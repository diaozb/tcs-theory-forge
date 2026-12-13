/- The four-copy matrix and its additive character defect. -/
import Quadratic
open Lean.Grind

namespace Phase

variable {A B P : Type} [IntModule A] [IntModule B] [IntModule P]

structure Four (A : Type) where
  x : A
  y : A
  z : A
  w : A

def Four.map (f : Map A B) (p : Four A) : Four B :=
  ⟨f p.x,f p.y,f p.z,f p.w⟩

def Four.plus (p t : Four A) : Four A :=
  ⟨p.x+t.x,p.y+t.y,p.z+t.z,p.w+t.w⟩

def Four.smul (u : Int) (p : Four A) : Four A :=
  ⟨u • p.x,u • p.y,u • p.z,u • p.w⟩

def Four.row (a b c d : Int) (p : Four A) : A :=
  a • p.x + b • p.y + c • p.z + d • p.w

def matrix (a b c d : Int) (p : Four A) : Four A :=
  ⟨p.row a (-b) (-c) (-d), p.row b a (-d) c,
   p.row c d a (-b), p.row d (-c) b a⟩

theorem localMatrix (f : Map A B) (a b c d : Int) (p : Four A) :
    (matrix a b c d p).map f = matrix a b c d (p.map f) := by
  simp only [matrix,Four.map,Four.row,f.add,f.scale]

theorem matrixAdd (a b c d : Int) (p t : Four A) :
    matrix a b c d (p.plus t) = (matrix a b c d p).plus (matrix a b c d t) := by
  simp only [matrix,Four.row,Four.plus,IntModule.zsmul_add,Four.mk.injEq]
  grind

def norm (a b c d : Int) := a*a+b*b+c*c+d*d

set_option maxHeartbeats 800000 in
theorem transposeProduct (a b c d : Int) (p : Four A) :
    matrix a (-b) (-c) (-d) (matrix a b c d p) = Four.smul (norm a b c d) p := by
  simp only [matrix,Four.row,Four.smul,norm,Four.mk.injEq,Int.neg_neg,
             IntModule.neg_zsmul,IntModule.zsmul_add,IntModule.add_zsmul,
             IntModule.zsmul_neg]
  simp only [← IntModule.mul_zsmul,Int.mul_comm]
  grind

theorem reverseProduct (a b c d : Int) (p : Four A) :
    matrix a b c d (matrix a (-b) (-c) (-d) p) = Four.smul (norm a b c d) p := by
  have h := transposeProduct a (-b) (-c) (-d) p
  simpa only [Int.neg_neg,norm,Int.neg_mul_neg] using h

def Form.b4 (F : Form A P) (p t : Four A) :=
  F.b p.x t.x + F.b p.y t.y + F.b p.z t.z + F.b p.w t.w

def Form.q4 (F : Form A P) (p : Four A) :=
  F.q p.x + F.q p.y + F.q p.z + F.q p.w

theorem Form.polarize4 (F : Form A P) (p t : Four A) :
    F.q4 (p.plus t) = F.q4 p + F.q4 t + F.b4 p t := by
  simp only [Form.q4,Form.b4,Four.plus,F.pol]
  grind

theorem adjoint (F : Form A P) (a b c d : Int) (p t : Four A) :
    F.b4 (matrix a b c d p) t = F.b4 p (matrix a (-b) (-c) (-d) t) := by
  simp only [Form.b4,matrix,Four.row,Int.neg_neg,F.addL,F.addR,F.scaleL,F.scaleR,F.negL,F.negR,IntModule.neg_zsmul]
  grind

theorem formProduct (F : Form A P) (a b c d : Int) (p t : Four A) :
    F.b4 (matrix a b c d p) (matrix a b c d t) = (norm a b c d) • F.b4 p t := by
  rw [adjoint,transposeProduct]
  simp only [Form.b4,Four.smul,F.scaleR,IntModule.zsmul_add]

/-- The exponent kills the labels. It need not kill their quadratic phases. -/
def Killed (A : Type) [IntModule A] (N : Int) : Prop := ∀ x : A, N • x = 0

structure Witness (N u : Int) where
  a : Int
  b : Int
  c : Int
  d : Int
  t : Int
  v : Int
  s : Int
  normEq : norm a b c d = u + t*N
  unitEq : v*u = 1 + s*N

variable {N u : Int}

def Witness.change (W : Witness N u) (p : Four A) := matrix W.a W.b W.c W.d p

def Witness.inv (W : Witness N u) (p : Four A) :=
  Four.smul W.v (matrix W.a (-W.b) (-W.c) (-W.d) p)

theorem matrixScale (a b c d v : Int) (p : Four A) :
    matrix a b c d (Four.smul v p) = Four.smul v (matrix a b c d p) := by
  simp only [matrix,Four.smul,Four.row,IntModule.zsmul_add,← IntModule.mul_zsmul, Int.mul_comm]

theorem Witness.undoScalar (W : Witness N u) (h : Killed A N) (x : A) :
    W.v • norm W.a W.b W.c W.d • x = x := by
  rw [W.normEq,IntModule.add_zsmul,IntModule.mul_zsmul,h,IntModule.zsmul_zero,
      AddCommMonoid.add_zero,← IntModule.mul_zsmul,W.unitEq,IntModule.add_zsmul,
      IntModule.mul_zsmul,h,IntModule.zsmul_zero,IntModule.one_zsmul,AddCommMonoid.add_zero]

theorem matrixInverses (W : Witness N u) (h : Killed A N) (p : Four A) :
    W.inv (W.change p) = p ∧ W.change (W.inv p) = p := by
  simp only [Witness.inv,Witness.change,matrixScale,transposeProduct,reverseProduct]
  simp only [Four.smul,W.undoScalar h]
  constructor <;> first | rfl | trivial

def correction (F : Form A P) (W : Witness N u) (p : Four A) :=
  F.q4 (W.change p) - u • F.q4 p

theorem congruence (F : Form A P) (W : Witness N u) (h : Killed A N) (p t : Four A) :
    F.b4 (W.change p) (W.change t) = u • F.b4 p t := by
  have hB (x y : A) : N • F.b x y = 0 := by
    rw [← F.scaleL,h]
    exact (F.left y).zero
  have h4 : N • F.b4 p t = 0 := by
    simp only [Form.b4,IntModule.zsmul_add,hB,AddCommMonoid.zero_add]
  unfold Witness.change
  rw [formProduct,W.normEq,IntModule.add_zsmul,IntModule.mul_zsmul,h4,IntModule.zsmul_zero,AddCommMonoid.add_zero]

theorem characterDefect (F : Form A P) (W : Witness N u) (h : Killed A N) (p t : Four A) :
    correction F W (p.plus t) = correction F W p + correction F W t := by
  have hadd : W.change (p.plus t) = (W.change p).plus (W.change t) :=
    matrixAdd ..
  unfold correction
  rw [hadd,F.polarize4,F.polarize4,congruence F W h,IntModule.zsmul_add,IntModule.zsmul_add]
  grind

theorem correctedPhase (F : Form A P) (W : Witness N u) (p : Four A) :
    F.q4 (W.change p) - correction F W p = u • F.q4 p := by
  unfold correction
  grind

theorem conjugatePhase (F : Form A P) (W : Witness N (-1)) (p : Four A) :
    F.q4 (W.change p) - correction F W p = -F.q4 p := by
  rw [correctedPhase,IntModule.neg_zsmul,IntModule.one_zsmul]

end Phase
