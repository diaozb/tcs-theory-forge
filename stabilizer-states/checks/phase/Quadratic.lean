/- Phase identities for finite abelian stabilizer codes.
   All groups below are written additively, including the phase group.
   Only Init is required. -/
import Init
open Lean.Grind

namespace Phase

variable {A B P : Type} [IntModule A] [IntModule B] [IntModule P]

/-- An additive map of abelian groups, with no finiteness assumptions. -/
structure Map (A B : Type) [IntModule A] [IntModule B] where
  val : A → B
  add : ∀ x y, val (x+y) = val x + val y

instance : CoeFun (Map A B) (fun _ => A → B) := ⟨Map.val⟩

theorem Map.zero (f : Map A B) : f 0 = 0 := by
  have h := f.add 0 0
  rw [AddCommMonoid.zero_add] at h
  grind

theorem Map.neg (f : Map A B) (a : A) : f (-a) = -f a := by
  have h := f.add (-a) a
  rw [AddCommGroup.neg_add_cancel, f.zero] at h
  grind

theorem Map.sub (f : Map A B) (a b : A) : f (a-b) = f a - f b := by
  rw [AddCommGroup.sub_eq_add_neg, f.add, f.neg, AddCommGroup.sub_eq_add_neg]

theorem Map.scale (f : Map A B) (m : Int) (a : A) : f (m • a) = m • f a := by
  have hn : ∀ n : Nat, f ((n : Int) • a) = (n : Int) • f a := by
    intro n
    induction n with
    | zero => simp only [Int.ofNat_zero, IntModule.zero_zsmul, f.zero]
    | succ n ih =>
      simp only [Int.natCast_succ, IntModule.add_zsmul, IntModule.one_zsmul, f.add, ih]
  cases m with
  | ofNat n => exact hn n
  | negSucc n =>
    change f ((-((n+1 : Nat) : Int)) • a) = (-((n+1 : Nat) : Int)) • f a
    rw [IntModule.neg_zsmul, f.neg, hn, IntModule.neg_zsmul]

/-- A quadratic phase specified via its polarization. -/
structure Form (A P : Type) [IntModule A] [IntModule P] where
  q : A → P
  b : A → A → P
  pol : ∀ x y, q (x+y) = q x + q y + b x y
  addL : ∀ x y z, b (x+y) z = b x z + b y z

theorem Form.symm (F : Form A P) (x y : A) : F.b x y = F.b y x := by
  have h := F.pol x y
  rw [AddCommMonoid.add_comm x y, F.pol] at h
  grind

theorem Form.addR (F : Form A P) (x y z : A) :
    F.b x (y+z) = F.b x y + F.b x z := by
  rw [F.symm, F.addL, F.symm y, F.symm z]

def Form.left (F : Form A P) (y : A) : Map A P := ⟨fun x => F.b x y, fun x t => F.addL x t y⟩
def Form.right (F : Form A P) (x : A) : Map A P := ⟨F.b x, F.addR x⟩

theorem Form.negR (F : Form A P) (x y : A) : F.b x (-y) = -F.b x y :=
  (F.right x).neg y

theorem Form.negL (F : Form A P) (x y : A) : F.b (-x) y = -F.b x y :=
  (F.left y).neg x

theorem Form.scaleR (F : Form A P) (m : Int) (x y : A) : F.b x (m • y) = m • F.b x y :=
  (F.right x).scale m y

theorem Form.scaleL (F : Form A P) (m : Int) (x y : A) : F.b (m • x) y = m • F.b x y :=
  (F.left y).scale m x

abbrev Triple (A : Type) := A × A × A

def mix (t : Triple A) : Triple A :=
  let (z,x,y) := t
  (z+x,z-y,z+x-y)

def undo (t : Triple A) : Triple A :=
  let (a,b,c) := t
  (a+b-c,c-b,a-c)

def map3 (f : Map A B) (v : Triple A) : Triple B := (f v.1, f v.2.1, f v.2.2)

theorem twoInverses (t : Triple A) : undo (mix t) = t ∧ mix (undo t) = t := by
  rcases t with ⟨z,x,y⟩
  simp only [mix,undo,Prod.mk.injEq]
  grind

theorem localMix (f : Map A B) (t : Triple A) : map3 f (mix t) = mix (map3 f t) := by
  rcases t with ⟨z,x,y⟩
  simp only [map3,mix,f.add,f.sub]

theorem threePhases (F : Form A P) (t : Triple A) :
    F.q (mix t).1 + F.q (mix t).2.1 - F.q (mix t).2.2 =
    F.q t.1 + F.b t.2.1 t.2.2 := by
  rcases t with ⟨z,x,y⟩
  simp only [mix, AddCommGroup.sub_eq_add_neg, F.pol, F.addL, F.negR]
  grind

end Phase
