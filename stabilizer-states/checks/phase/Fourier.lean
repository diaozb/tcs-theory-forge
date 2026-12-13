/- The character sum and its application to the three-copy move.
   The finite domain is presented by a translation-invariant enumeration. -/
import Quadratic
open Lean.Grind

namespace Phase
variable {A P C : Type} [IntModule A] [IntModule P] [Field C]

/-- An enumeration (with translation-invariance) for the support group. -/
structure Table (A : Type) [IntModule A] where
  elems : List A
  complete : ∀ a, a ∈ elems
  once : elems.Nodup
  shift : ∀ a, (elems.map (fun b => a+b)).Perm elems

/-- Additive phases as multiplicative scalars, faithfully represented at the unit. -/
structure Root (P C : Type) [IntModule P] [Field C] where
  val : P → C
  add : ∀ u v, val (u+v) = val u * val v
  unit : ∀ u, val u = 1 ↔ u = 0

theorem permSum {l m : List C} (h : l.Perm m) : l.sum = m.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.sum_cons,List.sum_cons, ih]
  | swap a b l => simp only [List.sum_cons]; grind
  | trans _ _ ih ih' => exact ih.trans ih'

omit [IntModule A] in
theorem factor (r : C) (f : A → C) (l : List A) :
    (l.map (fun x => r * f x)).sum = r * (l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil]; grind
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; grind

def Table.card (D : Table A) (C : Type) [Field C] : C :=
  (D.elems.map (fun _ => (1 : C))).sum

def charSum (D : Table A) (e : Root P C) (g : Map A P) :=
  (D.elems.map (fun y => e.val (g y))).sum

theorem shiftSum (D : Table A) (e : Root P C) (g : Map A P) (a : A) :
    charSum D e g = e.val (g a) * charSum D e g := by
  have h := permSum ((D.shift a).map (fun y => e.val (g y)))
  simp only [List.map_map,Function.comp_def,g.add,e.add] at h
  exact h.symm.trans (factor (e.val (g a)) (fun y => e.val (g y)) D.elems)

theorem orthogonality (D : Table A) (e : Root P C) (g : Map A P) :
    ((∀ y, g y = 0) → charSum D e g = D.card C) ∧
    ((∃ y, g y ≠ 0) → charSum D e g = 0) := by
  constructor
  · intro h
    simp only [charSum,Table.card,h,(e.unit 0).2 rfl]
  · rintro ⟨a,ha⟩
    have h₁ : e.val (g a) ≠ 1 := fun w => ha ((e.unit _).mp w)
    have h₂ := shiftSum D e g a
    grind

def defect (F : Form A P) (x : A) (chi : Map A P) : Map A P where
  val y := F.b x y - chi y
  add y z := by rw [F.addR,chi.add]; grind

def LLabel (F : Form A P) (x : A) (chi : Map A P) := ∀ y, F.b x y = chi y

/-- Unnormalized Fourier coefficient after moving the three input copies.
    The output coordinates are the old catalyst z, x, and the dual label chi. -/
def coeff (D : Table A) (e : Root P C) (F : Form A P) (z x : A) (chi : Map A P) : C :=
  (D.elems.map fun y =>
    let v := mix (z,x,y)
    e.val (F.q v.1 + F.q v.2.1 - F.q v.2.2 - chi y)).sum

theorem factoredCoeff (D : Table A) (e : Root P C) (F : Form A P) (z x : A)
    (chi : Map A P) : coeff D e F z x chi = e.val (F.q z) * charSum D e (defect F x chi) := by
  have hx (y : A) : F.q (mix (z,x,y)).1 + F.q (mix (z,x,y)).2.1 -
      F.q (mix (z,x,y)).2.2 - chi y = F.q z + defect F x chi y := by
    rw [threePhases]
    change F.q z + F.b x y - chi y = F.q z + (F.b x y - chi y)
    grind
  simp only [coeff,hx,e.add]
  exact factor (e.val (F.q z)) (fun y => e.val (defect F x chi y)) D.elems

theorem codeCoefficient (D : Table A) (e : Root P C) (F : Form A P) (z x : A) (chi : Map A P) :
    (LLabel F x chi → coeff D e F z x chi = e.val (F.q z) * D.card C) ∧
    (¬ LLabel F x chi → coeff D e F z x chi = 0) := by
  rw [factoredCoeff]
  have orth := orthogonality D e (defect F x chi)
  constructor
  · intro h
    have zero (y : A) : defect F x chi y = 0 := by
      change F.b x y - chi y = 0
      rw [h y]
      grind
    rw [orth.1 zero]
  · intro h
    have witness : ∃ y, defect F x chi y ≠ 0 := by
      apply Classical.byContradiction
      intro he
      apply h
      intro y
      have hz : defect F x chi y = 0 := Classical.byContradiction fun hne => he ⟨y,hne⟩
      change F.b x y - chi y = 0 at hz
      grind
    rw [orth.2 witness]
    grind
end Phase
