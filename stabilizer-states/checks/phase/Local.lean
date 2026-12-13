/- Localizing the corrective character over copies and physical sites. -/
import Extension
import Fourier
open Lean.Grind
namespace Phase

variable {A B P C : Type} [IntModule A] [IntModule B] [IntModule P] [Field C]
variable {N u : Int}

/-- Finite ambient input data. The table is for the ambient group, not the code. -/
structure Ambient (B : Type) [IntModule B] (N : Int) where
  labels : List B
  cover : ∀ b, b ∈ labels
  pos : 0 < N
  kill : Killed B N

theorem subgroupExponent (i : Map A B) (inj : Function.Injective i.val) (G : Ambient B N) :
    Killed A N := by
  intro a
  apply inj
  rw [i.scale,G.kill,i.zero]

def Four.pair (f : Four (Map B P)) (p : Four B) : P := f.x p.x + f.y p.y + f.z p.z + f.w p.w

theorem splitCorrection (i : Map A B) (inj : Function.Injective i.val) (G : Ambient B N)
    (roots : HasRoots P) (d : Four A → P) (hd : ∀ p t, d (p.plus t) = d p + d t) :
    ∃ f : Four (Map B P), ∀ p : Four A, f.pair (p.map i) = d p := by
  have ext : ∀ j : A → Four A, (∀ x y, j (x+y) = (j x).plus (j y)) →
      ∃ g : Map B P, ∀ a, g (i a) = d (j a) := by
    intro j lin
    let h : Map A P := ⟨fun a => d (j a), by intro x y; rw [lin,hd]⟩
    exact extendCharacter i inj h G.labels G.cover N G.pos G.kill roots
  obtain ⟨a,ha⟩ := ext (fun x => ⟨x,0,0,0⟩) (by simp only [Four.plus,AddCommMonoid.zero_add]; intros; trivial)
  obtain ⟨b,hb⟩ := ext (fun x => ⟨0,x,0,0⟩) (by simp only [Four.plus,AddCommMonoid.zero_add]; intros; trivial)
  obtain ⟨c,hc⟩ := ext (fun x => ⟨0,0,x,0⟩) (by simp only [Four.plus,AddCommMonoid.zero_add]; intros; trivial)
  obtain ⟨e,he⟩ := ext (fun x => ⟨0,0,0,x⟩) (by simp only [Four.plus,AddCommMonoid.zero_add]; intros; trivial)
  refine ⟨⟨a,b,c,e⟩,?_⟩
  intro p
  simp only [Four.pair,Four.map,ha,hb,hc,he,← hd]
  simp only [Four.plus,AddCommMonoid.zero_add,AddCommMonoid.add_zero]

/-- A direct product supplies a list of coordinate projections followed by
    zero-padding. Summing the resulting column recovers the original label. -/
def Sites (L : List (Map B B)) := ∀ b, (L.map (fun j => j b)).sum = b

def bySite (L : List (Map B B)) (f : Map B P) (x : B) : P :=
  (L.map (fun j => f (j x))).sum

theorem sumCharacters (L : List (Map B B)) (s : Sites L) (f : Map B P) (x : B) :
    bySite L f x = f x := by
  have aux (l : List (Map B B)) : bySite l f x = f ((l.map (fun j => j x)).sum) := by
    induction l with
    | nil => simp only [bySite,List.map_nil,List.sum_nil,f.zero]
    | cons j t ih =>
      simp only [bySite,List.map_cons,List.sum_cons,f.add] at ih ⊢
      rw [ih]
  rw [aux,s x]

def localPhase (L : List (Map B B)) (f : Four (Map B P)) (p : Four B) : P :=
  bySite L f.x p.x + bySite L f.y p.y + bySite L f.z p.z + bySite L f.w p.w

/-- A four-copy permutation of the ambient labels and sitewise diagonal phases.
    The resulting equality is for phase functions on the support. -/
theorem localTwist (i : Map A B) (inj : Function.Injective i.val) (G : Ambient B N)
    (roots : HasRoots P) (L : List (Map B B)) (s : Sites L) (F : Form A P) (W : Witness N u) :
    (∀ t : Four B, W.inv (W.change t) = t ∧ W.change (W.inv t) = t) ∧
    (∀ p : Four A, (W.change p).map i = W.change (p.map i)) ∧
    ∃ f : Four (Map B P), ∀ p : Four A,
      F.q4 (W.change p) - localPhase L f (p.map i) = u • F.q4 p := by
  refine ⟨matrixInverses W G.kill,fun p => localMatrix i _ _ _ _ p,?_⟩
  obtain ⟨f,hf⟩ := splitCorrection i inj G roots (correction F W)
    (characterDefect F W (subgroupExponent i inj G))
  refine ⟨f,?_⟩
  intro p
  simp only [localPhase,sumCharacters L s]
  change F.q4 (W.change p) - f.pair (p.map i) = u • F.q4 p
  rw [hf,correctedPhase]

def restrictChar (i : Map A B) (g : Map B P) : Map A P :=
  ⟨fun a => g (i a),by intro x y; rw [i.add,g.add]⟩

def label (i : Map A B) (F : Form A P) (x : A) (g : Map B P) :=
  LLabel F x (restrictChar i g)

/-- The unnormalized Fourier amplitudes are equal on every fiber of code
    labels, with zero off it. Every fiber has a point. -/
theorem fullCode (i : Map A B) (inj : Function.Injective i.val) (G : Ambient B N)
    (D : Table A) (roots : HasRoots P) (e : Root P C) (F : Form A P) (x z : A) :
    (∃ g, label i F x g) ∧
    ∀ g, (label i F x g →
        coeff D e F z x (restrictChar i g) = e.val (F.q z) * D.card C) ∧
      (¬ label i F x g → coeff D e F z x (restrictChar i g) = 0) := by
  obtain ⟨g,hg⟩ := extendCharacter i inj (F.right x) G.labels G.cover N G.pos G.kill roots
  exact ⟨⟨g,fun y => (hg y).symm⟩,fun g => codeCoefficient D e F z x (restrictChar i g)⟩

theorem codeAdd (i : Map A B) (F : Form A P) (x y : A) (g h k : Map B P)
    (hx : label i F x g) (hy : label i F y h) (hk : ∀ b, k b = g b + h b) :
    label i F (x+y) k := by
  intro a
  change F.b (x+y) a = k (i a)
  rw [F.addL,hk,hx a,hy a]
  rfl

/-- For every pair of code labels, the symplectic character vanishes. -/
theorem isotropic (i : Map A B) (F : Form A P) (x y : A) (g h : Map B P)
    (hx : label i F x g) (hy : label i F y h) : g (i y) = h (i x) :=
  (hx y).symm.trans ((F.symm x y).trans (hy x))
end Phase
