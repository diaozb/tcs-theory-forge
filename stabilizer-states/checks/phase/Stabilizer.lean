/- From a one-dimensional fixed space of Pauli shifts to a phase packet.
   T is scaled to take a unit value at a chosen point s. -/
import Twist
open Lean.Grind
namespace Phase
variable {A B P C : Type} [IntModule A] [IntModule B] [IntModule P] [Field C]

theorem Root.faithful (e : Root P C) {x y : P} (h : e.val x = e.val y) : x = y := by
  have hi : e.val (x + -y) = 1 := by
    rw [e.add,h,← e.add,show y + -y = 0 by grind]
    exact (e.unit _).mpr rfl
  have := (e.unit _).mp hi
  grind

theorem Root.nonzero (e : Root P C) (x : P) : e.val x ≠ 0 := by
  have hi : e.val x * e.val (-x) = 1 := by
    rw [← e.add,show x + -x = 0 by grind]
    exact (e.unit _).mpr rfl
  grind

def Moves (e : Root P C) (T : B → C) (x : B) (g : Map B P) (v : P) :=
  ∀ b, T (b+x) = e.val (v+g b) * T b

def Stab (e : Root P C) (T : B → C) (x : B) (g : Map B P) := ∃ v, Moves e T x g v

/-- i enumerates the shift subgroup. All Paulis fixing T are used.
    Uniqueness is stated with a fixed nonzero coordinate. -/
structure Pure (i : Map A B) (e : Root P C) (s : B) (phase : P) (T : B → C) : Prop where
  value : T s = e.val phase
  shifts : ∀ b, (∃ g, Stab e T b g) ↔ ∃ a, i a = b
  unique : ∀ V : B → C, V s = T s →
    (∀ x g v, Moves e T x g v → Moves e V x g v) → ∀ b, V b = T b

def On (i : Map A B) (s b : B) := ∃ a, s+i a = b

theorem stableCoset (i : Map A B) (s b : B) (a : A) :
    On i s (b+i a) ↔ On i s b := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x-a,by rw [i.sub]; grind⟩
  · rintro ⟨x,hx⟩
    exact ⟨x+a,by rw [i.add]; grind⟩

variable {i : Map A B} {e : Root P C} {s : B} {phase : P} {T : B → C}

/-- Cutting T down to a single orbit still satisfies every stabilizer
    equation and agrees at s. Uniqueness forces this to be the whole state. -/
theorem supportOrbit (H : Pure i e s phase T) (y : B) (ne : T y ≠ 0) : On i s y := by
  classical
  let V := fun b => if On i s b then T b else 0
  have hs : On i s s := ⟨0,by rw [i.zero,AddCommMonoid.add_zero]⟩
  have mv : ∀ x g v, Moves e T x g v → Moves e V x g v := by
    intro x g v move b
    obtain ⟨a,rfl⟩ := (H.shifts x).mp ⟨g,v,move⟩
    simp only [V,stableCoset,move b]
    split <;> grind
  have eq := H.unique V (by simp [V,hs]) mv y
  by_cases hy : On i s y
  · exact hy
  · have zero : V y = 0 := by simp [V,hy]
    exact False.elim (ne (eq.symm.trans zero))

theorem extractForm (H : Pure i e s phase T) :
    ∃ F : Form A P, ∀ a, T (s+i a) = e.val (phase + F.q a) := by
  have ex : ∀ a, ∃ g, Stab e T (i a) g := fun a => (H.shifts _).mpr ⟨a,rfl⟩
  let g := fun a => Classical.choose (ex a)
  have gx : ∀ a, Stab e T (i a) (g a) := fun a => Classical.choose_spec (ex a)
  let v := fun a => Classical.choose (gx a)
  have mv : ∀ a, Moves e T (i a) (g a) (v a) := fun a => Classical.choose_spec (gx a)
  let q := fun a => v a + g a s
  let b := fun x y => g x (i y)
  have hq : ∀ a, T (s+i a) = e.val (phase + q a) := by
    intro a
    rw [mv a,H.value,← e.add,AddCommMonoid.add_comm]
  have pol (x y : A) : q (x+y) = q x + q y + b x y := by
    have hh := hq (x+y)
    rw [i.add,show s + (i x + i y) = s + i y + i x by grind,
        mv x,hq,← e.add,(g x).add] at hh
    have eq := e.faithful hh
    change q (x+y) = (v x + g x s) + q y + g x (i y)
    grind
  have sym (x y : A) : b x y = b y x := by
    have hh := pol x y
    rw [AddCommMonoid.add_comm x y,pol] at hh
    grind
  have addR (x y z : A) : b x (y+z) = b x y + b x z := by
    unfold b
    rw [i.add,(g x).add]
  have addL (x y z : A) : b (x+y) z = b x z + b y z := by
    rw [sym,addR,sym z x,sym z y]
  exact ⟨⟨q,b,pol,addL⟩,hq⟩

theorem labelRecovery (H : Pure i e s phase T) (F : Form A P)
    (hq : ∀ a, T (s+i a) = e.val (phase + F.q a)) (x : B) (g : Map B P) :
    Stab e T x g ↔ inCode i F x g := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨a,rfl⟩ := (H.shifts x).mp ⟨g,v,h⟩
    have first := h s
    rw [hq,H.value,← e.add] at first
    have f := e.faithful first
    refine ⟨a,rfl,?_⟩
    intro b
    have next := h (s+i b)
    rw [show s+i b+i a = s+i (a+b) by rw [i.add]; grind,hq,hq,g.add,← e.add,F.pol] at next
    have n := e.faithful next
    change F.b a b = g (i b)
    grind
  · rintro ⟨a,rfl,h⟩
    refine ⟨F.q a - g s,?_⟩
    intro y
    by_cases hy : On i s y
    · obtain ⟨b,rfl⟩ := hy
      rw [show s+i b+i a = s+i (a+b) by rw [i.add]; grind,hq,hq,g.add,← e.add,F.pol]
      apply congrArg e.val
      have hh : F.b a b = g (i b) := h b
      grind
    · have hy' : ¬ On i s (y+i a) := fun z => hy ((stableCoset i s y a).mp z)
      have h₁ : T y = 0 := Classical.byContradiction (fun ne => hy (supportOrbit H y ne))
      have h₂ : T (y+i a) = 0 :=
        Classical.byContradiction (fun ne => hy' (supportOrbit H _ ne))
      rw [h₁,h₂]; grind

/-- Inversion of phase on the unit group, and conjugation of zero, are
    the only properties of complex conjugation required at this point. -/
structure Conjugates (e : Root P C) (T U : B → C) : Prop where
  zero : ∀ b, T b = 0 → U b = 0
  inv : ∀ b p, T b = e.val p → U b = e.val (-p)

variable {U : B → C}

theorem normalForm (H : Pure i e s phase T) (hc : Conjugates e T U) :
    ∃ F : Form A P, Packet i F e s phase T U ∧ ∀ x g, Stab e T x g ↔ inCode i F x g := by
  obtain ⟨F,hq⟩ := extractForm H
  refine ⟨F,⟨hq,fun a => hc.inv _ _ (hq a),supportOrbit H,?_⟩,labelRecovery H F hq⟩
  intro b ne
  exact supportOrbit H b (fun h => ne (hc.zero b h))

/-- The ambient transform takes the three copies to the original amplitude
    times the indicator of its full Pauli label set, up to |D|. -/
theorem pauliCatalyst (H : Pure i e s phase T) (hc : Conjugates e T U)
    (inj : Function.Injective i.val) (D : Table A) (G : Table B)
    (z x : B) (g : Map B P) :
    (Stab e T x g → transform G e T U z x g = T z * D.card C) ∧
    (¬ Stab e T x g → transform G e T U z x g = 0) := by
  obtain ⟨F,hq,equiv⟩ := normalForm H hc
  rw [equiv]
  exact exactCatalyst hq inj D G z x g

/-- A four-copy inverse-phase transform for the same Pauli data. -/
theorem pauliConjugation {N : Int} (H : Pure i e s phase T) (hc : Conjugates e T U)
    (inj : Function.Injective i.val) (G : Ambient B N) (roots : HasRoots P)
    (L : List (Map B B)) (split : Sites L) :
    ∃ W : Witness N (-1), (∀ p : Four B, W.inv (W.change p) = p ∧ W.change (W.inv p) = p) ∧
    ∃ f : Four (Map B P), ∀ p : Four B, corrected W L f e s phase T p = amp s U p := by
  obtain ⟨F,hq,_⟩ := normalForm H hc
  exact exactConjugation inj G roots L split hq

end Phase
