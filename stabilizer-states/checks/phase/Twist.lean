/- The four-copy reduction on all ambient basis labels. -/
import Catalyst
import Squares
open Lean.Grind
namespace Phase
variable {A B P C : Type} [IntModule A] [IntModule B] [IntModule P] [Field C] {N u : Int}

theorem inverseMap (i : Map A B) (W : Witness N u) (p : Four A) :
    (W.inv p).map i = W.inv (p.map i) := by
  unfold Witness.inv
  rw [← localMatrix]
  simp only [Four.map,Four.smul,i.scale]

def amp (s : B) (T : B → C) (p : Four B) :=
  T (s+p.x) * T (s+p.y) * T (s+p.z) * T (s+p.w)

structure TwistInput (i : Map A B) (F : Form A P) (e : Root P C) (s : B)
    (phase : P) (T : B → C) (u : Int) : Prop where
  atLabel : ∀ a, T (s+i a) = e.val (u • (phase + F.q a))
  support : ∀ b, T b ≠ 0 → ∃ a, s+i a = b

variable {i : Map A B} {F : Form A P} {e : Root P C} {s : B} {phase : P} {T U : B → C}

theorem ampValue (H : TwistInput i F e s phase T u) (p : Four A) :
    amp s T (p.map i) = e.val (u • ((4:Int) • phase + F.q4 p)) := by
  simp only [amp,Four.map,H.atLabel,← e.add,← IntModule.zsmul_add]
  apply congrArg e.val
  apply congrArg (fun v : P => u • v)
  simp only [Form.q4]
  grind

theorem ampOutside (H : TwistInput i F e s phase T u) (p : Four B)
    (h : ¬ ∃ q : Four A, q.map i = p) : amp s T p = 0 := by
  apply Classical.byContradiction
  intro ne
  unfold amp at ne
  obtain ⟨a,ha⟩ := H.support (s+p.x) (by grind)
  obtain ⟨b,hb⟩ := H.support (s+p.y) (by grind)
  obtain ⟨c,hc⟩ := H.support (s+p.z) (by grind)
  obtain ⟨d,hd⟩ := H.support (s+p.w) (by grind)
  apply h
  refine ⟨⟨a,b,c,d⟩,?_⟩
  cases p
  simp only [Four.map,Four.mk.injEq]
  grind

/-- The global corrective phase is isolated from the site contributions. -/
def offset (u : Int) (phase : P) := u • ((4:Int) • phase) - (4:Int) • phase

def corrected (W : Witness N u) (L : List (Map B B)) (f : Four (Map B P)) (e : Root P C)
    (s : B) (phase : P) (T : B → C) (p : Four B) : C :=
  amp s T (W.change p) * e.val (offset u phase - localPhase L f p)

theorem applyTwist (inj : Function.Injective i.val) (G : Ambient B N) (roots : HasRoots P)
    (L : List (Map B B)) (split : Sites L) (W : Witness N u)
    (H : TwistInput i F e s phase T 1) (K : TwistInput i F e s phase U u) :
    ∃ f : Four (Map B P), ∀ p : Four B, corrected W L f e s phase T p = amp s U p := by
  obtain ⟨inv,comm,⟨f,hf⟩⟩ := localTwist i inj G roots L split F W
  refine ⟨f,?_⟩
  intro p
  by_cases hp : ∃ q : Four A, q.map i = p
  · obtain ⟨q,rfl⟩ := hp
    rw [corrected,← comm,ampValue H,ampValue K,← e.add,IntModule.one_zsmul]
    apply congrArg e.val
    unfold offset
    rw [IntModule.zsmul_add]
    have h := hf q
    grind
  · have away : ¬ ∃ q : Four A, q.map i = W.change p := by
      rintro ⟨q,hq⟩
      exact hp ⟨W.inv q,by rw [inverseMap,hq,(inv _).1]⟩
    rw [corrected,ampOutside H _ away,ampOutside K _ hp]
    grind

theorem exactTwist (inj : Function.Injective i.val) (G : Ambient B N) (roots : HasRoots P)
    (L : List (Map B B)) (split : Sites L) (v t : Int) (unit : v*u = 1+t*N)
    (H : TwistInput i F e s phase T 1) (K : TwistInput i F e s phase U u) :
    ∃ W : Witness N u, (∀ p : Four B, W.inv (W.change p) = p ∧ W.change (W.inv p) = p) ∧
    ∃ f : Four (Map B P), ∀ p : Four B, corrected W L f e s phase T p = amp s U p := by
  obtain ⟨W⟩ := fourSquares N u v t G.pos unit
  exact ⟨W,matrixInverses W G.kill,applyTwist inj G roots L split W H K⟩

theorem exactConjugation (inj : Function.Injective i.val) (G : Ambient B N) (roots : HasRoots P)
    (L : List (Map B B)) (split : Sites L) (H : Packet i F e s phase T U) :
    ∃ W : Witness N (-1), (∀ p : Four B, W.inv (W.change p) = p ∧ W.change (W.inv p) = p) ∧
    ∃ f : Four (Map B P), ∀ p : Four B, corrected W L f e s phase T p = amp s U p := by
  have h : TwistInput i F e s phase T 1 := ⟨by intro a; rw [H.pos,IntModule.one_zsmul],H.support⟩
  have k : TwistInput i F e s phase U (-1) :=
    ⟨by intro a; rw [H.neg,IntModule.neg_zsmul,IntModule.one_zsmul],H.supportR⟩
  exact exactTwist inj G roots L split (-1) 0 (by grind only) h k
end Phase
