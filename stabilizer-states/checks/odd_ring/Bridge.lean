/-
  Pauli labels of the real sign state and exclusion of arbitrary orthogonal
  Cartesian splittings. This file is independent of Hilbert-space libraries.
-/
import FiveCycle
set_option autoImplicit false

namespace FiveCycle
open Site

variable {A U V W : Type}

theorem pa : ∀ x y z, plus (plus x y) z = plus x (plus y z) := by decide
theorem pc : ∀ x y, plus x y = plus y x := by decide
theorem pl : ∀ x y z, plus x (plus y z) = plus y (plus x z) := by decide
theorem cancelLeft : ∀ x y z, plus x y = plus x z → y = z := by decide

def total (x : Label Bool) : Bool :=
  plus (x a) (plus (x b) (plus (x c) (plus (x d) (x e))))

theorem totalPlus (x y : Label Bool) :
    total (fun i => plus (x i) (y i)) = plus (total x) (total y) := by
  simp only [total, pl, pc]

theorem totalRotate (x : Label Bool) : total (fun i => x (N i)) = total x := by
  simp only [total, N, pl, pc]

/-- Coordinates for a Pauli character use the nondegenerate form itself. -/
structure Alphabet (A : Type) extends Form A where
  add : A → A → A
  sumLeft : ∀ x y z, b (add x y) z = plus (b x z) (b y z)

variable (B : Alphabet A)

theorem Alphabet.sumRight (x y z : A) :
    B.b x (B.add y z) = plus (B.b x y) (B.b x z) := by
  rw [B.symm, B.sumLeft, B.symm y, B.symm z]

def quadratic (x : Label A) := total fun i => B.b (x i) (x (N i))
def weight (v x : Label A) := total fun i => B.b (v i) (x i)
def neighbors (u : Label A) : Label A := fun i => B.add (u (P i)) (u (N i))
def shift (u x : Label A) : Label A := fun i => B.add (x i) (u i)

theorem edge (x y u v) :
    B.b (B.add x u) (B.add y v) =
    plus (B.b x y) (plus (B.b u v) (plus (B.b u y) (B.b v x))) := by
  rw [B.sumLeft, B.sumRight, B.sumRight, B.symm x v]
  simp only [pa, pl, pc]

theorem previousSum (u x : Label A) :
    total (fun i => B.b (u i) (x (N i))) =
    total (fun i => B.b (u (P i)) (x i)) := by
  simpa only [pn] using totalRotate (fun i => B.b (u (P i)) (x i))

/-- Polarization of the sign exponent on all five edges. -/
theorem derivative (u x : Label A) :
    quadratic B (shift B u x) = plus (quadratic B x)
      (plus (quadratic B u) (weight B (neighbors B u) x)) := by
  simp only [quadratic, shift, weight, neighbors, edge]
  simp only [B.sumLeft, totalPlus, previousSum]

theorem weightSpike (v : Label A) (i : Site) (t : A) :
    weight B v (spike B.toForm i t) = B.b (v i) t := by
  cases i <;> simp [weight, total, spike]

theorem weightZero (v : Label A) :
    weight B v (fun _ => B.z) = false := by
  simp [weight, total]

/-- At computational basis x the signed Pauli takes the coefficient to x+u
    with sign exponent s + b(v,x). -/
def stabilizes (u v : Label A) (s : Bool) : Prop :=
  ∀ x, quadratic B (shift B u x) = plus (quadratic B x) (plus s (weight B v x))

theorem allPaulis (u v : Label A) (s : Bool) :
    stabilizes B u v s ↔ v = neighbors B u ∧ s = quadratic B u := by
  constructor
  · intro h
    have h₁ : ∀ x, plus s (weight B v x) =
        plus (quadratic B u) (weight B (neighbors B u) x) :=
      fun x => cancelLeft _ _ _ ((h x).symm.trans (derivative B u x))
    have hs : s = quadratic B u := by
      simpa only [weightZero, addZero] using h₁ (fun _ => B.z)
    refine ⟨?_, hs⟩
    funext i
    apply B.sep
    intro t
    have h₂ := h₁ (spike B.toForm i t)
    rw [hs, weightSpike, weightSpike] at h₂
    exact cancelLeft _ _ _ h₂
  · rintro ⟨rfl, rfl⟩
    exact derivative B u

/-- Difference in phase bits between the two orders of applying two Paulis. -/
def localSign (x v : A) (s : Bool) := plus s (B.b v x)
def localPair (u v t w : A) := plus (B.b v t) (B.b w u)

theorem commutatorSign (x u v t w : A) (r s : Bool) :
    plus (localSign B x w s) (localSign B (B.add x t) v r)
    = plus (localPair B u v t w)
      (plus (localSign B x v r) (localSign B (B.add x u) w s)) := by
  have k : ∀ a b c d e f, plus (plus a b) (plus c (plus d e)) =
      plus (plus e f) (plus (plus c d) (plus a (plus b f))) := by decide
  unfold localSign localPair
  rw [B.sumRight, B.sumRight]
  exact k _ _ _ _ _ _

theorem localTuple (i : Site) (u t : Label A) :
    localPair B (u i) (neighbors B u i) (t i) (neighbors B t i)
    = ring B.toForm i u t := by
  unfold localPair neighbors ring
  rw [B.sumLeft, B.sumLeft, B.symm (t (P i)), B.symm (t (N i))]
  exact pc _ _

def bit : Alphabet Bool where
  toForm := line
  add := plus
  sumLeft := by decide

def alternating : Alphabet Plane where
  toForm := plane
  add := fun x y => (plus x.1 y.1, plus x.2 y.2)
  sumLeft := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-- A simultaneous splitting may use arbitrary non-singleton factor sets.
    Only the second factor needs a zero annihilating all its local pairings. -/
def Split (C : Tuple W) : Prop :=
  ∃ (U V : Type) (D : Tuple U) (E : Tuple V) (u₀ u₁ : U) (v₀ v₁ : V)
    (f : U × V → W) (g : W → U × V),
    u₀ ≠ u₁ ∧ v₀ ≠ v₁ ∧
    (∀ i y, E i v₀ y = false) ∧ (∀ i x, E i x v₀ = false) ∧
    (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
    (∀ i x y, C i (f x) (f y) = joint D E i x y)

theorem noSplit {z : W} {C : Tuple W} (irr : Irreducible z C) : ¬ Split C := by
  rintro ⟨U,V,D,E,u₀,u₁,v₀,v₁,f,g,hu,hv,hleft,hright,gf,fg,pres⟩
  let p : U × V → U × V := fun x => (x.1,v₀)
  let r : W → W := fun x => f (p (g x))
  have adj : SelfAdj C r := by
    intro i x y
    have h : ∀ s t, joint D E i (p s) t = joint D E i s (p t) := by
      intro s t
      simp only [joint, p, hleft, hright]
    calc
      _ = C i (f (p (g x))) (f (g y)) := by rw [fg]
      _ = joint D E i (p (g x)) (g y) := pres _ _ _
      _ = joint D E i (g x) (p (g y)) := h _ _
      _ = C i (f (g x)) (f (p (g y))) := (pres _ _ _).symm
      _ = _ := by rw [fg]
  have idem : ∀ x, r (r x) = r x := by
    intro x
    simp only [r, gf, p]
  have use : ∀ x, g (r (f x)) = p x := by
    intro x
    simp only [r, gf]
  rcases irr r adj idem with h | h
  · apply hu
    have bad : p (u₀,v₀) = p (u₁,v₀) := by
      rw [← use, ← use (u₁,v₀), h, h]
    exact congrArg Prod.fst bad
  · apply hv
    have bad := use (u₀,v₁)
    rw [h, gf] at bad
    exact congrArg Prod.snd bad.symm

theorem bothNonsplit : (¬ Split (ring line)) ∧ (¬ Split (ring plane)) :=
  ⟨noSplit pentagon, noSplit doubleCover⟩

theorem bitPaulis (u v : L) (s : Bool) :
    stabilizes bit u v s ↔ v = neighbors bit u ∧ s = quadratic bit u :=
  allPaulis bit u v s

theorem planePaulis (u v : J) (s : Bool) :
    stabilizes alternating u v s ↔ v = neighbors alternating u ∧ s = quadratic alternating u :=
  allPaulis alternating u v s

theorem phaseTwo (x : Two) :
    phase hybrid (pack2 x) = plus (quadratic bit x.1) (quadratic alternating x.2) :=
  totalPlus (fun i => line.b (x.1 i) (x.1 (N i))) (fun i => plane.b (x.2 i) (x.2 (N i)))

theorem phaseThree (x : Three) :
    phase dot3 (pack3 x) = plus (quadratic bit x.1)
      (plus (quadratic bit x.2.1) (quadratic bit x.2.2)) := by
  let g : L → Label Bool := fun q i => line.b (q i) (q (N i))
  exact (totalPlus (g x.1) (fun i => plus (g x.2.1 i) (g x.2.2 i))).trans
    (congrArg (plus _) (totalPlus (g x.2.1) (g x.2.2)))

/-- Equality of the two product sign functions under the invertible local change. -/
theorem productSigns (x : Two) :
    plus (quadratic bit (forward x).1)
      (plus (quadratic bit (forward x).2.1) (quadratic bit (forward x).2.2))
    = plus (quadratic bit x.1) (quadratic alternating x.2) :=
  (phaseThree (forward x)).symm.trans ((allAmplitudes (pack2 x)).trans (phaseTwo x))

#print axioms bothNonsplit
#print axioms allPaulis
#print axioms commutatorSign
#print axioms localTuple
#print axioms productSigns

end FiveCycle
