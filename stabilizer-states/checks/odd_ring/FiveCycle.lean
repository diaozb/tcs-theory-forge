/-
  Five labelled parties and two inequivalent lengths of orthogonal decomposition.
  Check with the Lean kernel, with no Mathlib prerequisite.
  We formalize the binary commutation tuple and the phase identity. The physical
  interpretation for stabilizer states is given separately in the companion note.
-/
import Init

set_option autoImplicit false

namespace FiveCycle

inductive Site
  | a | b | c | d | e
  deriving DecidableEq, Repr

open Site

def N : Site → Site
  | a => b | b => c | c => d | d => e | e => a

def P : Site → Site
  | a => e | b => a | c => b | d => c | e => d

@[simp] theorem pn (i) : P (N i) = i := by cases i <;> rfl
@[simp] theorem np (i) : N (P i) = i := by cases i <;> rfl
@[simp] theorem ni (i) : N i ≠ i := by cases i <;> decide
@[simp] theorem pi' (i) : P i ≠ i := by cases i <;> decide
@[simp] theorem inn (i) : i ≠ N i := by cases i <;> decide
@[simp] theorem ipp (i) : i ≠ P i := by cases i <;> decide
@[simp] theorem near (i) : P i ≠ N i := by cases i <;> decide
@[simp] theorem farN (i) : N (N i) ≠ i := by cases i <;> decide
@[simp] theorem farP (i) : P (P i) ≠ i := by cases i <;> decide
@[simp] theorem tripleN (i) : N (N (N i)) = P (P i) := by cases i <;> rfl
@[simp] theorem tripleP (i) : P (P (P i)) = N (N i) := by cases i <;> rfl

def plus (x y : Bool) := decide (x ≠ y)
@[simp] theorem addZero (x) : plus x false = x := by cases x <;> rfl
@[simp] theorem zeroAdd (x) : plus false x = x := by cases x <;> rfl
theorem addEq (x y) : plus x y = false → x = y := by cases x <;> cases y <;> decide

/-- Only symmetric, zero and separation are needed for the rigidity argument. -/
structure Form (A : Type) where
  z : A
  b : A → A → Bool
  symm : ∀ u v, b u v = b v u
  left : ∀ u, b z u = false
  sep : ∀ x y, (∀ u, b x u = b y u) → x = y

variable {A : Type}

@[simp] theorem Form.right (B : Form A) (u) : B.b u B.z = false :=
  (B.symm u B.z).trans (B.left u)

attribute [simp] Form.left

abbrev Label (A : Type) := Site → A
abbrev Tuple (V : Type) := Site → V → V → Bool

/-- A local commutator form in graph-generator coordinates. -/
def ring (B : Form A) : Tuple (Label A) :=
  fun i x y => plus (plus (B.b (x i) (y (P i))) (B.b (x i) (y (N i))))
                    (plus (B.b (x (P i)) (y i)) (B.b (x (N i)) (y i)))

def spike (B : Form A) (i : Site) (u : A) : Label A :=
  fun j => if j = i then u else B.z

@[simp] theorem spikeHere (B : Form A) (i : Site) (u) : spike B i u i = u := by
  simp [spike]

@[simp] theorem testNext (B : Form A) (i : Site) (x : Label A) (u : A) :
    ring B i x (spike B (N i) u) = B.b (x i) u := by
  simp [ring, spike]

/-- A label in the radical at i has zero at i and equal neighbours. -/
theorem radical (B : Form A) (i : Site) (x : Label A)
    (h : ∀ y, ring B i x y = false) :
    x i = B.z ∧ x (P i) = x (N i) := by
  constructor
  · apply B.sep
    intro u
    simpa using h (spike B (N i) u)
  · apply B.sep
    intro u
    apply addEq
    simpa [ring, spike] using h (spike B i u)

/-- No linearity assumption on a simultaneous self-adjoint idempotent. -/
def SelfAdj {V : Type} (C : Tuple V) (f : V → V) : Prop :=
  ∀ i x y, C i (f x) y = C i x (f y)

def Irreducible {V : Type} (z : V) (C : Tuple V) : Prop :=
  ∀ f : V → V, SelfAdj C f → (∀ u, f (f u) = f u) →
    (∀ u, f u = z) ∨ (∀ u, f u = u)

def action (B : Form A) (f : Label A → Label A) (i : Site) (u : A) :=
  f (spike B i u) i

variable (B : Form A) (f : Label A → Label A)

/-- Two local radicals force each one-site subspace to be invariant. -/
theorem spikeInvariant (h : SelfAdj (ring B) f) (i : Site) (u : A) :
    f (spike B i u) = spike B i (action B f i u) := by
  obtain ⟨h₁,h₂⟩ := radical B (N (N i)) (f (spike B i u)) (by
    intro y
    rw [h]
    simp [ring, spike])
  obtain ⟨h₃,h₄⟩ := radical B (P (P i)) (f (spike B i u)) (by
    intro y
    rw [h]
    simp [ring, spike])
  simp only [pn, tripleN, h₃] at h₂
  simp only [np, tripleP, h₁] at h₄
  funext j
  have cases5 : j = i ∨ j = N i ∨ j = P i ∨ j = N (N i) ∨ j = P (P i) := by
    cases i <;> cases j <;> decide
  rcases cases5 with rfl | rfl | rfl | rfl | rfl
  · simp [action]
  · simpa [spike] using h₂
  · simpa [spike] using h₄.symm
  · simpa [spike] using h₁
  · simpa [spike] using h₃

theorem acrossEdge (h : SelfAdj (ring B) f) (i) (u v) :
    B.b (action B f i u) v = B.b u (action B f (N i) v) := by
  have p := h i (spike B i u) (spike B (N i) v)
  rw [spikeInvariant B f h (N i) v] at p
  simpa [action] using p

theorem twoSteps (h : SelfAdj (ring B) f) (i) (u) :
    action B f (N (N i)) u = action B f i u := by
  apply B.sep
  intro v
  calc
    _ = B.b v (action B f (N (N i)) u) := B.symm _ _
    _ = B.b (action B f (N i) v) u := (acrossEdge B f h (N i) v u).symm
    _ = B.b u (action B f (N i) v) := B.symm _ _
    _ = _ := (acrossEdge B f h i u v).symm

theorem uniform (h : SelfAdj (ring B) f) (i) (u) :
    action B f i u = action B f a u := by
  have hca : action B f c u = action B f a u := twoSteps B f h a u
  have hec : action B f e u = action B f c u := twoSteps B f h c u
  have hbe : action B f b u = action B f e u := twoSteps B f h e u
  have hdb : action B f d u = action B f b u := twoSteps B f h b u
  cases i <;> simp only [hdb, hbe, hec, hca]

theorem localAction (h : SelfAdj (ring B) f) (x) (i) :
    f x i = action B f a (x i) := by
  apply B.sep
  intro v
  calc
    _ = ring B i (f x) (spike B (N i) v) := (testNext B i (f x) v).symm
    _ = ring B i x (f (spike B (N i) v)) := h i x _
    _ = B.b (x i) (action B f (N i) v) := by
      rw [spikeInvariant B f h, testNext]
    _ = B.b (action B f i (x i)) v := (acrossEdge B f h i (x i) v).symm
    _ = _ := by rw [uniform B f h i]

/-- A dual pair of vectors separates points in a line and in a symplectic plane. -/
def Rigid (C : Form A) : Prop :=
  ∀ v w x y, C.b v w = true → C.b x v = C.b y v → C.b x w = C.b y w → x = y

theorem baseProjection (rigid : Rigid B) (g : A → A)
    (adj : ∀ x y, B.b (g x) y = B.b x (g y))
    (idem : ∀ x, g (g x) = g x) :
    (∀ x, g x = B.z) ∨ (∀ x, g x = x) := by
  by_cases h : ∀ v w, B.b (g v) w = false
  · left
    intro x
    exact B.sep _ _ (by intro w; simpa using h x w)
  · right
    obtain ⟨v, hv⟩ := Classical.not_forall.mp h
    obtain ⟨w, hw⟩ := Classical.not_forall.mp hv
    have paired : B.b (g v) (g w) = true := by
      rw [← adj, idem]
      cases ha : B.b (g v) w
      · exact False.elim (hw ha)
      · rfl
    intro x
    apply rigid (g v) (g w) _ _ paired
    · rw [adj, idem]
    · rw [adj, idem]

theorem ringIrreducible (rigid : Rigid B) :
    Irreducible (fun _ => B.z) (ring B) := by
  intro g h idem
  have adj : ∀ u v, B.b (action B g a u) v = B.b u (action B g a v) := by
    intro u v
    have p := acrossEdge B g h a u v
    rw [uniform B g h (N a)] at p
    exact p
  have sq : ∀ u, action B g a (action B g a u) = action B g a u := by
    intro u
    have k := congrFun (idem (spike B a u)) a
    rw [localAction B g h, localAction B g h, spikeHere] at k
    exact k
  rcases baseProjection B rigid (action B g a) adj sq with zero | one
  · left
    intro x
    funext i
    exact (localAction B g h x i).trans (zero _)
  · right
    intro x
    funext i
    exact (localAction B g h x i).trans (one _)

/-! Instantiations for the line and alternating plane. -/

local instance decidePairs {X Y : Type} (pred : X × Y → Prop)
    [inst : Decidable (∀ x y, pred (x, y))] : Decidable (∀ z, pred z) :=
  decidable_of_iff (∀ x y, pred (x,y))
    ⟨fun h z => h z.1 z.2, fun h x y => h (x,y)⟩

abbrev Plane := Bool × Bool
abbrev Triple := Bool × Plane

def cross (x y : Plane) : Bool :=
  plus (x.1 && y.2) (x.2 && y.1)

def line : Form Bool where
  z := false
  b := fun x y => x && y
  symm := by decide
  left := by decide
  sep := by decide

def plane : Form Plane where
  z := (false, false)
  b := cross
  symm := by decide
  left := by decide
  sep := by decide

theorem rigidLine : Rigid line := by unfold Rigid; decide
theorem rigidPlane : Rigid plane := by unfold Rigid; decide

theorem pentagon : Irreducible (fun _ => false) (ring line) :=
  ringIrreducible line rigidLine

theorem doubleCover : Irreducible (fun _ => (false, false)) (ring plane) :=
  ringIrreducible plane rigidPlane

/-! Congruence witness for I₃ and [1] ⊕ J. Multiplication is by rows. -/

def M (x : Triple) : Triple :=
  (plus x.1 x.2.1, plus (plus x.1 x.2.1) x.2.2, plus x.1 x.2.2)

def invM (x : Triple) : Triple :=
  (plus (plus x.1 x.2.1) x.2.2, plus x.2.1 x.2.2, plus x.1 x.2.1)

def sum3 (x y : Triple) : Triple :=
  (plus x.1 y.1, plus x.2.1 y.2.1, plus x.2.2 y.2.2)

theorem leftInverse : ∀ x, invM (M x) = x := by decide
theorem rightInverse : ∀ x, M (invM x) = x := by decide
theorem linear : ∀ x y, M (sum3 x y) = sum3 (M x) (M y) := by decide

def dot3 (x y : Triple) : Bool :=
  plus (x.1 && y.1) (plus (x.2.1 && y.2.1) (x.2.2 && y.2.2))

def hybrid (x y : Triple) : Bool :=
  plus (x.1 && y.1) (cross x.2 y.2)

theorem change : ∀ x y, dot3 (M x) (M y) = hybrid x y := by decide

def phase (pair : Triple → Triple → Bool) (x : Label Triple) : Bool :=
  plus (pair (x a) (x b)) (plus (pair (x b) (x c)) (plus (pair (x c) (x d))
    (plus (pair (x d) (x e)) (pair (x e) (x a)))))

theorem allAmplitudes (x : Label Triple) :
    phase dot3 (fun i => M (x i)) = phase hybrid x := by
  simp [phase, change]

def comm (b : Triple → Triple → Bool) : Tuple (Label Triple) :=
  fun i x y => plus (plus (b (x i) (y (P i))) (b (x i) (y (N i))))
                    (plus (b (x (P i)) (y i)) (b (x (N i)) (y i)))

theorem tupleCongruence (i : Site) (x y : Label Triple) :
    comm dot3 i (fun j => M (x j)) (fun j => M (y j)) = comm hybrid i x y := by
  simp [comm, change]

theorem interchange : ∀ x y u v, plus (plus x y) (plus u v) = plus (plus x u) (plus y v) := by
  decide

theorem spread : ∀ a b c d e f g h, plus (plus (plus a b) (plus c d)) (plus (plus e f) (plus g h))
    = plus (plus (plus a c) (plus e g)) (plus (plus b d) (plus f h)) := by
  intro a b c d e f g h
  rw [interchange a b c d, interchange e f g h, interchange (plus a c) (plus b d)]

def parallel (x y : Plane) := plus (x.1 && y.1) (x.2 && y.2)

def smallComm (p : Plane → Plane → Bool) : Tuple (Label Plane) :=
  fun i x y => plus (plus (p (x i) (y (P i))) (p (x i) (y (N i))))
                    (plus (p (x (P i)) (y i)) (p (x (N i)) (y i)))

theorem splitPair (i : Site) (x y : Label Plane) :
    smallComm parallel i x y =
      plus (ring line i (fun j => (x j).1) (fun j => (y j).1))
           (ring line i (fun j => (x j).2) (fun j => (y j).2)) := by
  exact spread _ _ _ _ _ _ _ _

theorem splitThree (i : Site) (x y : Label Triple) :
    comm dot3 i x y =
      plus (ring line i (fun j => (x j).1) (fun j => (y j).1))
           (plus (ring line i (fun j => (x j).2.1) (fun j => (y j).2.1))
                 (ring line i (fun j => (x j).2.2) (fun j => (y j).2.2))) := by
  have h : comm dot3 i x y =
      plus (ring line i (fun j => (x j).1) (fun j => (y j).1))
           (smallComm parallel i (fun j => (x j).2) (fun j => (y j).2)) :=
    spread _ _ _ _ _ _ _ _
  exact h.trans (congrArg (plus _) (splitPair i _ _))

theorem splitTwo (i : Site) (x y : Label Triple) :
    comm hybrid i x y =
      plus (ring line i (fun j => (x j).1) (fun j => (y j).1))
           (ring plane i (fun j => (x j).2) (fun j => (y j).2)) := by
  exact spread _ _ _ _ _ _ _ _

def joint {U V : Type} (C : Tuple U) (D : Tuple V) : Tuple (U × V) :=
  fun i x y => plus (C i x.1 y.1) (D i x.2 y.2)

abbrev L := Label Bool
abbrev J := Label Plane
abbrev Two := L × J
abbrev Three := L × L × L

def pack2 (x : Two) : Label Triple := fun i => (x.1 i, x.2 i)
def pack3 (x : Three) : Label Triple := fun i => (x.1 i, x.2.1 i, x.2.2 i)

def forward (x : Two) : Three :=
  (fun i => (M (pack2 x i)).1, fun i => (M (pack2 x i)).2.1, fun i => (M (pack2 x i)).2.2)

def backward (x : Three) : Two :=
  (fun i => (invM (pack3 x i)).1, fun i => (invM (pack3 x i)).2)

def add2 (x y : Two) : Two :=
  (fun i => plus (x.1 i) (y.1 i),
   fun i => (plus (x.2 i).1 (y.2 i).1, plus (x.2 i).2 (y.2 i).2))

def add3 (x y : Three) : Three :=
  (fun i => plus (x.1 i) (y.1 i), fun i => plus (x.2.1 i) (y.2.1 i),
   fun i => plus (x.2.2 i) (y.2.2 i))

theorem unpack2 {x y : Two} (h : ∀ i, pack2 x i = pack2 y i) : x = y :=
  Prod.ext (funext fun i => congrArg Prod.fst (h i)) (funext fun i => congrArg Prod.snd (h i))

theorem unpack3 {x y : Three} (h : ∀ i, pack3 x i = pack3 y i) : x = y :=
  Prod.ext (funext fun i => congrArg Prod.fst (h i))
    (Prod.ext (funext fun i => congrArg (fun w => w.2.1) (h i))
              (funext fun i => congrArg (fun w => w.2.2) (h i)))

theorem twoThree (i) (x y : Two) :
    joint (ring line) (joint (ring line) (ring line)) i (forward x) (forward y)
    = joint (ring line) (ring plane) i x y :=
  (splitThree i (fun j => M (pack2 x j)) (fun j => M (pack2 y j))).symm.trans
    ((tupleCongruence i (pack2 x) (pack2 y)).trans (splitTwo i (pack2 x) (pack2 y)))

/-- The two factors are nonzero and irreducible. The 2- and 3-factor sums are
    linearly isometric via the same change of variables at every party.
    This change also identifies all computational-basis phase bits. -/
theorem nonunique :
    Irreducible (fun _ => false) (ring line) ∧
    Irreducible (fun _ => (false, false)) (ring plane) ∧
    (∃ x y, ring line a x y = true) ∧
    (∃ x y, ring plane a x y = true) ∧
    (∀ x, backward (forward x) = x) ∧
    (∀ x, forward (backward x) = x) ∧
    (∀ x y, forward (add2 x y) = add3 (forward x) (forward y)) ∧
    (∀ i x y, joint (ring line) (joint (ring line) (ring line)) i (forward x) (forward y)
            = joint (ring line) (ring plane) i x y) ∧
    (∀ x, phase dot3 (pack3 (forward x)) = phase hybrid (pack2 x)) := by
  refine ⟨pentagon, doubleCover, ?_, ?_, ?_, ?_, ?_, twoThree, ?_⟩
  · exact ⟨spike line a true, spike line b true, rfl⟩
  · exact ⟨spike plane a (true,false), spike plane b (false,true), rfl⟩
  · exact fun x => unpack2 fun i => leftInverse (pack2 x i)
  · exact fun x => unpack3 fun i => rightInverse (pack3 x i)
  · exact fun x y => unpack3 fun i => linear (pack2 x i) (pack2 y i)
  · exact fun x => allAmplitudes (pack2 x)

/-- No bijection, even without assuming linearity, identifies the 2-copy
    line tuple with the plane tuple. The common line cannot be cancelled. -/
theorem noCancellation (F : L × L → J) (G : J → L × L)
    (gf : ∀ u, G (F u) = u) (fg : ∀ x, F (G x) = x)
    (pres : ∀ i u v, ring plane i (F u) (F v) = joint (ring line) (ring line) i u v) :
    False := by
  let zero : L := fun _ => false
  let one : L := fun _ => true
  let proj : L × L → L × L := fun x => (x.1, zero)
  let g : J → J := fun x => F (proj (G x))
  have adj : SelfAdj (ring plane) g := by
    intro i x y
    have s : ∀ u v, joint (ring line) (ring line) i (proj u) v =
        joint (ring line) (ring line) i u (proj v) := by
      intro u v
      simp [proj, joint, ring, zero, line]
    calc
      _ = ring plane i (F (proj (G x))) (F (G y)) := by rw [fg]
      _ = joint (ring line) (ring line) i (proj (G x)) (G y) := pres _ _ _
      _ = joint (ring line) (ring line) i (G x) (proj (G y)) := s _ _
      _ = ring plane i (F (G x)) (F (proj (G y))) := (pres _ _ _).symm
      _ = _ := by rw [fg]
  have idem : ∀ x, g (g x) = g x := by
    intro x
    simp [g, gf, proj]
  have use : ∀ x, G (g (F x)) = proj x := by
    intro x
    simp [g, gf]
  rcases doubleCover g adj idem with z | id'
  · have bad : proj (zero, zero) = proj (one, zero) := by
      rw [← use, ← use (one,zero), z, z]
    exact Bool.false_ne_true (congrArg (fun u => u.1 a) bad)
  · have bad := use (zero, one)
    rw [id', gf] at bad
    exact Bool.false_ne_true (congrArg (fun u => u.2 a) bad.symm)

#print axioms nonunique
#print axioms noCancellation

end FiveCycle
