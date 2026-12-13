/- Unnormalized, pointwise three-copy identity on the entire ambient group.
   The transform itself depends only on the labels and the Fourier pairing. -/
import Dual
open Lean.Grind
namespace Phase
variable {A B P C : Type} [IntModule A] [IntModule B] [IntModule P] [Field C]

omit [IntModule B] in
theorem sumOn (l : List B) (f : B → C) (p : B → Bool)
    (h : ∀ b, f b ≠ 0 → p b = true) :
    (l.map f).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases hb : p b = true
    · rw [List.filter_cons_of_pos hb,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih]
    · have hz := Classical.byContradiction (fun ne => hb (h b ne))
      rw [List.filter_cons_of_neg hb,List.map_cons,List.sum_cons,ih,hz]
      grind

theorem sumSubgroup (i : Map A B) (inj : Function.Injective i.val) (D : Table A)
    (G : Table B) (f : B → C) (supp : ∀ b, f b ≠ 0 → ∃ a, i a = b) :
    (G.elems.map f).sum = (D.elems.map (fun a => f (i a))).sum := by
  classical
  let p := fun b => decide (∃ a, i a = b)
  have nd : (D.elems.map i.val).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun h eq => h (inj eq)) D.once)
  have pm : (G.elems.filter p).Perm (D.elems.map i.val) := by
    apply (List.perm_ext_iff_of_nodup (G.once.sublist List.filter_sublist) nd).mpr
    intro b
    simp only [List.mem_filter,p,decide_eq_true_eq,List.mem_map,G.complete,D.complete,
      true_and]
  rw [sumOn G.elems f p (fun b h => decide_eq_true (supp b h)),permSum (pm.map f)]
  simp only [List.map_map,Function.comp_def]

/-- T and R are the packet and its inverse-phase copy, with a common
    translation s. Overall phase is arbitrary. Normalizing scalars omitted. -/
structure Packet (i : Map A B) (F : Form A P) (e : Root P C) (s : B)
    (phase : P) (T R : B → C) : Prop where
  pos : ∀ a, T (s+i a) = e.val (phase + F.q a)
  neg : ∀ a, R (s+i a) = e.val (-(phase + F.q a))
  support : ∀ b, T b ≠ 0 → ∃ a, s+i a = b
  supportR : ∀ b, R b ≠ 0 → ∃ a, s+i a = b

def tap (e : Root P C) (T R : B → C) (z x : B) (g : Map B P) (y : B) : C :=
  T (z+x) * T (z-y) * R (z+x-y) * e.val (-(g y))

def transform (G : Table B) (e : Root P C) (T R : B → C) (z x : B) (g : Map B P) :=
  (G.elems.map (tap e T R z x g)).sum

variable {i : Map A B} {F : Form A P} {e : Root P C} {s : B} {phase : P} {T R : B → C}

theorem tapSupport (H : Packet i F e s phase T R) (z x : B) (g : Map B P) (y : B)
    (ne : tap e T R z x g y ≠ 0) :
    (∃ a, s+i a = z) ∧ (∃ b, i b = x) ∧ (∃ c, i c = y) := by
  unfold tap at ne
  obtain ⟨a,ha⟩ := H.support (z+x) (by grind)
  obtain ⟨b,hb⟩ := H.support (z-y) (by grind)
  obtain ⟨c,hc⟩ := H.supportR (z+x-y) (by grind)
  refine ⟨⟨a+b-c,?_⟩,⟨c-b,?_⟩,⟨a-c,?_⟩⟩
  all_goals simp only [i.sub,i.add]; grind

theorem tapValue (H : Packet i F e s phase T R) (a b c : A) (g : Map B P) :
    tap e T R (s+i a) (i b) g (i c) =
      T (s+i a) * e.val (defect F b (restrictChar i g) c) := by
  unfold tap
  rw [show s+i a+i b-i c = s+i (a+b-c) by rw [i.sub,i.add]; grind,
      show s+i a+i b = s+i (a+b) by rw [i.add]; grind,
      show s+i a-i c = s+i (a-c) by rw [i.sub]; grind,
      H.pos,H.pos,H.neg,H.pos,← e.add,← e.add,← e.add,← e.add]
  apply congrArg e.val
  have h := threePhases F (a,b,c)
  simp only [mix] at h
  simp only [defect,restrictChar]
  grind

theorem tapSum (H : Packet i F e s phase T R) (inj : Function.Injective i.val)
    (D : Table A) (G : Table B) (a b : A) (g : Map B P) :
    transform G e T R (s+i a) (i b) g =
    T (s+i a) * charSum D e (defect F b (restrictChar i g)) := by
  unfold transform
  rw [sumSubgroup i inj D G _ (fun y h => (tapSupport H _ _ _ y h).2.2)]
  simp only [tapValue H]
  exact factor _ _ _

theorem transformZero (H : Packet i F e s phase T R) (G : Table B) (z x : B) (g : Map B P)
    (away : ¬ ((∃ a, s+i a = z) ∧ (∃ b, i b = x))) : transform G e T R z x g = 0 := by
  have hz : ∀ y, tap e T R z x g y = 0 := by
    intro y
    apply Classical.byContradiction
    intro ne
    have h := tapSupport H z x g y ne
    exact away ⟨h.1,h.2.1⟩
  unfold transform
  generalize G.elems = l
  induction l with
  | nil => rfl
  | cons y ys ih => rw [List.map_cons,List.sum_cons,hz,ih]; grind

/-- The full pointwise, unnormalized Fourier identity for every triple of
    output labels. No reference to the packet's translation in transform. -/
theorem exactCatalyst (H : Packet i F e s phase T R) (inj : Function.Injective i.val)
    (D : Table A) (G : Table B) (z x : B) (g : Map B P) :
    (inCode i F x g → transform G e T R z x g = T z * D.card C) ∧
    (¬ inCode i F x g → transform G e T R z x g = 0) := by
  by_cases hz : ∃ a, s+i a = z
  · obtain ⟨a,rfl⟩ := hz
    constructor
    · rintro ⟨b,rfl,hb⟩
      rw [tapSum H inj D]
      have zero (y : A) : defect F b (restrictChar i g) y = 0 := by
        change F.b b y - restrictChar i g y = 0
        rw [hb y]
        grind
      rw [(orthogonality D e _).1 zero]
    · intro no
      by_cases hx : ∃ b, i b = x
      · obtain ⟨b,rfl⟩ := hx
        rw [tapSum H inj D]
        have ne : ∃ y, defect F b (restrictChar i g) y ≠ 0 := by
          apply Classical.byContradiction
          intro none
          apply no
          refine ⟨b,rfl,?_⟩
          intro y
          have h : defect F b (restrictChar i g) y = 0 :=
            Classical.byContradiction (fun h => none ⟨y,h⟩)
          change F.b b y - restrictChar i g y = 0 at h
          change F.b b y = restrictChar i g y
          grind
        rw [(orthogonality D e _).2 ne]
        grind
      · exact transformZero H G _ x g (fun h => hx h.2)
  · have off := transformZero H G z x g (fun h => hz h.1)
    have eq : T z = 0 := Classical.byContradiction (fun ne => hz (H.support z ne))
    rw [off,eq]
    grind

end Phase
