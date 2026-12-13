/- Character extension in the bounded-exponent case.
   Hold a partial homomorphism by its graph. At each step adjoin all integer
   multiples of one more element, using one root of a phase already assigned. -/
import Quaternion
open Lean.Grind
namespace Phase

variable {A B P : Type} [IntModule A] [IntModule B] [IntModule P]

def HasRoots (P : Type) [IntModule P] := ∀ n : Int, 0 < n → ∀ v : P, ∃ w : P, n • w = v

structure Graph (B P : Type) [IntModule B] [IntModule P] where
  rel : B → P → Prop
  zero : rel 0 0
  plus : ∀ {x y u v}, rel x u → rel y v → rel (x+y) (u+v)
  neg : ∀ {x u}, rel x u → rel (-x) (-u)
  kernel : ∀ {v}, rel 0 v → v = 0

theorem Graph.sub {G : Graph B P} {x y : B} {u v : P} (a : G.rel x u) (b : G.rel y v) :
    G.rel (x-y) (u-v) := by
  rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.sub_eq_add_neg]
  exact G.plus a (G.neg b)

theorem Graph.unique {G : Graph B P} {x : B} {u v : P} (a : G.rel x u) (b : G.rel x v) :
    u = v := by
  have h := G.sub a b
  rw [show x - x = 0 by grind] at h
  have := G.kernel h
  grind

theorem Graph.scale {G : Graph B P} {x : B} {v : P} (a : G.rel x v) (k : Int) :
    G.rel (k • x) (k • v) := by
  have h (n : Nat) : G.rel ((n:Int) • x) ((n:Int) • v) := by
    induction n with
    | zero => simpa only [Int.ofNat_zero,IntModule.zero_zsmul] using G.zero
    | succ n ih =>
      simp only [Int.natCast_succ,IntModule.add_zsmul,IntModule.one_zsmul]
      exact G.plus ih a
  cases k with
  | ofNat n => exact h n
  | negSucc n =>
    change G.rel ((-((n+1 : Nat) : Int)) • x) ((-((n+1 : Nat) : Int)) • v)
    rw [IntModule.neg_zsmul,IntModule.neg_zsmul]
    exact G.neg (h _)

theorem leastPositive (R : Int → Prop) (N : Int) (pos : 0 < N) (ok : R N) :
    ∃ m, 0 < m ∧ R m ∧ ∀ k, 0 < k → R k → m ≤ k := by
  suffices aux : ∀ n : Nat, ∀ i : Int, i ≤ n → 0 < i → R i →
      ∃ m, 0 < m ∧ R m ∧ ∀ k, 0 < k → R k → m ≤ k from aux N.toNat N (by omega) pos ok
  intro n
  induction n with
  | zero => intro i a b; omega
  | succ n ih =>
    intro i _ hi ri
    by_cases h : ∃ k, 0 < k ∧ R k ∧ k < i
    · obtain ⟨k,hk,rk,hlt⟩ := h
      exact ih k (by omega) hk rk
    · refine ⟨i,hi,ri,?_⟩
      intro k hk rk
      exact Int.le_of_not_gt (fun lt => h ⟨k,hk,rk,lt⟩)

theorem consistentRoot (G : Graph B P) (x : B) (N : Int) (hN : 0 < N)
    (kill : Killed B N) (roots : HasRoots P) :
    ∃ z : P, ∀ k : Int, ∀ w : P, G.rel (k • x) w → w = k • z := by
  have start : ∃ v, G.rel (N • x) v := ⟨0,by rw [kill]; exact G.zero⟩
  obtain ⟨m,mp,⟨v,mv⟩,least⟩ := leastPositive (fun i => ∃ y, G.rel (i • x) y) N hN start
  obtain ⟨z,hz⟩ := roots m mp v
  refine ⟨z,?_⟩
  intro k w kw
  have div := Int.emod_add_mul_ediv k m
  rw [Int.mul_comm] at div
  have decomp : k % m = k - (k / m) * m := by omega
  have mult := G.scale mv (k / m)
  rw [← IntModule.mul_zsmul] at mult
  have rem := G.sub kw mult
  rw [← IntModule.sub_zsmul,← decomp] at rem
  have hi := Int.emod_lt_of_pos k mp
  have lo := Int.emod_nonneg k (by omega : m ≠ 0)
  have eq0 : k % m = 0 := by
    by_cases hp : 0 < k % m
    · have := least (k % m) hp ⟨_,rem⟩
      omega
    · omega
  have ke : k = k / m * m := by omega
  rw [← ke,← hz,← IntModule.mul_zsmul,← ke] at mult
  exact G.unique kw mult

def extendAt (G : Graph B P) (x : B) (z : P)
    (cons : ∀ k : Int, ∀ w : P, G.rel (k • x) w → w = k • z) : Graph B P where
  rel y w := ∃ k : Int, G.rel (y - k • x) (w - k • z)
  zero := by
    refine ⟨0,?_⟩
    simp only [IntModule.zero_zsmul,show (0:B) - 0 = 0 by grind,show (0:P) - 0 = 0 by grind]
    exact G.zero
  plus := by
    rintro y y' u v ⟨k,hk⟩ ⟨j,hj⟩
    refine ⟨k+j,?_⟩
    rw [IntModule.add_zsmul,IntModule.add_zsmul,
        show y + y' - (k • x + j • x) = (y - k • x) + (y' - j • x) by grind,
        show u + v - (k • z + j • z) = (u - k • z) + (v - j • z) by grind]
    exact G.plus hk hj
  neg := by
    rintro y u ⟨k,hk⟩
    refine ⟨-k,?_⟩
    rw [IntModule.neg_zsmul,IntModule.neg_zsmul,
        show -y - -(k • x) = -(y - k • x) by grind,
        show -u - -(k • z) = -(u - k • z) by grind]
    exact G.neg hk
  kernel := by
    rintro v ⟨k,hk⟩
    rw [show (0:B) - k • x = (-k) • x by rw [IntModule.neg_zsmul]; grind] at hk
    have hh := cons (-k) _ hk
    rw [IntModule.neg_zsmul] at hh
    grind

theorem extendList (G : Graph B P) (l : List B) (N : Int) (hN : 0 < N)
    (kill : Killed B N) (roots : HasRoots P) :
    ∃ H : Graph B P, (∀ b u, G.rel b u → H.rel b u) ∧ (∀ b ∈ l, ∃ u, H.rel b u) := by
  induction l with
  | nil => exact ⟨G,fun _ _ h => h,by simp⟩
  | cons x l ih =>
    obtain ⟨H,old,all⟩ := ih
    obtain ⟨z,hz⟩ := consistentRoot H x N hN kill roots
    let K := extendAt H x z hz
    have mono : ∀ b u, H.rel b u → K.rel b u := by
      intro b u h
      refine ⟨0,?_⟩
      rw [IntModule.zero_zsmul,IntModule.zero_zsmul,
          show b - 0 = b by grind,show u - 0 = u by grind]
      exact h
    refine ⟨K,fun b u h => mono b u (old b u h),?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with e | h
    · subst b
      refine ⟨z,1,?_⟩
      rw [IntModule.one_zsmul,IntModule.one_zsmul,
          show x - x = 0 by grind,show z - z = 0 by grind]
      exact H.zero
    · obtain ⟨u,hu⟩ := all b h
      exact ⟨u,mono b u hu⟩

def imageGraph (i : Map A B) (inj : Function.Injective i.val) (f : Map A P) : Graph B P where
  rel y w := ∃ x, y = i x ∧ w = f x
  zero := ⟨0,i.zero.symm,f.zero.symm⟩
  plus := by
    rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
    exact ⟨x+y,(i.add x y).symm,(f.add x y).symm⟩
  neg := by
    rintro _ _ ⟨x,rfl,rfl⟩
    exact ⟨-x,(i.neg x).symm,(f.neg x).symm⟩
  kernel := by
    rintro w ⟨x,h,rfl⟩
    rw [show x = 0 from inj (h.symm.trans i.zero.symm),f.zero]

/-- Given the ambient labels, their exponent and a divisible phase group,
    every character of an embedded group extends to the ambient group. -/
theorem extendCharacter (i : Map A B) (inj : Function.Injective i.val) (f : Map A P)
    (l : List B) (cover : ∀ b, b ∈ l) (N : Int) (hN : 0 < N)
    (kill : Killed B N) (roots : HasRoots P) :
    ∃ g : Map B P, ∀ a, g (i a) = f a := by
  obtain ⟨H,old,all⟩ := extendList (imageGraph i inj f) l N hN kill roots
  have ex : ∀ b, ∃ u, H.rel b u := fun b => all b (cover b)
  let v := fun b => Classical.choose (ex b)
  have hv : ∀ b, H.rel b (v b) := fun b => Classical.choose_spec (ex b)
  have hadd : ∀ x y, v (x+y) = v x + v y :=
    fun x y => H.unique (hv _) (H.plus (hv x) (hv y))
  exact ⟨⟨v,hadd⟩,fun a => H.unique (hv _) (old _ _ ⟨a,rfl,rfl⟩)⟩

end Phase
