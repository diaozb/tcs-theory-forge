/- Annihilators, separation, and the stabilizer label subgroup. -/
import Local
open Lean.Grind
namespace Phase

variable {A B P : Type} [IntModule A] [IntModule B] [IntModule P] {N : Int}

def TorsionRoots (P : Type) [IntModule P] :=
  ∀ n : Int, 1 < n → ∃ z : P, z ≠ 0 ∧ n • z = 0

def trivialChar (A P : Type) [IntModule A] [IntModule P] : Map A P where
  val _ := 0
  add _ _ := (AddCommMonoid.zero_add _).symm

theorem separates (i : Map A B) (inj : Function.Injective i.val) (G : Ambient B N)
    (roots : HasRoots P) (tors : TorsionRoots P) (x : B) (outside : ¬ ∃ a, i a = x) :
    ∃ g : Map B P, (∀ a, g (i a) = 0) ∧ g x ≠ 0 := by
  let H := imageGraph i inj (trivialChar A P)
  have start : ∃ v, H.rel (N • x) v := ⟨0,by rw [G.kill]; exact H.zero⟩
  obtain ⟨m,mp,⟨v,mv⟩,least⟩ := leastPositive (fun k => ∃ y, H.rel (k • x) y) N G.pos start
  have hm : 1 < m := by
    by_cases h : m = 1
    · rw [h,IntModule.one_zsmul] at mv
      obtain ⟨a,ha,_⟩ := mv
      exact False.elim (outside ⟨a,ha.symm⟩)
    · omega
  obtain ⟨z,nz,hz⟩ := tors m hm
  have hc : ∀ k : Int, ∀ w, H.rel (k • x) w → w = k • z := by
    intro k w kw
    have div := Int.emod_add_mul_ediv k m
    rw [Int.mul_comm] at div
    have decomp : k % m = k - (k / m) * m := by omega
    have mult := H.scale mv (k / m)
    rw [← IntModule.mul_zsmul] at mult
    have rem := H.sub kw mult
    rw [← IntModule.sub_zsmul,← decomp] at rem
    have hi := Int.emod_lt_of_pos k mp
    have lo := Int.emod_nonneg k (by omega : m ≠ 0)
    have eq0 : k % m = 0 := by
      by_cases hp : 0 < k % m
      · have := least (k % m) hp ⟨_,rem⟩
        omega
      · omega
    obtain ⟨_,_,hw⟩ := kw
    rw [show k • z = (k / m * m) • z from
        congrArg (fun l : Int => l • z) (show k = k / m * m by omega),
        IntModule.mul_zsmul,hz,IntModule.zsmul_zero]
    exact hw
  let K := extendAt H x z hc
  obtain ⟨U,old,all⟩ := extendList K G.labels N G.pos G.kill roots
  have ex : ∀ b, ∃ u, U.rel b u := fun b => all b (G.cover b)
  let f := fun b => Classical.choose (ex b)
  have hf : ∀ b, U.rel b (f b) := fun b => Classical.choose_spec (ex b)
  have hadd : ∀ a b, f (a+b) = f a + f b :=
    fun a b => U.unique (hf _) (U.plus (hf a) (hf b))
  refine ⟨⟨f,hadd⟩,?_,?_⟩
  · intro a
    apply U.unique (hf _)
    apply old
    refine ⟨0,?_⟩
    rw [IntModule.zero_zsmul,IntModule.zero_zsmul,
        show i a - 0 = i a by grind,show (0:P) - 0 = 0 by grind]
    exact ⟨a,rfl,rfl⟩
  · have hx : f x = z := by
      apply U.unique (hf _)
      apply old
      refine ⟨1,?_⟩
      rw [IntModule.one_zsmul,IntModule.one_zsmul,
          show x - x = 0 by grind,show z - z = 0 by grind]
      exact H.zero
    exact fun eq => nz (hx.symm.trans eq)

def inCode (i : Map A B) (F : Form A P) (b : B) (g : Map B P) :=
  ∃ x, i x = b ∧ label i F x g

/-- The code of pairs (shift,phase) is its own symplectic orthogonal. -/
theorem lagrangian (i : Map A B) (inj : Function.Injective i.val) (G : Ambient B N)
    (roots : HasRoots P) (tors : TorsionRoots P) (F : Form A P) (b : B) (g : Map B P) :
    inCode i F b g ↔ ∀ c h, inCode i F c h → g c = h b := by
  constructor
  · rintro ⟨x,rfl,hx⟩ c h ⟨y,rfl,hy⟩
    exact isotropic i F x y g h hx hy
  · intro orth
    have hx : ∃ x, i x = b := by
      apply Classical.byContradiction
      intro outside
      obtain ⟨h,ann,nz⟩ := separates i inj G roots tors b outside
      have zero : inCode i F 0 h := by
        refine ⟨0,i.zero,?_⟩
        intro a
        exact ((F.left a).zero).trans (ann a).symm
      exact nz ((orth 0 h zero).symm.trans g.zero)
    obtain ⟨x,rfl⟩ := hx
    refine ⟨x,rfl,?_⟩
    intro y
    obtain ⟨h,hy⟩ := extendCharacter i inj (F.right y) G.labels G.cover N G.pos G.kill roots
    have cy : inCode i F (i y) h := ⟨y,rfl,fun t => (hy t).symm⟩
    exact (F.symm x y).trans ((hy x).symm.trans (orth _ h cy).symm)
end Phase
