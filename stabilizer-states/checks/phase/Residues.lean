/- A pigeonhole proof that a prime p divides a positive sum of four
   squares smaller than p^2. Uses only integer gcd and finite lists. -/
import Quaternion
namespace Phase.Descent

def Prime (p : Int) := 1 < p ∧ ∀ d, 1 < d → d < p → ¬ d ∣ p

theorem primeMul {p a b : Int} (hp : Prime p) (h : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  have pp := hp.1
  have hp0 : 0 < p := by omega
  have ha := Int.gcd_dvd_left p a
  have hpos := Int.gcd_pos_of_ne_zero_left a (by omega : p ≠ 0)
  have hle := Int.le_of_dvd hp0 ha
  by_cases h1 : (p.gcd a : Int) = 1
  · have hd := Int.dvd_gcd_mul_iff_dvd_mul.mpr h
    rw [h1,Int.one_mul] at hd
    exact Or.inr hd
  · have e : (p.gcd a : Int) = p := by
      by_cases lt : (p.gcd a : Int) < p
      · exact False.elim (hp.2 _ (by omega) lt ha)
      · omega
    have hd := Int.gcd_dvd_right p a
    rw [e] at hd
    exact Or.inl hd

theorem eqFromSquares {p a b : Int} (hp : Prime p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sa : 2*a < p) (sb : 2*b < p) (h : p ∣ a*a-b*b) :
    a = b := by
  rw [show a*a-b*b = (a-b)*(a+b) by grind only] at h
  rcases primeMul hp h with hd | hd
  · have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega
  · have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega

def Left (p : Int) (i : Nat) := ((i:Int)*i) % p
def Right (p : Int) (i : Nat) := (-1-(i:Int)*i) % p

theorem leftUnique {p : Int} (hp : Prime p) {i j : Nat}
    (hi : 2*(i:Int) < p) (hj : 2*(j:Int) < p) (h : Left p i = Left p j) : i = j := by
  have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  have := eqFromSquares hp (by omega) (by omega) hi hj hd
  omega

theorem rightUnique {p : Int} (hp : Prime p) {i j : Nat}
    (hi : 2*(i:Int) < p) (hj : 2*(j:Int) < p) (h : Right p i = Right p j) : i = j := by
  have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h.symm)
  rw [show -1-(j:Int)*j - (-1-(i:Int)*i) = (i:Int)*i - (j:Int)*j by omega] at hd
  have := eqFromSquares hp (by omega) (by omega) hi hj hd
  omega

theorem boxes (p : Int) (hp : Prime p) (odd : p % 2 ≠ 0) :
    ∃ a b : Int, 0 ≤ a ∧ 2*a < p ∧ 0 ≤ b ∧ 2*b < p ∧ p ∣ a*a + b*b + 1 := by
  have pp := hp.1
  have pp0 : 0 < p := by omega
  let n := (p.toNat+1)/2
  let l := List.range n
  have half {i} (h : i ∈ l) : 2*(i:Int) < p := by
    have := List.mem_range.mp h
    unfold n at this
    omega
  have dup (f : Nat → Int) (inj : ∀ {i j : Nat},
      2*(i:Int) < p → 2*(j:Int) < p → f i = f j → i = j) : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem
      (fun ha hb ne eq => ne (inj (half ha) (half hb) eq)) (show l.Nodup from List.nodup_range)
  let s := l.map (Left p) ++ l.map (Right p)
  let box := (List.range p.toNat).map (fun z : Nat => (z:Int))
  have small (w : Int) : w % p ∈ box := by
    have lo := Int.emod_nonneg w (by omega : p ≠ 0)
    have hi := Int.emod_lt_of_pos w pp0
    exact List.mem_map.mpr ⟨(w % p).toNat,List.mem_range.mpr (by omega),by omega⟩
  have sub : s ⊆ box := by
    intro w hw
    rcases List.mem_append.mp hw with hx | hx
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact small _
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact small _
  apply Classical.byContradiction
  intro no
  have nd : s.Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨dup _ (leftUnique hp),dup _ (rightUnique hp),?_⟩
    intro a ha b hb e
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)
    rw [show (i:Int)*i-(-1-(j:Int)*j) = (i:Int)*i+(j:Int)*j+1 by omega] at hd
    exact no ⟨i,j,by omega,half hi,by omega,half hj,hd⟩
  have len := nd.length_le_of_subset sub
  simp only [s,l,n,box,List.length_append,List.length_map,List.length_range] at len
  omega

theorem posSq (x : Int) : 0 ≤ x*x ∧ (x*x = 0 → x = 0) := by
  by_cases h : x = 0
  · subst x; decide
  have hh : 0 < x*x := by
    by_cases h' : 0 < x
    · exact Int.mul_pos h' h'
    · have hne : 0 < -x := by omega
      simpa only [Int.neg_mul_neg] using Int.mul_pos hne hne
  omega

theorem sqBound {x m : Int} (hm : 0 < m) (l : -m < 2*x) (h : 2*x ≤ m) :
    4*(x*x) ≤ m*m ∧ (4*(x*x) = m*m → 2*x = m) := by
  by_cases e : 2*x = m
  · subst m
    have : 4*(x*x) = 2*x*(2*x) := by grind only
    omega
  have hp := Int.mul_pos (by omega : 0 < m + 2*x) (by omega : 0 < m - 2*x)
  rw [show (m+2*x)*(m-2*x) = m*m - 4*(x*x) by grind only] at hp
  omega

def Rep (n : Int) := ∃ a b c d, norm a b c d = n

theorem start (p : Int) (hp : Prime p) :
    ∃ m : Int, 0 < m ∧ m < p ∧ Rep (m*p) := by
  have pp := hp.1
  by_cases e : p = 2
  · subst p
    exact ⟨1,by decide,by decide,1,1,0,0,by decide⟩
  have odd : p % 2 ≠ 0 := fun h => hp.2 2 (by decide) (by omega) (Int.dvd_of_emod_eq_zero h)
  obtain ⟨a,b,a0,ha,b0,hb,⟨m,hm⟩⟩ := boxes p hp odd
  have p0 : 0 < p := by omega
  have a2 := (sqBound p0 (by omega : -p < 2*a) (by omega)).1
  have b2 := (sqBound p0 (by omega : -p < 2*b) (by omega)).1
  have sa := (posSq a).1
  have sb := (posSq b).1
  have p2 := Int.mul_lt_mul (by omega : 1 < p) (by omega : 2 ≤ p) (by decide) (by omega)
  have mp : m < p := Int.lt_of_mul_lt_mul_left (by omega : p*m < p*p) (by omega)
  refine ⟨m,Int.pos_of_mul_pos_right (by omega : 0 < p*m) p0,mp,a,b,1,0,?_⟩
  unfold norm
  rw [Int.mul_comm m p]
  omega
end Phase.Descent
