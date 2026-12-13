/- Four-square descent with the interval -m < 2r ≤ m. The endpoint
   4r²=m² can be excluded directly, including when m is even. -/
import Residues
import Extension
namespace Phase.Descent

theorem euler (a b c d x y z w : Int) :
    norm (a*x+b*y+c*z+d*w) (-a*y+b*x-c*w+d*z)
      (-a*z+b*w+c*x-d*y) (-a*w-b*z+c*y+d*x) = norm a b c d * norm x y z w := by
  unfold norm
  grind only

theorem product {m n : Int} (hm : Rep m) (hn : Rep n) : Rep (m*n) := by
  obtain ⟨a,b,c,d,rfl⟩ := hm
  obtain ⟨x,y,z,w,rfl⟩ := hn
  exact ⟨_,_,_,_,euler a b c d x y z w⟩

theorem center (a m : Int) (hm : 0 < m) :
    ∃ r t : Int, a = r+m*t ∧ -m < 2*r ∧ 2*r ≤ m := by
  have lo := Int.emod_nonneg a (by omega : m ≠ 0)
  have hi := Int.emod_lt_of_pos a hm
  have e := Int.emod_add_mul_ediv a m
  by_cases h : 2*(a%m) ≤ m
  · exact ⟨a%m,a/m,e.symm,by omega,h⟩
  · refine ⟨a%m - m,a/m+1,?_,by omega,by omega⟩
    rw [Int.mul_add,Int.mul_one]
    omega

def dot (a b c d x y z w : Int) := a*x + b*y + c*z + d*w

theorem smaller (p m r s t u a b c d : Int) (hp : Prime p) (hm : 1 < m) (lt : m < p)
    (pr : -m < 2*r ∧ 2*r ≤ m) (ps : -m < 2*s ∧ 2*s ≤ m)
    (pt : -m < 2*t ∧ 2*t ≤ m) (pu : -m < 2*u ∧ 2*u ≤ m)
    (h : norm (r+m*a) (s+m*b) (t+m*c) (u+m*d) = m*p) :
    ∃ k : Int, 0 < k ∧ k < m ∧ norm r s t u = m*k := by
  have hm0 : 0 < m := by omega
  obtain ⟨lr,zr⟩ := posSq r
  obtain ⟨ls,zs⟩ := posSq s
  obtain ⟨lt',zt⟩ := posSq t
  obtain ⟨lu,zu⟩ := posSq u
  obtain ⟨br,er⟩ := sqBound hm0 pr.1 pr.2
  obtain ⟨bs,es⟩ := sqBound hm0 ps.1 ps.2
  obtain ⟨bt,et⟩ := sqBound hm0 pt.1 pt.2
  obtain ⟨bu,eu⟩ := sqBound hm0 pu.1 pu.2
  let k := p - 2*dot r s t u a b c d - m*norm a b c d
  have eq : norm r s t u = m*k := by
    unfold k dot norm
    unfold norm at h
    grind only
  have nocase := hp.2 m hm lt
  have kk : p = k + (2*r*a + 2*s*b + 2*t*c + 2*u*d) + m*norm a b c d := by
    unfold k dot
    grind only
  refine ⟨k,Int.pos_of_mul_pos_right ?_ hm0,Int.lt_of_mul_lt_mul_left (a:=m) ?_ (by omega),eq⟩
  · by_cases h0 : 0 < m*k
    · exact h0
    unfold norm at eq
    have k0 : k = 0 := Int.eq_of_mul_eq_mul_left (by omega : m ≠ 0) (by rw [Int.mul_zero]; omega)
    rw [zr (by omega),zs (by omega),zt (by omega),zu (by omega),k0] at kk
    exact False.elim (nocase ⟨norm a b c d,by omega⟩)
  · by_cases h1 : m*k < m*m
    · exact h1
    unfold norm at eq
    have km : k = m := Int.eq_of_mul_eq_mul_left (by omega : m ≠ 0) (by omega)
    rw [er (by omega),es (by omega),et (by omega),eu (by omega),km] at kk
    exact False.elim (nocase ⟨1+a+b+c+d+norm a b c d,by grind only⟩)

theorem scaled (m x y z w : Int) :
    norm (m*x) (m*y) (m*z) (m*w) = m*m*norm x y z w := by
  unfold norm
  grind only

theorem quotient {m p k : Int} (r s t u a b c d : Int) (hm : 0 < m)
    (h : norm (r+m*a) (s+m*b) (t+m*c) (u+m*d) = m*p) (e : norm r s t u = m*k) :
    Rep (k*p) := by
  let x := k + dot a b c d r s t u
  let y := -a*s+b*r-c*u+d*t
  let z := -a*t+b*u+c*r-d*s
  let w := -a*u-b*t+c*s+d*r
  have f := euler (r+m*a) (s+m*b) (t+m*c) (u+m*d) r s t u
  rw [h,e] at f
  have lx : (r+m*a)*r+(s+m*b)*s+(t+m*c)*t+(u+m*d)*u = m*x := by
    unfold x dot
    unfold norm at e
    grind only
  have ly : -(r+m*a)*s+(s+m*b)*r-(t+m*c)*u+(u+m*d)*t = m*y := by unfold y; grind only
  have lz : -(r+m*a)*t+(s+m*b)*u+(t+m*c)*r-(u+m*d)*s = m*z := by unfold z; grind only
  have lw : -(r+m*a)*u-(s+m*b)*t+(t+m*c)*s+(u+m*d)*r = m*w := by unfold w; grind only
  rw [lx,ly,lz,lw] at f
  refine ⟨x,y,z,w,Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.mul_pos hm hm)) ?_⟩
  rw [scaled,show m*p*(m*k) = m*m*(k*p) by grind only] at f
  exact f

theorem repPrime {p : Int} (hp : Prime p) : Rep p := by
  obtain ⟨n,n0,np,hn⟩ := start p hp
  obtain ⟨m,m0,hm,least⟩ := leastPositive (fun i => Rep (i*p)) n n0 hn
  have lt := Int.lt_of_le_of_lt (least n n0 hn) np
  by_cases m1 : m = 1
  · rwa [m1,Int.one_mul] at hm
  obtain ⟨w,x,y,z,eq⟩ := hm
  obtain ⟨r,a,rfl,pr⟩ := center w m m0
  obtain ⟨s,b,rfl,ps⟩ := center x m m0
  obtain ⟨t,c,rfl,pt⟩ := center y m m0
  obtain ⟨u,d,rfl,pu⟩ := center z m m0
  obtain ⟨k,k0,km,hk⟩ := smaller p m r s t u a b c d hp (by omega) lt pr ps pt pu eq
  have contra := least k k0 (quotient r s t u a b c d m0 eq hk)
  omega

theorem repNonnegative (x : Int) (hx : 0 ≤ x) : Rep x := by
  suffices aux : ∀ n : Nat, ∀ y : Int, 0 ≤ y → y ≤ n → Rep y from aux x.toNat x hx (by omega)
  intro n
  induction n with
  | zero =>
    intro y hy hi
    rw [show y = 0 by omega]
    exact ⟨0,0,0,0,by decide⟩
  | succ n ih =>
    intro y hy hi
    by_cases le : y ≤ n
    · exact ih y hy le
    by_cases y1 : y = 1
    · rw [y1]; exact ⟨1,0,0,0,by decide⟩
    by_cases h : ∃ d : Int, 1 < d ∧ d < y ∧ d ∣ y
    · obtain ⟨d,d1,dy,⟨e,de⟩⟩ := h
      have e0 : 0 < e := Int.pos_of_mul_pos_right (by omega : 0 < d*e) (by omega)
      have ey := Int.mul_lt_mul_of_pos_right d1 e0
      rw [Int.one_mul,← de] at ey
      rw [de]
      exact product (ih d (by omega) (by omega)) (ih e (by omega) (by omega))
    · exact repPrime ⟨by omega,fun d d1 dy dvd => h ⟨d,d1,dy,dvd⟩⟩
end Phase.Descent

namespace Phase

/-- Construct a four-square matrix witness from an inverse of u mod N. -/
theorem fourSquares (N u v s : Int) (hN : 0 < N) (uv : v*u = 1+s*N) :
    Nonempty (Witness N u) := by
  obtain ⟨a,b,c,d,h⟩ := Descent.repNonnegative (u%N) (Int.emod_nonneg u (by omega : N ≠ 0))
  have eq := Int.emod_add_mul_ediv u N
  refine ⟨⟨a,b,c,d,-(u/N),v,s,?_,uv⟩⟩
  grind only

theorem minusOneWitness (N : Int) (hN : 0 < N) : Nonempty (Witness N (-1)) :=
  fourSquares N (-1) (-1) 0 hN (by grind only)

end Phase
