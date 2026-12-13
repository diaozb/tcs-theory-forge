/- Bookkeeping in the monoid of equivalence classes.
   We never cancel a tensor factor. Only numerical values are cancelled. -/
import Init
open Lean.Grind
namespace Phase
variable {M : Type} [NatModule M]

local instance : Std.Associative (fun (a b : M) => a+b) := ⟨AddCommMonoid.add_assoc⟩
local instance : Std.Commutative (fun (a b : M) => a+b) := ⟨AddCommMonoid.add_comm⟩

def pairMove (t b c : M) := t + (t + b) = t + c

theorem iteratePairs (t b c : M) (move : pairMove t b c) (k : Nat) :
    t + k • (t+b) = t + k • c := by
  induction k with
  | zero => simp only [NatModule.zero_nsmul]
  | succ k ih =>
    unfold pairMove at move
    simp only [NatModule.add_nsmul,NatModule.one_nsmul]
    rw [show t + (k • (t+b) + (t+b)) = t + (t+b) + k • (t+b) by ac_rfl,move,
        show t + c + k • (t+b) = t + k • (t+b) + c by ac_rfl,ih]
    ac_rfl

/-- Use the conjugate as catalyst. The final term has (r+1) copies left. -/
theorem shortMove (t b c : M) (move : pairMove b t c) (four : (4:Nat) • t = (4:Nat) • b)
    (k r : Nat) (kr : k+r+1 = 4) :
    (4+k) • t = k • c + (r+1) • b := by
  have split : (4:Nat) • b = k • b + r • b + b := by
    rw [← kr,NatModule.add_nsmul,NatModule.add_nsmul,NatModule.one_nsmul]
  rw [NatModule.add_nsmul,four,split,
      show k • b + r • b + b + k • t = b + k • (b+t) + r • b by
        rw [NatModule.nsmul_add]; ac_rfl,
      iteratePairs b t c move,NatModule.add_nsmul,NatModule.one_nsmul]
  ac_rfl

theorem nine (t b c : M) (move : pairMove t b c) (four : (4:Nat) • t = (4:Nat) • b) :
    (9:Nat) • t = t + (4:Nat) • c := by
  have a : (9:Nat) • t = t + ((4:Nat) • t + (4:Nat) • t) := by
    rw [show (9:Nat) = 1 + (4+4) by decide,NatModule.add_nsmul,NatModule.one_nsmul,NatModule.add_nsmul]
  rw [a,← iteratePairs t b c move,NatModule.nsmul_add,four]

theorem batches (t b c : M) (move : pairMove t b c) (four : (4:Nat) • t = (4:Nat) • b)
    (k : Nat) : (8*k+1) • t = t + (4*k) • c := by
  induction k with
  | zero => simp only [Nat.mul_zero,Nat.zero_add,NatModule.one_nsmul,NatModule.zero_nsmul,
                        AddCommMonoid.add_zero]
  | succ k ih =>
    have step : t + (8:Nat) • t = t + (4:Nat) • c := by
      have h := nine t b c move four
      rw [show (9:Nat) = 1+8 by decide,NatModule.add_nsmul,NatModule.one_nsmul] at h
      exact h
    rw [show 8*(k+1)+1 = (8*k+1)+8 by omega,NatModule.add_nsmul,ih,
        show t + (4*k) • c + (8:Nat) • t = t + (8:Nat) • t + (4*k) • c by ac_rfl,step,
        show 4*(k+1) = 4+4*k by omega,NatModule.add_nsmul]
    ac_rfl

variable {V : Type} [IntModule V] [NoNatZeroDivisors V]

/-- An additive evaluation on the monoid, e.g. the logarithm of a positive
    multiplicative spectrum point. -/
structure LogEval (M V : Type) [NatModule M] [IntModule V] where
  val : M → V
  add : ∀ x y, val (x+y) = val x + val y

omit [NoNatZeroDivisors V] in
theorem LogEval.nsmul (f : LogEval M V) (t : M) (k : Nat) : f.val (k • t) = k • f.val t := by
  induction k with
  | zero =>
    have h := f.add 0 0
    rw [AddCommMonoid.zero_add] at h
    rw [NatModule.zero_nsmul,NatModule.zero_nsmul]
    grind
  | succ k ih =>
    simp only [NatModule.add_nsmul,NatModule.one_nsmul,f.add,ih]

/-- Both conclusions of the numerical identity, without cancellation in M. -/
theorem spectralSquare (t b c : M) (move : pairMove t b c) (four : (4:Nat) • t = (4:Nat) • b)
    (f : LogEval M V) : f.val t = f.val b ∧ (2:Nat) • f.val t = f.val c := by
  have h := congrArg f.val four
  rw [f.nsmul,f.nsmul] at h
  have e := NoNatZeroDivisors.no_nat_zero_divisors 4 _ _ (by decide) h
  have p := congrArg f.val move
  rw [f.add,f.add,f.add,← e] at p
  exact ⟨e,by rw [show (2:Nat) = 1+1 by decide,NatModule.add_nsmul,NatModule.one_nsmul]; grind⟩

end Phase
