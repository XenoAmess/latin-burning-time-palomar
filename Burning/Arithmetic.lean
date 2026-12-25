module

public import Burning.Bounds

@[expose] public section
namespace Burning

/-- Value and number of multiplications for powering by binary digits.
At each digit one squares the old power and multiplies by 1 or 2. -/
inductive Power : ℕ → ℕ → ℕ → Prop
  | zero : Power 0 1 0
  | one : Power 1 2 0
  | digit {n v c : ℕ} (hn : 2 ≤ n) (prev : Power (n/2) v c) :
      Power n (v*v*2^(n%2)) (c+2)

theorem power_log (n : ℕ) : Power n (2^n) (2*n.log2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 2 ≤ n
    · have he := Power.digit h (ih (n/2) (by omega))
      rw [Nat.log2_def n, ite_eq_left h, Nat.mul_add, Nat.mul_one]
      rwa [← pow_add, ← pow_add, show n/2+n/2+n%2 = n by omega] at he
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · exact .zero
      · exact .one

/-- One layer of the scalar operations in a deadline test. All divisors
in the test are positive. A maximum over any finite nonempty list simply
selects an operand. -/
def ScalarStep (x y z : ℤ) : Prop :=
  z = x ∨ z = y ∨ z = -x ∨ z = x+y ∨ z = x-y ∨ z = x*y ∨
    z = x/y ∨ (0 < y ∧ z = x%y) ∨ z = min x y ∨ z = max x y

theorem scalar_step {b : ℕ} {x y z : ℤ} (hb : 1 ≤ b)
    (hx : x.natAbs ≤ 2^b) (hy : y.natAbs ≤ 2^b) (hz : ScalarStep x y z) :
    z.natAbs ≤ 2^(2*b) := by
  have h : 2^b+2^b ≤ 2^(2*b) := by
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show b+1 ≤ 2*b by omega)
    rw [pow_succ] at this
    omega
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hpos,rfl⟩ | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [Int.natAbs_mul, two_mul, pow_add]
    exact Nat.mul_le_mul hx hy
  · exact (Int.natAbs_ediv_le_natAbs _ _).trans (by omega)
  · have := Int.emod_nonneg x hpos.ne'
    have := Int.emod_lt_of_pos x hpos
    omega
  · omega
  · omega

/-- A node of depth k, with inputs of magnitude at most 2^b. -/
def Scalar (b : ℕ) : ℕ → ℤ → Prop
  | 0, z => z.natAbs ≤ 2^b
  | k+1, z => ∃ x y, Scalar b k x ∧ Scalar b k y ∧ ScalarStep x y z

theorem scalar_width {b k : ℕ} (hb : 1 ≤ b) {z : ℤ} (h : Scalar b k z) :
    z.natAbs ≤ 2^(2^k*b) := by
  induction k generalizing z with
  | zero => simpa [Scalar] using h
  | succ k ih =>
    obtain ⟨x,y,hx,hy,e⟩ := h
    rw [pow_succ' 2 k, mul_assoc]
    exact scalar_step (Nat.mul_pos (by positivity) hb) (ih hx) (ih hy) e

theorem scalar_inputs (n N p : ℕ) :
    max (max (2^n) N) (max p 3) ≤ 2^(n+N.log2+p.log2+2) := by
  have step (i : ℕ) (h : i ≤ n+N.log2+p.log2+2) : 2^i ≤ 2^(n+N.log2+p.log2+2) :=
    Nat.pow_le_pow_right (by decide) h
  exact max_le (max_le (step n (by omega)) ((Nat.lt_log2_self (n:=N)).le.trans
    (step _ (by omega)))) (max_le ((Nat.lt_log2_self (n:=p)).le.trans (step _ (by omega)))
    (le_trans (show 3 ≤ 2^2 by decide) (step 2 (by omega))))

/-- Exact translation of the two floor expressions used in the binary test. -/
theorem binary_floors (n : ℕ) :
    (2 * 2^n + 2) / 3 = 2^n - 2^n/3 ∧ (4 * 2^n + 2) / 3 = 2^n + 2^n/3 + 1 := by
  have := diag_add_two_off n
  have := diag_parity n
  omega

end Burning
