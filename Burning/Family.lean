module

public import Burning.Common
public import Burning.Frontier

@[expose] public section

/-!
An infinite sequence of deadlines at which equal allocations fail over
the field of eleven elements. The successful transfer lemma works for
every allocation meeting the initial deadline.
-/

namespace Burning

def familyU (h : ℕ) : ℕ := (2^(7+4*h)-128)/120

private theorem power_step (h : ℕ) : 2^(7+4*(h+1)) = 2^(7+4*h)*16 := by
  rw [show 7+4*(h+1) = 7+4*h+4 by omega, Nat.pow_add]

theorem family_power (h : ℕ) : 2^(7+4*h) = 128 + 120 * familyU h := by
  induction h with
  | zero => decide
  | succ h ih =>
    unfold familyU at *
    rw [power_step]
    omega

theorem familyU_strict : StrictMono familyU := by
  apply strictMono_nat_of_lt_succ
  intro h
  have h₁ := family_power h
  have h₂ := family_power (h+1)
  rw [power_step] at h₂
  omega

theorem family_coeff (h : ℕ) :
    diag (7+4*h) = 42 + 40 * familyU h ∧ off (7+4*h) = 43 + 40 * familyU h := by
  have he := family_power h
  have hd := diag_add_two_off (7+4*h)
  have ho := diag_parity (7+4*h)
  omega

private theorem translate_top (a u : ℕ) (d k L q : ℤ) :
    topLine 11 (a+11*u) (d+40*u) (k+40*u-11*L) q =
      topLine 11 a d k q + u*(q*(11-q)) + L*q := by
  have e : ((a : ℤ)+11*u)*q - (d+40*u) + (k+40*u-11*L) =
      (a*q-d+k) + 11*(u*q-L) := by ring
  simp only [topLine, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, e,
    Int.add_mul_ediv_left _ _ (by decide : (11:ℤ) ≠ 0), Int.add_mul_emod_self_left]
  ring

/-- Bounding each slope by its tangent across the integers 3 and 4. -/
private theorem gain (q : ℤ) : q*(11-q) ≤ 4*q+12 := by
  have he : 0 ≤ (q-3)*(q-4) := by
    by_cases h : q ≤ 3
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  rw [show (q-3)*(q-4) = 4*q+12-q*(11-q) by ring] at he
  omega

private theorem block_gain (q : ℤ) : q*(11-q) ≤ 30 := by
  have he : 0 ≤ (q-5)*(q-6) := by
    by_cases h : q ≤ 5
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  rw [show (q-5)*(q-6) = 30-q*(11-q) by ring] at he
  omega

private theorem translate_block {A d x q : ℤ} (h : A-q*x ≤ d) (u : ℕ) (L : ℤ) :
    A + u*(q*(11-q)) + L*q - q*(x+L) ≤ d + 40*u := by
  have ht := Int.mul_le_mul_of_nonneg_left (block_gain q) (Int.natCast_nonneg u)
  rw [mul_add, mul_comm q L]
  omega

private theorem translate_total {A B C i j l x d e f k : ℤ} (hQ : i+j+l ≤ 11)
    (h : A+B+C+(11-i-j-l)*x ≤ d+e+f-k) (u : ℕ) (L : ℤ) :
    A+u*(i*(11-i))+L*i + (B+u*(j*(11-j))+L*j) + (C+u*(l*(11-l))+L*l) +
      (11-i-j-l)*(x+L) ≤ d+40*u+(e+40*u)+(f+40*u)-(k+40*u-11*L) := by
  have hq : i*(11-i) + j*(11-j) + l*(11-l) ≤ 80 := by
    have hi := gain i
    have hj := gain j
    have hl := gain l
    omega
  have ht := Int.mul_le_mul_of_nonneg_left hq (Int.natCast_nonneg u)
  calc
    _ = A+B+C+(11-i-j-l)*x + u*(i*(11-i)+j*(11-j)+l*(11-l)) + 11*L := by ring
    _ ≤ _ := by omega

/-- A common increment of eleven seeds per block preserves feasibility
if accompanied by an increment of forty nodes per block. -/
theorem expand_allCheck {a b c d e f : ℕ} (ha : AllCheck 11 a b c d e f) (u : ℕ) :
    AllCheck 11 (a+11*u) (b+11*u) (c+11*u) (d+40*u) (e+40*u) (f+40*u) := by
  intro k' _ _ i j l hi hj hl hQ
  let k := (k'-40*u)%11
  let L := -((k'-40*u)/11)
  have hk : k' = k+40*u-11*L := by unfold k L; omega
  obtain ⟨x,h₁,h₂,h₃,hs⟩ := ha k (by unfold k; omega) (by unfold k; omega) i j l hi hj hl hQ
  rw [hk]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, translate_top]
  simp only [Nat.cast_ofNat] at hQ hs
  exact ⟨x+L, translate_block h₁ u L, translate_block h₂ u L, translate_block h₃ u L,
    translate_total hQ hs u L⟩

theorem family_pass (h : ℕ) {a b c : ℕ} (ha : AllCheck 11 a b c 42 43 43) :
    AllCheck 11 (a+11*familyU h) (b+11*familyU h) (c+11*familyU h)
      (diag (7+4*h)) (off (7+4*h)) (off (7+4*h)) := by
  rw [(family_coeff h).1, (family_coeff h).2]
  exact expand_allCheck ha _

/-- The slopes 3,4,4 sum to 11, so the tilt cancels. Their combined
demand exceeds the available supply by two for every increment. -/
private theorem equal_failure (u : ℕ) :
    ¬ AllCheck 11 (12+11*u) (12+11*u) (12+11*u) (42+40*u) (43+40*u) (43+40*u) := by
  let L := (6+40*(u:ℤ))/11
  intro ha
  obtain ⟨x,_,_,_,hs⟩ := ha (6+40*u-11*L) (by unfold L; omega) (by unfold L; omega)
    3 4 4 (by unfold RangeQ; decide) (by unfold RangeQ; decide) (by unfold RangeQ; decide) (by decide)
  have he : topLine 11 12 42 6 3 = 36 := by decide
  have hf : topLine 11 12 43 6 4 = 44 := by decide
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, translate_top, he, hf,
    show (11:ℤ)-3-4-4 = 0 by decide, zero_mul] at hs
  omega

theorem family_fail (h : ℕ) :
    ¬ AllCheck 11 (12+11*familyU h) (12+11*familyU h) (12+11*familyU h)
      (diag (7+4*h)) (off (7+4*h)) (off (7+4*h)) := by
  rw [(family_coeff h).1, (family_coeff h).2]
  exact equal_failure _

end Burning
