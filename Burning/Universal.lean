module

public import Burning.Extrema
public import Burning.Frontier
public import Burning.BinaryArith

@[expose] public section

namespace Burning

/-- Every possible binary weight triple in the first fibre can be realized
by leaf slots at time n + 1, allowing empty seed blocks. -/
def Good (n a b c : ℕ) : Prop :=
  ∀ x y z : ℕ, x ≤ a → y ≤ b → z ≤ c → x%2 ≠ y%2 → y%2 = z%2 →
    (∃ i j k : ℕ, i ≤ diag n ∧ j ≤ off n ∧ k ≤ off n ∧
      x ≤ diag n-i+(j+k) ∧ x%2 = (diag n-i+(j+k))%2 ∧
      (0 < a ∨ diag n-i+(j+k) = 0) ∧
      y ≤ off n-j+(k+i) ∧ y%2 = (off n-j+(k+i))%2 ∧
      (0 < b ∨ off n-j+(k+i) = 0) ∧
      z ≤ off n-k+(i+j) ∧ z%2 = (off n-k+(i+j))%2 ∧
      (0 < c ∨ off n-k+(i+j) = 0))


variable {n a b c x y z : ℕ}

private theorem weight_parity (n : ℕ) (hxy : x%2 ≠ y%2) (hyz : y%2 = z%2) :
    (x%2 = (off n+off n)%2 ∧ y%2 = (off n+diag n)%2 ∧ z%2 = (diag n+off n)%2) ∨
    (x%2 ≠ (off n+off n)%2 ∧ y%2 ≠ (off n+diag n)%2 ∧ z%2 ≠ (diag n+off n)%2) := by
  have h := diag_parity n
  omega

private theorem diagonal_lims (n : ℕ) :
    2^n + diag n ≤ (4 * 2^n + 2) / 3 ∧
    2^n + off n ≤ (4 * 2^n + 2) / 3 := by
  have h := diag_add_two_off n
  have e := diag_parity n
  omega

private theorem diag_bound (n : ℕ) (hyz : y%2 = z%2)
    (hb : y + z ≤ (4 * 2^n + 2) / 3) : y + z ≤ 2^n + diag n := by
  have h := diag_add_two_off n
  have e := diag_parity n
  omega

private theorem off_bound (n : ℕ) (hxy : x%2 ≠ y%2)
    (hb : x + y ≤ (4 * 2^n + 2) / 3) : x + y ≤ 2^n + off n := by
  have h := diag_add_two_off n
  have e := diag_parity n
  omega


/-- At a prescribed parity, the apparent rounding differences between
the three roots disappear. -/
private theorem good_of_bounds
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : a ≤ 2^n) (hb' : b ≤ 2^n) (hc' : c ≤ 2^n)
    (hab : a + b ≤ (4 * 2^n + 2) / 3)
    (hbc : b + c ≤ (4 * 2^n + 2) / 3)
    (hca : c + a ≤ (4 * 2^n + 2) / 3) : Good n a b c := by
  intro x y z hx hy hz hxy hyz
  simp only [ha, hb, hc, true_or, true_and, and_true]
  have h : diag n + off n + off n = 2^n := by
    have := diag_add_two_off n
    omega
  apply (binary_slots_iff (by rw [h]; exact Nat.pow_pos (by decide))
    (weight_parity n hxy hyz)).mpr
  rw [h]
  exact ⟨hx.trans ha', hy.trans hb', hz.trans hc',
    off_bound n hxy (by omega), diag_bound n hyz (by omega),
    off_bound n (by omega) (by omega)⟩

private theorem bounds_of_good (g : Good n a b c)
    (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ c)
    (hxy : x%2 ≠ y%2) (hyz : y%2 = z%2) :
    y ≤ 2^n ∧ x+y ≤ (4 * 2^n + 2) / 3 ∧
    z ≤ 2^n ∧ y+z ≤ (4 * 2^n + 2) / 3 := by
  obtain ⟨i,j,k,hi,hj,hk,hx',_,_,hy',_,_,hz',_,_⟩ := g x y z hx hy hz hxy hyz
  have hh := diag_add_two_off n
  have hu := diagonal_lims n
  omega

/-- A binary deadline with all three parts occupied is controlled by
the largest block and the two largest blocks together. -/
theorem good_pos_iff (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    (Good n a b c ∧ Good n b c a ∧ Good n c a b) ↔ Can (2^n) a b c := by
  rw [Can, ite_eq_right (by omega : a ≠ 0)]
  constructor
  · rintro ⟨g₁, g₂, _⟩
    by_cases h : b%2 = c%2
    · have hx : 1 - b%2 ≤ a := by omega
      obtain ⟨_, _, h₁, h₂⟩ :=
        bounds_of_good g₁ hx le_rfl le_rfl (by omega) h
      exact ⟨h₁, h₂⟩
    · have hz : c%2 ≤ a := by omega
      obtain ⟨h₁, h₂, _⟩ :=
        bounds_of_good g₂ le_rfl le_rfl hz h (by omega)
      exact ⟨h₁, h₂⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨good_of_bounds ha (by omega) (by omega) (by omega) (by omega) h₁
        (by omega) h₂ (by omega),
      good_of_bounds (by omega) (by omega) ha (by omega) h₁ (by omega)
        h₂ (by omega) (by omega),
      good_of_bounds (by omega) ha (by omega) h₁ (by omega) (by omega)
        (by omega) (by omega) h₂⟩

end Burning
