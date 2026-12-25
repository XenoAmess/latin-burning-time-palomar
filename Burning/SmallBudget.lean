module

public import Burning.SmallHeight
public import Burning.HeightBounds

@[expose] public section

namespace Burning

variable {p a b c D : ℕ}

private theorem six_bound [Fact p.Prime] (hp : 5 ≤ p)
    (h5 : 6*((p:ℤ)-1) ≤ 5*ht p 5)
    (ha : 6 ≤ ht 5 5) (hb : 8 ≤ ht 7 5)
    (hl : 3 * ht p 5 - 1 ≤ (D:ℤ)) : 13*(p:ℤ)-4 ≤ 4*(D:ℤ) := by
  have hprime : p.Prime := Fact.out
  have small : p = 5 ∨ p = 7 ∨ 11 ≤ p := by
    have h6 : p ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hprime)
    have h8 : p ≠ 8 := fun h => (by decide : ¬ Nat.Prime 8) (h ▸ hprime)
    have h9 : p ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hprime)
    have h10 : p ≠ 10 := fun h => (by decide : ¬ Nat.Prime 10) (h ▸ hprime)
    omega
  rcases small with rfl | rfl | h <;> omega

private theorem short_partitions (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hn : a+b+c ≤ 6) :
    (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2) ∨
    (a = 1 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 2) ∨
    (a = 1 ∧ b = 1 ∧ c = 4) ∨ (a = 1 ∧ b = 2 ∧ c = 3) ∨
    (a = 2 ∧ b = 2 ∧ c = 2) := by
  omega

private theorem small_numeric [Fact p.Prime] (hp : 5 ≤ p)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hn : a+b+c ≤ 6)
    (hD : 3 * ht p (a+b+c-1) + 1 ≤ D ∨ 3 * gt p (a+b+c-1) - 1 ≤ D)
    (hm : ht p (a+b+c-1) ≤ gt p (a+b+c-1))
    (h2 : ((p : ℤ)-1)/2 ≤ ht p 2)
    (h3 : 2*(p : ℤ)/3 ≤ ht p 3)
    (g3 : 2*((p : ℤ)+1)/3 ≤ gt p 3)
    (h4 : (p : ℤ)-1 ≤ ht p 4)
    (h5 : 6*((p:ℤ)-1) ≤ 5*ht p 5)
    (h55 : 6 ≤ ht 5 5) (h75 : 8 ≤ ht 7 5)
    (u1 : ht p 1 = 0)
    (u2 : 4*ht p 2 ≤ 2*(p:ℤ))
    (u3 : 4*ht p 3 ≤ 3*(p:ℤ))
    (u4 : 4*ht p 4 ≤ 4*(p:ℤ)) :
    let s := ht p a + ht p b + ht p c
    s + ht p c + p - 1 ≤ (D:ℤ) ∧ 3*s + 2*p - 2 ≤ 2*(D:ℤ) := by
  have hl : 3 * ht p (a+b+c-1) - 1 ≤ D := by omega
  rcases short_partitions ha hab hbc hn with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · change 3 * ht p 2 - 1 ≤ D at hl
    omega
  · change 3 * ht p 3 + 1 ≤ D ∨ 3 * gt p 3 - 1 ≤ D at hD
    omega
  · change 3 * ht p 4 - 1 ≤ D at hl
    by_cases h : p = 5 <;> omega
  · change 3 * ht p 4 - 1 ≤ D at hl
    by_cases h : p = 5 <;> omega
  all_goals
    have h := six_bound hp h5 h55 h75 (D := D) hl
    omega


/-- Three occupied parts with at most six seeds leave enough space for every residue. -/
theorem small_budget [Fact p.Prime] (hp : 5 ≤ p)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hn : a+b+c ≤ 6)
    (hD : 3 * ht p (a+b+c-1) + 1 ≤ D ∨ 3 * gt p (a+b+c-1) - 1 ≤ D) :
    let s := ht p a + ht p b + ht p c
    s + ht p c + p - 1 ≤ (D:ℤ) ∧ 3*s + 2*p - 2 ≤ 2*(D:ℤ) := by
  exact small_numeric hp ha hab hbc hn hD (height_shift (p := p) (a+b+c-1) 0).1
    (ht_two_lower hp) (ht_three_lower hp) (gt_three_lower hp) (ht_four_lower hp)
    (ht_five_lower hp) ht_five_five ht_seven_five ht_one
    (ht_coarse 2 (by decide)) (ht_coarse 3 (by decide)) (ht_coarse 4 (by decide))

end Burning
