module

public import Burning.Criterion
public import Burning.Weight
public import Burning.Empty
public import Burning.Spectrum

@[expose] public section

namespace Burning
private theorem parity (x z n : ℕ) :
    (x : ZMod 2) - z = (diag n : ZMod 2) - off n ↔ x%2 ≠ z%2 := by
  have h := diag_parity n
  rw [sub_eq_sub_iff_add_eq_add, ← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  omega

theorem covers_good (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] (n : ℕ) :
    Covers 2 I J K n ↔ Good n (Fintype.card I) (Fintype.card J) (Fintype.card K) := by
  simp only [Covers, Fits, weight_iff, wt_sum, parity, ZMod.natCast_eq_natCast_iff',
    ← Fintype.card_pos_iff]
  constructor
  · intro h a b c ha hb hc hxy hyz
    obtain ⟨x,rfl⟩ := exists_wt I a ha
    obtain ⟨y,rfl⟩ := exists_wt J b hb
    obtain ⟨z,rfl⟩ := exists_wt K c hc
    simpa only [and_assoc] using h x y z (by omega) hyz
  · intro h x y z hx hy
    simpa only [and_assoc] using h _ _ _ (wt_le x) (wt_le y) (wt_le z) (by omega) hy

variable {r : ℕ} {A B C : Set (V 2 r)}

theorem binary_deadline (h : ∃ t, Full A B C t)
    (hc : Nat.card A + Nat.card B + Nat.card C = r+2)
    (hab : Nat.card A ≤ Nat.card B) (hbc : Nat.card B ≤ Nat.card C) (n : ℕ) :
    Full A B C (n+1) ↔ Can (2^n) (Nat.card A) (Nat.card B) (Nat.card C) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofFinite C
  have hp := two_cards (two_of_full h)
  rw [full_supply h hc, ← covers_supply, ← covers_supply, ← covers_supply,
    covers_good, covers_good, covers_good, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  by_cases ha : Nat.card A = 0
  · rw [ha]; exact empty_good_iff (by omega) hbc
  · exact good_pos_iff (by omega) hab hbc

theorem binary_check {a b c n : ℕ} (ht : Allocation (r+2) a b c) :
    Deadline 2 a b c n ↔ Can (2^n) a b c := by
  obtain ⟨hab,hbc,hb,hs⟩ := ht
  obtain ⟨A,B,C,rfl,rfl,rfl,h⟩ := realize 2 r _ _ _ hs (.inr (.inl ⟨hb, by omega⟩))
  exact (full_deadline h hs hb (by omega) n).symm.trans (binary_deadline h hs hab hbc n)

end Burning
