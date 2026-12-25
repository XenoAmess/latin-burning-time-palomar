module

public import Burning.Universal

@[expose] public section

namespace Burning

private theorem odd_slots {n x : ℕ} (hx : x ≤ (2 * 2^n + 2) / 3) (ho : x%2 ≠ 0) :
    x ≤ diag n + off n ∧ x%2 = (diag n + off n)%2 := by
  have h₁ := diag_add_two_off n
  have h₂ := diag_parity n
  omega

private theorem even_slots {n x : ℕ} (hx : x ≤ (2 * 2^n + 2) / 3) (he : x%2 = 0) :
    x ≤ off n + off n ∧ x%2 = (off n + off n)%2 := by
  have h₁ := diag_add_two_off n
  have h₂ := diag_parity n
  omega

/-- An empty block forces all its nodes to expand and all the others to stop.
The two possible capacities are consecutive integers of opposite parity. -/
theorem empty_good_iff {n b c : ℕ} (hb : 0 < b) (hbc : b ≤ c) :
    (Good n 0 b c ∧ Good n b c 0 ∧ Good n c 0 b) ↔ Can (2^n) 0 b c := by
  simp only [Can, ite_true]
  constructor
  · rintro ⟨_, h₂, h₃⟩
    have hd := diag_add_two_off n
    have hp := diag_parity n
    by_cases he : c%2 = 0
    · obtain ⟨i,j,k,hi,hj,hk,_,_,_,hy,_,_,_,_,hz⟩ :=
        h₂ 1 c 0 hb le_rfl le_rfl (by omega) he
      omega
    · obtain ⟨i,j,k,hi,hj,hk,hx,_,_,_,_,hy,_⟩ :=
        h₃ c 0 0 le_rfl le_rfl (Nat.zero_le _) he rfl
      omega
  intro hc
  have hb' := hbc.trans hc
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hx hy hz hxy hyz
    have hy' := odd_slots (hy.trans hb') (by omega)
    have hz' := odd_slots (hz.trans hc) (by omega)
    refine ⟨diag n, 0, 0, le_rfl, Nat.zero_le _, Nat.zero_le _, ?_⟩
    omega
  · intro x y z hx hy hz hxy hyz
    have hx' := odd_slots (hx.trans hb') (by omega)
    have hy' := even_slots (hy.trans hc) (by omega)
    refine ⟨0, 0, off n, Nat.zero_le _, Nat.zero_le _, le_rfl, ?_⟩
    omega
  · intro x y z hx hy hz hxy hyz
    have hx' := odd_slots (hx.trans hc) (by omega)
    have hz' := even_slots (hz.trans hb') (by omega)
    refine ⟨0, off n, 0, Nat.zero_le _, le_rfl, Nat.zero_le _, ?_⟩
    omega

end Burning
