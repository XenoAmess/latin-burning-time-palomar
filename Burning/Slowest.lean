module

public import Burning.Ends
public import Burning.SmallBudget
public import Burning.LargeBudget
public import Burning.SlowPos

@[expose] public section

namespace Burning

variable {a b c n N p : ℕ} [Fact p.Prime]

private theorem slow_three_blocks (hp : 5 ≤ p) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hs : Slow p (a+b+c-1) n) : Deadline p a b c n := by
  have hd := diag_add_two_off n
  have he := diag_parity n
  have hw : 3*ht p (a+b+c-1) + 1 ≤ ((2^n:ℕ):ℤ) ∨
      3*gt p (a+b+c-1) - 1 ≤ ((2^n:ℕ):ℤ) := by
    rw [Slow] at hs
    rw [Nat.cast_pow, Nat.cast_ofNat]
    split at hs <;> simp [hs]
  have budget := (le_or_gt (a+b+c) 6).elim (fun h => small_budget hp ha hab hbc h hw)
    (fun h => large_budget hp ha hab hbc h hw)
  have hl : ht p c ≤ diag n ∧ ht p c ≤ off n := by
    have h : ht p c ≤ ht p (a+b+c-1) := height_mono (by omega) _
    have h' : gt p (c+1) ≤ gt p (a+b+c-1) := height_mono (by omega) _
    have h'' := height_step (p:=p) c (by omega)
    omega
  have ha' : ht p a ≤ ht p c := height_mono (hab.trans hbc) _
  have hb' : ht p b ≤ ht p c := height_mono hbc _
  rw [Deadline]
  dsimp only
  rw [ite_eq_right ha.ne']
  refine ⟨slow_positive ⟨ha',hb',le_rfl⟩ ⟨hl.1,hl.2,hl.2⟩ (by omega) ?_,
    slow_positive ⟨hb',le_rfl,ha'⟩ ⟨hl.1,hl.2,hl.2⟩ (by omega) ?_,
    slow_positive ⟨le_rfl,ha',hb'⟩ ⟨hl.1,hl.2,hl.2⟩ (by omega) ?_⟩ <;> omega

/-- A deadline holds for every allocation exactly when it holds for the
concentrated allocation. The height formula uses just two net sums. -/
theorem slowest (hN : 3 ≤ N) :
    (∀ a b c, Allocation N a b c → Deadline p a b c n) ↔ Slow p (N-1) n := by
  have e := empty_deadline (p:=p) (b:=1) (c:=N-1) (n:=n) (by omega)
  constructor
  · intro h
    exact e.mp (h 0 1 _ (concentrated_allocation hN))
  · intro h a b c ha
    have h0 := e.mpr h
    have hprime : p.Prime := Fact.out
    have cases : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
      have h2 := hprime.two_le
      have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hprime)
      omega
    rcases cases with rfl|rfl|hp
    · obtain ⟨r,rfl⟩ : ∃ r, N = r+2 := ⟨N-2,by omega⟩
      rw [binary_check ha]
      apply can_upper_bound ha
      exact concentrated_can_iff.mp ((binary_check (concentrated_allocation hN)).mp h0)
    · rw [ternary_check ha]
      apply threeCan_upper_bound ha
      exact concentrated_threeCan_iff.mp ((ternary_check (concentrated_allocation hN)).mp h0)
    · obtain ⟨hab,hbc,hb,hN'⟩ := ha
      by_cases hz : a = 0
      · subst a
        exact (empty_deadline hbc).mpr (slow_mono (by omega) h)
      · exact slow_three_blocks hp (by omega) hab hbc (by rwa [hN'])

end Burning
