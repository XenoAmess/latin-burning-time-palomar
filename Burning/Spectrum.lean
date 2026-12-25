module

public import Burning.Extrema

@[expose] public section

/-!
The exact spectrum for the binary allocation criterion.
Every time index n denotes propagation round n + 1.
-/

namespace Burning

/-- The first deadline met by an allocation is round n + 1. -/
def OnTime (n a b c : ℕ) : Prop :=
  Can (2^n) a b c ∧ ∀ j < n, ¬ Can (2^j) a b c

/-- Attainability of completion precisely in round n + 1. -/
def Spectrum (N n : ℕ) : Prop :=
  ∃ a b c, Allocation N a b c ∧ OnTime n a b c

variable {N n m j a b c : ℕ}

theorem can_mono (h : j ≤ n) (hc : Can (2^j) a b c) : Can (2^n) a b c := by
  have hp : 2^j ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) h
  unfold Can at *
  split at hc <;> split <;> omega

theorem onTime_succ_iff :
    OnTime (n+1) a b c ↔ Can (2^(n+1)) a b c ∧ ¬ Can (2^n) a b c := by
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, h' n (by omega)⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, fun i hi hci => h' (can_mono (by omega : i ≤ n) hci)⟩

/-- There are no gaps. If some allocation succeeds by round n + 1 and
some allocation still fails at the preceding deadline, one allocation
first succeeds in round n + 1. -/
theorem spectrum_iff (hN : 3 ≤ N) :
    Spectrum N n ↔ 2*N ≤ 3 * ((4 * 2^n + 2) / 3) ∧
      (n = 0 ∨ (2 * 2^(n-1) + 2) / 3 < N - 1) := by
  constructor
  · rintro ⟨a,b,c,ha,hc,hf⟩
    refine ⟨can_lower_bound ha hc, ?_⟩
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr (Nat.lt_of_not_ge fun h =>
        hf (n-1) (by omega) (can_upper_bound ha h))
  · rintro ⟨hs, hf⟩
    cases n with
    | zero =>
      exact ⟨_, _, _, balanced_allocation hN, (balanced_can_iff hN).mpr hs,
        fun _ h => by omega⟩
    | succ n =>
      have hprev : (2 * 2^n + 2) / 3 < N - 1 := by simpa using hf
      by_cases h : 2*N ≤ 3 * ((4 * 2^n + 2) / 3)
      · -- Choose the largest two-part block allowed at the new deadline.
        have hp : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
        let z := min (N-1) ((4 * 2^n + 2) / 3)
        refine ⟨0, N-z, z, ?_, onTime_succ_iff.mpr ?_⟩
        · unfold Allocation z
          omega
        · simp only [Can, ite_true, pow_succ, z]
          omega
      · exact ⟨_, _, _, balanced_allocation hN, onTime_succ_iff.mpr
          ⟨(balanced_can_iff hN).mpr hs, fun h' => h ((balanced_can_iff hN).mp h')⟩⟩


/-- At most two rounds separate the earliest and latest first successes. -/
theorem spectrum_width (hN : 3 ≤ N) (h : Spectrum N n) (h' : Spectrum N m) :
    m ≤ n + 2 := by
  have ht := ((spectrum_iff hN).mp h).1
  have hf := ((spectrum_iff hN).mp h').2
  by_contra hbad
  have hp : 2^(n+2) ≤ (2:ℕ)^(m-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ, pow_succ] at hp
  omega

theorem spectrum_between (hN : 3 ≤ N) (h : Spectrum N n) (h' : Spectrum N m)
    (hn : n ≤ j) (hm : j ≤ m) : Spectrum N j := by
  have ht := ((spectrum_iff hN).mp h).1
  have hf := ((spectrum_iff hN).mp h').2
  have hp : 2^n ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) hn
  have hq : 2^(j-1) ≤ (2:ℕ)^(m-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  apply (spectrum_iff hN).mpr
  omega

/-- If the two-round gap is attained, a balanced split over two
occupied parts attains the intermediate time. -/
theorem spectrum_middle (hN : 3 ≤ N) (h : Spectrum N n) (h' : Spectrum N (n+2)) :
    Allocation N 0 (N/2) ((N+1)/2) ∧ OnTime (n+1) 0 (N/2) ((N+1)/2) := by
  have ht := ((spectrum_iff hN).mp h).1
  have hf := ((spectrum_iff hN).mp h').2
  have hf' : (2 * 2^(n+1) + 2) / 3 < N - 1 := by simpa using hf
  rw [pow_succ] at hf'
  constructor
  · unfold Allocation
    omega
  · rw [onTime_succ_iff]
    simp only [Can, ite_true, pow_succ]
    omega


private theorem four_mod_three (k : ℕ) : 4^k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]

/-- Infinitely many ranks realize the full two-round gap. -/
theorem sharp_spectrum {k : ℕ} (hk : 1 ≤ k) :
    Spectrum (2 * 4^k + 1) n ↔ 2*k ≤ n ∧ n ≤ 2*k + 2 := by
  have hp : 4 ≤ (4:ℕ)^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 4) hk
  have he : (2:ℕ)^(2*k) = 4^k := by rw [pow_mul]; rfl
  have hN : 3 ≤ 2 * 4^k + 1 := by omega
  have hm := four_mod_three k
  have h0 : Spectrum (2 * 4^k + 1) (2*k) := by
    rw [spectrum_iff hN, he]
    have hpow : (2:ℕ)^(2*k-1) ≤ 4^k := by
      rw [← he]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2 : Spectrum (2 * 4^k + 1) (2*k+2) := by
    rw [spectrum_iff hN, show 2*k+2-1 = 2*k+1 by omega, pow_succ, pow_succ, he]
    omega
  constructor
  · intro h
    have := spectrum_width hN h h2
    exact ⟨by omega, spectrum_width hN h0 h⟩
  · exact fun h => spectrum_between hN h0 h2 h.1 h.2

/-- In binary rank seven the completion times are exactly 3, 4, and 5. -/
theorem nine_spectrum : Spectrum 9 n ↔ 2 ≤ n ∧ n ≤ 4 :=
  sharp_spectrum (k := 1) (by decide)

/-- In binary rank seven only the equal split succeeds by round three. -/
theorem nine_fastest (ha : Allocation 9 a b c) :
    Can (2^2) a b c ↔ a = 3 ∧ b = 3 ∧ c = 3 := by
  unfold Allocation at ha
  unfold Can
  split <;> omega

end Burning
