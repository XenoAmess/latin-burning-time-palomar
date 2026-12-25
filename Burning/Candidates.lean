module

public import Burning.Reduced

@[expose] public section
namespace Burning

def WindowAt (p N n : ℕ) : Prop :=
  scale p*((N:ℤ)-3) ≤ (p:ℤ)*2^n ∧ (p:ℤ)*2^n < scale p*((N:ℤ)+7)

def center (p n : ℕ) : ℤ := ((p:ℤ)*2^n)/scale p

variable {p N n d start : ℕ} [Fact p.Prime]

theorem ten_totals (hp : 5 ≤ p) :
    WindowAt p N n ↔ center p n - 6 ≤ (N:ℤ) ∧ (N:ℤ) ≤ center p n + 3 := by
  have h := scale_pos hp
  unfold WindowAt center
  rw [mul_comm (scale p), mul_comm (scale p),
    ← Int.le_ediv_iff_mul_le h, ← Int.ediv_lt_iff_lt_mul h]
  omega

theorem positive_window (hp : 5 ≤ p) (hN : 3 ≤ N) (hd : 0 < d)
    (h : Nearest p N n d) : WindowAt p N n := by
  obtain ⟨a,b,c,ha,ht,_⟩ := h.2.1
  refine ⟨(deadline_window hp ha ht).1, lt_of_not_ge ?_⟩
  intro he
  exact (not_le.mpr hd) (h.2.2 (show 0 ∈ Distances p N n from
    ⟨_,_,_,balanced_allocation hN,balanced_win hp hN he,by simp [distance]⟩))

private theorem double_scale (hp : 5 ≤ p) (hN : 13 ≤ N) :
    scale p*((N:ℤ)+7) ≤ 2*(scale p*((N:ℤ)-3)) := by
  have h := mul_le_mul_of_nonneg_left (show (N:ℤ)+7 ≤ 2*(N-3) by omega)
    (scale_pos hp).le
  linarith only [h]

theorem next_balanced (hp : 5 ≤ p) (hN : 13 ≤ N)
    (h : scale p*((N:ℤ)-3) ≤ (p:ℤ)*2^n) :
    Deadline p (N/3) ((N+1)/3) ((N+2)/3) (n+1) := by
  apply balanced_win hp (by omega)
  rw [pow_succ]
  linarith only [double_scale hp hN,h]

theorem no_earlier (hp : 5 ≤ p) (hN : 13 ≤ N) (h : WindowAt p N n) :
    ∀ j < n, ¬ (Distances p N j).Nonempty := by
  rintro j hj ⟨_,a,b,c,ha,ht,_⟩
  have ht' := (deadline_window hp ha ht).1
  have hl := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) hj) (Int.natCast_nonneg p)
  rw [pow_succ] at hl
  linarith only [hl,double_scale hp hN,ht',h.2]

theorem center_eventually (hp : 5 ≤ p) :
    ∃ start, 120*(p:ℤ)^2 + 6 ≤ center p start := by
  let b := (120*(p:ℤ)^2+6)*scale p
  refine ⟨b.toNat, (Int.le_ediv_iff_mul_le (scale_pos hp)).mpr ?_⟩
  have h : (b.toNat:ℤ) < 2^b.toNat := by
    exact_mod_cast (Nat.lt_two_pow_self (n := b.toNat))
  have hle := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ p by omega)
    (show (0:ℤ) ≤ 2^b.toNat by positivity)
  change b ≤ _
  omega

theorem large_total (hp : 5 ≤ p) (hs : 120*(p:ℤ)^2 + 6 ≤ center p start)
    (hn : start ≤ n) (hw : WindowAt p N n) : 120*(p:ℤ)^2 ≤ N := by
  have hc : 120*(p:ℤ)^2+6 ≤ center p n := by
    rw [center,Int.le_ediv_iff_mul_le (scale_pos hp)] at hs ⊢
    exact hs.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hn) (Int.natCast_nonneg p))
  have := ((ten_totals hp).mp hw).1
  omega

end Burning
