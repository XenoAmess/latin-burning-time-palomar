module

public import Burning.Candidates
public import Burning.PowerCycle
public import Burning.RepeatSlope

@[expose] public section
namespace Burning

variable {p N n m u d start : ℕ} [Fact p.Prime]

theorem repeat_center (hp : 5 ≤ p) (he : (2:ℤ)^n = 2^m + 3 * scale p * u) :
    center p n = center p m + 3*((p:ℤ)*u) := by
  unfold center
  rw [he,show (p:ℤ)*(2^m + 3 * scale p * u) = p*2^m + 3*(p*(u:ℤ))*scale p by ring,
      Int.add_mul_ediv_right _ _ (scale_pos hp).ne']

/-- The set of successful distances (including the empty set) repeats
after the common translation. -/
theorem repeat_distances (hp : 5 ≤ p) (hN : 120*(p:ℤ)^2 ≤ N)
    (hw : WindowAt p N m) (he : (2:ℤ)^n = 2^m + 3 * scale p * u) :
    Distances p (N+3*(p*u)) n = Distances p N m := by
  have hw' : WindowAt p (N+3*(p*u)) n := by
    have := (ten_totals hp).mp hw
    rw [ten_totals hp,repeat_center hp he]
    push_cast
    omega
  have hN' : 120*(p:ℤ)^2 ≤ (↑(N+3*(p*u) : ℕ) : ℤ) := by omega
  have shift (a b c : ℕ) (ha : Allocation N a b c) (hs : (c:ℤ)-a < 27*p) :
      Allocation (N+3*(p*u)) (a+p*u) (b+p*u) (c+p*u) ∧
      distance (N+3*(p*u)) (a+p*u) (b+p*u) (c+p*u) = distance N a b c ∧
      (Deadline p (a+p*u) (b+p*u) (c+p*u) n ↔ Deadline p a b c m) := by
    have ha' : Allocation (N+3*(p*u)) (a+p*u) (b+p*u) (c+p*u) := by
      unfold Allocation at *; omega
    have hs' : (↑(c+p*u:ℕ):ℤ)-↑(a+p*u:ℕ) < 27*p := by omega
    refine ⟨ha',?_,?_⟩
    · rw [distance_eq ha',distance_eq ha]
      omega
    · rw [critical_deadline hp hN' hw'.1 ha' hs',critical_deadline hp hN hw.1 ha hs]
      exact repeat_critical hp he
  apply Set.ext
  intro x
  constructor
  · rintro ⟨a,b,c,ha,ht,hx⟩
    have hs := (deadline_window hp ha ht).2 hw'.2
    have hlarge : 81*(p:ℤ) < N := by
      have hh : (5:ℤ) ≤ p := by omega
      nlinarith only [hN,hh]
    have h0 : p*u < a := by unfold Allocation at ha; omega
    have hk : Allocation N (a-p*u) (b-p*u) (c-p*u) := by unfold Allocation at *; omega
    obtain ⟨_,hd,hr⟩ := shift _ _ _ hk (by omega)
    obtain ⟨hab,hbc,_⟩ := ha
    rw [Nat.sub_add_cancel h0.le,Nat.sub_add_cancel (h0.le.trans hab),
      Nat.sub_add_cancel (h0.le.trans (hab.trans hbc))] at hd hr
    exact ⟨_,_,_,hk,hr.mp ht,hd.symm.trans hx⟩
  · rintro ⟨a,b,c,ha,ht,hx⟩
    obtain ⟨ha',hd,hr⟩ := shift _ _ _ ha ((deadline_window hp ha ht).2 hw.2)
    exact ⟨_,_,_,ha',hr.mpr ht,hd.trans hx⟩

/-- Every positive optimal distance is already realized within the first
start + p² deadlines, testing the ten indicated totals at each deadline. -/
theorem finite_search (hp : 5 ≤ p) (hs : 120*(p:ℤ)^2 + 6 ≤ center p start)
    (hN : 3 ≤ N) (hd : 0 < d) (h : Nearest p N n d) :
    ∃ M k, 3 ≤ M ∧ k < start+p^2 ∧ WindowAt p M k ∧ Nearest p M k d := by
  have hw := positive_window hp hN hd h
  by_cases hn : n < start
  · exact ⟨N,n,hN,by omega,hw,h⟩
  obtain ⟨k,u,hk,hl,_,he⟩ := power_cycle hp start n (by omega)
  have hc := (ten_totals hp).mp hw
  rw [repeat_center hp he] at hc
  let M := N-3*(p*u)
  have hp' : (5:ℤ) ≤ p := by omega
  have hlo : 13 ≤ center p k - 6 := by
    have hs' : 120*(p:ℤ)^2 + 6 ≤ center p k := by
      rw [center,Int.le_ediv_iff_mul_le (scale_pos hp)] at hs ⊢
      exact hs.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hk) (Int.natCast_nonneg p))
    nlinarith only [hp',hs']
  rw [← Nat.cast_mul (α := ℤ) p u] at hc
  have hm : 13 ≤ M := by unfold M; omega
  have hm' : WindowAt p M k := by rw [ten_totals hp]; unfold M; omega
  have heq := repeat_distances hp (large_total hp hs hk hm') hm' he
  rw [show M+3*(p*u)=N by unfold M; omega] at heq
  exact ⟨M,k,by omega,hl,hm',no_earlier hp hm hm',heq ▸ h.2⟩

end Burning
