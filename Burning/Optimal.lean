module

public import Burning.Separation
public import Burning.Phases

@[expose] public section
namespace Burning

/-- The set of distances attained by successful minimum allocations
meeting deadline n+1. -/
def Distances (p N n : ℕ) : Set ℕ :=
  {d | ∃ a b c, Allocation N a b c ∧ Deadline p a b c n ∧ distance N a b c = d}

/-- Earliest attainable deadline, followed by minimum distance to balance. -/
def Nearest (p N n d : ℕ) : Prop :=
  (∀ j < n, ¬ (Distances p N j).Nonempty) ∧ IsLeast (Distances p N n) d

variable {p N n d r : ℕ} [Fact p.Prime]

theorem distances_iff :
    (Distances p (r+2) n).Nonempty ↔
      ∃ A B C : Set (V p r), Minimum A B C ∧ Full A B C (n+1) := by
  rw [some_deadline]
  exact ⟨fun ⟨_,a,b,c,h,e,_⟩ => ⟨a,b,c,h,e⟩,
    fun ⟨a,b,c,h,e⟩ => ⟨_,a,b,c,h,e,rfl⟩⟩

/-- The witnesses are actual minimum sets and the first index counts
rounds after seeding, with no earlier completion by any such set. -/
theorem nearest_times (h : Nearest p (r+2) n d) :
    (∀ A B C : Set (V p r), Minimum A B C → ¬ Full A B C n) ∧
    ∃ A B C : Set (V p r), Minimum A B C ∧ Exactly A B C (n+1) ∧
      Allocation (r+2) (Nat.card A) (Nat.card B) (Nat.card C) ∧
      distance (r+2) (Nat.card A) (Nat.card B) (Nat.card C) = d := by
  have hc : ∀ A B C : Set (V p r), Minimum A B C → ¬ Full A B C n := by
    intro A B C hmin
    cases n with
    | zero => exact unsatisfied_zero hmin
    | succ j =>
      exact fun he => h.1 j (by omega) (distances_iff.mpr ⟨A,B,C,hmin,he⟩)
  obtain ⟨a,b,c,ha,he,hd⟩ := h.2.1
  obtain ⟨A,B,C,hm,hA,hB,hC,e⟩ := allocation_times p ha
  refine ⟨hc,A,B,C,hm,?_,by rwa [hA,hB,hC],by rwa [hA,hB,hC]⟩
  rw [Exactly,exact_succ_iff]
  exact ⟨(e n).mpr he,hc A B C hm⟩

theorem nearest_exists (p : ℕ) [Fact p.Prime] (hr : 0 < r) :
    ∃ n d, Nearest p (r+2) n d := by
  classical
  obtain ⟨A,B,C,h,_,_,_,_⟩ := allocation_times p
    (balanced_allocation (show 3 ≤ r+2 by omega))
  obtain ⟨t,ht⟩ := h.1
  have hm : ∃ j, (Distances p (r+2) j).Nonempty :=
    ⟨t, distances_iff.mpr ⟨A,B,C,h,full_mono ht (by omega)⟩⟩
  let n := Nat.find hm
  have hd : ∃ d, d ∈ Distances p (r+2) n := Nat.find_spec hm
  exact ⟨n,Nat.find hd,fun j hj e => Nat.find_min hm hj e,
    Nat.find_spec hd,fun _ he => Nat.find_min' hd he⟩

theorem close_to_balance (hN : 3 ≤ N) (h : Nearest p N n d) : d < 18*p := by
  obtain ⟨a,b,c,ha,he,_⟩ := h.2.1
  have hbal := balanced_allocation hN
  have hz (hc : Deadline p (N/3) ((N+1)/3) ((N+2)/3) n) : d = 0 := by
    have hd : 0 ∈ Distances p N n :=
      ⟨_,_,_,hbal,hc,by simp [distance]⟩
    exact Nat.eq_zero_of_le_zero (h.2.2 hd)
  have hpr : p.Prime := Fact.out
  have hs : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
    have := hpr.two_le
    have e : p ≠ 4 := fun hp => (by decide : ¬ Nat.Prime 4) (hp ▸ hpr)
    omega
  rcases hs with rfl|rfl|hp
  · obtain ⟨r,rfl⟩ : ∃ r, N = r+2 := ⟨N-2, by omega⟩
    have := hz ((binary_check hbal).mpr ((balanced_can_iff hN).mpr
      (can_lower_bound ha ((binary_check ha).mp he))))
    omega
  · have := hz ((ternary_check hbal).mpr ((balanced_threeCan_iff hN).mpr
      (threeCan_lower_bound ha ((ternary_check ha).mp he))))
    omega
  rcases le_or_gt (scale p*((N:ℤ)+7)) ((p:ℤ)*2^n) with hhigh | hlow
  · have := hz (balanced_win hp hN hhigh)
    omega
  obtain ⟨a',b',c',ha',he',rfl⟩ := h.2.1
  have := (deadline_window hp ha' he').2 hlow
  have := distance_bounds ha'
  omega

/-- A prescribed phase forces the exact distance for all sufficiently
large ranks in the family. -/
theorem sharp_distance {m u : ℕ} (hf : FarPhase p m n u)
    (hu : 40*p ≤ u) (hN : N = 3*p*u+108*m+8) :
    Nearest p N n (30*m+2) := by
  have hp : 5 ≤ p := by have := hf.1; omega
  obtain ⟨ha,hd,hs⟩ := phase_distance_upper hf hu hN
  refine ⟨?_, ⟨_,_,_,ha,hs,hd⟩, ?_⟩
  · rintro j hj ⟨_,a,b,c,h,e,_⟩
    have hl := (deadline_window hp h e).1
    have hle := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) (show j+1≤n by omega))
      (Int.natCast_nonneg p)
    rw [pow_succ] at hle
    linarith only [hl,hle,(phase_bounds hf hu hN).2.2.2.1]
  · rintro _ ⟨a,b,c,h,e,rfl⟩
    exact (phase_distance_lower hf hu hN h e).2

theorem infinitely_many_ranks {m : ℕ} (he : p = 192*m+13) (R : ℕ) :
    ∃ r n, R < r ∧ Nearest p (r+2) n (30*m+2) := by
  obtain ⟨n,u,hn,hu,ht⟩ := large_phase he (40*p+R)
  have := Nat.le_mul_of_pos_left u (show 0 < 3*p by omega)
  exact ⟨3*p*u+108*m+6,n,by omega,sharp_distance ⟨he,hn,ht⟩ (by omega) (by omega)⟩

/-- No bound sublinear in the characteristic can hold uniformly in rank. -/
theorem linear_distance (L : ℕ) :
    ∃ p, p.Prime ∧ L < p ∧ ∀ R : ℕ, ∃ r n d, R < r ∧ Nearest p (r+2) n d ∧
      32*d = 5*p-1 := by
  obtain ⟨p,m,hp,hL,_,he⟩ := large_progression L
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp,hL, fun R => ?_⟩
  obtain ⟨r,n,hR,h⟩ := infinitely_many_ranks he R
  exact ⟨r,n,_,hR,h,by omega⟩

end Burning
