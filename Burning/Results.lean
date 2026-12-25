module

public import Burning.Times

@[expose] public section

namespace Burning
variable {p r a b c n : ℕ} [Fact p.Prime]
variable {A B C : Set (V p r)}

def Exactly (A B C : Set (V p r)) (t : ℕ) : Prop :=
  Full A B C t ∧ ∀ j, j < t → ¬ Full A B C j

theorem full_mono {G : Type} [AddCommGroup G] {X Y Z : Set G} {i j : ℕ}
    (e : Full X Y Z i) (h : i ≤ j) : Full X Y Z j := by
  induction h with
  | refl => exact e
  | step _ ih =>
    obtain ⟨a,b,c⟩ := ih
    simp only [Full,burn,a,b,c,Set.univ_union, true_and]

theorem exact_succ_iff {G : Type} [AddCommGroup G] {X Y Z : Set G} :
    (Full X Y Z (n+1) ∧ ∀ j, j < n+1 → ¬ Full X Y Z j) ↔
      Full X Y Z (n+1) ∧ ¬ Full X Y Z n :=
  ⟨fun h => ⟨h.1,h.2 _ (by omega)⟩,fun h =>
    ⟨h.1,fun _ hj he => h.2 (full_mono he (by omega))⟩⟩

theorem binary_fast (hr : 0 < r) :
    (∃ A B C : Set (V 2 r), Minimum A B C ∧ Full A B C (n+1)) ↔
    2*(r+2) ≤ 3 * ((4 * 2^n + 2) / 3) := by
  rw [some_deadline, ← exists_can_iff (by omega)]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun ha => binary_check ha

theorem ternary_fast (hr : 0 < r) :
    (∃ A B C : Set (V 3 r), Minimum A B C ∧ Full A B C (n+1)) ↔ r+2 ≤ 2^n+1 := by
  rw [some_deadline, ← exists_threeCan_iff (by omega)]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun ha => ternary_check ha

theorem binary_spectrum :
    (∃ A B C : Set (V 2 r), Minimum A B C ∧ Exactly A B C (n+1)) ↔ Spectrum (r+2) n := by
  constructor
  · rintro ⟨X,Y,Z,h,e,g⟩
    obtain ⟨a,b,c,ha,he⟩ := sorted_times h
    exact ⟨a,b,c,ha,(binary_check ha).mp ((he _).mp e), fun j hj h' =>
      g (j+1) (by omega) ((he _).mpr ((binary_check ha).mpr h'))⟩
  · rintro ⟨a,b,c,ha,h,g⟩
    obtain ⟨X,Y,Z,hm,_,_,_,he⟩ := allocation_times 2 ha
    refine ⟨X,Y,Z,hm,(he _).mpr ((binary_check ha).mpr h), ?_⟩
    rintro (_|i) hi
    · exact unsatisfied_zero hm
    · exact fun h' => g i (by omega) ((binary_check ha).mp ((he _).mp h'))

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem eleven_times (h : ℕ) :
    let u := familyU h
    let r := 34+33*u
    (∀ A B C : Set (V 11 r), Minimum A B C → ¬ Full A B C (7+4*h)) ∧
    (∃ A B C : Set (V 11 r), Minimum A B C ∧ Nat.card A = 11+11*u ∧
      Nat.card B = 12+11*u ∧ Nat.card C = 13+11*u ∧ Exactly A B C (8+4*h)) ∧
    (∃ A B C : Set (V 11 r), Minimum A B C ∧ Nat.card A = 12+11*u ∧
      Nat.card B = 12+11*u ∧ Nat.card C = 12+11*u ∧ Exactly A B C (9+4*h)) := by
  let u := familyU h
  let r := 34+33*u
  have hs : r+2 = 36+33*familyU h := by unfold r u; omega
  have hl : ∀ A B C : Set (V 11 r), Minimum A B C → ¬ Full A B C (7+4*h) := by
    intro X Y Z hm he
    obtain ⟨a,b,c,ha,hd⟩ := sorted_times hm
    rw [hs] at ha
    exact earlier_impossible h ha ((hd _).mp (by rwa [show 6+4*h+1=7+4*h by omega]))
  refine ⟨hl,?_,?_⟩
  · obtain ⟨X,Y,Z,hm,hx,hy,hz,he⟩ := allocation_times 11
      (show Allocation (r+2) (11+11*u) (12+11*u) (13+11*u) by unfold Allocation r; omega)
    refine ⟨X,Y,Z,hm,hx,hy,hz,?_⟩
    rw [Exactly, show 8+4*h=7+4*h+1 by omega, exact_succ_iff]
    exact ⟨(he _).mpr (imbalanced h).1, hl _ _ _ hm⟩
  · obtain ⟨X,Y,Z,hm,hx,hy,hz,he⟩ := allocation_times 11
      (show Allocation (r+2) (12+11*u) (12+11*u) (12+11*u) by unfold Allocation r; omega)
    refine ⟨X,Y,Z,hm,hx,hy,hz,?_⟩
    rw [Exactly, show 9+4*h=8+4*h+1 by omega, exact_succ_iff]
    exact ⟨(he _).mpr (next_eleven h),fun e => (imbalanced h).2
      ((he _).mp (by rwa [show 7+4*h+1=8+4*h by omega]))⟩
/-- The two ternary thresholds differ by one round at every positive rank. -/
theorem ternary_gap {N : ℕ} (hN : 3 ≤ N) (hfast : N ≤ 2^n+1)
    (hprev : ∀ j < n, ¬ N ≤ 2^j+1) :
    ¬ 2*(N-1) ≤ 2^n+1 ∧ 2*(N-1) ≤ 2^(n+1)+1 := by
  rw [pow_succ]
  cases n with
  | zero => simp at hfast; omega
  | succ m =>
    have := hprev m (by omega)
    rw [pow_succ] at *
    omega

end Burning
