module

public import Burning.Common
public import Burning.Cost
public import Burning.Peak

@[expose] public section

/-!
For a fixed total number of expanded nodes each block has its own
upper bound on the number expanded in that block. The three bounds
and the bound on their sum are sufficient since they are integral.
-/

open scoped Pointwise
namespace Burning
variable {p : ℕ} [NeZero p] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [Nonempty I] [Nonempty J] [Nonempty K]

omit [Nonempty I] in
private theorem total_expansions {w : I → ZMod p} {d k : ℤ} {u v : ℕ}
    (hw : Valid w d k) (h : w ∈ u • units p I + -(v • units p I)) :
    ∃ x : ℤ, (u : ℤ) - v = d-k-p*x := by
  have hm : (p : ℤ) ∣ mass w - ((u : ℤ) - v) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [mass, Int.cast_sub, Int.cast_sum, Int.cast_natCast,
      ZMod.natCast_zmod_val, sum_slots h, sub_self]
  obtain ⟨x,hx⟩ := dvd_sub hm (Int.dvd_of_emod_eq_zero hw)
  exact ⟨x, by omega⟩

omit [Nonempty I] [DecidableEq I] in
private theorem peak_lb {w : I → ZMod p} {d k x a : ℤ}
    (hw : Valid w d k) (ha : Peak p (line w d k) x a) :
    0 ≤ a ∧ d-k-p*x ≤ a := by
  have h₀ := ha.1 0 le_rfl (by omega)
  have hp := ha.1 p (by omega) le_rfl
  have l₀ : line w d k 0 = 0 := by
    rw [line, zero_mul, sub_zero]
    exact Finset.sum_eq_zero fun i _ => min_eq_right (by omega)
  have lp : line w d k p = d-k := by
    have he : (∑ i, min ((w i).val : ℤ) (p:ℤ)) = mass w := by
      apply Finset.sum_congr rfl
      intro i _
      exact min_eq_left (Int.ofNat_le.mpr (w i).val_le)
    rw [line, he, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hw)]
    omega
  rw [l₀, zero_mul] at h₀
  rw [lp] at hp
  omega

private theorem slots_peak_iff {w : I → ZMod p} {d k x a : ℤ} {u v : ℕ}
    (hw : Valid w d k) (ha : Peak p (line w d k) x a)
    (he : (u:ℤ) - v = d-k-p*x) :
    w ∈ u • units p I + -(v • units p I) ↔ a ≤ u := by
  rw [cost_iff hw he]
  constructor
  · intro h
    obtain ⟨q, hq, hq', rfl⟩ := ha.2
    exact h q hq hq'
  · exact fun h q hq hq' => (ha.1 q hq hq').trans h

private theorem split_expansions {m n l B : ℤ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hl : 0 ≤ l)
    (hB : 0 ≤ B) (hs : B ≤ m+n+l) :
    ∃ i j t : ℕ, i ≤ m ∧ j ≤ n ∧ t ≤ l ∧ (i:ℤ)+j+t = B := by
  let i := min B m
  let j := min (B-i) n
  refine ⟨i.toNat, j.toNat, (B-i-j).toNat, ?_⟩
  unfold j i
  omega

/-- A common tilt records the congruence class of the total expansion
count. The tilted peaks give the least numbers of unexpanded slots
required in the three nonempty blocks. -/
theorem supply_iff {d e f : ℕ} {w : I → ZMod p} {v : J → ZMod p} {u : K → ZMod p}
    {k : ℤ} (hw : Valid w d k) (hv : Valid v e k) (hu : Valid u f k) :
    Supply d e f w v u ↔
      ∃ x a b c : ℤ, Peak p (line w d k) x a ∧ Peak p (line v e k) x b ∧
        Peak p (line u f k) x c ∧ a ≤ d ∧ b ≤ e ∧ c ≤ f ∧
        a+b+c+p*x ≤ (d:ℤ)+e+f-k := by
  constructor
  · rintro ⟨i,j,t,hi,hj,ht,hi',hj',ht'⟩
    obtain ⟨x,hx⟩ := total_expansions hw hi'
    obtain ⟨a,ha⟩ := peak_exists p (line w d k) x
    obtain ⟨b,hb⟩ := peak_exists p (line v e k) x
    obtain ⟨c,hc⟩ := peak_exists p (line u f k) x
    have h₁ := (slots_peak_iff hw ha hx).mp hi'
    have h₂ := (slots_peak_iff hv hb (u:=e-j) (v:=t+i) (by omega)).mp hj'
    have h₃ := (slots_peak_iff hu hc (u:=f-t) (v:=i+j) (by omega)).mp ht'
    exact ⟨x,a,b,c,ha,hb,hc,by omega⟩
  · rintro ⟨x,a,b,c,ha,hb,hc,had,hbe,hcf,hs⟩
    obtain ⟨ha₀,ha'⟩ := peak_lb hw ha
    obtain ⟨hb₀,_⟩ := peak_lb hv hb
    obtain ⟨hc₀,_⟩ := peak_lb hu hc
    obtain ⟨i,j,t,hi,hj,ht,he⟩ := split_expansions
      (m:=d-a) (n:=e-b) (l:=f-c) (B:=k+p*x)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨i,j,t,by omega,by omega,by omega,?_,?_,?_⟩
    · exact (slots_peak_iff hw ha (by omega)).mpr (by omega)
    · exact (slots_peak_iff hv hb (by omega)).mpr (by omega)
    · exact (slots_peak_iff hu hc (by omega)).mpr (by omega)

end Burning
