module

public import Burning.Loads

@[expose] public section

namespace Burning
variable {p : ℕ} {I : Type} [Fintype I]

/-- At a fixed slope the best possible intercept is obtained by rounding
the crossing of the mass and cardinality bounds in one of two directions. -/
theorem topLine_bound {w : I → ZMod p} {d k q : ℤ} (hv : Valid w d k)
    (hq : RangeQ p q) : line w d k q ≤ topLine p (Fintype.card I) d k q := by
  let z := (mass w - d + k) / (p : ℤ)
  let s := (Fintype.card I : ℤ) * q - d + k
  let L := s / p
  let r := s % p
  let T := ∑ i, min ((w i).val : ℤ) q
  have ht : T ≤ mass w := Finset.sum_le_sum fun _ _ => min_le_left _ _
  have hu : T ≤ Fintype.card I * q := by
    calc
      T ≤ ∑ _i : I, q := Finset.sum_le_sum fun _ _ => min_le_right _ _
      _ = _ := by simp
  have hz : p * z = mass w - d + k := by
    unfold Valid at hv
    exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hv)
  have hs : r + p * L = Fintype.card I * q - d + k := Int.emod_add_mul_ediv s p
  change T - q * z ≤ Fintype.card I * q - q * L - min r q
  rcases le_or_gt z L with h|h
  · have hm := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq.2)
    rw [sub_mul,sub_mul] at hm
    omega
  · have hm := mul_le_mul_of_nonneg_left (show L+1 ≤ z by omega) hq.1
    rw [mul_add,mul_one] at hm
    omega

variable [NeZero p]

private theorem spike (I : Type) [Fintype I] [Nonempty I]
    (u v q : ℤ) (hu : 0 ≤ u) (hu' : u < p) (hv : 0 ≤ v) (hv' : v < p) :
    ∃ w : I → ZMod p, mass w = Fintype.card I * u - u + v ∧
    (∑ i, min ((w i).val : ℤ) q) =
      Fintype.card I * min u q - min u q + min v q := by
  classical
  let j := Classical.arbitrary I
  let w : I → ZMod p := fun i => if i = j then v else u
  have val (i : I) : ((w i).val : ℤ) = if i = j then v else u := by
    by_cases h : i = j
    · simp only [w,ite_eq_left h,ZMod.val_intCast,Int.emod_eq_of_lt hv hv']
    · simp only [w,ite_eq_right h,ZMod.val_intCast,Int.emod_eq_of_lt hu hu']
  have aux (f : ℤ → ℤ) : (∑ i, f ((w i).val : ℤ)) =
      Fintype.card I * f u - f u + f v := by
    calc
      _ = ∑ i, (f u + if i = j then f v - f u else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [val]
        split <;> omega
      _ = _ := by rw [Finset.sum_add_distrib]; simp; ring
  exact ⟨w, aux id, aux (fun x => min x q)⟩

private theorem spike_valid {w : I → ZMod p} {d k q t y : ℤ}
    (hm : mass w - d + k = p * t)
    (ht : (∑ i, min ((w i).val : ℤ) q) - q * t = y) :
    Valid w d k ∧ line w d k q = y := by
  have hp : (0 : ℤ) < p := Int.natCast_pos.mpr (NeZero.pos _)
  unfold Valid line
  rw [hm, Int.mul_emod_right, Int.mul_ediv_cancel_left _ hp.ne']
  exact ⟨rfl,ht⟩

/-- All but one coordinate equal the chosen slope modulo `p`.
The remaining coordinate corrects the residue of the total mass. -/
theorem topLine_attain (I : Type) [Fintype I] [Nonempty I] (d k q : ℤ) (hq : RangeQ p q) :
    ∃ w : I → ZMod p, Valid w d k ∧ line w d k q = topLine p (Fintype.card I) d k q := by
  have hp : (0 : ℤ) < p := Int.natCast_pos.mpr (NeZero.pos _)
  let s := (Fintype.card I : ℤ) * q - d + k
  let L := s / p
  let r := s % p
  have hr : 0 ≤ r := Int.emod_nonneg s hp.ne'
  have hr' : r < p := Int.emod_lt_of_pos s hp
  have hs : r + p * L = Fintype.card I * q - d + k := Int.emod_add_mul_ediv s p
  change ∃ w : I → ZMod p, Valid w d k ∧
    line w d k q = Fintype.card I * q - q * L - min r q
  rcases hq.2.eq_or_lt with h|h
  · let v := (d-k) % (p : ℤ)
    have hv : 0 ≤ v := Int.emod_nonneg _ hp.ne'
    have hv' : v < p := Int.emod_lt_of_pos _ hp
    have he : v + p * ((d-k)/p) = d-k := Int.emod_add_mul_ediv _ _
    obtain ⟨w,hm,ht⟩ := spike I 0 v q (by omega) hp hv hv'
    refine ⟨w,spike_valid (t := -((d-k)/p)) ?_ ?_⟩
    · rw [hm,mul_zero,mul_neg]
      omega
    · rw [ht, min_eq_left hq.1,min_eq_left (by omega : v ≤ q), min_eq_left (by omega : r ≤ q),
        mul_zero, h, mul_neg]
      rw [h] at hs
      omega
  rcases le_or_gt r q with hrq | hrq
  · obtain ⟨w,hm,ht⟩ := spike I q (q-r) q hq.1 h (by omega) (by omega)
    refine ⟨w,spike_valid (t := L) ?_ ?_⟩
    · omega
    · rw [ht,min_self,min_eq_left (by omega : q-r ≤ q),min_eq_left hrq]
      omega
  · obtain ⟨w,hm,ht⟩ := spike I q (q-r+p) q hq.1 h (by have := hq.1; omega) (by omega)
    refine ⟨w,spike_valid (t := L+1) ?_ ?_⟩
    · rw [mul_add,mul_one]
      omega
    · rw [ht,min_self,min_eq_right (by omega : q ≤ q-r+p),min_eq_right hrq.le,mul_add,mul_one]
      omega

end Burning
