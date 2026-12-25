module

public import Burning.Height

@[expose] public section
namespace Burning

variable {p a b : ℕ} [NeZero p] {m q : ℤ}

omit [NeZero p] in
theorem topLine_z_bound (a : ℕ) (m : ℤ) (hq : RangeQ p q) (z : ℤ) :
    min ((a : ℤ)*q) (m+p*z)-q*z ≤ topLine p a m 0 q := by
  let s := (a : ℤ)*q - m
  let L := s / p
  let r := s % p
  have hs : r + p * L = a * q - m := Int.emod_add_mul_ediv s p
  simp only [topLine,add_zero]
  change min ((a : ℤ)*q) (m+p*z)-q*z ≤ a*q-q*L-min r q
  rcases le_or_gt z L with h|h
  · have hm := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq.2)
    rw [sub_mul,sub_mul] at hm
    omega
  · have hm := mul_le_mul_of_nonneg_left (show L+1 ≤ z by omega) hq.1
    rw [mul_add,mul_one] at hm
    omega

theorem topLine_z_attain (a : ℕ) (m q : ℤ) :
    ∃ z : ℤ, min ((a : ℤ)*q) (m+p*z)-q*z = topLine p a m 0 q := by
  let s := (a : ℤ)*q - m
  let L := s / p
  let r := s % p
  have hp : (0 : ℤ) < p := Int.natCast_pos.mpr (NeZero.pos _)
  have hs : r + p * L = a * q - m := Int.emod_add_mul_ediv s p
  have hr : 0 ≤ r := Int.emod_nonneg _ hp.ne'
  have hr' : r < p := Int.emod_lt_of_pos _ hp
  simp only [topLine,add_zero]
  change ∃ z : ℤ, min ((a : ℤ)*q) (m+p*z)-q*z = a*q-q*L-min r q
  rcases le_or_gt r q with h|h
  · exact ⟨L, by omega⟩
  · refine ⟨L+1,?_⟩
    rw [mul_add,mul_add,mul_one,mul_one]
    omega

omit [NeZero p] in
theorem height_bound (hq : RangeQ p q) (z : ℤ) :
    min ((a : ℤ)*q) (m+p*z)-q*z ≤ height p a m :=
  (topLine_z_bound a m hq z).trans ((height_spec p a m).1 q hq)

theorem height_attain (a : ℕ) (m : ℤ) :
    ∃ q z : ℤ, RangeQ p q ∧ min ((a : ℤ)*q) (m+p*z)-q*z = height p a m := by
  obtain ⟨q,hq,eq⟩ := (height_spec p a m).2
  obtain ⟨z,hz⟩ := topLine_z_attain (p := p) a m q
  exact ⟨q,z,hq,hz.trans eq⟩

theorem height_mono (hab : a ≤ b) (m : ℤ) : height p a m ≤ height p b m := by
  obtain ⟨q,z,hq,e⟩ := height_attain (p := p) a m
  have h := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hab) hq.1
  have he := height_bound (a := b) (m := m) hq z
  omega

theorem height_shift (a : ℕ) (m : ℤ) :
    height p a m ≤ height p a (m+1) ∧ height p a (m+1) ≤ height p a m + 1 := by
  constructor
  · obtain ⟨q,z,hq,e⟩ := height_attain (p := p) a m
    have h := height_bound (a := a) (m := m+1) hq z
    omega
  · obtain ⟨q,z,hq,e⟩ := height_attain (p := p) a (m+1)
    have h := height_bound (a := a) (m := m) hq z
    omega

private theorem reflect_height (a : ℕ) (m : ℤ) :
    height p a m - m ≤ height p a (-m) := by
  obtain ⟨q,z,hq,e⟩ := height_attain (p := p) a m
  have hq' : RangeQ p ((p : ℤ)-q) := ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩
  have h := height_bound (a := a) (m := -m) hq' ((a : ℤ)-z)
  simp only [sub_mul,mul_sub,mul_comm (p : ℤ) (a : ℤ),mul_comm q (a : ℤ)] at h
  omega

theorem height_neg (a : ℕ) (m : ℤ) : height p a (-m) = height p a m - m := by
  have h := reflect_height (p := p) a m
  have h' := reflect_height (p := p) a (-m)
  rw [neg_neg] at h'
  omega

theorem height_neg_one (a : ℕ) : height p a (-1) = gt p a - 1 :=
  height_neg a 1

theorem height_step (a : ℕ) (ha : 0 < a) : ht p a + 1 ≤ gt p (a+1) := by
  unfold ht gt
  obtain ⟨q,z,hq,e⟩ := height_attain (p := p) a 0
  rcases hq.1.eq_or_lt with h|h
  · subst q
    have h1 : RangeQ p 1 := ⟨by decide,by have := NeZero.pos p; omega⟩
    have h := height_bound (a := a+1) (m := 1) h1 0
    simp only [mul_zero,zero_mul,mul_one,Nat.cast_add,Nat.cast_one] at h e
    omega
  · have he := height_bound (a := a+1) (m := 1) hq z
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at he
    omega

end Burning
