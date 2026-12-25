module

public import Burning.Arithmetic
public import Burning.RankOne
public import Burning.Smooth
public import Burning.Transfer
public import Burning.Repeat

@[expose] public section
namespace Burning

/- The two substitutions after Theorem 12, with their common target
   and slope triple. The two input pairs are the first two sizes. -/
theorem worked_thirteen :
    let row := fun (a b : ℕ) =>
      let d : ℤ := diag 17
      let e : ℤ := off 17
      let k := (e-4*b)%13
      (k, topLine 13 a d k 5, topLine 13 b e k 4,
        k + topLine 13 a d k 5 + 2 * topLine 13 b e k 4)
    (diag 17, off 17) = (43690, 43691) ∧
    row 10142 10143 = (12, 48005, 41528, 131073) ∧
    row 10140 10144 = (8, 48000, 41532, 131072) := by
  decide +kernel

/- The shorter derivation in Section 6. -/
theorem revised_preceding (h : ℕ) {a b c : ℕ} (ha : Allocation (36 + 33 * familyU h) a b c) :
    ¬ Deadline 11 a b c (6 + 4 * h) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro hd
  have lower := (deadline_window (by decide : 5 ≤ 11) ha hd).1
  have hw := family_power h
  rw [show 7 + 4*h = 6 + 4*h + 1 by omega, pow_succ] at hw
  rw [show scale 11 = 40 by decide, ← show ((↑(2:ℕ) : ℤ) = 2) by rfl, ← Int.natCast_pow] at lower
  omega

theorem revised_following (h : ℕ) :
    Deadline 11 (12+11*familyU h) (12+11*familyU h) (12+11*familyU h) (8+4*h) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hw := family_power h
  have upper : scale 11 * ((↑(36 + 33 * familyU h : ℕ) : ℤ) + 7) ≤ (11:ℤ)*2^(8+4*h) := by
    rw [show scale 11 = 40 by decide, show 8+4*h = 7+4*h+1 by omega, pow_succ,
        ← show ((↑(2:ℕ) : ℤ) = 2) by rfl, ← Int.natCast_pow]
    omega
  have hw' := balanced_win (by decide : 5 ≤ 11) (by omega) upper
  convert hw' using 1 <;> omega

-- Same bounds as the cap table. Use five rows at d = 43.
theorem revised_five_columns (d k q : ℤ) (hd : d = 42 ∨ d = 43) (hk : 0 ≤ k) (hk' : k ≤ 10) (hq : RangeQ 11 q) :
    topLine 11 11 d k q - q*7 ≤ max 12 (15-k) ∧
    topLine 11 12 d k q - q*7 ≤ min 16 (22-k) ∧
    topLine 11 13 d k q - q*7 ≤ max 16 (min 20 (22-k)) := by
  have rows : ∀ i : Fin 12, let j : ℤ := i.val
      topLine 11 11 43 3 j - j*7 ≤ 12 ∧
      topLine 11 12 43 0 j - j*7 ≤ 16 ∧
      topLine 11 12 43 10 j - j*7 ≤ 12 ∧
      topLine 11 13 43 0 j - j*7 ≤ 20 ∧
      topLine 11 13 43 6 j - j*7 ≤ 16 := by decide +kernel
  have hq' := hq
  unfold RangeQ at hq'
  have bounds := rows ⟨q.toNat, by omega⟩
  dsimp only at bounds
  rw [Int.toNat_of_nonneg hq'.1] at bounds
  have shift (a : ℕ) (r : ℤ) :
      topLine 11 a d k q ≤ topLine 11 a 43 r q + max (r-k) 0 := by
    obtain ⟨z,hz⟩ := topLine_z_attain (p:=11) a (d-k) q
    have hb := topLine_z_bound (p:=11) a (43-r) hq z
    rw [show topLine 11 a d k q = topLine 11 a (d-k) 0 q by
      simp only [topLine]; ring_nf]
    rw [show topLine 11 a 43 r q = topLine 11 a (43-r) 0 q by
      simp only [topLine]; ring_nf]
    omega
  have h1 := shift 11 3
  have h2 := shift 12 0
  have h3 := shift 12 10
  have h4 := shift 13 0
  have h5 := shift 13 6
  omega

end Burning
