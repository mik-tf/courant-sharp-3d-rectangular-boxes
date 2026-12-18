import CourantBoxes.ProductLemma

/-!
# The six families

Under `1 <= B <= C`, the inequalities (X), (Y), (Z) hold exactly for the six families of the
classification table. Soundness is a direct check; completeness splits on `p >= 2`,
`n >= 3`, `n = 2` and `n = 1`.
-/

namespace CourantBoxes

theorem family_xyz {b c d m n p : Nat} (ho : Ordered b c d) (h : Family b c d m n p) :
    XYZ b c d m n p := by
  obtain ⟨hd, hdb, hbc⟩ := ho
  unfold XYZ CondX CondY CondZ
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩ |
    ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩ <;> omega_dec

theorem xyz_family {b c d m n p : Nat} (ho : Ordered b c d) (hs : IsState m n p)
    (h : XYZ b c d m n p) : Family b c d m n p := by
  obtain ⟨hd, hdb, hbc⟩ := ho
  obtain ⟨hm, hn, hp⟩ := hs
  obtain ⟨hX, hY, hZ⟩ := h
  unfold CondX at hX
  unfold CondY at hY
  unfold CondZ at hZ
  unfold Family
  by_cases hp2 : 2 ≤ p
  · have hc1 := lin_le_sq c hp2
    have hc2 := lin_mono c hp2
    by_cases hn2 : 2 ≤ n
    · exfalso
      have hb1 := lin_le_sq b hn2
      have hb2 := lin_mono b hn2
      by_cases hm3 : 3 ≤ m
      · have hd1 := lin_le_sq d hm3
        omega_dec
      · have hd2 : d * m ≤ d * 2 := Nat.mul_le_mul_left d (by omega_dec)
        omega_dec
    · have hn1 : n = 1 := by omega_dec
      subst hn1
      have hm1 : m = 1 := by
        apply Nat.le_antisymm _ hm
        apply Nat.le_of_not_lt
        intro h2
        have f1 := lin_le_sq d (show 2 ≤ m by omega_dec)
        have f2 := lin_mono d (show 2 ≤ m by omega_dec)
        omega_dec
      subst hm1
      have hp3 : p = 2 := by
        apply Nat.le_antisymm _ hp2
        apply Nat.le_of_not_lt
        intro h3
        have f1 := lin_le_sq c (show 3 ≤ p by omega_dec)
        have f2 := lin_mono c (show 3 ≤ p by omega_dec)
        omega_dec
      subst hp3
      omega_dec
  · have hp1 : p = 1 := by omega_dec
    subst hp1
    by_cases hn3 : 3 ≤ n
    · exfalso
      have hb1 := lin_le_sq b hn3
      have hb2 := lin_mono b hn3
      by_cases hm4 : 4 ≤ m
      · have f1 := lin_le_sq d hm4
        have f2 := lin_mono d hm4
        omega_dec
      · have f : d * m ≤ d * 3 := Nat.mul_le_mul_left d (by omega_dec)
        omega_dec
    · by_cases hn2 : n = 2
      · subst hn2
        have hm4 : m ≤ 4 := by
          apply Nat.le_of_not_lt
          intro h5
          have f1 := lin_le_sq d (show 5 ≤ m by omega_dec)
          have f2 := lin_mono d (show 5 ≤ m by omega_dec)
          omega_dec
        have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega_dec
        rcases hcases with rfl | rfl | rfl | rfl <;> omega_dec
      · have hn1 : n = 1 := by omega_dec
        subst hn1
        omega_dec

/-- The product lemma in its final form: a state is a closed product state exactly when it
belongs to one of the six families. -/
theorem below_iff_family {b c d m n p : Nat} (ho : Ordered b c d) (hs : IsState m n p) :
    Below b c d m n p ↔ Family b c d m n p :=
  (below_iff_xyz ho hs).trans ⟨xyz_family ho hs, family_xyz ho⟩

/-- Needle algebra: for `B > 37` only the family `(m,1,1)` survives. -/
theorem family_needle {b c d m n p : Nat} (ho : Ordered b c d) (h : Family b c d m n p)
    (hb : 37 * d < b) : n = 1 ∧ p = 1 ∧ d * (m * m) ≤ 3 * b + d := by
  obtain ⟨hd, hdb, hbc⟩ := ho
  unfold Family at h
  omega_dec

/-- Slab algebra: for `C > 66 B` every family has `p = 1`. -/
theorem family_slab {b c d m n p : Nat} (ho : Ordered b c d) (h : Family b c d m n p)
    (hc : 66 * b < c) : p = 1 := by
  obtain ⟨hd, hdb, hbc⟩ := ho
  unfold Family at h
  omega_dec

end CourantBoxes
