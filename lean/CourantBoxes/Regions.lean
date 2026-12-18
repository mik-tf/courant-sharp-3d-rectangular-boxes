import CourantBoxes.Basic

/-!
# The region partition

The ordered parameter domain `1 <= B <= C` is cut into three bands in `B`
(`B <= 8`, `8 < B <= 37`, `B > 37`), each split at the slab line `C = 66 B`. The six cells
cover the domain and are pairwise disjoint. The certificates are attached to four regions
(needle, the band `8 < B <= 37`, the slab `C > 66 B` with `B <= 8`, and the box
`B <= 8, C <= 66 B`), which also cover the domain.
-/

namespace CourantBoxes

/-- The six cells, in the integer encoding `B = b / d`, `C = c / d`. -/
def Cell : Nat → Nat → Nat → Nat → Prop
  | 0, b, c, d => b ≤ 8 * d ∧ c ≤ 66 * b
  | 1, b, c, d => b ≤ 8 * d ∧ 66 * b < c
  | 2, b, c, d => 8 * d < b ∧ b ≤ 37 * d ∧ c ≤ 66 * b
  | 3, b, c, d => 8 * d < b ∧ b ≤ 37 * d ∧ 66 * b < c
  | 4, b, c, d => 37 * d < b ∧ c ≤ 66 * b
  | 5, b, c, d => 37 * d < b ∧ 66 * b < c
  | _, _, _, _ => False

theorem cell_cover {b c d : Nat} : ∃ i, i < 6 ∧ Cell i b c d := by
  by_cases h1 : b ≤ 8 * d
  · by_cases h2 : c ≤ 66 * b
    · exact ⟨0, by decide, h1, h2⟩
    · exact ⟨1, by decide, h1, by omega_dec⟩
  · by_cases h3 : b ≤ 37 * d
    · by_cases h2 : c ≤ 66 * b
      · exact ⟨2, by decide, by omega_dec, h3, h2⟩
      · exact ⟨3, by decide, by omega_dec, h3, by omega_dec⟩
    · by_cases h2 : c ≤ 66 * b
      · exact ⟨4, by decide, by omega_dec, h2⟩
      · exact ⟨5, by decide, by omega_dec, by omega_dec⟩

theorem cell_unique {b c d i j : Nat} (hi : Cell i b c d) (hj : Cell j b c d) : i = j := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 =>
    simp only [Cell] at hi hj; omega_dec
  | i + 6, _ => exact absurd hi (by simp [Cell])
  | _, j + 6 => exact absurd hj (by simp [Cell])

/-- The four certified regions cover the whole parameter domain. -/
theorem certified_cover (b c d : Nat) :
    37 * d < b ∨ (8 * d < b ∧ b ≤ 37 * d) ∨ (b ≤ 8 * d ∧ 66 * b < c) ∨
      (b ≤ 8 * d ∧ c ≤ 66 * b) := by
  omega_dec

/-- The same partition over the rationals: every rational point `(B, C)` lies in a cell.
Here `S` stands for the slab threshold `66 B`. It is kept abstract because multiplication of
rationals in the Lean core library is itself built with classical choice; the statement holds
for every value of `S`, in particular for `S = 66 B`. -/
theorem rat_cell_cover (B C S : Rat) :
    (B ≤ 8 ∧ C ≤ S) ∨ (B ≤ 8 ∧ S < C) ∨ (8 < B ∧ B ≤ 37 ∧ C ≤ S) ∨
      (8 < B ∧ B ≤ 37 ∧ S < C) ∨ (37 < B ∧ C ≤ S) ∨ (37 < B ∧ S < C) := by
  by_cases h1 : B ≤ 8
  · by_cases h2 : C ≤ S
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, Rat.not_le.mp h2⟩)
  · by_cases h3 : B ≤ 37
    · by_cases h2 : C ≤ S
      · exact Or.inr (Or.inr (Or.inl ⟨Rat.not_le.mp h1, h3, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Rat.not_le.mp h1, h3, Rat.not_le.mp h2⟩)))
    · by_cases h2 : C ≤ S
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Rat.not_le.mp h3, h2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Rat.not_le.mp h3, Rat.not_le.mp h2⟩))))

/-- Over the rationals the three bands are pairwise disjoint, and so are the two sides of the
slab line (with `S` again standing for `66 B`). -/
theorem rat_cells_disjoint (B C S : Rat) :
    ¬ (B ≤ 8 ∧ 8 < B) ∧ ¬ (B ≤ 37 ∧ 37 < B) ∧ ¬ (C ≤ S ∧ S < C) :=
  ⟨fun h => Rat.not_le.mpr h.2 h.1, fun h => Rat.not_le.mpr h.2 h.1,
    fun h => Rat.not_le.mpr h.2 h.1⟩

end CourantBoxes
