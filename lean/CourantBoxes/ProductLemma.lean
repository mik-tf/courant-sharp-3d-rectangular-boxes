import CourantBoxes.Basic

/-!
# The product lemma

For a state `(m, n, p)`, the closed product criterion `Below` is equivalent to the three
inequalities (X), (Y), (Z). The states `(m+1,1,1)`, `(1,n+1,1)`, `(1,1,p+1)` are the extreme
competitors outside the box, and every other state outside the box dominates one of them.
-/

namespace CourantBoxes

theorem below_iff_xyz {b c d m n p : Nat} (ho : Ordered b c d) (hs : IsState m n p) :
    Below b c d m n p ↔ XYZ b c d m n p := by
  obtain ⟨hd, hdb, hbc⟩ := ho
  obtain ⟨hm, hn, hp⟩ := hs
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · unfold CondX
      apply Nat.le_of_not_lt
      intro hlt
      have := h (m + 1) 1 1 ⟨by omega_dec, by omega_dec, by omega_dec⟩ (by unfold Q; rw [sq_succ d m]; omega_dec)
      omega_dec
    · unfold CondY
      apply Nat.le_of_not_lt
      intro hlt
      have := h 1 (n + 1) 1 ⟨by omega_dec, by omega_dec, by omega_dec⟩ (by unfold Q; rw [sq_succ b n]; omega_dec)
      omega_dec
    · unfold CondZ
      apply Nat.le_of_not_lt
      intro hlt
      have := h 1 1 (p + 1) ⟨by omega_dec, by omega_dec, by omega_dec⟩ (by unfold Q; rw [sq_succ c p]; omega_dec)
      omega_dec
  · intro h m' n' p' hs' hlt
    obtain ⟨hX, hY, hZ⟩ := h
    unfold CondX at hX
    unfold CondY at hY
    unfold CondZ at hZ
    obtain ⟨h1, h2, h3⟩ := hs'
    unfold Q at hlt
    have e1 := one_le_sq d h1
    have e2 := one_le_sq b h2
    have e3 := one_le_sq c h3
    refine ⟨?_, ?_, ?_⟩
    · apply Nat.le_of_not_lt
      intro hgt
      have f := sq_mono d (show m + 1 ≤ m' by omega_dec)
      rw [sq_succ] at f
      omega_dec
    · apply Nat.le_of_not_lt
      intro hgt
      have f := sq_mono b (show n + 1 ≤ n' by omega_dec)
      rw [sq_succ] at f
      omega_dec
    · apply Nat.le_of_not_lt
      intro hgt
      have f := sq_mono c (show p + 1 ≤ p' by omega_dec)
      rw [sq_succ] at f
      omega_dec

/-- Inside the box every other state has a strictly smaller eigenvalue. Together with `Below`
this gives `#{Q < L} = m n p - 1`, so a closed product state has index `k = m n p`, which is
the number of nodal domains of the product eigenfunction. -/
theorem box_lt {b c d m n p m' n' p' : Nat} (ho : Ordered b c d)
    (hle : m' ≤ m ∧ n' ≤ n ∧ p' ≤ p) (hne : ¬ (m' = m ∧ n' = n ∧ p' = p)) :
    Q b c d m' n' p' < Q b c d m n p := by
  obtain ⟨hd, hdb, hbc⟩ := ho
  obtain ⟨hm, hn, hp⟩ := hle
  simp only [Decidable.not_and_iff_not_or_not] at hne
  have a1 := sq_mono d hm
  have a2 := sq_mono b hn
  have a3 := sq_mono c hp
  unfold Q
  by_cases h1 : m' < m
  · have f := sq_mono d (show m' + 1 ≤ m by omega_dec)
    rw [sq_succ] at f
    omega_dec
  · by_cases h2 : n' < n
    · have f := sq_mono b (show n' + 1 ≤ n by omega_dec)
      rw [sq_succ] at f
      omega_dec
    · have h3 : p' < p := by omega_dec
      have f := sq_mono c (show p' + 1 ≤ p by omega_dec)
      rw [sq_succ] at f
      omega_dec

end CourantBoxes
