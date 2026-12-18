import CourantBoxes.Certificates

/-!
# The classification

Under the certificate hypotheses, an eigenvalue of the box is Courant-sharp exactly when it
is the eigenvalue of a state in one of the six families.
-/

namespace CourantBoxes

/-- A Courant-sharp eigenvalue carries a closed product state, in every region. -/
theorem below_of_cs {IsCS : Nat → Nat → Nat → Nat → Prop} (H : Certificates IsCS)
    {b c d L : Nat} (ho : Ordered b c d) (h : IsCS b c d L) :
    ∃ m n p, IsState m n p ∧ Q b c d m n p = L ∧ Below b c d m n p := by
  rcases certified_cover b c d with h1 | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact H.needle ho h1 h
  · exact H.band ho h1 h2 h
  · exact H.slab ho h2 h
  · exact H.box ho h1 h2 h

/-- **Classification of Courant-sharp eigenvalues of 3D boxes.** -/
theorem classification {IsCS : Nat → Nat → Nat → Nat → Prop} (H : Certificates IsCS)
    {b c d L : Nat} (ho : Ordered b c d) :
    IsCS b c d L ↔ ∃ m n p, IsState m n p ∧ Q b c d m n p = L ∧ Family b c d m n p := by
  constructor
  · intro h
    obtain ⟨m, n, p, hs, hq, hb⟩ := below_of_cs H ho h
    exact ⟨m, n, p, hs, hq, (below_iff_family ho hs).1 hb⟩
  · rintro ⟨m, n, p, hs, rfl, hf⟩
    exact H.productSufficient ho hs ((below_iff_family ho hs).2 hf)

/-- Needle classification: for `B > 37` the Courant-sharp eigenvalues are exactly
`m^2 + B + C` with `m^2 <= 3 B + 1`. -/
theorem needle_classification {IsCS : Nat → Nat → Nat → Nat → Prop} (H : Certificates IsCS)
    {b c d L : Nat} (ho : Ordered b c d) (hb : 37 * d < b) :
    IsCS b c d L ↔ ∃ m, 1 ≤ m ∧ d * (m * m) ≤ 3 * b + d ∧ L = d * (m * m) + b + c := by
  rw [classification H ho]
  constructor
  · rintro ⟨m, n, p, hs, rfl, hf⟩
    obtain ⟨rfl, rfl, h⟩ := family_needle ho hf hb
    exact ⟨m, hs.1, h, by unfold Q; omega_dec⟩
  · rintro ⟨m, hm, h, rfl⟩
    exact ⟨m, 1, 1, ⟨hm, by omega_dec, by omega_dec⟩, by unfold Q; omega_dec, Or.inl ⟨rfl, rfl, h⟩⟩

/-- Slab classification: for `C > 66 B` every Courant-sharp eigenfunction space contains a
family state with `p = 1`. -/
theorem slab_classification {IsCS : Nat → Nat → Nat → Nat → Prop} (H : Certificates IsCS)
    {b c d L : Nat} (ho : Ordered b c d) (hc : 66 * b < c) :
    IsCS b c d L ↔ ∃ m n, 1 ≤ m ∧ 1 ≤ n ∧ Q b c d m n 1 = L ∧ Family b c d m n 1 := by
  rw [classification H ho]
  constructor
  · rintro ⟨m, n, p, hs, hq, hf⟩
    have hp := family_slab ho hf hc
    subst hp
    exact ⟨m, n, hs.1, hs.2.1, hq, hf⟩
  · rintro ⟨m, n, hm, hn, hq, hf⟩
    exact ⟨m, n, 1, ⟨hm, hn, by omega_dec⟩, hq, hf⟩

private theorem le_two_of_sq {m : Nat} (h : m * m ≤ 4) : m ≤ 2 := by
  apply Nat.le_of_not_lt
  intro h3
  have := Nat.mul_le_mul h3 h3
  omega_dec

/-- The cube: the Courant-sharp eigenvalues of the unit cube are `3 pi^2` and `6 pi^2`. -/
theorem cube_classification {IsCS : Nat → Nat → Nat → Nat → Prop} (H : Certificates IsCS)
    (L : Nat) : IsCS 1 1 1 L ↔ L = 3 ∨ L = 6 := by
  rw [classification H (b := 1) (c := 1) (d := 1) ⟨by decide, by decide, by decide⟩]
  constructor
  · rintro ⟨m, n, p, hs, rfl, hf⟩
    unfold Family at hf
    rcases hf with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, _, _, h⟩ |
      ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨rfl, rfl, rfl, _⟩
    · rw [Nat.one_mul] at h
      have hm2 : m ≤ 2 := le_two_of_sq (by omega_dec)
      have hcases : m = 1 ∨ m = 2 := by have := hs.1; omega_dec
      rcases hcases with rfl | rfl <;> decide
    · decide
    · omega_dec
    · omega_dec
    · omega_dec
    · decide
  · rintro (rfl | rfl)
    · exact ⟨1, 1, 1, ⟨by decide, by decide, by decide⟩, by decide,
        Or.inl ⟨rfl, rfl, by decide⟩⟩
    · exact ⟨2, 1, 1, ⟨by decide, by decide, by decide⟩, by decide,
        Or.inl ⟨rfl, rfl, by decide⟩⟩

/-- The needle threshold `B_0 = max(3, 36.93007, 37) = 37`, in units of `10^-5`. -/
theorem needle_threshold : max 300000 (max 3693007 3700000) = 3700000 := by decide

/-- Consistency witness: the predicate "is the eigenvalue of a family state" satisfies every
certificate hypothesis, so the hypotheses are jointly satisfiable. It is not a numerical
certificate. -/
def familyCS (b c d L : Nat) : Prop :=
  ∃ m n p, IsState m n p ∧ Q b c d m n p = L ∧ Family b c d m n p

private theorem familyCS_below {b c d L : Nat} (ho : Ordered b c d) (h : familyCS b c d L) :
    ∃ m n p, IsState m n p ∧ Q b c d m n p = L ∧ Below b c d m n p := by
  obtain ⟨m, n, p, hs, hq, hf⟩ := h
  exact ⟨m, n, p, hs, hq, (below_iff_family ho hs).2 hf⟩

theorem consistency : Certificates familyCS where
  productSufficient ho hs hb := ⟨_, _, _, hs, rfl, (below_iff_family ho hs).1 hb⟩
  needle ho _ h := familyCS_below ho h
  band ho _ _ h := familyCS_below ho h
  slab ho _ h := familyCS_below ho h
  box ho _ _ h := familyCS_below ho h

end CourantBoxes
