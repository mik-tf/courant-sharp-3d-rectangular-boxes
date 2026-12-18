/-!
# Boxes, eigenvalues and the closed product criterion

The Dirichlet box `[0,1] x [0,b] x [0,c]` has eigenvalues `pi^2 (m^2 + B n^2 + C p^2)` with
`B = 1/b^2` and `C = 1/c^2`, after ordering the sides so that `1 <= B <= C`.

Every rational pair `(B, C)` is written over a common denominator as `B = b / d` and
`C = c / d` with natural numbers `b`, `c`, `d` (here `b` and `c` are numerators, not the side
lengths). The ordering `1 <= B <= C` becomes `0 < d`, `d <= b`, `b <= c`, and the scaled eigenvalue
`d (m^2 + B n^2 + C p^2)` is the natural number `Q b c d m n p` below. Every statement is
homogeneous in `(b, c, d)`, so nothing depends on the choice of denominator.
-/

namespace CourantBoxes

/-- The ordering `1 <= B <= C` for `B = b/d`, `C = c/d`. -/
def Ordered (b c d : Nat) : Prop := 0 < d ∧ d ≤ b ∧ b ≤ c

/-- The scaled eigenvalue `d (m^2 + B n^2 + C p^2)` of the state `(m, n, p)`. -/
def Q (b c d m n p : Nat) : Nat := d * (m * m) + b * (n * n) + c * (p * p)

/-- A state has all three quantum numbers at least `1`. -/
def IsState (m n p : Nat) : Prop := 1 ≤ m ∧ 1 ≤ n ∧ 1 ≤ p

/-- The closed product criterion: no state outside the box `{m' <= m, n' <= n, p' <= p}`
has a strictly smaller eigenvalue. -/
def Below (b c d m n p : Nat) : Prop :=
  ∀ m' n' p', IsState m' n' p' → Q b c d m' n' p' < Q b c d m n p →
    m' ≤ m ∧ n' ≤ n ∧ p' ≤ p

/-- Condition (X): `2m + 1 >= B (n^2 - 1) + C (p^2 - 1)`, without subtraction. -/
def CondX (b c d m n p : Nat) : Prop := b * (n * n) + c * (p * p) ≤ 2 * (d * m) + d + b + c

/-- Condition (Y): `B (2n + 1) >= (m^2 - 1) + C (p^2 - 1)`, without subtraction. -/
def CondY (b c d m n p : Nat) : Prop := d * (m * m) + c * (p * p) ≤ 2 * (b * n) + b + d + c

/-- Condition (Z): `C (2p + 1) >= (m^2 - 1) + B (n^2 - 1)`, without subtraction. -/
def CondZ (b c d m n p : Nat) : Prop := d * (m * m) + b * (n * n) ≤ 2 * (c * p) + c + d + b

/-- The three inequalities of the product lemma. -/
def XYZ (b c d m n p : Nat) : Prop := CondX b c d m n p ∧ CondY b c d m n p ∧ CondZ b c d m n p

/-- The six families of the classification table. -/
def Family (b c d m n p : Nat) : Prop :=
  -- (m,1,1): 3B >= m^2 - 1
  (n = 1 ∧ p = 1 ∧ d * (m * m) ≤ 3 * b + d) ∨
  -- (1,2,1): B = 1
  (m = 1 ∧ n = 2 ∧ p = 1 ∧ b = d) ∨
  -- (2,2,1): B <= 5/3 and C >= 1 + B
  (m = 2 ∧ n = 2 ∧ p = 1 ∧ 3 * b ≤ 5 * d ∧ b + d ≤ c) ∨
  -- (3,2,1): 8/5 <= B <= 7/3 and C >= (8 + 3B)/3
  (m = 3 ∧ n = 2 ∧ p = 1 ∧ 8 * d ≤ 5 * b ∧ 3 * b ≤ 7 * d ∧ 8 * d + 3 * b ≤ 3 * c) ∨
  -- (4,2,1): B = 3 and C >= 8
  (m = 4 ∧ n = 2 ∧ p = 1 ∧ b = 3 * d ∧ 8 * d ≤ c) ∨
  -- (1,1,2): B = C = 1, the cube
  (m = 1 ∧ n = 1 ∧ p = 2 ∧ b = d ∧ c = d)

/-! ## Arithmetic helpers -/

theorem sq_mono (k : Nat) {x y : Nat} (h : x ≤ y) : k * (x * x) ≤ k * (y * y) :=
  Nat.mul_le_mul_left k (Nat.mul_le_mul h h)

theorem lin_le_sq (k : Nat) {a x : Nat} (h : a ≤ x) : a * (k * x) ≤ k * (x * x) := by
  have h1 := Nat.mul_le_mul_left k (Nat.mul_le_mul_right x h)
  rwa [Nat.mul_left_comm] at h1

theorem lin_mono (k : Nat) {a x : Nat} (h : a ≤ x) : a * k ≤ k * x := by
  have h1 := Nat.mul_le_mul_left k h
  rwa [Nat.mul_comm k a] at h1

theorem one_le_sq (k : Nat) {x : Nat} (h : 1 ≤ x) : k ≤ k * (x * x) := by
  have h1 := sq_mono k h
  rw [Nat.one_mul, Nat.mul_one] at h1
  exact h1

theorem sq_succ (k x : Nat) : k * ((x + 1) * (x + 1)) = k * (x * x) + 2 * (k * x) + k := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.two_mul]
  omega

/-- `omega` run through a decidable contradiction, so that negated conjunctions are split
with `Decidable.not_and_iff_not_or_not` and the proof uses no classical choice. -/
macro "omega_dec" : tactic =>
  `(tactic| (refine Decidable.byContradiction fun hn => ?_
             try simp only [not_or, Decidable.not_and_iff_not_or_not, not_true_eq_false,
               not_false_eq_true, true_or, or_true, false_or, or_false, true_and, and_true,
               false_and, and_false] at hn
             all_goals omega))

end CourantBoxes
