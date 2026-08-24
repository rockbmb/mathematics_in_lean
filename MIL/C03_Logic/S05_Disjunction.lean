import MIL.Common
import Mathlib.Data.Real.Basic

namespace C03S05

section

variable {x y : ℝ}

example (h : y > x ^ 2) : y > 0 ∨ y < -1 := by
  left
  linarith [pow_two_nonneg x]

example (h : -y > x ^ 2 + 1) : y > 0 ∨ y < -1 := by
  right
  linarith [pow_two_nonneg x]

example (h : y > 0) : y > 0 ∨ y < -1 :=
  Or.inl h

example (h : y < -1) : y > 0 ∨ y < -1 :=
  Or.inr h

example : x < |y| → x < y ∨ x < -y := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h]
    intro h; left; exact h
  · rw [abs_of_neg h]
    intro h; right; exact h

-- Testing
example : x < |y| → x < y ∨ x < -y := by
  rcases le_or_gt 0 y with h₁ | h₂
  · rw [abs_of_nonneg h₁]
    intro h₁; left; exact h₁
  · rw [abs_of_neg h₂]
    intro h₂; right; exact h₂

example : x < |y| → x < y ∨ x < -y := by
  cases le_or_gt 0 y
  case inl h =>
    rw [abs_of_nonneg h]
    intro h; left; exact h
  case inr h =>
    rw [abs_of_neg h]
    intro h; right; exact h

example : x < |y| → x < y ∨ x < -y := by
  cases le_or_gt 0 y
  next h =>
    rw [abs_of_nonneg h]
    intro h; left; exact h
  next h =>
    rw [abs_of_neg h]
    intro h; right; exact h

example : x < |y| → x < y ∨ x < -y := by
  match le_or_gt 0 y with
    | Or.inl h =>
      rw [abs_of_nonneg h]
      intro h; left; exact h
    | Or.inr h =>
      rw [abs_of_neg h]
      intro h; right; exact h

namespace MyAbs

#check abs_of_nonneg
#check abs_of_neg

theorem le_abs_self (x : ℝ) : x ≤ |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    linarith

theorem neg_le_abs_self (x : ℝ) : -x ≤ |x| := by
  rcases le_or_gt 0 x with h₁ | h₂
  · rw [abs_of_nonneg h₁]
    linarith
  · rw [abs_of_neg h₂]

#check add_le_add
#check neg_le_abs_self

theorem abs_add_le (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  rcases le_or_gt 0 (x + y) with h₁ | h₂
  · rw [abs_of_nonneg h₁]
    have j : x ≤ |x| := by apply le_abs_self
    have k : y ≤ |y| := by apply le_abs_self
    linarith
  · rw [abs_of_neg h₂]
    have j : -x ≤ |x| := by apply neg_le_abs_self
    have k : -y ≤ |y| := by apply neg_le_abs_self
    linarith

#check le_abs
#check lt_of_le_of_lt

theorem lt_abs : x < |y| ↔ x < y ∨ x < -y := by
  constructor
  · intro h
    rcases le_or_gt 0 y with h₁ | h₂
    · have i : |y| = y := by apply abs_of_nonneg h₁
      rw [i] at h
      left
      exact h
    · have i : |y| = -y := by apply abs_of_neg h₂
      rw [i] at h
      exact Or.inr h
  · intro h
    cases h
    case inr h₂ =>
      have : -y ≤ |y| := by apply neg_le_abs_self
      linarith
    case inl h₁ =>
      have : y ≤ |y| := by apply le_abs_self
      linarith

theorem abs_lt : |x| < y ↔ -y < x ∧ x < y := by
  constructor
  · show |x| < y → -y < x ∧ x < y
    intro k
    have m : x ≤ |x| := by apply le_abs_self
    have n : x < y := by apply lt_of_le_of_lt m k

    have o : -x ≤ |x| := by apply neg_le_abs_self
    have a : -x < y := by
      apply lt_of_le_of_lt o k
    have p : x > -y := by apply neg_lt_of_neg_lt a
    exact ⟨p, n⟩
  · show -y < x ∧ x < y → |x| < y
    rintro k
    have ⟨k₁, k₂⟩ := k
    rcases le_or_gt 0 x with h₁ | h₂
    · rw [abs_of_nonneg h₁]
      exact k₂
    · rw [abs_of_neg h₂]
      apply neg_lt_of_neg_lt
      exact k₁

end MyAbs

end

example {x : ℝ} (h : x ≠ 0) : x < 0 ∨ x > 0 := by
  rcases lt_trichotomy x 0 with xlt | xeq | xgt
  · left
    exact xlt
  · contradiction
  · right; exact xgt

example {m n k : ℕ} (h : m ∣ n ∨ m ∣ k) : m ∣ n * k := by
  rcases h with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [mul_assoc]
    apply dvd_mul_right
  · rw [mul_comm, mul_assoc]
    apply dvd_mul_right

example {z : ℝ} (h : ∃ x y, z = x ^ 2 + y ^ 2 ∨ z = x ^ 2 + y ^ 2 + 1) : z ≥ 0 := by
  rcases h with ⟨x, y, h₁ | h₂⟩
  all_goals have k : x ^ 2 ≥ 0 ∧ y ^2 ≥ 0 := by constructor <;> apply pow_two_nonneg
  case inr
  · linarith
  case inl
  · linarith

#check eq_zero_or_eq_zero_of_mul_eq_zero
#check add_eq_zero_iff_eq_neg

example {x : ℝ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  rw [← sub_eq_zero] at h
  have i : x ^ 2 - 1 = (x + 1) * (x - 1) := by ring
  rw [i] at h
  apply eq_zero_or_eq_zero_of_mul_eq_zero at h
  rw [sub_eq_zero, add_eq_zero_iff_eq_neg, or_comm] at h
  exact h

example {x y : ℝ} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  rw [← sub_eq_zero] at h
  have i : x ^ 2 - y ^ 2 = (x + y) * (x - y) := by ring
  rw [i] at h
  apply eq_zero_or_eq_zero_of_mul_eq_zero at h
  rw [sub_eq_zero, add_eq_zero_iff_eq_neg, or_comm] at h
  exact h

section
variable {R : Type*} [CommRing R] [IsDomain R]
variable (x y : R)

example (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  rw [← sub_eq_zero] at h
  have i : x ^ 2 - 1 = (x + 1) * (x - 1) := by ring
  rw [i] at h
  apply eq_zero_or_eq_zero_of_mul_eq_zero at h
  rw [sub_eq_zero, add_eq_zero_iff_eq_neg, or_comm] at h
  exact h

example (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  rw [← sub_eq_zero] at h
  have i : x ^ 2 - y ^ 2 = (x + y) * (x - y) := by ring
  rw [i] at h
  apply eq_zero_or_eq_zero_of_mul_eq_zero at h
  rw [sub_eq_zero, add_eq_zero_iff_eq_neg, or_comm] at h
  exact h
end

example (P : Prop) : ¬¬P → P := by
  intro h
  cases em P
  · assumption
  · contradiction

example (P : Prop) : ¬¬P → P := by
  intro h
  by_cases h' : P
  · assumption
  contradiction

example (P Q : Prop) : P → Q ↔ ¬P ∨ Q := by
  constructor
  · intro k
    by_cases h : P
    · apply k at h
      right
      exact h
    · left
      exact h
  · intro k p
    rcases k with h₁ | h₂
    · contradiction
    · exact h₂
