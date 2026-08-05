import MIL.Common
import Mathlib.Data.Real.Basic

namespace C02S04

section
variable (a b c d : ℝ)

#check (min_le_left a b : min a b ≤ a)
-- wrong
--#check (max_ge_left a b : max a b ≥ a)
-- wrong
--#check (left_le_max a b : a ≤ max a b)
#check (le_max_left a b : a ≤ max a b)
#check (min_le_right a b : min a b ≤ b)
#check (le_max_right a b : max a b ≥ b)
#check (le_min : c ≤ a → c ≤ b → c ≤ min a b)
-- wrong
--#check (ge_max : c ≥ a → c ≥ b → c ≥ max a b)
#check (max_le : a ≤ c → b ≤ c → max a b ≤ c)


example : min a b = min b a := by
  apply le_antisymm
  · show min a b ≤ min b a
    apply le_min
    · apply min_le_right
    apply min_le_left
  · show min b a ≤ min a b
    apply le_min
    · apply min_le_right
    apply min_le_left

example : min a b = min b a := by
  have h : ∀ x y : ℝ, min x y ≤ min y x := by
    intro x y
    apply le_min
    apply min_le_right
    apply min_le_left
  apply le_antisymm
  apply h
  apply h

example : min a b = min b a := by
  apply le_antisymm
  repeat
    apply le_min
    apply min_le_right
    apply min_le_left

example : max a b = max b a := by
  apply le_antisymm
  · show max a b ≤ max b a
    apply max_le
    · apply le_max_right
    apply le_max_left
  · show max b a ≤ max a b
    apply max_le
    · apply le_max_right
    apply le_max_left

example : min (min a b) c = min a (min b c) := by
  apply le_antisymm
  · show min (min a b) c ≤ min a (min b c)
    apply le_min
    · show min (min a b) c ≤ a
      apply le_trans
      . apply min_le_left
      . apply min_le_left
    · apply le_min
      · apply le_trans
        · apply min_le_left
        · apply min_le_right
      · apply min_le_right
  · show min (min a b) c ≥ min a (min b c)
    -- Using show can also turn ≤ into ≥
    --show min a (min b c) ≤ min (min a b) c
    rw [ge_iff_le]
    apply le_min
    · apply le_min
      · apply min_le_left
      · apply le_trans
        · apply min_le_right
        · apply min_le_left
    · apply le_trans
      · apply min_le_right
      · apply min_le_right

#check add_neg_cancel_right
#check add_le_add_left
#check sub_eq_add_neg

theorem aux : min a b + c ≤ min (a + c) (b + c) := by
  sorry

example : min a b + c = min (a + c) (b + c) := by
  apply le_antisymm
  · apply aux
  · show min (a + c) (b + c) ≤ min a b + c
    have h : min (a + c) (b + c) = min (a + c) (b + c) - c + c := by
      rw [sub_add_cancel]
    rw [h]
    apply add_le_add_left
    rw [sub_eq_add_neg]
    apply le_trans
    apply aux
    rw [add_neg_cancel_right, add_neg_cancel_right]


#check (abs_add_le : ∀ a b : ℝ, |a + b| ≤ |a| + |b|)
#check sub_le_sub_right

example : |a| - |b| ≤ |a - b| := by
  calc
    |a| - |b| = |a - b + b| - |b| := by rw [sub_add_cancel]
    _ ≤ |a - b| + |b| - |b| := by
      apply sub_le_sub_right
      apply abs_add_le
    _ = |a - b| := by
      apply add_sub_cancel_right
end

section
variable (w x y z : ℕ)

example (h₀ : x ∣ y) (h₁ : y ∣ z) : x ∣ z :=
  dvd_trans h₀ h₁

example : x ∣ y * x * z := by
  apply dvd_mul_of_dvd_left
  apply dvd_mul_left

example : x ∣ x ^ 2 := by
  apply dvd_mul_left

#check dvd_add
#check dvd_pow
#check dvd_mul_right
#check dvd_mul_left

example (h : x ∣ w) : x ∣ y * (x * z) + x ^ 2 + w ^ 2 := by
  have h₁ : x ∣ y * (x * z) := by
    apply dvd_mul_of_dvd_right
    apply dvd_mul_right
  have h₂ : x ∣ (x ^ 2) := by
    apply dvd_pow
    apply dvd_rfl
    norm_num
  have h_pos : 2 ≠ 0 := by norm_num
  have h₃ : x ∣ w ^ 2 := by apply dvd_pow h h_pos
  exact dvd_add (dvd_add h₁ h₂) h₃
end

section
variable (m n : ℕ)

#check (Nat.gcd_zero_right n : Nat.gcd n 0 = n)
#check (Nat.gcd_zero_left n : Nat.gcd 0 n = n)
#check (Nat.lcm_zero_right n : Nat.lcm n 0 = 0)
#check (Nat.lcm_zero_left n : Nat.lcm 0 n = 0)

#check gcd_dvd_left
#check gcd_dvd_right
#check dvd_gcd

example : Nat.gcd m n = Nat.gcd n m := by
  have h₁ : Nat.gcd m n ∣ m := by apply gcd_dvd_left
  have h₂ : Nat.gcd m n ∣ n := by apply gcd_dvd_right
  have h₃ : Nat.gcd n m ∣ m := by apply gcd_dvd_right
  have h₄ : Nat.gcd n m ∣ n := by apply gcd_dvd_left
  apply dvd_antisymm
  · show Nat.gcd m n ∣ Nat.gcd n m
    apply dvd_gcd h₂ h₁
  · show Nat.gcd n m ∣ Nat.gcd m n
    apply dvd_gcd h₃ h₄
end
