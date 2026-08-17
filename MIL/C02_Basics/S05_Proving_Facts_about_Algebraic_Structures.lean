import MIL.Common
import Mathlib.Topology.MetricSpace.Basic

section
variable {α : Type*} [PartialOrder α]
variable (x y z : α)

#check x ≤ y
#check (le_refl x : x ≤ x)
#check (le_trans : x ≤ y → y ≤ z → x ≤ z)
#check (le_antisymm : x ≤ y → y ≤ x → x = y)


#check x < y
#check (lt_irrefl x : ¬ (x < x))
#check (lt_trans : x < y → y < z → x < z)
#check (lt_of_le_of_lt : x ≤ y → y < z → x < z)
#check (lt_of_lt_of_le : x < y → y ≤ z → x < z)

example : x < y ↔ x ≤ y ∧ x ≠ y :=
  lt_iff_le_and_ne

end

section
variable {α : Type*} [Lattice α]
variable (x y z : α)

#check x ⊓ y
#check (inf_le_left : x ⊓ y ≤ x)
#check (inf_le_right : x ⊓ y ≤ y)
#check (le_inf : z ≤ x → z ≤ y → z ≤ x ⊓ y)
#check x ⊔ y
#check (le_sup_left : x ≤ x ⊔ y)
#check (le_sup_right : y ≤ x ⊔ y)
#check (sup_le : x ≤ z → y ≤ z → x ⊔ y ≤ z)

example : x ⊓ y = y ⊓ x := by
  apply le_antisymm
  repeat
  · apply le_inf
    · exact inf_le_right
    · exact inf_le_left

example : x ⊓ y ⊓ z = x ⊓ (y ⊓ z) := by
  apply le_antisymm
  · show x ⊓ y ⊓ z ≤ x ⊓ (y ⊓ z)
    apply le_inf
    · apply le_trans
      · apply inf_le_left
      · apply inf_le_left
    · apply le_inf
      · apply le_trans
        · apply inf_le_left
        · apply inf_le_right
      · apply inf_le_right
  · show x ⊓ (y ⊓ z) ≤ x ⊓ y ⊓ z
    have h₁ : x ⊓ (y ⊓ z) ≤ x := by exact inf_le_left
    have h₂ : x ⊓ (y ⊓ z) ≤ y :=
    calc
      x ⊓ (y ⊓ z) ≤ (y ⊓ z) := by exact inf_le_right
      _ ≤ y := by exact inf_le_left
    have h₃ : x ⊓ (y ⊓ z) ≤ z :=
    calc
      x ⊓ (y ⊓ z) ≤ (y ⊓ z) := by exact inf_le_right
      _ ≤ z := by exact inf_le_right
    have h₄ : x ⊓ (y ⊓ z) ≤ (x ⊓ y) := by
      apply le_inf h₁ h₂


    exact le_inf h₄ h₃

example : x ⊔ y = y ⊔ x := by
  apply ge_antisymm
  repeat
  · apply sup_le
    · exact le_sup_right
    · exact le_sup_left

example : x ⊔ y ⊔ z = x ⊔ (y ⊔ z) := by
  have h₁ : x ≤ x ⊔ (y ⊔ z) := by apply le_sup_left
  have h₂ : y ≤ x ⊔ (y ⊔ z) :=
      calc
        y ≤ y ⊔ z := by apply le_sup_left
        y ⊔ z ≤ x ⊔ (y ⊔ z) := by apply le_sup_right
  have h₃ : x ⊔ y ≤ x ⊔ (y ⊔ z) := by apply sup_le h₁ h₂
  have h₄ : z ≤ x ⊔ (y ⊔ z) :=
    calc
      z ≤ y ⊔ z := by apply le_sup_right
      y ⊔ z ≤ x ⊔ (y ⊔ z) := by apply le_sup_right

  have h₅₁ : x ≤ x ⊔ y ⊔ z :=
    calc
      x ≤ x ⊔ y := by apply le_sup_left
      _ ≤ x ⊔ y ⊔ z := by apply le_sup_left
  have h₅₂ : y ≤ x ⊔ y ⊔ z :=
    calc
      y ≤ x ⊔ y := by apply le_sup_right
      _ ≤ x ⊔ y ⊔ z := by apply le_sup_left
  have h₅₃ : z ≤ x ⊔ y ⊔ z := by apply le_sup_right
  have h₆ : y ⊔ z ≤ x ⊔ y ⊔ z := by apply sup_le h₅₂ h₅₃
  apply ge_antisymm
  . show x ⊔ (y ⊔ z) ≤ x ⊔ y ⊔ z
    apply sup_le h₅₁ h₆
  . show x ⊔ y ⊔ z ≤ x ⊔ (y ⊔ z)
    apply sup_le h₃ h₄

theorem absorb1 : x ⊓ (x ⊔ y) = x := by
  apply le_antisymm
  · show x ⊓ (x ⊔ y) ≤ x
    apply inf_le_left
  · show x ≤ x ⊓ (x ⊔ y)
    have h₁ : x ≤ x := by apply le_refl
    have h₂ : x ≤ x ⊔ y := by apply le_sup_left
    apply le_inf h₁ h₂

theorem absorb2 : x ⊔ x ⊓ y = x := by
  apply ge_antisymm
  · show x ≤ x ⊔ x ⊓ y
    apply le_sup_left
  · show x ⊔ x ⊓ y ≤ x
    have h₁ : x ⊓ y ≤ x := by apply inf_le_left
    have h₂ : x ≤ x := by apply le_refl
    apply sup_le h₂ h₁
end

section
variable {α : Type*} [DistribLattice α]
variable (x y z : α)

#check (inf_sup_left x y z : x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z)
#check (inf_sup_right x y z : (x ⊔ y) ⊓ z = x ⊓ z ⊔ y ⊓ z)
#check (sup_inf_left x y z : x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z))
#check (sup_inf_right x y z : x ⊓ y ⊔ z = (x ⊔ z) ⊓ (y ⊔ z))
end

section
variable {α : Type*} [Lattice α]
variable (a b c : α)

example (h : ∀ x y z : α, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) : a ⊔ b ⊓ c = (a ⊔ b) ⊓ (a ⊔ c) := by
  rw [h (a ⊔ b), inf_comm (a ⊔ b), absorb1, inf_comm (a ⊔ b), h, ← sup_assoc, inf_comm c a, absorb2, inf_comm]

example (h : ∀ x y z : α, x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z)) : a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c := by
  rw [h (a ⊓ b), sup_comm (a ⊓ b), absorb2, sup_comm (a ⊓ b), h, sup_comm c a, ← inf_assoc, absorb1, sup_comm]
end

section
variable {R : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
variable (a b c : R)

#check (add_le_add_right : a ≤ b → ∀ c, c + a ≤ c + b)
#check (mul_pos : 0 < a → 0 < b → 0 < a * b)

#check (mul_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a * b)

theorem first (h : a ≤ b) : 0 ≤ b - a := by
  rw [← add_neg_cancel a, sub_eq_add_neg, add_comm, add_comm b]
  apply add_le_add_right
  exact h

theorem second (h: 0 ≤ b - a) : a ≤ b := by
  rw [←  add_zero a, ← sub_add_cancel b a, add_comm (b - a)]
  apply add_le_add_right
  exact h

#check mul_nonneg

example (h : a ≤ b) (h' : 0 ≤ c) : a * c ≤ b * c := by
  apply first at h
  have h₁ : 0 ≤ (b - a) * c := mul_nonneg h h'
  rw [sub_mul] at h₁
  apply second at h₁
  exact h₁
end

section
variable {X : Type*} [MetricSpace X]
variable (x y z : X)

#check (dist_self x : dist x x = 0)
#check (dist_comm x y : dist x y = dist y x)
#check (dist_triangle x y z : dist x z ≤ dist x y + dist y z)

example (x y : X) : 0 ≤ dist x y := by
  have h : dist x x ≤ dist x y + dist y x := by apply dist_triangle x y x
  rw [dist_self, dist_comm y x, ← two_mul] at h
  linarith
end
