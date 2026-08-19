import MIL.Common
import Mathlib.Data.Real.Basic

namespace C03S03

section
variable (a b : ℝ)

example (h : a < b) : ¬b < a := by
  intro h'
  have : a < a := lt_trans h h'
  apply lt_irrefl a this

def FnUb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, f x ≤ a

def FnLb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, a ≤ f x

def FnHasUb (f : ℝ → ℝ) :=
  ∃ a, FnUb f a

def FnHasLb (f : ℝ → ℝ) :=
  ∃ a, FnLb f a

variable (f : ℝ → ℝ)

example (h : ∀ a, ∃ x, f x > a) : ¬FnHasUb f := by
  intro fnub
  rcases fnub with ⟨a, fnuba⟩
  rcases h a with ⟨x, hx⟩
  have : f x ≤ a := fnuba x
  linarith

example (h : ∀ a, ∃ x, f x < a) : ¬FnHasLb f := by
  intro fnlb
  rcases fnlb with ⟨u, propᵤ⟩
  rcases h u with ⟨v, hᵥ⟩
  have j : u ≤ f v := propᵤ v
  linarith

example : ¬FnHasUb fun x ↦ x := by
  intro h
  rcases h with ⟨a, propₐ⟩
  have g : (a + 1) ≤ a := propₐ (a + 1)
  linarith

#check (not_le_of_gt : a > b → ¬a ≤ b)
#check (not_lt_of_ge : a ≥ b → ¬a < b)
#check (lt_of_not_ge : ¬a ≥ b → a < b)
#check (le_of_not_gt : ¬a > b → a ≤ b)

example (h : Monotone f) (h' : f a < f b) : a < b := by
  apply lt_of_not_ge
  intro g
  have j : f b ≤ f a := h g
  linarith

example (h : a ≤ b) (h' : f b < f a) : ¬Monotone f := by
  intro p
  have u : f a ≤ f b := p h
  linarith

example : ¬∀ {f : ℝ → ℝ}, Monotone f → ∀ {a b}, f a ≤ f b → a ≤ b := by
  intro h
  let f := fun x : ℝ ↦ (0 : ℝ)
  have monof : Monotone f := by
    intro a b p
    have k1 : f a = 0 := rfl
    have k2 : f b = 0 := rfl
    norm_num
  have h' : f 1 ≤ f 0 := le_refl _
  have k : (1 : ℝ) ≤ 0 := h monof h'
  linarith

example (x : ℝ) (h : ∀ ε > 0, x < ε) : x ≤ 0 := by
  apply le_of_not_gt
  intro k
  have p : x < x := h x k
  linarith
end

section
variable {α : Type*} (P : α → Prop) (Q : Prop)

example (h : ¬∃ x, P x) : ∀ x, ¬P x := by
  intro x p
  have k : ∃ u, P u := by use x
  exact h k

example (h : ∀ x, ¬P x) : ¬∃ x, P x := by
  intro k
  rcases k with ⟨x, px⟩
  have h': ¬ P x := h x
  exact h' px

-- My proof; the following is the book's.
example (h : ¬∀ x, P x) : ∃ x, ¬P x := by
  by_contra h'
  apply h
  intro x
  show P x
  by_contra h''
  have k : False := by apply h' ⟨x, h''⟩
  exact k

example (h : ∃ x, ¬P x) : ¬∀ x, P x := by
  intro p
  rcases h with ⟨x, px⟩
  have k : P x := p x
  exact px k

example (h : ¬∀ x, P x) : ∃ x, ¬P x := by
  by_contra h'
  apply h
  intro x
  show P x
  by_contra h''
  exact h' ⟨x, h''⟩

example (h : ¬¬Q) : Q := by
  by_contra k
  exact h k

example (h : Q) : ¬¬Q := by
  intro j
  apply j
  exact h
end

section
variable (f : ℝ → ℝ)

example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  intro a
  by_contra p
  apply h
  use a
  intro x
  apply le_of_not_gt
  intro k
  apply p ⟨x, k⟩

-- One more for the road
example (h : ¬FnHasLb f) : ∀ a, ∃ x, a > f x := by
  intro a
  by_contra p
  apply h
  use a
  intro x
  apply le_of_not_gt
  intro k
  apply p ⟨x, k⟩


example (h : ¬∀ a, ∃ x, f x > a) : FnHasUb f := by
  push_neg at h
  exact h

example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  dsimp only [FnHasUb, FnUb] at h
  push_neg at h
  exact h

example (h : ¬Monotone f) : ∃ x y, x ≤ y ∧ f y < f x := by
  dsimp only [Monotone] at h
  push_neg at h
  exact h

example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  contrapose! h
  exact h

example (x : ℝ) (h : ∀ ε > 0, x ≤ ε) : x ≤ 0 := by
  contrapose! h
  use x / 2
  constructor <;> linarith

end

section
variable (a : ℕ)

example (h : 0 < 0) : a > 37 := by
  exfalso
  apply lt_irrefl 0 h

example (h : 0 < 0) : a > 37 :=
  absurd h (lt_irrefl 0)

example (h : 0 < 0) : a > 37 := by
  have h' : ¬0 < 0 := lt_irrefl 0
  contradiction

example (h : 0 < 0) : a > 37 := by
  linarith

end
