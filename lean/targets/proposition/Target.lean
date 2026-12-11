import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : Fin 2 → ℝ → E ≃ₗᵢ[ℂ] E) (bath : E)
    (V : Matrix.unitaryGroup (Fin 2) ℂ) (p t₀ : ℝ),
    (∀ (j : Fin 2) (v : E), U j 0 v = v) →
    (∀ (j : Fin 2) (s t : ℝ) (v : E), U j (s + t) v = U j s (U j t v)) →
    (∀ (j : Fin 2) (v : E), Continuous (fun t : ℝ => U j t v)) →
    ‖bath‖ = 1 → 0 ≤ p → p ≤ 1 → p ≠ 1 / 2 →
    let weight (j : Fin 2) : ℝ := if j = 0 then p else 1 - p
    let oneTime (x : Fin 2) : ℝ :=
      ∑ j : Fin 2, weight j * Complex.normSq (V.val j x)
    let twoTime (y : Fin 2) (t₂ : ℝ) (x : Fin 2) (t₁ : ℝ) : ℝ :=
      ∑ j : Fin 2, weight j * Complex.normSq (V.val j x) *
        ‖∑ k : Fin 2, (star (V.val k y) * V.val k x) •
          (U k (t₂ - t₁) (U j (t₁ - t₀) bath))‖ ^ 2
    (∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ →
      (∑ x : Fin 2, oneTime x) = 1 ∧
      (∀ y : Fin 2, (∑ x : Fin 2, twoTime y t₂ x t₁) = oneTime y) ∧
      (∀ x : Fin 2, (∑ y : Fin 2, twoTime y t₂ x t₁) = oneTime x)) →
    (∃ (t₁ t₂ s₁ s₂ : ℝ) (x y : Fin 2),
      t₀ ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₀ ≤ s₁ ∧ s₁ ≤ s₂ ∧
      twoTime y t₂ x t₁ ≠ twoTime y s₂ x s₁) →
    ∀ j x : Fin 2, Complex.normSq (V.val j x) = 1 / 2
