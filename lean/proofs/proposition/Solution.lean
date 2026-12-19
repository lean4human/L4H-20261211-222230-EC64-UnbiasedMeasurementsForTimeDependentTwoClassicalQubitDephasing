import Mathlib
import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro E _ _ _ U bath V p t₀ hU0 hUadd _ hbath _ _ hpne
  dsimp only
  intro hmarg hnonconst
  -- unitary identities
  have hcol := Matrix.mem_unitaryGroup_iff'.mp V.prop
  have hrow := Matrix.mem_unitaryGroup_iff.mp V.prop
  have hc00 := congrFun (congrFun hcol 0) 0
  have hc11 := congrFun (congrFun hcol 1) 1
  have hc01 := congrFun (congrFun hcol 0) 1
  have hc10 := congrFun (congrFun hcol 1) 0
  have hr00 := congrFun (congrFun hrow 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    RCLike.star_def, Complex.conj_mul', Complex.mul_conj'] at hc00 hc11 hc01 hc10 hr00
  have ha01 : ‖V.val 0 1‖ ^ 2 = 1 - ‖V.val 0 0‖ ^ 2 := by
    have := congrArg Complex.re hr00
    simp only [Complex.add_re, Complex.one_re, ← Complex.ofReal_pow, Complex.ofReal_re] at this
    linarith
  have ha10 : ‖V.val 1 0‖ ^ 2 = 1 - ‖V.val 0 0‖ ^ 2 := by
    have := congrArg Complex.re hc00
    simp only [Complex.add_re, Complex.one_re, ← Complex.ofReal_pow, Complex.ofReal_re] at this
    linarith
  have ha11 : ‖V.val 1 1‖ ^ 2 = ‖V.val 0 0‖ ^ 2 := by
    have := congrArg Complex.re hc11
    simp only [Complex.add_re, Complex.one_re, ← Complex.ofReal_pow, Complex.ofReal_re] at this
    rw [ha01] at this
    linarith
  have hoff1 : star (V.val 1 0) * V.val 1 1 = -(star (V.val 0 0) * V.val 0 1) := by
    simp only [RCLike.star_def]; linear_combination hc01
  have hoff2 : star (V.val 1 1) * V.val 1 0 = -(star (V.val 0 1) * V.val 0 0) := by
    simp only [RCLike.star_def]; linear_combination hc10
  set a := ‖V.val 0 0‖ ^ 2 with hda
  -- norm lemmas
  have hconv : ∀ (b : ℝ) (u₀ u₁ : E), ‖u₀‖ = 1 → ‖u₁‖ = 1 →
      ‖(b : ℂ) • u₀ + ((1 - b : ℝ) : ℂ) • u₁‖ ^ 2 = 1 - b * (1 - b) * ‖u₀ - u₁‖ ^ 2 := by
    intro b u₀ u₁ h0 h1
    have e1 := @norm_add_sq ℂ E _ _ _ ((b : ℂ) • u₀) (((1 - b : ℝ) : ℂ) • u₁)
    have e2 := @norm_sub_sq ℂ E _ _ _ u₀ u₁
    rw [h0, h1] at e2
    rw [e1, e2]
    simp only [inner_smul_left, inner_smul_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      h0, h1, mul_one, Complex.conj_ofReal, one_pow]
    ring_nf
    simp [RCLike.re_to_complex, sq_abs]
    ring
  have hoff : ∀ (c : ℂ) (u₀ u₁ : E),
      ‖c • u₀ + (-c) • u₁‖ ^ 2 = Complex.normSq c * ‖u₀ - u₁‖ ^ 2 := by
    intro c u₀ u₁
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, norm_smul, mul_pow, Complex.normSq_eq_norm_sq]
  have hdiag : ∀ k x : Fin 2, star (V.val k x) * V.val k x = ((Complex.normSq (V.val k x) : ℝ) : ℂ) := by
    intro k x; simp only [RCLike.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  -- unit norms of propagated bath
  have hnorm : ∀ (j k : Fin 2) (t₁ t₂ : ℝ), ‖U k (t₂ - t₁) (U j (t₁ - t₀) bath)‖ = 1 := by
    intro j k t₁ t₂
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hbath]
  -- inner-sum evaluations
  have hI00 : ∀ (j : Fin 2) (t₁ t₂ : ℝ),
      ‖∑ k : Fin 2, (star (V.val k 0) * V.val k 0) • (U k (t₂ - t₁) (U j (t₁ - t₀) bath))‖ ^ 2
      = 1 - a * (1 - a) * ‖U 0 (t₂ - t₁) (U j (t₁ - t₀) bath) - U 1 (t₂ - t₁) (U j (t₁ - t₀) bath)‖ ^ 2 := by
    intro j t₁ t₂
    rw [Fin.sum_univ_two, hdiag 0 0, hdiag 1 0]
    simp only [Complex.normSq_eq_norm_sq, ha10]
    convert hconv a _ _ (hnorm j 0 t₁ t₂) (hnorm j 1 t₁ t₂) using 3
  have hI11 : ∀ (j : Fin 2) (t₁ t₂ : ℝ),
      ‖∑ k : Fin 2, (star (V.val k 1) * V.val k 1) • (U k (t₂ - t₁) (U j (t₁ - t₀) bath))‖ ^ 2
      = 1 - a * (1 - a) * ‖U 0 (t₂ - t₁) (U j (t₁ - t₀) bath) - U 1 (t₂ - t₁) (U j (t₁ - t₀) bath)‖ ^ 2 := by
    intro j t₁ t₂
    rw [Fin.sum_univ_two, hdiag 0 1, hdiag 1 1]
    simp only [Complex.normSq_eq_norm_sq, ha01]
    have hc := hconv (1 - a) (U 0 (t₂ - t₁) (U j (t₁ - t₀) bath)) (U 1 (t₂ - t₁) (U j (t₁ - t₀) bath))
      (hnorm j 0 t₁ t₂) (hnorm j 1 t₁ t₂)
    rw [ha11]
    convert hc using 3 <;> push_cast <;> ring_nf
  have hoffc : Complex.normSq (star (V.val 0 0) * V.val 0 1) = a * (1 - a) := by
    simp only [RCLike.star_def]
    rw [Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ha01]
  have hoffc2 : Complex.normSq (star (V.val 0 1) * V.val 0 0) = a * (1 - a) := by
    simp only [RCLike.star_def]
    rw [Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ha01]; ring_nf; ring
  have hI01 : ∀ (j : Fin 2) (t₁ t₂ : ℝ),
      ‖∑ k : Fin 2, (star (V.val k 0) * V.val k 1) • (U k (t₂ - t₁) (U j (t₁ - t₀) bath))‖ ^ 2
      = a * (1 - a) * ‖U 0 (t₂ - t₁) (U j (t₁ - t₀) bath) - U 1 (t₂ - t₁) (U j (t₁ - t₀) bath)‖ ^ 2 := by
    intro j t₁ t₂
    rw [Fin.sum_univ_two, hoff1, ← hoffc]
    exact hoff _ _ _
  have hI10 : ∀ (j : Fin 2) (t₁ t₂ : ℝ),
      ‖∑ k : Fin 2, (star (V.val k 1) * V.val k 0) • (U k (t₂ - t₁) (U j (t₁ - t₀) bath))‖ ^ 2
      = a * (1 - a) * ‖U 0 (t₂ - t₁) (U j (t₁ - t₀) bath) - U 1 (t₂ - t₁) (U j (t₁ - t₀) bath)‖ ^ 2 := by
    intro j t₁ t₂
    rw [Fin.sum_univ_two, hoff2, ← hoffc2]
    exact hoff _ _ _
  have hT00 : ∀ t₁ t₂ : ℝ, (∑ j : Fin 2, (if j = 0 then p else 1 - p) * Complex.normSq (V.val j 0) *
        ‖∑ k : Fin 2, (star (V.val k 0) * V.val k 0) • (U k (t₂ - t₁) (U j (t₁ - t₀) bath))‖ ^ 2)
      = p * a * (1 - a * (1 - a) * ‖U 0 (t₂ - t₁) (U 0 (t₁ - t₀) bath) - U 1 (t₂ - t₁) (U 0 (t₁ - t₀) bath)‖ ^ 2) + (1 - p) * (1 - a) * (1 - a * (1 - a) * ‖U 0 (t₂ - t₁) (U 1 (t₁ - t₀) bath) - U 1 (t₂ - t₁) (U 1 (t₁ - t₀) bath)‖ ^ 2) := by
    intro t₁ t₂
    rw [Fin.sum_univ_two, hI00 0, hI00 1]
    simp only [Complex.normSq_eq_norm_sq, ha10, Fin.isValue, ↓reduceIte]
    try rw [← hda]
    norm_num
  have hT01 : ∀ t₁ t₂ : ℝ, (∑ j : Fin 2, (if j = 0 then p else 1 - p) * Complex.normSq (V.val j 1) *
        ‖∑ k : Fin 2, (star (V.val k 0) * V.val k 1) • (U k (t₂ - t₁) (U j (t₁ - t₀) bath))‖ ^ 2)
      = p * (1 - a) * (a * (1 - a) * ‖U 0 (t₂ - t₁) (U 0 (t₁ - t₀) bath) - U 1 (t₂ - t₁) (U 0 (t₁ - t₀) bath)‖ ^ 2) + (1 - p) * a * (a * (1 - a) * ‖U 0 (t₂ - t₁) (U 1 (t₁ - t₀) bath) - U 1 (t₂ - t₁) (U 1 (t₁ - t₀) bath)‖ ^ 2) := by
    intro t₁ t₂
    rw [Fin.sum_univ_two, hI01 0, hI01 1]
    simp only [Complex.normSq_eq_norm_sq, ha01, ha11, Fin.isValue, ↓reduceIte]
    norm_num
  have hT10 : ∀ t₁ t₂ : ℝ, (∑ j : Fin 2, (if j = 0 then p else 1 - p) * Complex.normSq (V.val j 0) *
        ‖∑ k : Fin 2, (star (V.val k 1) * V.val k 0) • (U k (t₂ - t₁) (U j (t₁ - t₀) bath))‖ ^ 2)
      = p * a * (a * (1 - a) * ‖U 0 (t₂ - t₁) (U 0 (t₁ - t₀) bath) - U 1 (t₂ - t₁) (U 0 (t₁ - t₀) bath)‖ ^ 2) + (1 - p) * (1 - a) * (a * (1 - a) * ‖U 0 (t₂ - t₁) (U 1 (t₁ - t₀) bath) - U 1 (t₂ - t₁) (U 1 (t₁ - t₀) bath)‖ ^ 2) := by
    intro t₁ t₂
    rw [Fin.sum_univ_two, hI10 0, hI10 1]
    simp only [Complex.normSq_eq_norm_sq, ha10, Fin.isValue, ↓reduceIte]
    try rw [← hda]
    norm_num
  have hT11 : ∀ t₁ t₂ : ℝ, (∑ j : Fin 2, (if j = 0 then p else 1 - p) * Complex.normSq (V.val j 1) *
        ‖∑ k : Fin 2, (star (V.val k 1) * V.val k 1) • (U k (t₂ - t₁) (U j (t₁ - t₀) bath))‖ ^ 2)
      = p * (1 - a) * (1 - a * (1 - a) * ‖U 0 (t₂ - t₁) (U 0 (t₁ - t₀) bath) - U 1 (t₂ - t₁) (U 0 (t₁ - t₀) bath)‖ ^ 2) + (1 - p) * a * (1 - a * (1 - a) * ‖U 0 (t₂ - t₁) (U 1 (t₁ - t₀) bath) - U 1 (t₂ - t₁) (U 1 (t₁ - t₀) bath)‖ ^ 2) := by
    intro t₁ t₂
    rw [Fin.sum_univ_two, hI11 0, hI11 1]
    simp only [Complex.normSq_eq_norm_sq, ha01, ha11, Fin.isValue, ↓reduceIte]
    norm_num
  -- constancy under degeneracy
  have hconst : (a * (1 - a) = 0 ∨ ∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ →
      ‖U 0 (t₂ - t₁) (U 0 (t₁ - t₀) bath) - U 1 (t₂ - t₁) (U 0 (t₁ - t₀) bath)‖ ^ 2 = 0 ∧
      ‖U 0 (t₂ - t₁) (U 1 (t₁ - t₀) bath) - U 1 (t₂ - t₁) (U 1 (t₁ - t₀) bath)‖ ^ 2 = 0) →
      ∀ t₁ t₂ s₁ s₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ → t₀ ≤ s₁ → s₁ ≤ s₂ → ∀ x y : Fin 2,
      (∑ j : Fin 2, (if j = 0 then p else 1 - p) * Complex.normSq (V.val j x) *
        ‖∑ k : Fin 2, (star (V.val k y) * V.val k x) • (U k (t₂ - t₁) (U j (t₁ - t₀) bath))‖ ^ 2) =
      (∑ j : Fin 2, (if j = 0 then p else 1 - p) * Complex.normSq (V.val j x) *
        ‖∑ k : Fin 2, (star (V.val k y) * V.val k x) • (U k (s₂ - s₁) (U j (s₁ - t₀) bath))‖ ^ 2) := by
    intro h t₁ t₂ s₁ s₂ h1 h2 h3 h4 x y
    have e : ∀ u₁ u₂ : ℝ, t₀ ≤ u₁ → u₁ ≤ u₂ →
        (a * (1 - a) * ‖U 0 (u₂ - u₁) (U 0 (u₁ - t₀) bath) - U 1 (u₂ - u₁) (U 0 (u₁ - t₀) bath)‖ ^ 2 = 0) ∧
        (a * (1 - a) * ‖U 0 (u₂ - u₁) (U 1 (u₁ - t₀) bath) - U 1 (u₂ - u₁) (U 1 (u₁ - t₀) bath)‖ ^ 2 = 0) := by
      intro u₁ u₂ hu1 hu2
      rcases h with h | h
      · rw [h]; simp
      · rw [(h u₁ u₂ hu1 hu2).1, (h u₁ u₂ hu1 hu2).2]; simp
    obtain ⟨e1, e2⟩ := e t₁ t₂ h1 h2
    obtain ⟨e3, e4⟩ := e s₁ s₂ h3 h4
    fin_cases x <;> fin_cases y
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [hT00, hT00]; linear_combination (-(p * a)) * e1 + (-((1 - p) * (1 - a))) * e2 + (p * a) * e3 + ((1 - p) * (1 - a)) * e4
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      rw [hT10, hT10]; linear_combination (p * a) * e1 + ((1 - p) * (1 - a)) * e2 + (-(p * a)) * e3 + (-((1 - p) * (1 - a))) * e4
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue]
      rw [hT01, hT01]; linear_combination (p * (1 - a)) * e1 + ((1 - p) * a) * e2 + (-(p * (1 - a))) * e3 + (-((1 - p) * a)) * e4
    · simp only [Fin.mk_one, Fin.isValue]
      rw [hT11, hT11]; linear_combination (-(p * (1 - a))) * e1 + (-((1 - p) * a)) * e2 + (p * (1 - a)) * e3 + ((1 - p) * a) * e4
  -- marginal identity at t₁ = t₀
  have hkey : ∀ Δ : ℝ, 0 ≤ Δ →
      a * (1 - a) * (1 - 2 * a) * (2 * p - 1) * ‖U 0 Δ bath - U 1 Δ bath‖ ^ 2 = 0 := by
    intro Δ hΔ
    have hm := (hmarg t₀ (t₀ + Δ) le_rfl (by linarith)).2.1 0
    simp only [sub_self, hU0] at hm
    rw [Fin.sum_univ_two (f := fun x => ∑ j : Fin 2, _ * _ * _)] at hm
    have e0 := hT00 t₀ (t₀ + Δ)
    have e1 := hT01 t₀ (t₀ + Δ)
    have e0' : (∑ j : Fin 2, (if j = 0 then p else 1 - p) * Complex.normSq (V.val j 0) *
        ‖∑ k : Fin 2, (star (V.val k 0) * V.val k 0) • (U k (t₀ + Δ - t₀) bath)‖ ^ 2)
        = p * a * (1 - a * (1 - a) * ‖U 0 Δ bath - U 1 Δ bath‖ ^ 2) +
          (1 - p) * (1 - a) * (1 - a * (1 - a) * ‖U 0 Δ bath - U 1 Δ bath‖ ^ 2) := by
      simp only [sub_self, hU0] at e0
      rw [e0]; simp only [add_sub_cancel_left]
    have e1' : (∑ j : Fin 2, (if j = 0 then p else 1 - p) * Complex.normSq (V.val j 1) *
        ‖∑ k : Fin 2, (star (V.val k 0) * V.val k 1) • (U k (t₀ + Δ - t₀) bath)‖ ^ 2)
        = p * (1 - a) * (a * (1 - a) * ‖U 0 Δ bath - U 1 Δ bath‖ ^ 2) +
          (1 - p) * a * (a * (1 - a) * ‖U 0 Δ bath - U 1 Δ bath‖ ^ 2) := by
      simp only [sub_self, hU0] at e1
      rw [e1]; simp only [add_sub_cancel_left]
    rw [e0', e1'] at hm
    simp only [Fin.sum_univ_two, Fin.isValue, Complex.normSq_eq_norm_sq, ha10, ↓reduceIte] at hm
    norm_num at hm
    linear_combination hm
  have ha2 : a = 1 / 2 := by
    by_contra hne
    obtain ⟨t₁, t₂, s₁, s₂, x, y, h1, h2, h3, h4, hne'⟩ := hnonconst
    have h2a : 1 - 2 * a ≠ 0 := fun h => hne (by linarith)
    have h2p : 2 * p - 1 ≠ 0 := fun h => hpne (by linarith)
    by_cases hz : a * (1 - a) = 0
    · exact absurd (hconst (Or.inl hz) t₁ t₂ s₁ s₂ h1 h2 h3 h4 x y) hne'
    · apply hne'
      apply hconst (Or.inr ?_) t₁ t₂ s₁ s₂ h1 h2 h3 h4 x y
      intro u₁ u₂ hu1 hu2
      have hsync : ∀ τ : ℝ, 0 ≤ τ → U 0 τ bath = U 1 τ bath := by
        intro τ hτ
        have := hkey τ hτ
        have hD : ‖U 0 τ bath - U 1 τ bath‖ ^ 2 = 0 := by
          rcases mul_eq_zero.mp this with h | h
          · rcases mul_eq_zero.mp h with h | h
            · rcases mul_eq_zero.mp h with h | h
              · exact absurd h hz
              · exact absurd h h2a
            · exact absurd h h2p
          · exact h
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hD
        exact sub_eq_zero.mp (norm_eq_zero.mp this)
      have hτ : 0 ≤ u₁ - t₀ := by linarith
      have hδ : 0 ≤ u₂ - u₁ := by linarith
      have hsum : 0 ≤ u₂ - u₁ + (u₁ - t₀) := by linarith
      constructor
      · have l0 : U 0 (u₂ - u₁) (U 0 (u₁ - t₀) bath) = U 0 (u₂ - u₁ + (u₁ - t₀)) bath :=
          (hUadd 0 _ _ _).symm
        have l1 : U 1 (u₂ - u₁) (U 0 (u₁ - t₀) bath) = U 0 (u₂ - u₁ + (u₁ - t₀)) bath := by
          rw [hsync _ hτ, ← hUadd, hsync _ hsum]
        rw [l0, l1]; simp
      · have l0 : U 0 (u₂ - u₁) (U 1 (u₁ - t₀) bath) = U 0 (u₂ - u₁ + (u₁ - t₀)) bath := by
          rw [← hsync _ hτ, ← hUadd]
        have l1 : U 1 (u₂ - u₁) (U 1 (u₁ - t₀) bath) = U 0 (u₂ - u₁ + (u₁ - t₀)) bath := by
          rw [← hUadd, hsync _ hsum]
        rw [l0, l1]; simp
  intro j x
  rw [Complex.normSq_eq_norm_sq]
  fin_cases j <;> fin_cases x
  · simpa [Fin.isValue] using ha2
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]; rw [ha01, ha2]; norm_num
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue]; rw [ha10, ha2]; norm_num
  · simp only [Fin.mk_one, Fin.isValue]; rw [ha11, ha2]
