import OMAStatements.S_mo_250944

private lemma part1 (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (E : Submodule ℝ X) :
    (∃ x : X, x ∉ E ∧ ∀ y ∈ E, ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖) ↔
      ∃ (F : Submodule ℝ X) (hEF : E ≤ F), F ≠ E ∧
        ∃ P : F →ₗ[ℝ] E, (∀ y : E, P (Submodule.inclusion hEF y) = y) ∧
          ∀ z : F, ‖P z‖ ≤ ‖z‖ := by
  constructor
  · rintro ⟨x, hxE, hnorm⟩
    let F : Submodule ℝ X := E ⊔ Submodule.span ℝ {x}
    have hEF : E ≤ F := le_sup_left
    have hne : F ≠ E := by
      intro hFE
      apply hxE
      rw [← hFE]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
    have hdecomp : ∀ z : F, ∃ y : E, ∃ a : ℝ, (z : X) = (y : X) + a • x := by
      intro ⟨z, hz⟩
      rcases Submodule.mem_sup.mp hz with ⟨y, hy, w, hw, rfl⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
      exact ⟨⟨y, hy⟩, a, rfl⟩
    have huniq : ∀ (y₁ y₂ : E) (a₁ a₂ : ℝ),
        (y₁ : X) + a₁ • x = (y₂ : X) + a₂ • x → y₁ = y₂ ∧ a₁ = a₂ := by
      intro y₁ y₂ a₁ a₂ h
      have ha : a₁ = a₂ := by
        by_contra hne_a
        have hsub : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne_a
        have hmem : (a₁ - a₂) • x ∈ E := by
          have heq : (a₁ - a₂) • x = (y₂ : X) - (y₁ : X) := by
            rw [sub_smul, sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq]
            calc a₁ • x + (y₁ : X) = (y₁ : X) + a₁ • x := add_comm _ _
              _ = (y₂ : X) + a₂ • x := h
              _ = (y₂ : X) + a₂ • x := rfl
          rw [heq]
          exact E.sub_mem y₂.2 y₁.2
        apply hxE
        have h1 : x = (a₁ - a₂)⁻¹ • ((a₁ - a₂) • x) := by
          rw [smul_smul, inv_mul_cancel₀ hsub, one_smul]
        rw [h1]
        exact E.smul_mem _ hmem
      subst ha
      have hy : (y₁ : X) = (y₂ : X) := add_right_cancel h
      exact ⟨Subtype.ext hy, rfl⟩
    choose y_fn a_fn hspec using hdecomp
    let P : F →ₗ[ℝ] E :=
      { toFun := y_fn
        map_add' := fun z₁ z₂ => by
          have h1 := hspec z₁
          have h2 := hspec z₂
          have h12 := hspec (z₁ + z₂)
          have heq : (y_fn (z₁ + z₂) : X) + a_fn (z₁ + z₂) • x =
              ((y_fn z₁ + y_fn z₂ : E) : X) + (a_fn z₁ + a_fn z₂) • x := by
            change ((z₁ + z₂ : F) : X) = _ at h12
            rw [Submodule.coe_add, h1, h2] at h12
            rw [← h12, Submodule.coe_add, add_smul]
            abel
          exact (huniq _ _ _ _ heq).1
        map_smul' := fun r z => by
          have h1 := hspec z
          have hr := hspec (r • z)
          have heq : (y_fn (r • z) : X) + a_fn (r • z) • x =
              ((r • y_fn z : E) : X) + (r * a_fn z) • x := by
            change ((r • z : F) : X) = _ at hr
            rw [Submodule.coe_smul, h1, smul_add, smul_smul] at hr
            rw [← hr, Submodule.coe_smul]
          exact (huniq _ _ _ _ heq).1 }
    refine ⟨F, hEF, hne, P, ?_, ?_⟩
    · intro y
      have h1 := hspec (Submodule.inclusion hEF y)
      have heq : (y_fn (Submodule.inclusion hEF y) : X) + a_fn (Submodule.inclusion hEF y) • x =
          (y : X) + (0 : ℝ) • x := by
        change (y : X) = _ at h1
        rw [← h1, zero_smul, add_zero]
      exact (huniq _ _ _ _ heq).1
    · intro z
      have hz := hspec z
      change ‖y_fn z‖ ≤ ‖z‖
      rw [Submodule.coe_norm, Submodule.coe_norm, hz]
      exact hnorm (y_fn z) (y_fn z).2 (a_fn z)
  · rintro ⟨F, hEF, hne, P, hret, hle⟩
    have hnot : ¬ F ≤ E := fun h => hne (le_antisymm h hEF)
    rw [SetLike.not_le_iff_exists] at hnot
    rcases hnot with ⟨x₀, hx₀F, hx₀E⟩
    let p₀ : E := P ⟨x₀, hx₀F⟩
    refine ⟨x₀ - (p₀ : X), ?_, ?_⟩
    · intro hmem
      apply hx₀E
      have heq : x₀ = (x₀ - (p₀ : X)) + (p₀ : X) := by abel
      rw [heq]
      exact E.add_mem hmem p₀.2
    · intro y hy a
      have hxF : x₀ - (p₀ : X) ∈ F := F.sub_mem hx₀F (hEF p₀.2)
      have hPx : P ⟨x₀ - (p₀ : X), hxF⟩ = 0 := by
        have heq : (⟨x₀ - (p₀ : X), hxF⟩ : F) = ⟨x₀, hx₀F⟩ - Submodule.inclusion hEF p₀ := rfl
        rw [heq, map_sub, hret p₀]
        exact sub_self p₀
      have hzF : y + a • (x₀ - (p₀ : X)) ∈ F := F.add_mem (hEF hy) (F.smul_mem a hxF)
      have hPz : P ⟨y + a • (x₀ - (p₀ : X)), hzF⟩ = ⟨y, hy⟩ := by
        have heq : (⟨y + a • (x₀ - (p₀ : X)), hzF⟩ : F) =
            Submodule.inclusion hEF ⟨y, hy⟩ + a • ⟨x₀ - (p₀ : X), hxF⟩ := rfl
        rw [heq, map_add, map_smul, hret ⟨y, hy⟩, hPx, smul_zero, add_zero]
      have hnorm := hle ⟨y + a • (x₀ - (p₀ : X)), hzF⟩
      rw [hPz] at hnorm
      exact hnorm

private lemma part2 (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (E : Submodule ℝ X) [FiniteDimensional ℝ E] (hE : E ≠ ⊤) :
    ∃ x : X, x ∉ E ∧ ∀ y ∈ E, ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖ := by
  have hx0 : ∃ x₀ : X, x₀ ∉ E := by
    by_contra h
    push Not at h
    exact hE (eq_top_iff.mpr fun x _ => h x)
  rcases hx0 with ⟨x₀, hx₀⟩
  let b := stdOrthonormalBasis ℝ E
  let p : E := ∑ i, (@inner ℝ X _ (b i : X) x₀) • b i
  refine ⟨x₀ - (p : X), ?_, fun y hy a => ?_⟩
  · intro hmem
    apply hx₀
    have heq : x₀ = (x₀ - (p : X)) + (p : X) := by abel
    rw [heq]
    exact E.add_mem hmem p.2
  · have hb_orth : ∀ j, @inner ℝ X _ (b j : X) (x₀ - (p : X)) = 0 := by
      intro j
      have hp_coe : (p : X) = ∑ i, (@inner ℝ X _ (b i : X) x₀) • (b i : X) := by
        simp [p]
      rw [inner_sub_right, hp_coe, inner_sum]
      have hsum : (∑ i, @inner ℝ X _ (b j : X) ((@inner ℝ X _ (b i : X) x₀) • (b i : X))) =
          @inner ℝ X _ (b j : X) x₀ := by
        have hterm : ∀ i, @inner ℝ X _ (b j : X) ((@inner ℝ X _ (b i : X) x₀) • (b i : X)) =
            if j = i then @inner ℝ X _ (b j : X) x₀ else 0 := by
          intro i
          rw [inner_smul_right]
          have hji : @inner ℝ X _ (b j : X) (b i : X) = if j = i then 1 else 0 :=
            orthonormal_iff_ite.mp b.orthonormal j i
          rw [hji]
          split_ifs with h
          · subst h; ring
          · ring
        simp [hterm]
      rw [hsum, sub_self]
    have horth_yx : @inner ℝ X _ y (x₀ - (p : X)) = 0 := by
      have hy_repr : (⟨y, hy⟩ : E) = ∑ j, (@inner ℝ E _ (b j) ⟨y, hy⟩) • b j :=
        (b.sum_repr' ⟨y, hy⟩).symm
      have hy_coe : y = ∑ j, (@inner ℝ E _ (b j) ⟨y, hy⟩) • (b j : X) := by
        have := congrArg Subtype.val hy_repr
        simpa using this
      rw [hy_coe, sum_inner]
      exact Finset.sum_eq_zero fun j _ => by rw [inner_smul_left, hb_orth j, mul_zero]
    have horth : @inner ℝ X _ y (a • (x₀ - (p : X))) = 0 := by
      rw [inner_smul_right, horth_yx, mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    have hsq : ‖y‖ ^ 2 ≤ ‖y + a • (x₀ - (p : X))‖ ^ 2 := by
      nlinarith [sq_nonneg ‖a • (x₀ - (p : X))‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma part3 :
    ¬ ∃ x : Fin 3 → ℝ, x ≠ 0 ∧
      ∀ y : Fin 3 → ℝ, (∑ i, y i) = 0 → ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖ := by
  rintro ⟨x, hx0, hnorm⟩
  have hex : ∃ i : Fin 3, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  rcases hex with ⟨i, hxi⟩
  let y : Fin 3 → ℝ := fun k => if k = i then 2 else -1
  have hsum : (∑ k : Fin 3, y k) = 0 := by
    fin_cases i <;> simp [y, Fin.sum_univ_three] <;> norm_num
  have hynorm : ‖y‖ = 2 := by
    have hle : ‖y‖ ≤ 2 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro k
      by_cases hk : k = i <;> simp [y, hk] <;> norm_num
    have hge : (2 : ℝ) ≤ ‖y‖ := by
      have h1 : ‖y i‖ ≤ ‖y‖ := norm_le_pi_norm y i
      simp [y] at h1
      exact h1
    linarith
  let M : ℝ := 1 + ‖x‖
  have hMpos : 0 < M := by positivity
  let a : ℝ := if 0 < x i then -1 / (2 * M) else 1 / (2 * M)
  have hcontra := hnorm y hsum a
  rw [hynorm] at hcontra
  have hk_lt : ∀ k : Fin 3, ‖(y + a • x) k‖ < 2 := by
    intro k
    have hxk : |x k| ≤ ‖x‖ := norm_le_pi_norm x k
    have ha_abs : |a| = 1 / (2 * M) := by
      by_cases hpos : 0 < x i <;> simp [a, hpos, abs_div, abs_of_pos hMpos] <;> ring
    have haxk : |a * x k| < 1 / 2 := by
      rw [abs_mul, ha_abs]
      have h1 : 1 / (2 * M) * |x k| ≤ ‖x‖ / (2 * M) := by
        rw [div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right hxk (by positivity)
      have h2 : ‖x‖ / (2 * M) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        dsimp [M]
        linarith
      linarith
    by_cases hk : k = i
    · subst hk
      have haxi_neg : a * x k < 0 := by
        by_cases hpos : 0 < x k
        · simp only [a, hpos, ↓reduceIte]
          have : -1 / (2 * M) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
          exact mul_neg_of_neg_of_pos this hpos
        · simp only [a, hpos, ↓reduceIte]
          have hneg : x k < 0 := lt_of_le_of_ne (not_lt.mp hpos) hxi
          have : 0 < 1 / (2 * M) := div_pos (by norm_num) (by positivity)
          exact mul_neg_of_pos_of_neg this hneg
      have hval : (y + a • x) k = 2 + a * x k := by simp [y]
      rw [Real.norm_eq_abs, hval, abs_lt]
      have hbound := abs_lt.mp haxk
      constructor <;> linarith
    · have hval : (y + a • x) k = -1 + a * x k := by simp [y, hk]
      rw [Real.norm_eq_abs, hval, abs_lt]
      have hbound := abs_lt.mp haxk
      constructor <;> linarith
  let r : ℝ := max (‖(y + a • x) 0‖) (max (‖(y + a • x) 1‖) (‖(y + a • x) 2‖))
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg _) (le_max_left _ _)
  have hle : ‖y + a • x‖ ≤ r := by
    rw [pi_norm_le_iff_of_nonneg hr_nonneg]
    intro k
    fin_cases k
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hr_lt : r < 2 := max_lt (hk_lt 0) (max_lt (hk_lt 1) (hk_lt 2))
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_250944.main := by
  exact ⟨part1, part2, part3⟩
