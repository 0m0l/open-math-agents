import OMAStatements.S_mo_259598

open OMA.S_mo_259598

lemma mo259598_pos (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ) :
    0 < unifDensity n θ x ↔ ∀ i, 0 < x i ∧ x i < θ := by
  unfold unifDensity
  split_ifs with h
  · refine iff_of_true ?_ h
    apply pos_iff_ne_zero.2
    apply pow_ne_zero
    simp
  · simp [h]

lemma mo259598_val (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ) (h : ∀ i, 0 < x i ∧ x i < θ) :
    unifDensity n θ x = ((ENNReal.ofReal θ)⁻¹) ^ (n + 1) := by
  unfold unifDensity
  simp [h]

lemma mo259598_zero (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ) (h : ¬ ∀ i, 0 < x i ∧ x i < θ) :
    unifDensity n θ x = 0 := by
  unfold unifDensity
  simp [h]

lemma mo259598_partA (X : Type) (f₁ f₂ : X → ENNReal) (T : X → ℝ)
    (hmono : ∀ x y, (0 < f₂ x ∨ 0 < f₁ x) → (0 < f₂ y ∨ 0 < f₁ y) → T x ≤ T y →
        f₂ x / f₁ x ≤ f₂ y / f₁ y) (k : ℝ) :
    ∃ k₁ : ENNReal, ∀ x, (0 < f₂ x ∨ 0 < f₁ x) →
        (k ≤ T x → k₁ ≤ f₂ x / f₁ x) ∧ (T x < k → f₂ x / f₁ x ≤ k₁) := by
  refine ⟨⨅ y : {y : X // (0 < f₂ y ∨ 0 < f₁ y) ∧ k ≤ T y}, f₂ y.1 / f₁ y.1, ?_⟩
  intro x hx
  refine ⟨fun hk => iInf_le (fun y : {y : X // (0 < f₂ y ∨ 0 < f₁ y) ∧ k ≤ T y} =>
    f₂ y.1 / f₁ y.1) ⟨x, hx, hk⟩, fun hk => ?_⟩
  apply le_iInf
  intro y
  exact hmono x y.1 hx y.2.1 (le_of_lt (lt_of_lt_of_le hk y.2.2))

lemma mo259598_mono (n : ℕ) (θ₁ θ₂ : ℝ) (h12 : θ₁ < θ₂) (x y : Fin (n + 1) → ℝ)
    (hx : 0 < unifDensity n θ₂ x ∨ 0 < unifDensity n θ₁ x)
    (hy : 0 < unifDensity n θ₂ y ∨ 0 < unifDensity n θ₁ y)
    (hxy : maxStat n x ≤ maxStat n y) :
    unifDensity n θ₂ x / unifDensity n θ₁ x ≤ unifDensity n θ₂ y / unifDensity n θ₁ y := by
  have P2 : ∀ z : Fin (n + 1) → ℝ, (0 < unifDensity n θ₂ z ∨ 0 < unifDensity n θ₁ z) →
      ∀ i, 0 < z i ∧ z i < θ₂ := by
    intro z hz
    rcases hz with hz | hz
    · exact (mo259598_pos n θ₂ z).1 hz
    · intro i
      have := (mo259598_pos n θ₁ z).1 hz i
      exact ⟨this.1, lt_trans this.2 h12⟩
  have px := P2 x hx
  have py := P2 y hy
  by_cases hy1 : ∀ i, 0 < y i ∧ y i < θ₁
  · have hTy : maxStat n y < θ₁ := by
      unfold maxStat
      rw [Finset.sup'_lt_iff]
      intro i _
      exact (hy1 i).2
    have hx1 : ∀ i, 0 < x i ∧ x i < θ₁ := by
      intro i
      refine ⟨(px i).1, ?_⟩
      have : x i ≤ maxStat n x := Finset.le_sup' x (Finset.mem_univ i)
      linarith
    rw [mo259598_val n θ₁ x hx1, mo259598_val n θ₁ y hy1,
      mo259598_val n θ₂ x px, mo259598_val n θ₂ y py]
  · rw [mo259598_zero n θ₁ y hy1, ENNReal.div_zero]
    · exact le_top
    · rw [mo259598_val n θ₂ y py]
      apply pow_ne_zero
      simp

lemma mo259598_partB (n : ℕ) (θ₁ θ₂ : ℝ) (h12 : θ₁ < θ₂) (k : ℝ) (hk0 : 0 < k) (hk1 : k < θ₁) :
    ¬ ∃ k₁ : ENNReal, ∀ x : Fin (n + 1) → ℝ,
          (0 < unifDensity n θ₂ x ∨ 0 < unifDensity n θ₁ x) →
          (k ≤ maxStat n x → k₁ ≤ unifDensity n θ₂ x / unifDensity n θ₁ x) ∧
          (maxStat n x < k → unifDensity n θ₂ x / unifDensity n θ₁ x < k₁) := by
  rintro ⟨k₁, h⟩
  have hc : ∀ a : ℝ, 0 < a → a < θ₁ →
      unifDensity n θ₂ (fun _ => a) / unifDensity n θ₁ (fun _ => a) =
        ((ENNReal.ofReal θ₂)⁻¹) ^ (n + 1) / ((ENNReal.ofReal θ₁)⁻¹) ^ (n + 1) := by
    intro a ha0 ha1
    rw [mo259598_val n θ₁ _ (fun _ => ⟨ha0, ha1⟩),
      mo259598_val n θ₂ _ (fun _ => ⟨ha0, lt_trans ha1 h12⟩)]
  have hmax : ∀ a : ℝ, maxStat n (fun _ => a) = a := by
    intro a
    unfold maxStat
    simp
  have hpos : ∀ a : ℝ, 0 < a → a < θ₁ →
      (0 < unifDensity n θ₂ (fun _ => a) ∨ 0 < unifDensity n θ₁ (fun _ => a)) := by
    intro a ha0 ha1
    right
    exact (mo259598_pos n θ₁ _).2 (fun _ => ⟨ha0, ha1⟩)
  have h1 := (h (fun _ => k) (hpos k hk0 hk1)).1 (by rw [hmax])
  have h2 := (h (fun _ => k / 2) (hpos (k / 2) (by linarith) (by linarith))).2
    (by rw [hmax]; linarith)
  rw [hc k hk0 hk1] at h1
  rw [hc (k / 2) (by linarith) (by linarith)] at h2
  exact absurd h1 (not_le.2 h2)

theorem OMA.solution : type_of% @OMA.S_mo_259598.main := by
  refine ⟨fun X f₁ f₂ T hmono k => mo259598_partA X f₁ f₂ T hmono k, ?_⟩
  intro n θ₁ θ₂ _ h12
  exact ⟨fun x y hx hy hxy => mo259598_mono n θ₁ θ₂ h12 x y hx hy hxy,
    fun k hk0 hk1 => mo259598_partB n θ₁ θ₂ h12 k hk0 hk1⟩
