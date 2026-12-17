import OMAStatements.S_mo_95156
import Mathlib

open Filter Topology NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_95156.main := by
  intro P Q f g F G a b hab hf hF hg hG hfu hgu hP hQ
  have hFG : ContractingWith (a * b) (F ∘ G) := ⟨hab, hF.comp hG⟩
  have hfg : ∀ n, ContractingWith (a * b) (f n ∘ g n) := fun n => ⟨hab, (hf n).comp (hg n)⟩
  obtain ⟨xs, hxs, hxsu⟩ : ∃ xs, Function.IsFixedPt (F ∘ G) xs ∧
      ∀ y, Function.IsFixedPt (F ∘ G) y → y = xs :=
    ⟨_, hFG.fixedPoint_isFixedPt, fun y hy => hFG.fixedPoint_unique hy⟩
  choose xn hxn hxnu using fun n => (⟨_, (hfg n).fixedPoint_isFixedPt,
    fun y hy => (hfg n).fixedPoint_unique hy⟩ : ∃ x, Function.IsFixedPt (f n ∘ g n) x ∧
      ∀ y, Function.IsFixedPt (f n ∘ g n) y → y = x)
  have hδ : (0:ℝ) < 1 - ((a * b : ℝ≥0) : ℝ) := by
    have : ((a * b : ℝ≥0) : ℝ) < 1 := by exact_mod_cast hab
    linarith
  have ha0 : (0:ℝ) ≤ (a:ℝ) := a.2
  have hb0 : (0:ℝ) ≤ (b:ℝ) := b.2
  have h1 : Tendsto xn atTop (𝓝 xs) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hηdef, hηpos⟩ : ∃ η : ℝ, η * ((a:ℝ) + 2) = ε * (1 - ((a * b : ℝ≥0) : ℝ)) ∧ 0 < η :=
      ⟨ε * (1 - ((a * b : ℝ≥0) : ℝ)) / ((a:ℝ) + 2),
        div_mul_cancel₀ _ (ne_of_gt (by positivity)), div_pos (mul_pos hε hδ) (by positivity)⟩
    filter_upwards [Metric.tendstoUniformly_iff.1 hfu η hηpos,
      Metric.tendstoUniformly_iff.1 hgu η hηpos] with n hn1 hn2
    have hC : ∀ z, dist ((F ∘ G) z) ((f n ∘ g n) z) ≤ (a:ℝ) * η + η := by
      intro z
      calc dist (F (G z)) (f n (g n z))
          ≤ dist (F (G z)) (F (g n z)) + dist (F (g n z)) (f n (g n z)) := dist_triangle _ _ _
        _ ≤ (a:ℝ) * dist (G z) (g n z) + η := add_le_add (hF.dist_le_mul _ _) (hn1 _).le
        _ ≤ (a:ℝ) * η + η := add_le_add_left (mul_le_mul_of_nonneg_left (hn2 z).le ha0) _
    have hb := hFG.dist_fixedPoint_fixedPoint_of_dist_le' (f n ∘ g n) hxs (hxn n) hC
    rw [dist_comm]
    calc dist xs (xn n) ≤ ((a:ℝ) * η + η) / (1 - ((a * b : ℝ≥0) : ℝ)) := hb
      _ < ε := by
        rw [div_lt_iff₀ hδ]
        nlinarith
  have h2 : Tendsto (fun n => g n (xn n)) atTop (𝓝 (G xs)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    have hε3 : 0 < ε / (2 * ((b:ℝ) + 1)) := by positivity
    filter_upwards [Metric.tendsto_nhds.1 h1 _ hε3, Metric.tendstoUniformly_iff.1 hgu _ hε2]
      with n hn1 hn2
    calc dist (g n (xn n)) (G xs)
        ≤ dist (g n (xn n)) (G (xn n)) + dist (G (xn n)) (G xs) := dist_triangle _ _ _
      _ ≤ ε / 2 + (b:ℝ) * dist (xn n) xs :=
          add_le_add (by rw [dist_comm]; exact (hn2 _).le) (hG.dist_le_mul _ _)
      _ ≤ ε / 2 + (b:ℝ) * (ε / (2 * ((b:ℝ) + 1))) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hn1.le hb0) _
      _ < ε := by
        have : (b:ℝ) * (ε / (2 * ((b:ℝ) + 1))) < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
  refine ⟨(xs, G xs), fun n => (xn n, g n (xn n)), ?_, ?_, h1.prodMk_nhds h2⟩
  · rintro ⟨v1, v2⟩
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have hfix : Function.IsFixedPt (F ∘ G) v1 := by
        show F (G v1) = v1
        rw [← h2]; exact h1.symm
      have := hxsu v1 hfix
      exact ⟨this, by rw [h2, this]⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨hxs.symm, rfl⟩
  · intro n v
    obtain ⟨v1, v2⟩ := v
    simp only [Prod.mk.injEq, hP, hQ]
    constructor
    · rintro ⟨h1, h2⟩
      have hfix : Function.IsFixedPt (f n ∘ g n) v1 := by
        show f n (g n v1) = v1
        rw [← h2]; exact h1.symm
      have := hxnu n v1 hfix
      exact ⟨this, by rw [h2, this]⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨(hxn n).symm, rfl⟩
