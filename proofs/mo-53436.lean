import OMAStatements.S_mo_53436
import Mathlib

theorem OMA.mo53436_upper (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ) (A : ℝ → ℕ) (L : ℝ) :
    OMA.S_mo_53436.sumCount a b σ A L ≤ A L := by
  unfold OMA.S_mo_53436.sumCount
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)

theorem OMA.mo53436_lower (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ) (A B : ℝ → ℕ)
    (ha : StrictMono a) (hb : StrictMono b)
    (hA : ∀ L i, a i < L ↔ i < A L) (hB : ∀ L i, b i < L ↔ i < B L) (L : ℝ) (hL : 0 < L) :
    (OMA.S_mo_53436.hits σ (min (A (L / 2)) (B (L / 2)))).card ≤
      OMA.S_mo_53436.sumCount a b σ A L := by
  classical
  set n := min (A (L / 2)) (B (L / 2))
  have hinj : Function.Injective (fun i => a i + b i) := (ha.add hb).injective
  rw [← Finset.card_image_of_injective _ hinj]
  unfold OMA.S_mo_53436.sumCount
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_image] at hx ⊢
  obtain ⟨i, hi, rfl⟩ := hx
  simp only [OMA.S_mo_53436.hits, Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hin, hfix⟩ := hi
  have h1 : a i < L / 2 := (hA _ _).2 (lt_of_lt_of_le hin (min_le_left _ _))
  have h2 : b i < L / 2 := (hB _ _).2 (lt_of_lt_of_le hin (min_le_right _ _))
  refine ⟨i, ?_, by rw [hfix]⟩
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨(hA _ _).1 (by linarith), ?_⟩
  rw [hfix]; linarith

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_53436.main := by
  intro a b σ A B α hα ha hb _ _ hA hB htA htB hd
  obtain ⟨d, hd0, hdn⟩ := hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  have h2a : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos two_pos α
  refine ⟨1 / (2 * d * 2 ^ α), 2, by positivity, two_pos, ?_⟩
  have hhalf : Tendsto (fun L : ℝ => L / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have e1 : ∀ᶠ L : ℝ in atTop, (A L : ℝ) / L ^ α < 2 :=
    htA.eventually (gt_mem_nhds (by norm_num))
  have e2 : ∀ᶠ L : ℝ in atTop, 1 / 2 < (A (L / 2) : ℝ) / (L / 2) ^ α :=
    (htA.comp hhalf).eventually (lt_mem_nhds (by norm_num))
  have e3 : ∀ᶠ L : ℝ in atTop, 1 / 2 < (B (L / 2) : ℝ) / (L / 2) ^ α :=
    (htB.comp hhalf).eventually (lt_mem_nhds (by norm_num))
  filter_upwards [e1, e2, e3, eventually_gt_atTop (0 : ℝ)] with L h1 h2 h3 hL
  have hLa : 0 < L ^ α := Real.rpow_pos_of_pos hL α
  have hL2a : 0 < (L / 2) ^ α := Real.rpow_pos_of_pos (by linarith) α
  have hsplit : (L / 2) ^ α = L ^ α / 2 ^ α := Real.div_rpow hL.le (by norm_num) α
  constructor
  · have hlow := OMA.mo53436_lower a b σ A B ha hb hA hB L hL
    have hn := hdn (min (A (L / 2)) (B (L / 2)))
    have hcast : ((min (A (L / 2)) (B (L / 2)) : ℕ) : ℝ) ≤ d * (OMA.S_mo_53436.sumCount a b σ A L : ℝ) := by
      have := hn.trans (Nat.mul_le_mul_left d hlow)
      exact_mod_cast this
    have hmin : (L / 2) ^ α / 2 ≤ ((min (A (L / 2)) (B (L / 2)) : ℕ) : ℝ) := by
      rw [Nat.cast_min]
      have ha2 : (L / 2) ^ α / 2 ≤ (A (L / 2) : ℝ) := by
        rw [lt_div_iff₀ hL2a] at h2; linarith
      have hb2 : (L / 2) ^ α / 2 ≤ (B (L / 2) : ℝ) := by
        rw [lt_div_iff₀ hL2a] at h3; linarith
      exact le_min ha2 hb2
    rw [hsplit] at hmin
    have : 1 / (2 * d * 2 ^ α) * L ^ α = (L ^ α / 2 ^ α / 2) / d := by
      field_simp
    rw [this, div_le_iff₀ hdpos]
    linarith
  · have hup : (OMA.S_mo_53436.sumCount a b σ A L : ℝ) ≤ A L := by
      exact_mod_cast OMA.mo53436_upper a b σ A L
    rw [div_lt_iff₀ hLa] at h1
    linarith
