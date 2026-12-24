import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H3_R1

-- Credit: @longvvy

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H3_R1.H1 := by
  intro P T d hTP hM E
  let M : ℝ × ℝ → Finset ℝ := fun v =>
    if hv : v ∈ T then Classical.choose (hM v hv) else ∅
  have hM_card : ∀ v ∈ T, d ≤ ((M v).card : ℝ) := fun v hv => by
    simp only [M, dif_pos hv]
    exact (Classical.choose_spec (hM v hv)).1
  have hM_mem : ∀ v ∈ T, ∀ m ∈ M v,
      (P.filter (fun w => w.2 - v.2 = m * (w.1 - v.1))).card = 4 := fun v hv m hm => by
    simp only [M, dif_pos hv] at hm
    exact (Classical.choose_spec (hM v hv)).2 m hm
  let S : Finset (Σ _ : ℝ × ℝ, ℝ) := T.sigma M
  let π : (Σ _ : ℝ × ℝ, ℝ) → ℝ × ℝ := fun x => (x.2, x.1.2 - x.2 * x.1.1)
  let L : Finset (ℝ × ℝ) := S.image π
  have hL_prop : ∀ ℓ ∈ L, ∃ v ∈ T, v.2 = ℓ.1 * v.1 + ℓ.2 ∧
      (P.filter (fun w => w.2 = ℓ.1 * w.1 + ℓ.2)).card = 4 := by
    intro ℓ hℓ
    obtain ⟨⟨v, m⟩, hvm, hπ⟩ := Finset.mem_image.mp hℓ
    obtain ⟨hvT, hmM⟩ := Finset.mem_sigma.mp hvm
    have h4 := hM_mem v hvT m hmM
    have hm_eq : ℓ.1 = m := (congrArg Prod.fst hπ).symm
    have hb_eq : ℓ.2 = v.2 - m * v.1 := (congrArg Prod.snd hπ).symm
    refine ⟨v, hvT, by rw [hm_eq, hb_eq]; ring, ?_⟩
    rw [← h4]
    congr 1
    refine Finset.filter_congr fun w _ => ?_
    rw [hm_eq, hb_eq]
    constructor <;> intro h <;> linarith
  have hS_lower : (T.card : ℝ) * d ≤ (S.card : ℝ) := by
    calc (T.card : ℝ) * d
        = ∑ _v ∈ T, d := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ T, ((M v).card : ℝ) := Finset.sum_le_sum fun v hv => hM_card v hv
      _ = (S.card : ℝ) := by
            rw [Finset.card_sigma, Nat.cast_sum]
  have hS_upper : S.card ≤ 4 * L.card := by
    have hfib : S.card = ∑ ℓ ∈ L, (S.filter (fun x => π x = ℓ)).card :=
      Finset.card_eq_sum_card_fiberwise fun _ hx => Finset.mem_image_of_mem π hx
    rw [hfib]
    calc ∑ ℓ ∈ L, (S.filter (fun x => π x = ℓ)).card
        ≤ ∑ _ℓ ∈ L, 4 := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            obtain ⟨_, _, _, h4⟩ := hL_prop ℓ hℓ
            rw [← h4]
            refine Finset.card_le_card_of_injOn Sigma.fst ?_ ?_
            · intro ⟨v, m⟩ hx
              obtain ⟨hxS, hπ⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
              have hvP : v ∈ P := hTP (Finset.mem_sigma.mp hxS).1
              have hvm : m = ℓ.1 := congrArg Prod.fst hπ
              have hvb : v.2 - m * v.1 = ℓ.2 := congrArg Prod.snd hπ
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hvP, by rw [← hvm, ← hvb]; ring⟩)
            · intro ⟨v₁, m₁⟩ h₁ ⟨v₂, m₂⟩ h₂ (hv : v₁ = v₂)
              have hm₁ : m₁ = ℓ.1 := congrArg Prod.fst (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
              have hm₂ : m₂ = ℓ.1 := congrArg Prod.fst (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
              subst hv
              rw [hm₁, hm₂]
      _ = 4 * L.card := by simp [Finset.sum_const, mul_comm]
  have line_unique : ∀ ℓ₁ ℓ₂ p q : ℝ × ℝ, p ≠ q →
      p.2 = ℓ₁.1 * p.1 + ℓ₁.2 → q.2 = ℓ₁.1 * q.1 + ℓ₁.2 →
      p.2 = ℓ₂.1 * p.1 + ℓ₂.2 → q.2 = ℓ₂.1 * q.1 + ℓ₂.2 → ℓ₁ = ℓ₂ := by
    intro ℓ₁ ℓ₂ p q hpq hp1 hq1 hp2 hq2
    have hdiff : (ℓ₁.1 - ℓ₂.1) * (q.1 - p.1) = 0 := by linarith
    have hx : p.1 ≠ q.1 := fun h => hpq (Prod.ext h (by rw [hp1, hq1, h]))
    have ha : ℓ₁.1 = ℓ₂.1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hx.symm))
    have h0 : ℓ₂.1 - ℓ₁.1 = 0 := sub_eq_zero.mpr ha.symm
    have hsub : ℓ₁.2 - ℓ₂.2 = (ℓ₂.1 - ℓ₁.1) * p.1 := by linarith
    have hb : ℓ₁.2 = ℓ₂.2 := sub_eq_zero.mp (hsub.trans (by rw [h0, zero_mul]))
    exact Prod.ext ha hb
  have make_E : ∀ (ℓ : ℝ × ℝ), (P.filter (fun w => w.2 = ℓ.1 * w.1 + ℓ.2)).card = 4 →
      ∀ a b : ℝ × ℝ, a ≠ b → a.2 = ℓ.1 * a.1 + ℓ.2 → b.2 = ℓ.1 * b.1 + ℓ.2 →
      E a b := by
    intro ℓ h4 a b hab ha hb
    refine ⟨hab, ℓ.1, by linarith, ?_⟩
    rw [← h4]
    congr 1
    refine Finset.filter_congr fun w _ => ?_
    constructor <;> intro h <;> linarith
  have hpick : ∀ ℓ ∈ L, ∃ u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      u.1 ∈ T ∧ u.2.1 ∈ P ∧ u.2.2 ∈ P ∧
      u.1 ≠ u.2.1 ∧ u.1 ≠ u.2.2 ∧ u.2.1 ≠ u.2.2 ∧
      u.1.2 = ℓ.1 * u.1.1 + ℓ.2 ∧
      u.2.1.2 = ℓ.1 * u.2.1.1 + ℓ.2 ∧
      u.2.2.2 = ℓ.1 * u.2.2.1 + ℓ.2 ∧
      E u.1 u.2.1 ∧ E u.1 u.2.2 ∧ E u.2.1 u.2.2 := by
    intro ℓ hℓ
    obtain ⟨v, hvT, hv_on, h4⟩ := hL_prop ℓ hℓ
    let Pℓ := P.filter (fun w => w.2 = ℓ.1 * w.1 + ℓ.2)
    have hvPℓ : v ∈ Pℓ := Finset.mem_filter.mpr ⟨hTP hvT, hv_on⟩
    have herase : 1 < (Pℓ.erase v).card := by
      rw [Finset.card_erase_of_mem hvPℓ, h4]
      decide
    obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp herase
    obtain ⟨hw₁_ne, hw₁Pℓ⟩ := Finset.mem_erase.mp hw₁
    obtain ⟨hw₂_ne, hw₂Pℓ⟩ := Finset.mem_erase.mp hw₂
    obtain ⟨hw₁P, hw₁_on⟩ := Finset.mem_filter.mp hw₁Pℓ
    obtain ⟨hw₂P, hw₂_on⟩ := Finset.mem_filter.mp hw₂Pℓ
    exact ⟨(v, w₁, w₂), hvT, hw₁P, hw₂P, hw₁_ne.symm, hw₂_ne.symm, hw12,
      hv_on, hw₁_on, hw₂_on,
      make_E ℓ h4 v w₁ hw₁_ne.symm hv_on hw₁_on,
      make_E ℓ h4 v w₂ hw₂_ne.symm hv_on hw₂_on,
      make_E ℓ h4 w₁ w₂ hw12 hw₁_on hw₂_on⟩
  let g (ℓ : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    if hℓ : ℓ ∈ L then Classical.choose (hpick ℓ hℓ) else ((0, 0), (0, 0), (0, 0))
  have hg_spec : ∀ ℓ (hℓ : ℓ ∈ L),
      (g ℓ).1 ∈ T ∧ (g ℓ).2.1 ∈ P ∧ (g ℓ).2.2 ∈ P ∧
      (g ℓ).1 ≠ (g ℓ).2.1 ∧ (g ℓ).1 ≠ (g ℓ).2.2 ∧ (g ℓ).2.1 ≠ (g ℓ).2.2 ∧
      (g ℓ).1.2 = ℓ.1 * (g ℓ).1.1 + ℓ.2 ∧
      (g ℓ).2.1.2 = ℓ.1 * (g ℓ).2.1.1 + ℓ.2 ∧
      (g ℓ).2.2.2 = ℓ.1 * (g ℓ).2.2.1 + ℓ.2 ∧
      E (g ℓ).1 (g ℓ).2.1 ∧ E (g ℓ).1 (g ℓ).2.2 ∧ E (g ℓ).2.1 (g ℓ).2.2 := by
    intro ℓ hℓ
    simpa only [g, dif_pos hℓ] using Classical.choose_spec (hpick ℓ hℓ)
  have hg_pair_eq : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L,
      ((g ℓ₁).1 = (g ℓ₂).1 ∧ (g ℓ₁).2.1 = (g ℓ₂).2.1) ∨
      ((g ℓ₁).1 = (g ℓ₂).1 ∧ (g ℓ₁).2.2 = (g ℓ₂).2.2) ∨
      ((g ℓ₁).2.1 = (g ℓ₂).2.1 ∧ (g ℓ₁).2.2 = (g ℓ₂).2.2) → ℓ₁ = ℓ₂ := by
    intro ℓ₁ h1 ℓ₂ h2 hpair
    obtain ⟨_, _, _, h12, h13, h23, ha1, hb1, hc1, _⟩ := hg_spec ℓ₁ h1
    obtain ⟨_, _, _, _, _, _, ha2, hb2, hc2, _⟩ := hg_spec ℓ₂ h2
    rcases hpair with ⟨e1, e2⟩ | ⟨e1, e3⟩ | ⟨e2, e3⟩
    · exact line_unique ℓ₁ ℓ₂ (g ℓ₁).1 (g ℓ₁).2.1 h12 ha1 hb1 (e1 ▸ ha2) (e2 ▸ hb2)
    · exact line_unique ℓ₁ ℓ₂ (g ℓ₁).1 (g ℓ₁).2.2 h13 ha1 hc1 (e1 ▸ ha2) (e3 ▸ hc2)
    · exact line_unique ℓ₁ ℓ₂ (g ℓ₁).2.1 (g ℓ₁).2.2 h23 hb1 hc1 (e2 ▸ hb2) (e3 ▸ hc2)
  have hg_inj : Set.InjOn g (L : Set (ℝ × ℝ)) := by
    intro ℓ₁ h1 ℓ₂ h2 heq
    exact hg_pair_eq ℓ₁ (Finset.mem_coe.mp h1) ℓ₂ (Finset.mem_coe.mp h2)
      (Or.inl ⟨congrArg Prod.fst heq, congrArg (fun u => u.2.1) heq⟩)
  refine ⟨L.image g, ?_, ?_, ?_⟩
  · have hcard : L.card = (L.image g).card := (Finset.card_image_of_injOn hg_inj).symm
    have hS_upperR : (S.card : ℝ) ≤ 4 * (L.card : ℝ) := by exact_mod_cast hS_upper
    rw [hcard] at hS_upperR
    exact hS_lower.trans hS_upperR
  · intro u hu v hv huv hbad
    obtain ⟨ℓ₁, h1, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨ℓ₂, h2, rfl⟩ := Finset.mem_image.mp hv
    exact huv (congrArg g (hg_pair_eq ℓ₁ h1 ℓ₂ h2 hbad))
  · intro u hu
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨huT, hu21, hu22, _, _, _, _, _, _, hE1, hE2, hE3⟩ := hg_spec ℓ hℓ
    exact ⟨huT, hu21, hu22, hE1, hE2, hE3⟩
