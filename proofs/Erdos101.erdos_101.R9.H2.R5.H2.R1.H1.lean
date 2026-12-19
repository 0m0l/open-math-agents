import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1

/-!
# Proof of Erdos101.erdos_101.R9.H2.R5.H2.R1.H1

Constructs a generic separating affine chart `f v / g v` via the moment curve
`t ↦ (1, t, t^2)`, buckets `V` into `B` rank blocks of size `≤ n / B + 1`,
discards lines repeating a block (at most `B * (n / B + 1)^2` by projective
uniqueness of the line through two projectively distinct points), and
pigeonholes over ordered 4-tuples of blocks to obtain 4 consecutive slabs.
-/

open scoped Classical

private lemma quad_roots_le_two (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Set.Finite {t : ℝ | a + b * t + c * t ^ 2 = 0} := by
  let P : Polynomial ℝ := Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
  have hP : P ≠ 0 := by
    intro h0
    have hc0 : P.coeff 0 = 0 := by rw [h0]; simp
    have hc1 : P.coeff 1 = 0 := by rw [h0]; simp
    have hc2 : P.coeff 2 = 0 := by rw [h0]; simp
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow] at hc0 hc1 hc2
    rcases hne with ha | hb | hc
    · exact ha (by simpa using hc0)
    · exact hb (by simpa using hc1)
    · exact hc (by simpa using hc2)
  have hsub : {t : ℝ | a + b * t + c * t ^ 2 = 0} ⊆ (P.roots.toFinset : Set ℝ) := by
    intro t ht
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP,
      Polynomial.IsRoot.def, P, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    exact ht
  exact (P.roots.toFinset.finite_toSet).subset hsub

private lemma r3_ext {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> [exact h0; exact h1; exact h2]

private lemma orth_unique {u v w1 w2 : Fin 3 → ℝ}
    (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (huv : ∀ t : ℝ, u ≠ t • v)
    (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0)
    (h1u : w1 0 * u 0 + w1 1 * u 1 + w1 2 * u 2 = 0)
    (h1v : w1 0 * v 0 + w1 1 * v 1 + w1 2 * v 2 = 0)
    (h2u : w2 0 * u 0 + w2 1 * u 1 + w2 2 * u 2 = 0)
    (h2v : w2 0 * v 0 + w2 1 * v 1 + w2 2 * v 2 = 0) :
    ∃ t : ℝ, w1 = t • w2 := by
  let c0 := u 1 * v 2 - u 2 * v 1
  let c1 := u 2 * v 0 - u 0 * v 2
  let c2 := u 0 * v 1 - u 1 * v 0
  have hc_ne : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨hc0, hc1, hc2⟩
    have hv_ex : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra hv
      push Not at hv
      apply hv0
      ext i; fin_cases i <;> simp [hv.1, hv.2.1, hv.2.2]
    rcases hv_ex with h | h | h
    · apply huv (u 0 / v 0)
      refine r3_ext ?_ ?_ ?_
      · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h]
      · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h]; dsimp only [c2] at hc2; linarith
      · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h]; dsimp only [c1] at hc1; linarith
    · apply huv (u 1 / v 1)
      refine r3_ext ?_ ?_ ?_
      · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h]; dsimp only [c2] at hc2; linarith
      · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h]
      · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h]; dsimp only [c0] at hc0; linarith
    · apply huv (u 2 / v 2)
      refine r3_ext ?_ ?_ ?_
      · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h]; dsimp only [c1] at hc1; linarith
      · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h]; dsimp only [c0] at hc0; linarith
      · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h]
  have hprop : ∀ w : Fin 3 → ℝ,
      w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0 →
      w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 →
      w 0 * c1 = w 1 * c0 ∧ w 0 * c2 = w 2 * c0 ∧ w 1 * c2 = w 2 * c1 := by
    intro w hwu hwv
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [c0, c1]; linear_combination -v 2 * hwu + u 2 * hwv
    · dsimp only [c0, c2]; linear_combination v 1 * hwu - u 1 * hwv
    · dsimp only [c1, c2]; linear_combination -v 0 * hwu + u 0 * hwv
  have hp1 := hprop w1 h1u h1v
  have hp2 := hprop w2 h2u h2v
  rcases hc_ne with hc0 | hc1 | hc2
  · have hw20 : w2 0 ≠ 0 := by
      intro h0
      apply hw2
      ext i; fin_cases i
      · exact h0
      · have h0' := hp2.1; rw [h0, zero_mul] at h0'
        exact (mul_eq_zero.mp h0'.symm).resolve_right hc0
      · have h0' := hp2.2.1; rw [h0, zero_mul] at h0'
        exact (mul_eq_zero.mp h0'.symm).resolve_right hc0
    refine ⟨w1 0 / w2 0, r3_ext ?_ ?_ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; exact (div_mul_cancel₀ _ hw20).symm
    · simp only [Pi.smul_apply, smul_eq_mul]
      have h : w1 1 * (c0 * w2 0) = w1 0 * w2 1 * c0 := by linear_combination -w2 0 * hp1.1 + w1 0 * hp2.1
      have h1 : w1 1 * w2 0 = w1 0 * w2 1 := mul_right_cancel₀ hc0 (by linear_combination h)
      calc w1 1 = (w1 1 * w2 0) / w2 0 := (mul_div_cancel_right₀ _ hw20).symm
        _ = (w1 0 * w2 1) / w2 0 := by rw [h1]
        _ = w1 0 / w2 0 * w2 1 := by ring
    · simp only [Pi.smul_apply, smul_eq_mul]
      have h : w1 2 * (c0 * w2 0) = w1 0 * w2 2 * c0 := by linear_combination -w2 0 * hp1.2.1 + w1 0 * hp2.2.1
      have h1 : w1 2 * w2 0 = w1 0 * w2 2 := mul_right_cancel₀ hc0 (by linear_combination h)
      calc w1 2 = (w1 2 * w2 0) / w2 0 := (mul_div_cancel_right₀ _ hw20).symm
        _ = (w1 0 * w2 2) / w2 0 := by rw [h1]
        _ = w1 0 / w2 0 * w2 2 := by ring
  · have hw21 : w2 1 ≠ 0 := by
      intro h1
      apply hw2
      refine r3_ext ?_ h1 ?_
      · have h1' := hp2.1; rw [h1, zero_mul] at h1'
        exact (mul_eq_zero.mp h1').resolve_right hc1
      · have h1' := hp2.2.2; rw [h1, zero_mul] at h1'
        exact (mul_eq_zero.mp h1'.symm).resolve_right hc1
    refine ⟨w1 1 / w2 1, r3_ext ?_ ?_ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      have h : w1 0 * (c1 * w2 1) = w1 1 * w2 0 * c1 := by linear_combination w2 1 * hp1.1 - w1 1 * hp2.1
      have h1 : w1 0 * w2 1 = w1 1 * w2 0 := mul_right_cancel₀ hc1 (by linear_combination h)
      calc w1 0 = (w1 0 * w2 1) / w2 1 := (mul_div_cancel_right₀ _ hw21).symm
        _ = (w1 1 * w2 0) / w2 1 := by rw [h1]
        _ = w1 1 / w2 1 * w2 0 := by ring
    · simp only [Pi.smul_apply, smul_eq_mul]; exact (div_mul_cancel₀ _ hw21).symm
    · simp only [Pi.smul_apply, smul_eq_mul]
      have h : w1 2 * (c1 * w2 1) = w1 1 * w2 2 * c1 := by linear_combination -w2 1 * hp1.2.2 + w1 1 * hp2.2.2
      have h1 : w1 2 * w2 1 = w1 1 * w2 2 := mul_right_cancel₀ hc1 (by linear_combination h)
      calc w1 2 = (w1 2 * w2 1) / w2 1 := (mul_div_cancel_right₀ _ hw21).symm
        _ = (w1 1 * w2 2) / w2 1 := by rw [h1]
        _ = w1 1 / w2 1 * w2 2 := by ring
  · have hw22 : w2 2 ≠ 0 := by
      intro h2
      apply hw2
      refine r3_ext ?_ ?_ h2
      · have h2' := hp2.2.1; rw [h2, zero_mul] at h2'
        exact (mul_eq_zero.mp h2').resolve_right hc2
      · have h2' := hp2.2.2; rw [h2, zero_mul] at h2'
        exact (mul_eq_zero.mp h2').resolve_right hc2
    refine ⟨w1 2 / w2 2, r3_ext ?_ ?_ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      have h : w1 0 * (c2 * w2 2) = w1 2 * w2 0 * c2 := by linear_combination w2 2 * hp1.2.1 - w1 2 * hp2.2.1
      have h1 : w1 0 * w2 2 = w1 2 * w2 0 := mul_right_cancel₀ hc2 (by linear_combination h)
      calc w1 0 = (w1 0 * w2 2) / w2 2 := (mul_div_cancel_right₀ _ hw22).symm
        _ = (w1 2 * w2 0) / w2 2 := by rw [h1]
        _ = w1 2 / w2 2 * w2 0 := by ring
    · simp only [Pi.smul_apply, smul_eq_mul]
      have h : w1 1 * (c2 * w2 2) = w1 2 * w2 1 * c2 := by linear_combination w2 2 * hp1.2.2 - w1 2 * hp2.2.2
      have h1 : w1 1 * w2 2 = w1 2 * w2 1 := mul_right_cancel₀ hc2 (by linear_combination h)
      calc w1 1 = (w1 1 * w2 2) / w2 2 := (mul_div_cancel_right₀ _ hw22).symm
        _ = (w1 2 * w2 1) / w2 2 := by rw [h1]
        _ = w1 2 / w2 2 * w2 1 := by ring
    · simp only [Pi.smul_apply, smul_eq_mul]; exact (div_mul_cancel₀ _ hw22).symm

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1.H1 := by
  intro δ hδ
  obtain ⟨B, hB_eq⟩ : ∃ B : ℕ, B = Nat.ceil (4 / δ) + 4 := ⟨_, rfl⟩
  have hB_pos : 0 < B := by omega
  have hB_real : (4 : ℝ) / δ ≤ (B : ℝ) := by
    have h1 : 4 / δ ≤ (Nat.ceil (4 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / δ) : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast (show Nat.ceil (4 / δ) ≤ B by omega)
    linarith
  let η : ℝ := δ / (2 * (B : ℝ) ^ 4)
  have hη : 0 < η := by positivity
  let N : ℕ := Nat.ceil (32 * (B : ℝ) / δ) + 1
  refine ⟨η, hη, N, ?_⟩
  intro V W hN hVne0 hVproj hWproj hW4 hWdense
  let n : ℕ := V.card
  have hn_pos : 0 < n := by
    have : 1 ≤ N := by omega
    omega
  have hn_ge : 32 * (B : ℝ) / δ ≤ (n : ℝ) := by
    have h1 : 32 * (B : ℝ) / δ ≤ (Nat.ceil (32 * (B : ℝ) / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (32 * (B : ℝ) / δ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show Nat.ceil (32 * (B : ℝ) / δ) ≤ n by omega)
    linarith
  -- Step 1: Moment-curve linear functional g nonvanishing on V.
  let BadG : Set ℝ := ⋃ v ∈ V, {t : ℝ | v 0 + v 1 * t + v 2 * t ^ 2 = 0}
  have hBadG_fin : BadG.Finite := by
    refine Set.Finite.biUnion V.finite_toSet fun v hv => quad_roots_le_two (v 0) (v 1) (v 2) ?_
    by_contra h
    push Not at h
    apply hVne0 v hv
    ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  obtain ⟨t0, ht0⟩ := Infinite.exists_notMem_finset hBadG_fin.toFinset
  let g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v 0 + v 1 * t0 + v 2 * t0 ^ 2
      map_add' := fun u v => by simp; ring
      map_smul' := fun r v => by simp; ring }
  have hg_ne : ∀ v ∈ V, g v ≠ 0 := by
    intro v hv h0
    apply ht0
    rw [Set.Finite.mem_toFinset]
    exact Set.mem_biUnion hv h0
  -- Step 2: Moment-curve linear functional f separating V via f v / g v.
  let BadF : Set ℝ := ⋃ p ∈ (V ×ˢ V).filter (fun uv => uv.1 ≠ uv.2),
    {s : ℝ | (p.1 0 * g p.2 - p.2 0 * g p.1) + (p.1 1 * g p.2 - p.2 1 * g p.1) * s +
      (p.1 2 * g p.2 - p.2 2 * g p.1) * s ^ 2 = 0}
  have hBadF_fin : BadF.Finite := by
    refine Set.Finite.biUnion ((V ×ˢ V).filter _).finite_toSet fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hprod, hne⟩
    rcases Finset.mem_product.mp hprod with ⟨huV, hvV⟩
    refine quad_roots_le_two _ _ _ ?_
    by_contra h
    push Not at h
    have hgv : g p.2 ≠ 0 := hg_ne p.2 hvV
    apply hVproj p.1 huV p.2 hvV hne (g p.1 / g p.2)
    refine r3_ext ?_ ?_ ?_
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hgv]; linarith [h.1]
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hgv]; linarith [h.2.1]
    · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hgv]; linarith [h.2.2]
  obtain ⟨s0, hs0⟩ := Infinite.exists_notMem_finset hBadF_fin.toFinset
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v 0 + v 1 * s0 + v 2 * s0 ^ 2
      map_add' := fun u v => by simp; ring
      map_smul' := fun r v => by simp; ring }
  let chart : (Fin 3 → ℝ) → ℝ := fun v => f v / g v
  have hchart_inj : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → chart u ≠ chart v := by
    intro u hu v hv huv heq
    apply hs0
    rw [Set.Finite.mem_toFinset]
    refine Set.mem_biUnion (x := (u, v))
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩) ?_
    have hgu : g u ≠ 0 := hg_ne u hu
    have hgv : g v ≠ 0 := hg_ne v hv
    dsimp only [chart] at heq
    have hcross : f u * g v = f v * g u := by
      have := (div_eq_div_iff hgu hgv).mp heq
      exact this
    show (u 0 * g v - v 0 * g u) + (u 1 * g v - v 1 * g u) * s0 + (u 2 * g v - v 2 * g u) * s0 ^ 2 = 0
    have hfu : f u = u 0 + u 1 * s0 + u 2 * s0 ^ 2 := rfl
    have hfv : f v = v 0 + v 1 * s0 + v 2 * s0 ^ 2 := rfl
    rw [hfu, hfv] at hcross
    linarith
  -- Step 3: Rank-based monotone block assignment β : ℝ → Fin B.
  let rank : ℝ → ℕ := fun x => (V.filter (fun v => chart v < x)).card
  have hrank_mono : Monotone rank := fun x y hxy =>
    Finset.card_le_card fun _ hv =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, lt_of_lt_of_le (Finset.mem_filter.mp hv).2 hxy⟩
  have hrank_le : ∀ x : ℝ, rank x ≤ n := fun x => Finset.card_filter_le _ _
  let β : ℝ → Fin B := fun x => ⟨min (B - 1) (rank x * B / n), by omega⟩
  have hβ_mono : Monotone β := by
    intro x y hxy
    show min (B - 1) (rank x * B / n) ≤ min (B - 1) (rank y * B / n)
    exact min_le_min_left _ (Nat.div_le_div_right (Nat.mul_le_mul_right B (hrank_mono hxy)))
  have hfiber_le : ∀ j : Fin B, (V.filter (fun v => β (chart v) = j)).card ≤ n / B + 1 := by
    intro j
    let Fj := V.filter (fun v => β (chart v) = j)
    change Fj.card ≤ n / B + 1
    by_cases hne : Fj.Nonempty
    · obtain ⟨vmin, hvmin_mem, hvmin_le⟩ := Finset.exists_min_image Fj chart hne
      obtain ⟨vmax, hvmax_mem, hvmax_ge⟩ := Finset.exists_max_image Fj chart hne
      have hsub_union : Fj ⊆ ((V.filter (fun v => chart v < chart vmax)) \
          (V.filter (fun v => chart v < chart vmin))) ∪ {vmax} := by
        intro v hv
        have hvV : v ∈ V := (Finset.mem_filter.mp hv).1
        have hle_max : chart v ≤ chart vmax := hvmax_ge v hv
        have hge_min : chart vmin ≤ chart v := hvmin_le v hv
        rcases lt_or_eq_of_le hle_max with hlt | heq
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨hvV, hlt⟩, by simp [Finset.mem_filter, not_lt.mpr hge_min]⟩)
        · have hvmaxV : vmax ∈ V := (Finset.mem_filter.mp hvmax_mem).1
          have hveq : v = vmax := by
            by_contra hne'
            exact hchart_inj v hvV vmax hvmaxV hne' heq
          exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hveq)
      have hle_sum : Fj.card ≤ (rank (chart vmax) - rank (chart vmin)) + 1 := by
        have h1 := Finset.card_le_card hsub_union
        have h2 := Finset.card_union_le
          ((V.filter (fun v => chart v < chart vmax)) \ (V.filter (fun v => chart v < chart vmin))) {vmax}
        have hsub_lt : V.filter (fun v => chart v < chart vmin) ⊆ V.filter (fun v => chart v < chart vmax) :=
          fun _ hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
            lt_of_lt_of_le (Finset.mem_filter.mp hv).2 (hvmax_ge vmin hvmin_mem)⟩
        have h3 := Finset.card_sdiff_of_subset hsub_lt
        simp only [Finset.card_singleton] at h2
        dsimp only [rank]
        omega
      have hjmin : min (B - 1) (rank (chart vmin) * B / n) = j.val :=
        congrArg Fin.val (Finset.mem_filter.mp hvmin_mem).2
      have hjmax : min (B - 1) (rank (chart vmax) * B / n) = j.val :=
        congrArg Fin.val (Finset.mem_filter.mp hvmax_mem).2
      have hdiff_le : rank (chart vmax) - rank (chart vmin) ≤ n / B := by
        have hrmax_le : rank (chart vmax) ≤ n := hrank_le (chart vmax)
        have hr_le : rank (chart vmin) ≤ rank (chart vmax) := hrank_mono (hvmax_ge vmin hvmin_mem)
        by_cases hjm : j.val < B - 1
        · have hdiv_min : rank (chart vmin) * B / n = j.val := by omega
          have hdiv_max : rank (chart vmax) * B / n = j.val := by omega
          have hlow : j.val * n ≤ rank (chart vmin) * B := by
            have := Nat.div_mul_le_self (rank (chart vmin) * B) n
            rw [hdiv_min] at this; exact this
          have hhigh : rank (chart vmax) * B < (j.val + 1) * n := by
            have := Nat.lt_div_mul_add (a := rank (chart vmax) * B) hn_pos
            rw [hdiv_max] at this; linarith
          have hmul : (rank (chart vmax) - rank (chart vmin)) * B ≤ n := by
            rw [Nat.sub_mul]
            have hstep : (j.val + 1) * n = j.val * n + n := by ring
            exact Nat.sub_le_of_le_add (by linarith)
          exact (Nat.le_div_iff_mul_le hB_pos).mpr hmul
        · have hj_eq : j.val = B - 1 := by omega
          have hdiv_min : B - 1 ≤ rank (chart vmin) * B / n := by omega
          have hlow : (B - 1) * n ≤ rank (chart vmin) * B := by
            have h1 := Nat.mul_le_mul_right n hdiv_min
            have h2 := Nat.div_mul_le_self (rank (chart vmin) * B) n
            omega
          have hmul : (rank (chart vmax) - rank (chart vmin)) * B ≤ n := by
            rw [Nat.sub_mul]
            have h1 : rank (chart vmax) * B ≤ n * B := Nat.mul_le_mul_right B hrmax_le
            have h2 : (B - 1) * n + n = n * B := by
              have hB1 : B - 1 + 1 = B := by omega
              calc (B - 1) * n + n = (B - 1 + 1) * n := by ring
                _ = B * n := by rw [hB1]
                _ = n * B := mul_comm B n
            exact Nat.sub_le_of_le_add (by linarith)
          exact (Nat.le_div_iff_mul_le hB_pos).mpr hmul
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  -- Step 4: Discard bad w ∈ W that have two distinct orthogonal vectors in the same block.
  let orth : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop := fun w v =>
    w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  let Wbad := W.filter (fun w =>
    ∃ u ∈ V, ∃ v ∈ V, u ≠ v ∧ orth w u ∧ orth w v ∧ β (chart u) = β (chart v))
  let Wgood := W \ Wbad
  have hWbad_card : Wbad.card ≤ B * (n / B + 1) ^ 2 := by
    let P_same := (V ×ˢ V).filter (fun uv => uv.1 ≠ uv.2 ∧ β (chart uv.1) = β (chart uv.2))
    let pickPair : (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun w =>
      if h : ∃ p ∈ P_same, orth w p.1 ∧ orth w p.2 then Classical.choose h else (0, 0)
    have hpick : ∀ w ∈ Wbad, pickPair w ∈ P_same ∧ orth w (pickPair w).1 ∧ orth w (pickPair w).2 := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨_, u, hu, v, hv, huv, hwu, hwv, hβ⟩
      have hex : ∃ p ∈ P_same, orth w p.1 ∧ orth w p.2 :=
        ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv, hβ⟩, hwu, hwv⟩
      dsimp only [pickPair]; rw [dif_pos hex]; exact Classical.choose_spec hex
    have hinj : Set.InjOn pickPair (Wbad : Set _) := by
      intro w1 hw1 w2 hw2 heq
      have h1 := hpick w1 hw1
      have h2 := hpick w2 hw2
      have h1W : w1 ∈ W := (Finset.mem_filter.mp hw1).1
      have h2W : w2 ∈ W := (Finset.mem_filter.mp hw2).1
      have hp := Finset.mem_filter.mp h1.1
      have hprod := Finset.mem_product.mp hp.1
      by_contra hne
      obtain ⟨t, ht⟩ := orth_unique (hVne0 _ hprod.1) (hVne0 _ hprod.2)
        (hVproj _ hprod.1 _ hprod.2 hp.2.1) (hW4 w1 h1W).1 (hW4 w2 h2W).1
        h1.2.1 h1.2.2 (heq ▸ h2.2.1) (heq ▸ h2.2.2)
      exact hWproj w1 h1W w2 h2W hne t ht
    have hWbad_le_P : Wbad.card ≤ P_same.card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (Finset.image_subset_iff.mpr fun w hw => (hpick w hw).1)
    have hP_le : P_same.card ≤ ∑ j : Fin B, (V.filter (fun v => β (chart v) = j)).card ^ 2 := by
      have hsub : P_same ⊆ Finset.univ.biUnion (fun j : Fin B =>
          (V.filter (fun v => β (chart v) = j)) ×ˢ (V.filter (fun v => β (chart v) = j))) := by
        intro uv huv
        rcases Finset.mem_filter.mp huv with ⟨hprod, _, hβeq⟩
        rcases Finset.mem_product.mp hprod with ⟨huV, hvV⟩
        exact Finset.mem_biUnion.mpr ⟨β (chart uv.1), Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨huV, rfl⟩,
            Finset.mem_filter.mpr ⟨hvV, hβeq.symm⟩⟩⟩
      calc P_same.card
          ≤ (Finset.univ.biUnion (fun j : Fin B =>
              (V.filter (fun v => β (chart v) = j)) ×ˢ (V.filter (fun v => β (chart v) = j)))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ j : Fin B, ((V.filter (fun v => β (chart v) = j)) ×ˢ
              (V.filter (fun v => β (chart v) = j))).card := Finset.card_biUnion_le
        _ = ∑ j : Fin B, (V.filter (fun v => β (chart v) = j)).card ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.card_product, sq]
    calc Wbad.card
        ≤ P_same.card := hWbad_le_P
      _ ≤ ∑ j : Fin B, (V.filter (fun v => β (chart v) = j)).card ^ 2 := hP_le
      _ ≤ ∑ _j : Fin B, (n / B + 1) ^ 2 :=
          Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left (hfiber_le j) 2
      _ = B * (n / B + 1) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hWgood_ge : δ / 2 * (n : ℝ) ^ 2 ≤ (Wgood.card : ℝ) := by
    have hWbad_real : (Wbad.card : ℝ) ≤ δ / 2 * (n : ℝ) ^ 2 := by
      have hcast : (Wbad.card : ℝ) ≤ (B : ℝ) * (((n / B : ℕ) : ℝ) + 1) ^ 2 := by
        exact_mod_cast hWbad_card
      have hdiv_le : ((n / B : ℕ) : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ))]
        exact_mod_cast Nat.div_mul_le_self n B
      have hsq : (((n / B : ℕ) : ℝ) + 1) ^ 2 ≤ ((n : ℝ) / (B : ℝ) + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ ((n / B : ℕ) : ℝ) by positivity]
      have h1 : (Wbad.card : ℝ) ≤ (B : ℝ) * ((n : ℝ) / (B : ℝ) + 1) ^ 2 :=
        hcast.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
      have hB_ne : (B : ℝ) ≠ 0 := by positivity
      have hexpand : (B : ℝ) * ((n : ℝ) / (B : ℝ) + 1) ^ 2 =
          (n : ℝ) ^ 2 / (B : ℝ) + 2 * (n : ℝ) + (B : ℝ) := by field_simp [hB_ne]; ring
      rw [hexpand] at h1
      have ht1 : (n : ℝ) ^ 2 / (B : ℝ) ≤ δ / 4 * (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (B : ℝ))]
        have hB4' : 4 ≤ (B : ℝ) * δ := (div_le_iff₀ hδ).mp hB_real
        nlinarith [sq_nonneg (n : ℝ)]
      have hδn : 32 * (B : ℝ) ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp hn_ge
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
      have ht2 : 2 * (n : ℝ) ≤ δ / 8 * (n : ℝ) ^ 2 := by nlinarith
      have ht3 : (B : ℝ) ≤ δ / 8 * (n : ℝ) ^ 2 := by nlinarith
      linarith
    have hsub : Wbad ⊆ W := Finset.filter_subset _ _
    have hcard_sdiff : Wgood.card = W.card - Wbad.card := Finset.card_sdiff_of_subset hsub
    have hcard_le : Wbad.card ≤ W.card := Finset.card_le_card hsub
    have hR : (Wgood.card : ℝ) = (W.card : ℝ) - (Wbad.card : ℝ) := by
      rw [hcard_sdiff, Nat.cast_sub hcard_le]
    linarith
  -- Step 5: Pigeonhole over ordered 4-tuples of blocks (b0 < b1 < b2 < b3).
  let Tuples : Finset (Fin B × Fin B × Fin B × Fin B) :=
    Finset.univ.filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2)
  let Wt : (Fin B × Fin B × Fin B × Fin B) → Finset (Fin 3 → ℝ) := fun t =>
    Wgood.filter (fun w =>
      (∃ v ∈ V, orth w v ∧ β (chart v) = t.1) ∧
      (∃ v ∈ V, orth w v ∧ β (chart v) = t.2.1) ∧
      (∃ v ∈ V, orth w v ∧ β (chart v) = t.2.2.1) ∧
      (∃ v ∈ V, orth w v ∧ β (chart v) = t.2.2.2))
  have hcover : Wgood ⊆ Tuples.biUnion Wt := by
    intro w hw
    have hwW : w ∈ W := (Finset.mem_sdiff.mp hw).1
    have hnotbad : w ∉ Wbad := (Finset.mem_sdiff.mp hw).2
    have hge4 : 4 ≤ (V.filter (orth w)).card := (hW4 w hwW).2
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hge4
    have hinj : Set.InjOn (fun v => β (chart v)) (A : Set _) := by
      intro u hu v hv hβeq
      by_contra huv
      apply hnotbad
      exact Finset.mem_filter.mpr ⟨hwW, u, (Finset.mem_filter.mp (hAsub hu)).1,
        v, (Finset.mem_filter.mp (hAsub hv)).1, huv,
        (Finset.mem_filter.mp (hAsub hu)).2, (Finset.mem_filter.mp (hAsub hv)).2, hβeq⟩
    let Bset : Finset (Fin B) := A.image (fun v => β (chart v))
    have hBcard : Bset.card = 4 := by rw [Finset.card_image_of_injOn hinj, hAcard]
    let emb : Fin 4 ↪o Fin B := Bset.orderEmbOfFin hBcard
    let t := (emb 0, emb 1, emb 2, emb 3)
    have htMem : t ∈ Tuples := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      emb.strictMono (by decide), emb.strictMono (by decide), emb.strictMono (by decide)⟩
    have hmem_k : ∀ k : Fin 4, ∃ v ∈ V, orth w v ∧ β (chart v) = emb k := by
      intro k
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem Bset hBcard k) with ⟨v, hvA, hveq⟩
      exact ⟨v, (Finset.mem_filter.mp (hAsub hvA)).1, (Finset.mem_filter.mp (hAsub hvA)).2, hveq⟩
    exact Finset.mem_biUnion.mpr ⟨t, htMem, Finset.mem_filter.mpr
      ⟨hw, hmem_k 0, hmem_k 1, hmem_k 2, hmem_k 3⟩⟩
  have hTup_card : Tuples.card ≤ B ^ 4 := by
    calc Tuples.card ≤ (Finset.univ : Finset (Fin B × Fin B × Fin B × Fin B)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = B ^ 4 := by simp [Fintype.card_prod]; ring
  have hex_t : ∃ t ∈ Tuples, η * (n : ℝ) ^ 2 ≤ ((Wt t).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_le : (Wgood.card : ℝ) ≤ ∑ t ∈ Tuples, ((Wt t).card : ℝ) := by
      have h1 : Wgood.card ≤ ∑ t ∈ Tuples, (Wt t).card :=
        (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      exact_mod_cast h1
    by_cases hTne : Tuples.Nonempty
    · have hstrict : ∑ t ∈ Tuples, ((Wt t).card : ℝ) < ∑ _t ∈ Tuples, (η * (n : ℝ) ^ 2) :=
        Finset.sum_lt_sum_of_nonempty hTne hall
      rw [Finset.sum_const, nsmul_eq_mul] at hstrict
      have hTleR : (Tuples.card : ℝ) ≤ (B : ℝ) ^ 4 := by exact_mod_cast hTup_card
      have hprod : (Tuples.card : ℝ) * (η * (n : ℝ) ^ 2) ≤ δ / 2 * (n : ℝ) ^ 2 := by
        have hηeq : (B : ℝ) ^ 4 * (η * (n : ℝ) ^ 2) = δ / 2 * (n : ℝ) ^ 2 := by
          dsimp only [η]
          have hB4ne : (B : ℝ) ^ 4 ≠ 0 := by positivity
          field_simp [hB4ne]
        calc (Tuples.card : ℝ) * (η * (n : ℝ) ^ 2)
            ≤ (B : ℝ) ^ 4 * (η * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hTleR (by positivity)
          _ = δ / 2 * (n : ℝ) ^ 2 := hηeq
      linarith only [hWgood_ge, hsum_le, hstrict, hprod]
    · have hTe : Tuples = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
      have h0 : ∑ t ∈ Tuples, ((Wt t).card : ℝ) = 0 := by rw [hTe]; exact Finset.sum_empty
      have hpos : 0 < δ / 2 * (n : ℝ) ^ 2 := by positivity
      linarith only [hWgood_ge, hsum_le, h0, hpos]
  obtain ⟨⟨b0, b1, b2, b3⟩, htMem, hWt_ge⟩ := hex_t
  rcases (Finset.mem_filter.mp htMem).2 with ⟨hb01, hb12, hb23⟩
  let S := Wt (b0, b1, b2, b3)
  have hS_sub : S ⊆ W := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hS_ne : S.Nonempty := by
    refine Finset.card_pos.mp ?_
    have hpos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hWt_ge
    exact_mod_cast hpos
  -- Build strict slab boundaries c : Fin 5 → ℝ from the 4 blocks b0 < b1 < b2 < b3.
  let B0 := (V.filter (fun v => β (chart v) = b0)).image chart
  let B1 := (V.filter (fun v => β (chart v) = b1)).image chart
  let B2 := (V.filter (fun v => β (chart v) = b2)).image chart
  let B3 := (V.filter (fun v => β (chart v) = b3)).image chart
  obtain ⟨w0, hw0⟩ := hS_ne
  rcases (Finset.mem_filter.mp hw0).2 with ⟨⟨v0, hv0V, _, hv0b⟩, ⟨v1, hv1V, _, hv1b⟩,
    ⟨v2, hv2V, _, hv2b⟩, ⟨v3, hv3V, _, hv3b⟩⟩
  have hB0_ne : B0.Nonempty := ⟨chart v0, Finset.mem_image.mpr ⟨v0, Finset.mem_filter.mpr ⟨hv0V, hv0b⟩, rfl⟩⟩
  have hB1_ne : B1.Nonempty := ⟨chart v1, Finset.mem_image.mpr ⟨v1, Finset.mem_filter.mpr ⟨hv1V, hv1b⟩, rfl⟩⟩
  have hB2_ne : B2.Nonempty := ⟨chart v2, Finset.mem_image.mpr ⟨v2, Finset.mem_filter.mpr ⟨hv2V, hv2b⟩, rfl⟩⟩
  have hB3_ne : B3.Nonempty := ⟨chart v3, Finset.mem_image.mpr ⟨v3, Finset.mem_filter.mpr ⟨hv3V, hv3b⟩, rfl⟩⟩
  have hlt_blocks : ∀ x y : ℝ, β x < β y → x < y := by
    intro x y hlt; by_contra hle; push Not at hle; exact not_lt_of_ge (hβ_mono hle) hlt
  have h01 : B0.max' hB0_ne < B1.min' hB1_ne := by
    rcases Finset.mem_image.mp (Finset.max'_mem B0 hB0_ne) with ⟨x, hx, hxeq⟩
    rcases Finset.mem_image.mp (Finset.min'_mem B1 hB1_ne) with ⟨y, hy, hyeq⟩
    rw [← hxeq, ← hyeq]
    exact hlt_blocks _ _ (by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]; exact hb01)
  have h12 : B1.max' hB1_ne < B2.min' hB2_ne := by
    rcases Finset.mem_image.mp (Finset.max'_mem B1 hB1_ne) with ⟨x, hx, hxeq⟩
    rcases Finset.mem_image.mp (Finset.min'_mem B2 hB2_ne) with ⟨y, hy, hyeq⟩
    rw [← hxeq, ← hyeq]
    exact hlt_blocks _ _ (by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]; exact hb12)
  have h23 : B2.max' hB2_ne < B3.min' hB3_ne := by
    rcases Finset.mem_image.mp (Finset.max'_mem B2 hB2_ne) with ⟨x, hx, hxeq⟩
    rcases Finset.mem_image.mp (Finset.min'_mem B3 hB3_ne) with ⟨y, hy, hyeq⟩
    rw [← hxeq, ← hyeq]
    exact hlt_blocks _ _ (by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]; exact hb23)
  have hB0_le : B0.min' hB0_ne ≤ B0.max' hB0_ne := Finset.min'_le B0 _ (Finset.max'_mem B0 hB0_ne)
  have hB1_le : B1.min' hB1_ne ≤ B1.max' hB1_ne := Finset.min'_le B1 _ (Finset.max'_mem B1 hB1_ne)
  have hB2_le : B2.min' hB2_ne ≤ B2.max' hB2_ne := Finset.min'_le B2 _ (Finset.max'_mem B2 hB2_ne)
  have hB3_le : B3.min' hB3_ne ≤ B3.max' hB3_ne := Finset.min'_le B3 _ (Finset.max'_mem B3 hB3_ne)
  let c0 := B0.min' hB0_ne - 1
  let c1 := (B0.max' hB0_ne + B1.min' hB1_ne) / 2
  let c2 := (B1.max' hB1_ne + B2.min' hB2_ne) / 2
  let c3 := (B2.max' hB2_ne + B3.min' hB3_ne) / 2
  let c4 := B3.max' hB3_ne + 1
  let c : Fin 5 → ℝ := fun k => match k with
    | 0 => c0
    | 1 => c1
    | 2 => c2
    | 3 => c3
    | 4 => c4
  have hc01 : c0 < c1 := by dsimp only [c0, c1]; linarith
  have hc12 : c1 < c2 := by dsimp only [c1, c2]; linarith
  have hc23 : c2 < c3 := by dsimp only [c2, c3]; linarith
  have hc34 : c3 < c4 := by dsimp only [c3, c4]; linarith
  have hc_mono : StrictMono c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> try omega
    all_goals dsimp only [c]; linarith
  refine ⟨S, hS_sub, f, g, c, hc_mono, hg_ne, hWt_ge, ?_⟩
  intro w hw i
  rcases (Finset.mem_filter.mp hw).2 with ⟨h0, h1, h2, h3⟩
  fin_cases i
  · rcases h0 with ⟨v, hvV, horth, hvb⟩
    have hmem : chart v ∈ B0 := Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvV, hvb⟩, rfl⟩
    have hlo : B0.min' hB0_ne ≤ chart v := Finset.min'_le B0 _ hmem
    have hhi : chart v ≤ B0.max' hB0_ne := Finset.le_max' B0 _ hmem
    refine ⟨v, hvV, horth, ?_, ?_⟩
    · change c0 < chart v; dsimp only [c0]; linarith
    · change chart v < c1; dsimp only [c1]; linarith
  · rcases h1 with ⟨v, hvV, horth, hvb⟩
    have hmem : chart v ∈ B1 := Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvV, hvb⟩, rfl⟩
    have hlo : B1.min' hB1_ne ≤ chart v := Finset.min'_le B1 _ hmem
    have hhi : chart v ≤ B1.max' hB1_ne := Finset.le_max' B1 _ hmem
    refine ⟨v, hvV, horth, ?_, ?_⟩
    · change c1 < chart v; dsimp only [c1]; linarith
    · change chart v < c2; dsimp only [c2]; linarith
  · rcases h2 with ⟨v, hvV, horth, hvb⟩
    have hmem : chart v ∈ B2 := Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvV, hvb⟩, rfl⟩
    have hlo : B2.min' hB2_ne ≤ chart v := Finset.min'_le B2 _ hmem
    have hhi : chart v ≤ B2.max' hB2_ne := Finset.le_max' B2 _ hmem
    refine ⟨v, hvV, horth, ?_, ?_⟩
    · change c2 < chart v; dsimp only [c2]; linarith
    · change chart v < c3; dsimp only [c3]; linarith
  · rcases h3 with ⟨v, hvV, horth, hvb⟩
    have hmem : chart v ∈ B3 := Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvV, hvb⟩, rfl⟩
    have hlo : B3.min' hB3_ne ≤ chart v := Finset.min'_le B3 _ hmem
    have hhi : chart v ≤ B3.max' hB3_ne := Finset.le_max' B3 _ hmem
    refine ⟨v, hvV, horth, ?_, ?_⟩
    · change c3 < chart v; dsimp only [c3]; linarith
    · change chart v < c4; dsimp only [c4]; linarith
