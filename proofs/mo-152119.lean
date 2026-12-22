import OMAStatements.S_mo_152119

open OMA.S_mo_152119
open Set Metric
open scoped NNReal Topology ContDiff

lemma mo152119_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : ℝ → E →L[ℝ] E) (s e t₀ M : ℝ) (hst : s ≤ t₀) (hte : t₀ ≤ e)
    (hB : ContinuousOn B (Icc s e)) (hM : ∀ t ∈ Icc s e, ‖B t‖ ≤ M)
    (hMe : 2 * M * (e - s) ≤ 1) (x : E) :
    ∃ α : ℝ → E, α t₀ = x ∧ ∀ t ∈ Icc s e, HasDerivWithinAt α (B t (α t)) (Icc s e) t := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM t₀ ⟨hst, hte⟩)
  have hR : 0 < ‖x‖ + 1 := by positivity
  set R : ℝ := ‖x‖ + 1 with hRdef
  have hf : IsPicardLindelof (fun (t : ℝ) (y : E) => B t y) (⟨t₀, ⟨hst, hte⟩⟩ : Icc s e) (0 : E)
      (2 * R).toNNReal R.toNNReal (2 * M * R).toNNReal M.toNNReal := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      have h1 : LipschitzWith ‖B t‖₊ (B t) := (B t).lipschitz
      have h2 : ‖B t‖₊ ≤ M.toNNReal := by
        rw [← NNReal.coe_le_coe]
        simp only [coe_nnnorm, Real.coe_toNNReal _ hM0]
        exact hM t ht
      exact (h1.weaken h2).lipschitzOnWith
    · intro y _
      exact hB.clm_apply continuousOn_const
    · intro t ht y hy
      rw [mem_closedBall_zero_iff] at hy
      have hy' : ‖y‖ ≤ 2 * R := by
        rwa [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 2 * R)] at hy
      calc ‖B t y‖ ≤ ‖B t‖ * ‖y‖ := (B t).le_opNorm y
        _ ≤ M * (2 * R) := mul_le_mul (hM t ht) hy' (norm_nonneg _) hM0
        _ = ((2 * M * R).toNNReal : ℝ) := by
          rw [Real.coe_toNNReal _ (by positivity)]; ring
    · rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hR.le,
        Real.coe_toNNReal _ (by positivity)]
      have : max (e - t₀) (t₀ - s) ≤ e - s := max_le (by linarith) (by linarith)
      calc 2 * M * R * max (e - t₀) (t₀ - s) ≤ 2 * M * R * (e - s) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = R * (2 * M * (e - s)) := by ring
        _ ≤ R * 1 := mul_le_mul_of_nonneg_left hMe hR.le
        _ = 2 * R - R := by ring
  have hx : x ∈ closedBall (0 : E) (R.toNNReal : ℝ) := by
    rw [mem_closedBall_zero_iff, Real.coe_toNNReal _ hR.le]
    simp [hRdef]
  obtain ⟨α, hα0, hα⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt hx
  exact ⟨α, hα0, hα⟩

lemma mo152119_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (a s e : ℝ) (has : a ≤ s) (hse : s ≤ e) (α β : ℝ → E)
    (hα : ∀ t ∈ Icc a s, HasDerivWithinAt α (F t (α t)) (Icc a s) t)
    (hβ : ∀ t ∈ Icc s e, HasDerivWithinAt β (F t (β t)) (Icc s e) t)
    (hs : α s = β s) :
    ∃ γ : ℝ → E, (∀ t ∈ Icc a s, γ t = α t) ∧ (∀ t ∈ Icc s e, γ t = β t) ∧
      ∀ t ∈ Icc a e, HasDerivWithinAt γ (F t (γ t)) (Icc a e) t := by
  classical
  refine ⟨fun t => if t ≤ s then α t else β t, ?_, ?_, ?_⟩
  · intro t ht
    simp [ht.2]
  · intro t ht
    by_cases h : t ≤ s
    · have : t = s := le_antisymm h ht.1
      subst this
      simp [hs]
    · simp [h]
  · intro t ht
    rcases lt_trichotomy t s with h | h | h
    · have h1 := hα t ⟨ht.1, h.le⟩
      have hmem : Icc a s ∈ 𝓝[Icc a e] t := by
        have : ∀ᶠ y in 𝓝[Icc a e] t, y ∈ Icc a s := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h), self_mem_nhdsWithin] with y h1 h2
          exact ⟨h2.1, le_of_lt h1⟩
        exact this
      have h2 := h1.mono_of_mem_nhdsWithin hmem
      have h3 : (fun t => if t ≤ s then α t else β t) =ᶠ[𝓝[Icc a e] t] α := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with y hy
        have hy' : y ≤ s := le_of_lt hy
        simp [hy']
      have hee : (if t ≤ s then α t else β t) = α t := by simp [h.le]
      show HasDerivWithinAt _ (F t (if t ≤ s then α t else β t)) _ _
      rw [hee]
      exact h2.congr_of_eventuallyEq h3 (by simp [h.le])
    · subst t
      have hl := (hα s ⟨has, le_rfl⟩).congr (f₁ := fun t => if t ≤ s then α t else β t)
        (fun y hy => by simp [hy.2]) (by simp)
      have hr := (hβ s ⟨le_rfl, hse⟩).congr (f₁ := fun t => if t ≤ s then α t else β t)
        (fun y hy => by
          by_cases hh : y ≤ s
          · have : y = s := le_antisymm hh hy.1
            subst this
            simp [hs]
          · simp [hh]) (by simp [hs])
      have hee : (fun t => if t ≤ s then α t else β t) s = α s := by simp
      have hl' : HasDerivWithinAt (fun t => if t ≤ s then α t else β t)
          (F s ((fun t => if t ≤ s then α t else β t) s)) (Icc a s) s := by
        rw [hee]; exact hl
      have hr' : HasDerivWithinAt (fun t => if t ≤ s then α t else β t)
          (F s ((fun t => if t ≤ s then α t else β t) s)) (Icc s e) s := by
        rw [hee, hs]; exact hr
      have := hl'.union hr'
      rwa [Icc_union_Icc_eq_Icc has hse] at this
    · have h1 := hβ t ⟨h.le, ht.2⟩
      have hmem : Icc s e ∈ 𝓝[Icc a e] t := by
        have : ∀ᶠ y in 𝓝[Icc a e] t, y ∈ Icc s e := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h), self_mem_nhdsWithin] with y h1 h2
          exact ⟨le_of_lt h1, h2.2⟩
        exact this
      have h2 := h1.mono_of_mem_nhdsWithin hmem
      have h3 : (fun t => if t ≤ s then α t else β t) =ᶠ[𝓝[Icc a e] t] β := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with y hy
        have : ¬ y ≤ s := not_le.mpr hy
        simp [this]
      have hn : ¬ t ≤ s := not_le.mpr h
      have hee : (if t ≤ s then α t else β t) = β t := by simp [hn]
      show HasDerivWithinAt _ (F t (if t ≤ s then α t else β t)) _ _
      rw [hee]
      exact h2.congr_of_eventuallyEq h3 (by simp [hn])

lemma mo152119_exists_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : ℝ → E →L[ℝ] E) (b : ℝ) (hb : 0 ≤ b) (hB : ContinuousOn B (Icc (-b) b)) (x : E) :
    ∃ α : ℝ → E, α 0 = x ∧
      ∀ t ∈ Icc (-b) b, HasDerivWithinAt α (B t (α t)) (Icc (-b) b) t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  set M : ℝ := max C 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMC : ∀ t ∈ Icc (-b) b, ‖B t‖ ≤ M := fun t ht => (hC t ht).trans (le_max_left _ _)
  set δ : ℝ := 1 / (2 * (M + 1)) with hδdef
  have hδpos : 0 < δ := by positivity
  have hδM : 2 * M * δ ≤ 1 := by
    rw [hδdef, mul_one_div, div_le_one (by positivity)]
    linarith
  have key : ∀ k : ℕ, ∃ α : ℝ → E, α 0 = x ∧ ∀ t ∈ Icc (-(min b (k * δ))) (min b (k * δ)),
      HasDerivWithinAt α (B t (α t)) (Icc (-(min b (k * δ))) (min b (k * δ))) t := by
    intro k
    induction k with
    | zero =>
      have h0 : min b (((0 : ℕ) : ℝ) * δ) = 0 := by simp [hb]
      rw [h0]
      obtain ⟨α, hα0, hα⟩ := mo152119_step B 0 0 0 M le_rfl le_rfl
        (hB.mono (by intro t ht; simp at ht; subst ht; simp [hb]))
        (fun t ht => hMC t (by simp at ht; subst ht; simp [hb])) (by simp) x
      exact ⟨α, hα0, by simpa using hα⟩
    | succ k ih =>
      obtain ⟨α, hα0, hα⟩ := ih
      set c : ℝ := min b (k * δ) with hc
      set c' : ℝ := min b (((k + 1 : ℕ) : ℝ) * δ) with hc'
      have hc0 : 0 ≤ c := le_min hb (by positivity)
      have hcc' : c ≤ c' := by
        apply min_le_min le_rfl
        push_cast
        nlinarith
      have hc'b : c' ≤ b := min_le_left _ _
      have hc'c : c' - c ≤ δ := by
        have h1 : c' ≤ (k + 1 : ℕ) * δ := min_le_right _ _
        have h2 : c = min b (k * δ) := hc
        rcases min_cases b (k * δ) with ⟨h3, _⟩ | ⟨h3, h4⟩
        · have : c = b := by rw [hc, h3]
          linarith
        · have : c = k * δ := by rw [hc, h3]
          push_cast at h1
          linarith
      have hsub1 : Icc c c' ⊆ Icc (-b) b := Icc_subset_Icc (by linarith) hc'b
      have hsub2 : Icc (-c') (-c) ⊆ Icc (-b) b := Icc_subset_Icc (by linarith) (by linarith)
      have hlen : 2 * M * (c' - c) ≤ 1 := by
        calc 2 * M * (c' - c) ≤ 2 * M * δ := mul_le_mul_of_nonneg_left hc'c (by positivity)
          _ ≤ 1 := hδM
      obtain ⟨β, hβ0, hβ⟩ := mo152119_step B c c' c M le_rfl hcc' (hB.mono hsub1)
        (fun t ht => hMC t (hsub1 ht)) hlen (α c)
      obtain ⟨β', hβ'0, hβ'⟩ := mo152119_step B (-c') (-c) (-c) M (by linarith) le_rfl
        (hB.mono hsub2) (fun t ht => hMC t (hsub2 ht)) (by
          calc 2 * M * (-c - -c') = 2 * M * (c' - c) := by ring
            _ ≤ 1 := hlen) (α (-c))
      obtain ⟨γ1, hγ1a, hγ1b, hγ1⟩ := mo152119_glue (fun t y => B t y) (-c) c c'
        (by linarith) hcc' α β hα hβ hβ0.symm
      obtain ⟨γ2, hγ2a, hγ2b, hγ2⟩ := mo152119_glue (fun t y => B t y) (-c') (-c) c'
        (by linarith) (by linarith) β' γ1 hβ' hγ1 (by
          rw [hβ'0, hγ1a (-c) ⟨le_rfl, by linarith⟩])
      refine ⟨γ2, ?_, hγ2⟩
      rw [hγ2b 0 ⟨by linarith, hc0.trans hcc'⟩, hγ1a 0 ⟨by linarith, hc0⟩, hα0]
  obtain ⟨k, hk⟩ := exists_nat_ge (b / δ)
  have hbk : b ≤ k * δ := (div_le_iff₀ hδpos).mp hk
  have hmin : min b (k * δ) = b := min_eq_left hbk
  obtain ⟨α, hα0, hα⟩ := key k
  rw [hmin] at hα
  exact ⟨α, hα0, hα⟩

lemma mo152119_exists_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : ℝ → E →L[ℝ] E) (ε : ℝ) (hε : 0 < ε) (hB : ContinuousOn B (Ioo (-ε) ε)) (x : E) :
    ∃ ψ : ℝ → E, ψ 0 = x ∧ ∀ t ∈ Ioo (-ε) ε, HasDerivAt ψ (B t (ψ t)) t := by
  classical
  have H : ∀ b : ℝ, ∃ α : ℝ → E, (0 < b → b < ε →
      α 0 = x ∧ ∀ t ∈ Ioo (-b) b, HasDerivAt α (B t (α t)) t) := by
    intro b
    by_cases hb : 0 < b ∧ b < ε
    · obtain ⟨α, h0, h⟩ := mo152119_exists_Icc B b hb.1.le
        (hB.mono (Icc_subset_Ioo (by linarith) hb.2)) x
      refine ⟨α, fun _ _ => ⟨h0, fun t ht => ?_⟩⟩
      exact (h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    · exact ⟨fun _ => x, fun h1 h2 => absurd ⟨h1, h2⟩ hb⟩
  choose G hG using H
  have uniq : ∀ b b' : ℝ, 0 < b → b ≤ b' → b' < ε → ∀ t ∈ Ioo (-b) b, G b t = G b' t := by
    intro b b' hb hbb' hb'
    have hbε : b < ε := lt_of_le_of_lt hbb' hb'
    have hBc : ContinuousOn B (Icc (-b) b) := hB.mono (Icc_subset_Ioo (by linarith) hbε)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
    have hC0 : ∀ t ∈ Icc (-b) b, ‖B t‖ ≤ max C 0 := fun t ht => (hC t ht).trans (le_max_left _ _)
    have key := ODE_solution_unique_of_mem_Ioo (v := fun t y => B t y) (s := fun _ => univ)
      (K := (max C 0).toNNReal) (f := G b) (g := G b') (t₀ := 0) (a := -b) (b := b)
      (fun t ht => by
        have h1 : LipschitzWith ‖B t‖₊ (B t) := (B t).lipschitz
        have h2 : ‖B t‖₊ ≤ (max C 0).toNNReal := by
          rw [← NNReal.coe_le_coe]
          simp only [coe_nnnorm, Real.coe_toNNReal _ (le_max_right C 0)]
          exact hC0 t (Ioo_subset_Icc_self ht)
        exact (h1.weaken h2).lipschitzOnWith)
      ⟨by linarith, hb⟩
      (fun t ht => ⟨((hG b hb hbε).2 t ht), mem_univ _⟩)
      (fun t ht => ⟨((hG b' (by linarith) hb').2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩),
        mem_univ _⟩)
      (by rw [(hG b hb hbε).1, (hG b' (by linarith) hb').1])
    exact fun t ht => key ht
  have pair : ∀ b b' : ℝ, 0 < b → 0 < b' → b < ε → b' < ε → ∀ t : ℝ, |t| < b → |t| < b' →
      G b t = G b' t := by
    intro b b' hb hb' hbε hb'ε t htb htb'
    rcases le_total b b' with h | h
    · exact uniq b b' hb h hb'ε t (abs_lt.mp htb)
    · exact (uniq b' b hb' h hbε t (abs_lt.mp htb')).symm
  refine ⟨fun t => G ((|t| + ε) / 2) t, ?_, ?_⟩
  · simp only [abs_zero, zero_add]
    exact (hG (ε / 2) (by linarith) (by linarith)).1
  · intro t ht
    have habs : |t| < ε := abs_lt.mpr ⟨ht.1, ht.2⟩
    set b0 : ℝ := (|t| + ε) / 2 with hb0
    have hb0pos : 0 < b0 := by positivity
    have hb0ε : b0 < ε := by rw [hb0]; linarith
    have htb0 : |t| < b0 := by rw [hb0]; linarith
    have hder := (hG b0 hb0pos hb0ε).2 t (abs_lt.mp htb0 |> fun h => ⟨h.1, h.2⟩)
    have hev : (fun s => G ((|s| + ε) / 2) s) =ᶠ[𝓝 t] G b0 := by
      have hnb : Ioo (-b0) b0 ∈ 𝓝 t := Ioo_mem_nhds (abs_lt.mp htb0).1 (abs_lt.mp htb0).2
      filter_upwards [hnb] with s hs
      have hs' : |s| < b0 := abs_lt.mpr ⟨hs.1, hs.2⟩
      have hsε : |s| < ε := lt_trans hs' hb0ε
      exact pair ((|s| + ε) / 2) b0 (by positivity) hb0pos (by linarith) hb0ε s
        (by linarith) hs'
    have hψt : G ((|t| + ε) / 2) t = G b0 t := hev.eq_of_nhds
    have := hder.congr_of_eventuallyEq hev
    simpa [hψt] using this

lemma mo152119_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (ε : ℝ) (η : Fin m → ℝ → E)
    (hη : ∀ i, ContDiffOn ℝ ∞ (η i) (Ioo (-ε) ε)) (ψ : ℝ → E)
    (hψ : ∀ t ∈ Ioo (-ε) ε,
      HasDerivAt ψ (-∑ i, inner ℝ (deriv (η i) t) (ψ t) • η i t) t) :
    ContDiffOn ℝ ∞ ψ (Ioo (-ε) ε) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr (fun t ht => (hψ t ht).continuousAt.continuousWithinAt)
  | succ k ih =>
    have hdiff : DifferentiableOn ℝ ψ (Ioo (-ε) ε) :=
      fun t ht => (hψ t ht).differentiableAt.differentiableWithinAt
    have hk : ∀ i, ContDiffOn ℝ k (deriv (η i)) (Ioo (-ε) ε) := fun i =>
      (hη i).deriv_of_isOpen isOpen_Ioo (by
        have : ((k : ℕ∞) + 1 : ℕ∞) ≤ ⊤ := le_top
        exact_mod_cast this)
    have hk' : ∀ i, ContDiffOn ℝ k (η i) (Ioo (-ε) ε) := fun i =>
      (hη i).of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    have hg : ContDiffOn ℝ k (fun t => -∑ i, inner ℝ (deriv (η i) t) (ψ t) • η i t)
        (Ioo (-ε) ε) := by
      apply ContDiffOn.neg
      apply ContDiffOn.sum
      intro i _
      exact (ContDiffOn.inner ℝ (hk i) ih).smul (hk' i)
    have hd : ContDiffOn ℝ k (deriv ψ) (Ioo (-ε) ε) :=
      hg.congr (fun t ht => (hψ t ht).deriv)
    have : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) ψ (Ioo (-ε) ε) :=
      (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
        ⟨hdiff, fun h => by simp at h, hd⟩
    exact_mod_cast this

theorem OMA.solution : type_of% @OMA.S_mo_152119.main := by
  intro m r ε hε η hη horth
  classical
  have h0S : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hdη : ∀ i, ∀ t ∈ Ioo (-ε) ε, HasDerivAt (η i) (deriv (η i) t) t := by
    intro i t ht
    have : DifferentiableAt ℝ (η i) t :=
      ((hη i).contDiffAt (Ioo_mem_nhds ht.1 ht.2)).differentiableAt (by simp)
    exact this.hasDerivAt
  have hηc : ∀ i, ContinuousOn (deriv (η i)) (Ioo (-ε) ε) := fun i =>
    ((hη i).deriv_of_isOpen isOpen_Ioo (m := 0) (by
      have : ((0 : ℕ∞) + 1 : ℕ∞) ≤ ⊤ := le_top
      exact_mod_cast this)).continuousOn
  let B : ℝ → EuclideanSpace ℝ (Fin (m + r)) →L[ℝ] EuclideanSpace ℝ (Fin (m + r)) := fun t =>
    -∑ i, ContinuousLinearMap.smulRightL ℝ _ _ (innerSL ℝ (deriv (η i) t)) (η i t)
  have hBapp : ∀ t y, B t y = -∑ i, inner ℝ (deriv (η i) t) y • η i t := by
    intro t y
    simp [B]
  have hBc : ContinuousOn B (Ioo (-ε) ε) := by
    have h1 : ∀ i ∈ Finset.univ, ContinuousOn (fun t =>
        ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (m + r)))
          (EuclideanSpace ℝ (Fin (m + r))) (innerSL ℝ (deriv (η i) t)) (η i t))
        (Ioo (-ε) ε) := by
      intro i _
      have hc : ContinuousOn (fun t => innerSL ℝ (deriv (η i) t)) (Ioo (-ε) ε) :=
        (innerSL ℝ).continuous.comp_continuousOn (hηc i)
      exact (continuousOn_const.clm_apply hc).clm_apply ((hη i).continuousOn)
    exact (continuousOn_finsetSum _ h1).neg
  -- initial frame
  have hli : LinearIndependent ℝ (fun i => η i 0) := (horth 0 h0S).linearIndependent
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => η i 0))ᗮ = r := by
    have h1 := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ (Set.range fun i => η i 0))
    have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => η i 0)) = m := by
      rw [finrank_span_eq_card hli]; simp
    have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + r))) = m + r := by simp
    omega
  let b := (stdOrthonormalBasis ℝ (Submodule.span ℝ (Set.range fun i => η i 0))ᗮ).reindex
    (finCongr hfin)
  let ψ0 : Fin r → EuclideanSpace ℝ (Fin (m + r)) := fun j => (b j : EuclideanSpace ℝ (Fin (m + r)))
  have hψ0o : Orthonormal ℝ ψ0 :=
    b.orthonormal.comp_linearIsometry (Submodule.span ℝ (Set.range fun i => η i 0))ᗮ.subtypeₗᵢ
  have hψ0p : ∀ i j, inner ℝ (η i 0) (ψ0 j) = 0 := fun i j =>
    (Submodule.mem_orthogonal _ _).mp (b j).2 (η i 0) (Submodule.subset_span ⟨i, rfl⟩)
  choose Ψ hΨ0 hΨ using fun j => mo152119_exists_Ioo B ε hε hBc (ψ0 j)
  have hΨ' : ∀ j, ∀ t ∈ Ioo (-ε) ε,
      HasDerivAt (Ψ j) (-∑ i, inner ℝ (deriv (η i) t) (Ψ j t) • η i t) t := by
    intro j t ht
    have := hΨ j t ht
    rwa [hBapp] at this
  have hperp : ∀ j i, ∀ t ∈ Ioo (-ε) ε, inner ℝ (η i t) (Ψ j t) = 0 := by
    intro j i t ht
    have hc : ∀ s ∈ Ioo (-ε) ε, HasDerivAt (fun t => inner ℝ (η i t) (Ψ j t)) 0 s := by
      intro s hs
      have h := HasDerivAt.inner ℝ (hdη i s hs) (hΨ' j s hs)
      have e : inner ℝ (η i s) (-∑ k, inner ℝ (deriv (η k) s) (Ψ j s) • η k s) +
          inner ℝ (deriv (η i) s) (Ψ j s) = 0 := by
        rw [inner_neg_right, inner_sum]
        simp_rw [inner_smul_right]
        have := orthonormal_iff_ite.mp (horth s hs)
        simp [this]
      rwa [e] at h
    have hd : DifferentiableOn ℝ (fun t => inner ℝ (η i t) (Ψ j t)) (Ioo (-ε) ε) :=
      fun s hs => (hc s hs).differentiableAt.differentiableWithinAt
    have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd
      (fun s hs => (hc s hs).deriv) h0S ht
    rw [← this]
    simp only [hΨ0]
    exact hψ0p i j
  have hconst : ∀ a c, ∀ t ∈ Ioo (-ε) ε, inner ℝ (Ψ a t) (Ψ c t) = inner ℝ (ψ0 a) (ψ0 c) := by
    intro a c t ht
    have hc : ∀ s ∈ Ioo (-ε) ε, HasDerivAt (fun t => inner ℝ (Ψ a t) (Ψ c t)) 0 s := by
      intro s hs
      have h := HasDerivAt.inner ℝ (hΨ' a s hs) (hΨ' c s hs)
      have e1 : ∀ k, inner ℝ (Ψ a s) (η k s) = 0 := fun k => by
        rw [real_inner_comm]; exact hperp a k s hs
      have e2 : ∀ k, inner ℝ (η k s) (Ψ c s) = 0 := fun k => hperp c k s hs
      have e : inner ℝ (Ψ a s) (-∑ k, inner ℝ (deriv (η k) s) (Ψ c s) • η k s) +
          inner ℝ (-∑ k, inner ℝ (deriv (η k) s) (Ψ a s) • η k s) (Ψ c s) = 0 := by
        simp [inner_neg_right, inner_neg_left, inner_sum, sum_inner, real_inner_smul_right,
          real_inner_smul_left, e1, e2]
      rwa [e] at h
    have hd : DifferentiableOn ℝ (fun t => inner ℝ (Ψ a t) (Ψ c t)) (Ioo (-ε) ε) :=
      fun s hs => (hc s hs).differentiableAt.differentiableWithinAt
    have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd
      (fun s hs => (hc s hs).deriv) h0S ht
    rw [← this]
    simp only [hΨ0]
  refine ⟨Ψ, fun j => mo152119_smooth ε η hη (Ψ j) (hΨ' j), ?_, fun t ht i j => hperp j i t ht⟩
  intro t ht
  rw [orthonormal_iff_ite]
  intro a c
  rw [hconst a c t ht]
  exact orthonormal_iff_ite.mp hψ0o a c
