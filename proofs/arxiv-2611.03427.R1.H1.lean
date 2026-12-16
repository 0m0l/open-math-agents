import OMAReductions.R_arxiv_2611_03427_R1

-- Credit: @dynamicwebpaige

/-
Complete proof of `OMA.R_arxiv_2611_03427_R1.H1` (finite-dimensional signed
rearrangement bound for all `d ≤ D`, with explicit constant `C(D) = 2 * D + 1`).

Proof outline (elementary linear-algebraic Steinitz / Grinberg–Sevastyanov):
1. Sign balancing: starting from zero weights in `[-1, 1]`, repeatedly move in
   the kernel of `t ↦ ∑ t_i v_i` until at most `d` weights lie strictly in
   `(-1, 1)`, then round each remaining weight to `±1`. This yields signs
   `ε_i ∈ {-1, 1}` with `‖∑ ε_i v_i‖ ≤ d`.
2. Grinberg–Sevastyanov backward peeling: setting `w_i = ε_i v_i` and
   `s = ∑ w_i`, for `n > d + 1` we inductively construct a permutation from the
   back (`k = n` down to `k = d + 1`) maintaining weights `λ_i ∈ [0, 1]` on the
   remaining `k` indices with `∑ λ_i = k - (d + 1)` and
   `∑ λ_i w_i = ((k - (d + 1)) / n) • s`. Moving in the kernel of the `(d + 1)`
   linear constraints leaves at most `d + 1` fractional weights, forcing some
   weight to vanish; erasing that index and rescaling preserves the invariant
   and bounds every partial sum in norm by `d + (d + 1) = 2 * d + 1`.
-/

namespace OMA.Proof_arxiv_2611_03427_R1_H1

open scoped BigOperators

private lemma exists_ne_zero_map_eq_zero {U V : Type*}
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (L : U →ₗ[ℝ] V) (h : Module.finrank ℝ V < Module.finrank ℝ U) :
    ∃ x : U, x ≠ 0 ∧ L x = 0 := by
  by_contra hnone
  push Not at hnone
  have hinj : Function.Injective L := by
    intro a b hab
    have hsub : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
    by_contra hne
    exact hnone (a - b) (sub_ne_zero.mpr hne) hsub
  have hle : Module.finrank ℝ U ≤ Module.finrank ℝ V :=
    L.finrank_le_finrank_of_injective hinj
  omega

/-- Linear-algebraic reduction of strictly interior weights in `[-1, 1]` for a
zero linear combination in `ℝ^d`: we can reduce to at most `d` coordinates in
`(-1, 1)`. -/
private lemma reduce_free_signed {d n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∀ m : ℕ, ∀ lam : Fin n → ℝ,
      (∀ i, -1 ≤ lam i ∧ lam i ≤ 1) →
      (∑ i : Fin n, lam i • v i = 0) →
      (Finset.univ.filter (fun i : Fin n => -1 < lam i ∧ lam i < 1)).card ≤ m →
      ∃ lam' : Fin n → ℝ,
        (∀ i, -1 ≤ lam' i ∧ lam' i ≤ 1) ∧
        (∑ i : Fin n, lam' i • v i = 0) ∧
        (Finset.univ.filter (fun i : Fin n => -1 < lam' i ∧ lam' i < 1)).card ≤ d := by
  intro m
  induction m with
  | zero =>
    intro lam hlam hsum hcard
    exact ⟨lam, hlam, hsum, by omega⟩
  | succ m ih =>
    intro lam hlam hsum hcard
    set F : Finset (Fin n) :=
      Finset.univ.filter (fun i : Fin n => -1 < lam i ∧ lam i < 1) with hF_def
    by_cases hFd : F.card ≤ d
    · exact ⟨lam, hlam, hsum, hFd⟩
    have hdF : d < F.card := Nat.lt_of_not_ge hFd
    let L : ({i : Fin n // i ∈ F} → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun t => ∑ i : {i : Fin n // i ∈ F}, t i • v i.1
        map_add' := fun t₁ t₂ => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c t => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hrank :
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) <
          Module.finrank ℝ ({i : Fin n // i ∈ F} → ℝ) := by
      rw [finrank_euclideanSpace_fin, Module.finrank_pi, Fintype.card_coe]
      exact hdF
    obtain ⟨t₀, ht₀_ne, ht₀_ker⟩ := exists_ne_zero_map_eq_zero L hrank
    let T : Fin n → ℝ := fun i => if h : i ∈ F then t₀ ⟨i, h⟩ else 0
    have hT_zero : ∀ i, i ∉ F → T i = 0 := fun i hi => dif_neg hi
    have hT_sum : ∑ i : Fin n, T i • v i = 0 := by
      have hsub : ∑ i : Fin n, T i • v i = ∑ i ∈ F, T i • v i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ F) fun i _ hi => ?_
        rw [hT_zero i hi, zero_smul]
      rw [hsub, ← Finset.sum_attach F (fun i => T i • v i)]
      have heq :
          ∑ i ∈ F.attach, T i.1 • v i.1 = ∑ i : {i : Fin n // i ∈ F}, t₀ i • v i.1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [T, i.2]
      rw [heq]
      exact ht₀_ker
    set Snz : Finset (Fin n) := F.filter (fun i => T i ≠ 0) with hSnz_def
    have hSnz_ne : Snz.Nonempty := by
      have hex : ∃ x : {i : Fin n // i ∈ F}, t₀ x ≠ 0 := Function.ne_iff.mp ht₀_ne
      obtain ⟨⟨i, hi⟩, hti⟩ := hex
      refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
      simpa [T, hi] using hti
    let step : Fin n → ℝ :=
      fun i => if 0 < T i then (1 - lam i) / T i else (-1 - lam i) / T i
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image Snz step hSnz_ne
    have hi₀_F : i₀ ∈ F := (Finset.mem_filter.mp hi₀_mem).1
    have hi₀_T : T i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_lam : -1 < lam i₀ ∧ lam i₀ < 1 := (Finset.mem_filter.mp hi₀_F).2
    set α : ℝ := step i₀ with hα_def
    have hα_pos : 0 < α := by
      rw [hα_def]
      rcases lt_or_gt_of_ne hi₀_T with hneg | hpos
      · have hnot : ¬ 0 < T i₀ := not_lt_of_gt hneg
        simp only [step, if_neg hnot]
        exact div_pos_of_neg_of_neg (by linarith) hneg
      · simp only [step, if_pos hpos]
        exact div_pos (by linarith) hpos
    let lam₁ : Fin n → ℝ := fun i => lam i + α * T i
    have hlam₁_bounds : ∀ i, -1 ≤ lam₁ i ∧ lam₁ i ≤ 1 := by
      intro i
      by_cases hTi : T i = 0
      · simpa [lam₁, hTi] using hlam i
      · have hiF : i ∈ F := by
          by_contra hnot
          exact hTi (hT_zero i hnot)
        have hiSnz : i ∈ Snz := Finset.mem_filter.mpr ⟨hiF, hTi⟩
        have hle : α ≤ step i := hi₀_min i hiSnz
        have hilam : -1 < lam i ∧ lam i < 1 := (Finset.mem_filter.mp hiF).2
        rcases lt_or_gt_of_ne hTi with hneg | hpos
        · have hnot : ¬ 0 < T i := not_lt_of_gt hneg
          simp only [step, if_neg hnot] at hle
          have h1 : α * T i ≥ -1 - lam i := by
            have := mul_le_mul_of_nonpos_right hle (le_of_lt hneg)
            rwa [div_mul_cancel₀ _ (ne_of_lt hneg)] at this
          have h2 : α * T i < 0 := mul_neg_of_pos_of_neg hα_pos hneg
          exact ⟨by linarith [lam₁], by linarith [lam₁]⟩
        · simp only [step, if_pos hpos] at hle
          have h1 : α * T i ≤ 1 - lam i := by
            have := mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
            rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
          have h2 : 0 < α * T i := mul_pos hα_pos hpos
          exact ⟨by linarith [lam₁], by linarith [lam₁]⟩
    have hlam₁_sum : ∑ i : Fin n, lam₁ i • v i = 0 := by
      have h1 :
          ∑ i : Fin n, lam₁ i • v i =
            ∑ i : Fin n, lam i • v i + α • ∑ i : Fin n, T i • v i := by
        simp only [lam₁, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      rw [h1, hsum, hT_sum, smul_zero, add_zero]
    set F₁ : Finset (Fin n) :=
      Finset.univ.filter (fun i : Fin n => -1 < lam₁ i ∧ lam₁ i < 1) with hF₁_def
    have hF₁_sub : F₁ ⊆ F := by
      intro i hi
      by_contra hnot
      have hTi : T i = 0 := hT_zero i hnot
      have h1 : -1 < lam₁ i ∧ lam₁ i < 1 := (Finset.mem_filter.mp hi).2
      have h2 : -1 < lam i ∧ lam i < 1 := by simpa [lam₁, hTi] using h1
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩)
    have hi₀_not_F₁ : i₀ ∉ F₁ := by
      intro hmem
      have h1 : -1 < lam₁ i₀ ∧ lam₁ i₀ < 1 := (Finset.mem_filter.mp hmem).2
      rcases lt_or_gt_of_ne hi₀_T with hneg | hpos
      · have hnot : ¬ 0 < T i₀ := not_lt_of_gt hneg
        have hval : lam₁ i₀ = -1 := by
          simp only [lam₁, hα_def, step, if_neg hnot]
          rw [div_mul_cancel₀ _ (ne_of_lt hneg)]
          ring
        linarith
      · have hval : lam₁ i₀ = 1 := by
          simp only [lam₁, hα_def, step, if_pos hpos]
          rw [div_mul_cancel₀ _ (ne_of_gt hpos)]
          ring
        linarith
    have hF₁_lt : F₁.card < F.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hF₁_sub, fun heq => hi₀_not_F₁ (heq ▸ hi₀_F)⟩)
    have hF₁_le : F₁.card ≤ m := by omega
    exact ih lam₁ hlam₁_bounds hlam₁_sum hF₁_le

/-- Sign-balancing lemma: any finite family of unit-ball vectors in `ℝ^d`
admits signs `ε_i ∈ {-1, 1}` with `‖∑ ε_i v_i‖ ≤ d`. -/
private lemma exists_balanced_signs {d n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ ε : Fin n → ℝ,
      (∀ i, ε i = -1 ∨ ε i = 1) ∧
      ‖∑ i : Fin n, ε i • v i‖ ≤ (d : ℝ) := by
  obtain ⟨lam, hlam, hsum, hcard⟩ :=
    reduce_free_signed v n (fun _ => 0)
      (fun _ => ⟨by norm_num, by norm_num⟩)
      (by simp)
      (by
        calc
          (Finset.univ.filter (fun i : Fin n => (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1)).card
              ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by simp)
  set F : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n => -1 < lam i ∧ lam i < 1)
  let ε : Fin n → ℝ := fun i => if 0 ≤ lam i then 1 else -1
  refine ⟨ε, fun i => by by_cases h : 0 ≤ lam i <;> simp [ε, h], ?_⟩
  have hdiff : ∑ i : Fin n, ε i • v i = ∑ i ∈ F, (ε i - lam i) • v i := by
    have h1 : ∑ i : Fin n, ε i • v i = ∑ i : Fin n, (ε i - lam i) • v i := by
      have : ∑ i : Fin n, (ε i - lam i) • v i =
          ∑ i : Fin n, ε i • v i - ∑ i : Fin n, lam i • v i := by
        simp only [sub_smul, Finset.sum_sub_distrib]
      rw [this, hsum, sub_zero]
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.subset_univ F) fun i _ hi => ?_
    have hnot : ¬ (-1 < lam i ∧ lam i < 1) := by
      intro hc
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩)
    have hb := hlam i
    have heq : lam i = -1 ∨ lam i = 1 := by
      by_cases h1 : lam i = -1
      · exact Or.inl h1
      · by_cases h2 : lam i = 1
        · exact Or.inr h2
        · exfalso
          exact hnot ⟨lt_of_le_of_ne hb.1 (Ne.symm h1), lt_of_le_of_ne hb.2 h2⟩
    rcases heq with hneg | hpos
    · have : ε i - lam i = 0 := by norm_num [ε, hneg]
      rw [this, zero_smul]
    · have : ε i - lam i = 0 := by norm_num [ε, hpos]
      rw [this, zero_smul]
  rw [hdiff]
  calc
    ‖∑ i ∈ F, (ε i - lam i) • v i‖
        ≤ ∑ i ∈ F, ‖(ε i - lam i) • v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ F, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        have hli := hlam i
        have habs : |ε i - lam i| ≤ 1 := by
          by_cases h0 : 0 ≤ lam i
          · simp only [ε, if_pos h0]
            rw [abs_le]
            exact ⟨by linarith, by linarith⟩
          · simp only [ε, if_neg h0]
            rw [abs_le]
            exact ⟨by linarith, by linarith⟩
        calc
          |ε i - lam i| * ‖v i‖ ≤ 1 * 1 :=
            mul_le_mul habs (hv i) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = (F.card : ℝ) := by simp
    _ ≤ (d : ℝ) := by exact_mod_cast hcard

/-- Linear-algebraic reduction of fractional weights in `[0, 1]` subject to one
scalar sum constraint and `d` vector constraints: reduces to at most `d + 1`
strictly fractional coordinates. -/
private lemma reduce_frac_subset {d n : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) (targetSum : ℝ) (targetVec : EuclideanSpace ℝ (Fin d)) :
    ∀ m : ℕ, ∀ lam : Fin n → ℝ,
      (∀ i ∈ S, 0 ≤ lam i ∧ lam i ≤ 1) →
      (∑ i ∈ S, lam i = targetSum) →
      (∑ i ∈ S, lam i • w i = targetVec) →
      (S.filter (fun i => 0 < lam i ∧ lam i < 1)).card ≤ m →
      ∃ lam' : Fin n → ℝ,
        (∀ i ∈ S, 0 ≤ lam' i ∧ lam' i ≤ 1) ∧
        (∑ i ∈ S, lam' i = targetSum) ∧
        (∑ i ∈ S, lam' i • w i = targetVec) ∧
        (S.filter (fun i => 0 < lam' i ∧ lam' i < 1)).card ≤ d + 1 := by
  intro m
  induction m with
  | zero =>
    intro lam hlam hsum hvec hcard
    exact ⟨lam, hlam, hsum, hvec, by omega⟩
  | succ m ih =>
    intro lam hlam hsum hvec hcard
    set F : Finset (Fin n) := S.filter (fun i => 0 < lam i ∧ lam i < 1) with hF_def
    by_cases hFd : F.card ≤ d + 1
    · exact ⟨lam, hlam, hsum, hvec, hFd⟩
    have hdF : d + 1 < F.card := Nat.lt_of_not_ge hFd
    let M : ({i : Fin n // i ∈ F} → ℝ) →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) :=
      { toFun := fun t =>
          (∑ i : {i : Fin n // i ∈ F}, t i,
           ∑ i : {i : Fin n // i ∈ F}, t i • w i.1)
        map_add' := fun t₁ t₂ => by
          ext
          · simp only [Prod.fst_add, Pi.add_apply, Finset.sum_add_distrib]
          · simp only [Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c t => by
          ext
          · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
          · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.smul_sum, smul_smul] }
    have hrank :
        Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) <
          Module.finrank ℝ ({i : Fin n // i ∈ F} → ℝ) := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
        Module.finrank_pi, Fintype.card_coe]
      omega
    obtain ⟨t₀, ht₀_ne, ht₀_ker⟩ := exists_ne_zero_map_eq_zero M hrank
    have ht₀_s : ∑ i : {i : Fin n // i ∈ F}, t₀ i = 0 := congrArg Prod.fst ht₀_ker
    have ht₀_v : ∑ i : {i : Fin n // i ∈ F}, t₀ i • w i.1 = 0 := congrArg Prod.snd ht₀_ker
    let T : Fin n → ℝ := fun i => if h : i ∈ F then t₀ ⟨i, h⟩ else 0
    have hT_zero : ∀ i, i ∉ F → T i = 0 := fun i hi => dif_neg hi
    have hFS : F ⊆ S := Finset.filter_subset _ _
    have hT_sum : ∑ i ∈ S, T i = 0 := by
      have hsub : ∑ i ∈ S, T i = ∑ i ∈ F, T i := by
        symm
        exact Finset.sum_subset hFS fun i _ hi => hT_zero i hi
      rw [hsub, ← Finset.sum_attach F (fun i => T i)]
      have heq : ∑ i ∈ F.attach, T i.1 = ∑ i : {i : Fin n // i ∈ F}, t₀ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [T, i.2]
      rw [heq]
      exact ht₀_s
    have hT_vec : ∑ i ∈ S, T i • w i = 0 := by
      have hsub : ∑ i ∈ S, T i • w i = ∑ i ∈ F, T i • w i := by
        symm
        refine Finset.sum_subset hFS fun i _ hi => ?_
        rw [hT_zero i hi, zero_smul]
      rw [hsub, ← Finset.sum_attach F (fun i => T i • w i)]
      have heq :
          ∑ i ∈ F.attach, T i.1 • w i.1 = ∑ i : {i : Fin n // i ∈ F}, t₀ i • w i.1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [T, i.2]
      rw [heq]
      exact ht₀_v
    set Snz : Finset (Fin n) := F.filter (fun i => T i ≠ 0) with hSnz_def
    have hSnz_ne : Snz.Nonempty := by
      have hex : ∃ x : {i : Fin n // i ∈ F}, t₀ x ≠ 0 := Function.ne_iff.mp ht₀_ne
      obtain ⟨⟨i, hi⟩, hti⟩ := hex
      refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
      simpa [T, hi] using hti
    let step : Fin n → ℝ :=
      fun i => if 0 < T i then (1 - lam i) / T i else (-lam i) / T i
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image Snz step hSnz_ne
    have hi₀_F : i₀ ∈ F := (Finset.mem_filter.mp hi₀_mem).1
    have hi₀_T : T i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_lam : 0 < lam i₀ ∧ lam i₀ < 1 := (Finset.mem_filter.mp hi₀_F).2
    set α : ℝ := step i₀ with hα_def
    have hα_pos : 0 < α := by
      rw [hα_def]
      rcases lt_or_gt_of_ne hi₀_T with hneg | hpos
      · have hnot : ¬ 0 < T i₀ := not_lt_of_gt hneg
        simp only [step, if_neg hnot]
        exact div_pos_of_neg_of_neg (by linarith) hneg
      · simp only [step, if_pos hpos]
        exact div_pos (by linarith) hpos
    let lam₁ : Fin n → ℝ := fun i => lam i + α * T i
    have hlam₁_bounds : ∀ i ∈ S, 0 ≤ lam₁ i ∧ lam₁ i ≤ 1 := by
      intro i hiS
      by_cases hTi : T i = 0
      · simpa [lam₁, hTi] using hlam i hiS
      · have hiF : i ∈ F := by
          by_contra hnot
          exact hTi (hT_zero i hnot)
        have hiSnz : i ∈ Snz := Finset.mem_filter.mpr ⟨hiF, hTi⟩
        have hle : α ≤ step i := hi₀_min i hiSnz
        have hilam : 0 < lam i ∧ lam i < 1 := (Finset.mem_filter.mp hiF).2
        rcases lt_or_gt_of_ne hTi with hneg | hpos
        · have hnot : ¬ 0 < T i := not_lt_of_gt hneg
          simp only [step, if_neg hnot] at hle
          have h1 : α * T i ≥ -lam i := by
            have := mul_le_mul_of_nonpos_right hle (le_of_lt hneg)
            rwa [div_mul_cancel₀ _ (ne_of_lt hneg)] at this
          have h2 : α * T i < 0 := mul_neg_of_pos_of_neg hα_pos hneg
          exact ⟨by linarith [lam₁], by linarith [lam₁]⟩
        · simp only [step, if_pos hpos] at hle
          have h1 : α * T i ≤ 1 - lam i := by
            have := mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
            rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
          have h2 : 0 < α * T i := mul_pos hα_pos hpos
          exact ⟨by linarith [lam₁], by linarith [lam₁]⟩
    have hlam₁_sum : ∑ i ∈ S, lam₁ i = targetSum := by
      calc
        ∑ i ∈ S, lam₁ i = ∑ i ∈ S, lam i + α * ∑ i ∈ S, T i := by
          simp only [lam₁, Finset.sum_add_distrib, Finset.mul_sum]
        _ = targetSum := by rw [hsum, hT_sum, mul_zero, add_zero]
    have hlam₁_vec : ∑ i ∈ S, lam₁ i • w i = targetVec := by
      calc
        ∑ i ∈ S, lam₁ i • w i = ∑ i ∈ S, lam i • w i + α • ∑ i ∈ S, T i • w i := by
          simp only [lam₁, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
        _ = targetVec := by rw [hvec, hT_vec, smul_zero, add_zero]
    set F₁ : Finset (Fin n) := S.filter (fun i => 0 < lam₁ i ∧ lam₁ i < 1) with hF₁_def
    have hF₁_sub : F₁ ⊆ F := by
      intro i hi
      by_contra hnot
      have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
      have hTi : T i = 0 := hT_zero i hnot
      have h1 : 0 < lam₁ i ∧ lam₁ i < 1 := (Finset.mem_filter.mp hi).2
      have h2 : 0 < lam i ∧ lam i < 1 := by simpa [lam₁, hTi] using h1
      exact hnot (Finset.mem_filter.mpr ⟨hiS, h2⟩)
    have hi₀_not_F₁ : i₀ ∉ F₁ := by
      intro hmem
      have h1 : 0 < lam₁ i₀ ∧ lam₁ i₀ < 1 := (Finset.mem_filter.mp hmem).2
      rcases lt_or_gt_of_ne hi₀_T with hneg | hpos
      · have hnot : ¬ 0 < T i₀ := not_lt_of_gt hneg
        have hval : lam₁ i₀ = 0 := by
          simp only [lam₁, hα_def, step, if_neg hnot]
          rw [div_mul_cancel₀ _ (ne_of_lt hneg)]
          ring
        linarith
      · have hval : lam₁ i₀ = 1 := by
          simp only [lam₁, hα_def, step, if_pos hpos]
          rw [div_mul_cancel₀ _ (ne_of_gt hpos)]
          ring
        linarith
    have hF₁_lt : F₁.card < F.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hF₁_sub, fun heq => hi₀_not_F₁ (heq ▸ hi₀_F)⟩)
    have hF₁_le : F₁.card ≤ m := by omega
    exact ih lam₁ hlam₁_bounds hlam₁_sum hlam₁_vec hF₁_le

/-- Grinberg–Sevastyanov one-step peeling lemma: given a subset `S` with
`|S| > d + 1` carrying weights in `[0, 1]` summing to `|S| - (d + 1)` with
weighted vector sum `((|S| - (d + 1)) / n) • s`, we can erase some `j ∈ S` and
obtain rescaled weights on `S.erase j` satisfying the same invariant. -/
private lemma peel_one_element {d n : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) (hS : d + 1 < S.card)
    (lam : Fin n → ℝ)
    (hlam : ∀ i ∈ S, 0 ≤ lam i ∧ lam i ≤ 1)
    (hsum : ∑ i ∈ S, lam i = ((S.card - (d + 1) : ℕ) : ℝ))
    (hvec : ∑ i ∈ S, lam i • w i = (((S.card - (d + 1) : ℕ) : ℝ) / (n : ℝ)) • s) :
    ∃ (j : Fin n) (_ : j ∈ S) (lam' : Fin n → ℝ),
      (∀ i ∈ S.erase j, 0 ≤ lam' i ∧ lam' i ≤ 1) ∧
      (∑ i ∈ S.erase j, lam' i = (((S.erase j).card - (d + 1) : ℕ) : ℝ)) ∧
      (∑ i ∈ S.erase j, lam' i • w i =
        ((((S.erase j).card - (d + 1) : ℕ) : ℝ) / (n : ℝ)) • s) := by
  obtain ⟨lam₁, hlam₁, hsum₁, hvec₁, hF₁⟩ :=
    reduce_frac_subset w S ((S.card - (d + 1) : ℕ) : ℝ)
      ((((S.card - (d + 1) : ℕ) : ℝ) / (n : ℝ)) • s)
      S.card lam hlam hsum hvec (Finset.card_filter_le _ _)
  set F : Finset (Fin n) := S.filter (fun i => 0 < lam₁ i ∧ lam₁ i < 1)
  have hex_zero : ∃ j ∈ S, lam₁ j = 0 := by
    by_contra hno
    push Not at hno
    have hsum_comp : ∑ i ∈ S, (1 - lam₁ i) = (d : ℝ) + 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hsum₁]
      have hsub : ((S.card - (d + 1) : ℕ) : ℝ) = (S.card : ℝ) - ((d + 1 : ℕ) : ℝ) :=
        Nat.cast_sub (le_of_lt hS)
      rw [hsub]
      push_cast
      ring
    have hsum_F : ∑ i ∈ S, (1 - lam₁ i) = ∑ i ∈ F, (1 - lam₁ i) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hiS hiF => ?_
      have hpos : 0 < lam₁ i := lt_of_le_of_ne (hlam₁ i hiS).1 (Ne.symm (hno i hiS))
      have hnotlt : ¬ lam₁ i < 1 := by
        intro hlt
        exact hiF (Finset.mem_filter.mpr ⟨hiS, hpos, hlt⟩)
      have heq1 : lam₁ i = 1 := le_antisymm (hlam₁ i hiS).2 (le_of_not_gt hnotlt)
      linarith
    rcases F.eq_empty_or_nonempty with hFempty | hFne
    · rw [hFempty, Finset.sum_empty] at hsum_F
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      linarith
    · have hlt : ∑ i ∈ F, (1 - lam₁ i) < ∑ _i ∈ F, (1 : ℝ) := by
        refine Finset.sum_lt_sum_of_nonempty hFne fun i hi => ?_
        have hpos : 0 < lam₁ i := (Finset.mem_filter.mp hi).2.1
        linarith
      have hFcard : ∑ _i ∈ F, (1 : ℝ) ≤ (d : ℝ) + 1 := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hF₁
      linarith
  obtain ⟨j, hjS, hj0⟩ := hex_zero
  have hcard_erase : (S.erase j).card = S.card - 1 := Finset.card_erase_of_mem hjS
  set a : ℝ := ((S.card - (d + 1) : ℕ) : ℝ) with ha_def
  set b : ℝ := (((S.erase j).card - (d + 1) : ℕ) : ℝ) with hb_def
  have ha_pos : 0 < a := by
    rw [ha_def]
    exact_mod_cast Nat.sub_pos_of_lt hS
  have hb_nonneg : 0 ≤ b := by
    rw [hb_def]
    exact Nat.cast_nonneg _
  have hb_le_a : b ≤ a := by
    rw [ha_def, hb_def, hcard_erase]
    exact_mod_cast Nat.sub_le_sub_right (Nat.sub_le S.card 1) (d + 1)
  set γ : ℝ := b / a with hγ_def
  have hγ_nonneg : 0 ≤ γ := div_nonneg hb_nonneg (le_of_lt ha_pos)
  have hγ_le_one : γ ≤ 1 := (div_le_one ha_pos).mpr hb_le_a
  let lam' : Fin n → ℝ := fun i => γ * lam₁ i
  refine ⟨j, hjS, lam', ?_, ?_, ?_⟩
  · intro i hi
    have hiS : i ∈ S := Finset.mem_of_mem_erase hi
    have hbi := hlam₁ i hiS
    refine ⟨mul_nonneg hγ_nonneg hbi.1, ?_⟩
    calc
      γ * lam₁ i ≤ 1 * 1 := mul_le_mul hγ_le_one hbi.2 hbi.1 zero_le_one
      _ = 1 := one_mul 1
  · have herase_sum : ∑ i ∈ S.erase j, lam₁ i = a := by
      have h1 := Finset.add_sum_erase S lam₁ hjS
      rw [hj0, zero_add] at h1
      exact h1.trans hsum₁
    calc
      ∑ i ∈ S.erase j, lam' i = γ * ∑ i ∈ S.erase j, lam₁ i := by
        simp only [lam', Finset.mul_sum]
      _ = (b / a) * a := by rw [herase_sum, hγ_def]
      _ = b := div_mul_cancel₀ b (ne_of_gt ha_pos)
  · have herase_vec : ∑ i ∈ S.erase j, lam₁ i • w i = (a / (n : ℝ)) • s := by
      have h1 := Finset.add_sum_erase S (fun i => lam₁ i • w i) hjS
      rw [hj0, zero_smul, zero_add] at h1
      exact h1.trans hvec₁
    have hcoeff : γ * (a / (n : ℝ)) = b / (n : ℝ) := by
      rw [hγ_def, div_mul_div_comm, mul_comm b a, mul_div_mul_left b (n : ℝ) (ne_of_gt ha_pos)]
    calc
      ∑ i ∈ S.erase j, lam' i • w i = γ • ∑ i ∈ S.erase j, lam₁ i • w i := by
        simp only [lam', Finset.smul_sum, smul_smul]
      _ = γ • ((a / (n : ℝ)) • s) := by rw [herase_vec]
      _ = (γ * (a / (n : ℝ))) • s := by rw [smul_smul]
      _ = (b / (n : ℝ)) • s := by rw [hcoeff]

/-- Any subset `S` of size `d + 1 ≤ |S| ≤ n` carrying Grinberg–Sevastyanov
weights has vector sum bounded in norm by `2 * d + 1`. -/
private lemma norm_sum_le_of_good_weight {d n : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (hw : ∀ i, ‖w i‖ ≤ 1)
    (s : EuclideanSpace ℝ (Fin d)) (hs : ‖s‖ ≤ (d : ℝ))
    (S : Finset (Fin n)) (hS_lo : d + 1 ≤ S.card) (hS_hi : S.card ≤ n) (hn : 0 < n)
    (lam : Fin n → ℝ)
    (hlam : ∀ i ∈ S, 0 ≤ lam i ∧ lam i ≤ 1)
    (hsum : ∑ i ∈ S, lam i = ((S.card - (d + 1) : ℕ) : ℝ))
    (hvec : ∑ i ∈ S, lam i • w i = (((S.card - (d + 1) : ℕ) : ℝ) / (n : ℝ)) • s) :
    ‖∑ i ∈ S, w i‖ ≤ 2 * (d : ℝ) + 1 := by
  have hsplit : ∑ i ∈ S, w i = ∑ i ∈ S, lam i • w i + ∑ i ∈ S, (1 - lam i) • w i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul, add_sub_cancel, one_smul]
  rw [hsplit]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hratio_nonneg : 0 ≤ ((S.card - (d + 1) : ℕ) : ℝ) / (n : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
  have hratio_le_one : ((S.card - (d + 1) : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    exact_mod_cast (Nat.sub_le S.card (d + 1)).trans hS_hi
  have hterm1 : ‖∑ i ∈ S, lam i • w i‖ ≤ (d : ℝ) := by
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg hratio_nonneg]
    calc
      ((S.card - (d + 1) : ℕ) : ℝ) / (n : ℝ) * ‖s‖ ≤ 1 * (d : ℝ) :=
        mul_le_mul hratio_le_one hs (norm_nonneg _) zero_le_one
      _ = (d : ℝ) := one_mul _
  have hterm2 : ‖∑ i ∈ S, (1 - lam i) • w i‖ ≤ (d : ℝ) + 1 := by
    calc
      ‖∑ i ∈ S, (1 - lam i) • w i‖
          ≤ ∑ i ∈ S, ‖(1 - lam i) • w i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S, (1 - lam i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_smul, Real.norm_eq_abs]
          have h1nonneg : 0 ≤ 1 - lam i := by linarith [(hlam i hi).2]
          rw [abs_of_nonneg h1nonneg]
          calc
            (1 - lam i) * ‖w i‖ ≤ (1 - lam i) * 1 :=
              mul_le_mul_of_nonneg_left (hw i) h1nonneg
            _ = 1 - lam i := mul_one _
      _ = (d : ℝ) + 1 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hsum]
          have hsub : ((S.card - (d + 1) : ℕ) : ℝ) = (S.card : ℝ) - ((d + 1 : ℕ) : ℝ) :=
            Nat.cast_sub hS_lo
          rw [hsub]
          push_cast
          ring
  calc
    ‖∑ i ∈ S, lam i • w i + ∑ i ∈ S, (1 - lam i) • w i‖
        ≤ ‖∑ i ∈ S, lam i • w i‖ + ‖∑ i ∈ S, (1 - lam i) • w i‖ := norm_add_le _ _
    _ ≤ (d : ℝ) + ((d : ℝ) + 1) := add_le_add hterm1 hterm2
    _ = 2 * (d : ℝ) + 1 := by ring

private lemma mem_initImage_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n) :
    x ∈ (Finset.univ.filter (fun a : Fin n => a.val < k)).image π ↔ (π.symm x).val < k := by
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hx
    exact ⟨π.symm x, hx, π.apply_symm_apply x⟩

private lemma card_initImage {n k : ℕ} (π : Equiv.Perm (Fin n)) (hk : k ≤ n) :
    ((Finset.univ.filter (fun a : Fin n => a.val < k)).image π).card = k := by
  rw [Finset.card_image_of_injective _ π.injective]
  exact OMA.R_arxiv_2611_03427_R1.card_filter_lt_le hk

/-- Swapping `π.symm j` with position `k - 1` leaves all initial segments of
length `m ≥ k` unchanged and turns the `(k - 1)`-initial segment into
`(initial k-segment).erase j`. -/
private lemma swap_initImage_eq {n k : ℕ} (π : Equiv.Perm (Fin n))
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {j : Fin n}
    (hj : j ∈ (Finset.univ.filter (fun a : Fin n => a.val < k)).image π) :
    let p : Fin n := π.symm j
    let q : Fin n := ⟨k - 1, by omega⟩
    let π' : Equiv.Perm (Fin n) := (Equiv.swap p q).trans π
    (∀ m : ℕ, k ≤ m →
      (Finset.univ.filter (fun a : Fin n => a.val < m)).image π' =
        (Finset.univ.filter (fun a : Fin n => a.val < m)).image π) ∧
    (Finset.univ.filter (fun a : Fin n => a.val < k - 1)).image π' =
      ((Finset.univ.filter (fun a : Fin n => a.val < k)).image π).erase j := by
  intro p q π'
  have hp_lt : p.val < k := (mem_initImage_iff π k j).mp hj
  have hq_val : q.val = k - 1 := rfl
  have hsymm : ∀ x : Fin n, π'.symm x = Equiv.swap p q (π.symm x) := by
    intro x
    simp [π']
  constructor
  · intro m hm
    ext x
    rw [mem_initImage_iff, mem_initImage_iff, hsymm]
    by_cases hxp : π.symm x = p
    · rw [hxp, Equiv.swap_apply_left]
      exact ⟨fun _ => lt_of_lt_of_le hp_lt hm, fun _ => by omega⟩
    · by_cases hxq : π.symm x = q
      · rw [hxq, Equiv.swap_apply_right]
        exact ⟨fun _ => by omega, fun _ => lt_of_lt_of_le hp_lt hm⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]
  · ext x
    rw [mem_initImage_iff, Finset.mem_erase, mem_initImage_iff, hsymm]
    have hxj : x ≠ j ↔ π.symm x ≠ p := by
      constructor
      · intro hne heq
        apply hne
        have := congrArg π heq
        simpa [p] using this
      · intro hne heq
        exact hne (by simp [p, heq])
    rw [hxj]
    by_cases hxp : π.symm x = p
    · rw [hxp, Equiv.swap_apply_left]
      simp [hq_val]
    · by_cases hxq : π.symm x = q
      · rw [hxq, Equiv.swap_apply_right]
        have hp_ne_q : p ≠ q := fun heq => hxp (hxq.trans heq.symm)
        have hp_lt' : p.val < k - 1 := by
          have hval_ne : p.val ≠ k - 1 := fun h => hp_ne_q (Fin.ext h)
          omega
        exact ⟨fun _ => ⟨hp_ne_q.symm, by omega⟩, fun _ => hp_lt'⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]
        have hval_ne : (π.symm x).val ≠ k - 1 := fun h => hxq (Fin.ext h)
        constructor
        · intro hlt
          exact ⟨hxp, by omega⟩
        · rintro ⟨_, hlt⟩
          omega

/-- Backward Grinberg–Sevastyanov induction constructing a permutation whose
initial segments of sizes `n - t .. n` all have norm at most `2 * d + 1`. -/
private lemma backward_peeling {d n : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hs : ‖∑ i : Fin n, w i‖ ≤ (d : ℝ)) (hn : d + 1 < n) :
    ∀ t : ℕ, t ≤ n - (d + 1) →
      ∃ (π : Equiv.Perm (Fin n)) (lam : Fin n → ℝ),
        (∀ k : ℕ, n - t ≤ k → k ≤ n →
          ‖∑ x ∈ (Finset.univ.filter (fun a : Fin n => a.val < k)).image π, w x‖ ≤
            2 * (d : ℝ) + 1) ∧
        (let S := (Finset.univ.filter (fun a : Fin n => a.val < n - t)).image π
         (∀ i ∈ S, 0 ≤ lam i ∧ lam i ≤ 1) ∧
         (∑ i ∈ S, lam i = ((S.card - (d + 1) : ℕ) : ℝ)) ∧
         (∑ i ∈ S, lam i • w i =
           (((S.card - (d + 1) : ℕ) : ℝ) / (n : ℝ)) • (∑ i : Fin n, w i))) := by
  set s : EuclideanSpace ℝ (Fin d) := ∑ i : Fin n, w i
  intro t
  induction t with
  | zero =>
    intro _
    let π := Equiv.refl (Fin n)
    have hSn : (Finset.univ.filter (fun a : Fin n => a.val < n)).image π = Finset.univ := by
      ext x
      simp [π]
    let c : ℝ := ((n - (d + 1) : ℕ) : ℝ) / (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hc_nonneg : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
    have hc_le_one : c ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast Nat.sub_le n (d + 1)
    refine ⟨π, fun _ => c, ?_, ?_⟩
    · intro k hlo hhi
      have hkn : k = n := by omega
      rw [hkn, hSn]
      calc
        ‖s‖ ≤ (d : ℝ) := hs
        _ ≤ 2 * (d : ℝ) + 1 := by linarith
    · simp only [Nat.sub_zero, hSn, Finset.card_univ, Fintype.card_fin]
      refine ⟨fun _ _ => ⟨hc_nonneg, hc_le_one⟩, ?_, ?_⟩
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c]
        exact mul_div_cancel₀ _ (ne_of_gt hn_pos)
      · rw [← Finset.smul_sum]
  | succ t ih =>
    intro ht
    obtain ⟨π, lam, hbounds, hlam, hsum, hvec⟩ := ih (by omega)
    set k : ℕ := n - t with hk_def
    have hk_gt : d + 1 < k := by omega
    have hk_le : k ≤ n := by omega
    set S : Finset (Fin n) := (Finset.univ.filter (fun a : Fin n => a.val < k)).image π
    have hS_card : S.card = k := card_initImage π hk_le
    have hS_gt : d + 1 < S.card := by omega
    obtain ⟨j, hjS, lam', hlam', hsum', hvec'⟩ :=
      peel_one_element w s S hS_gt lam hlam hsum hvec
    let p : Fin n := π.symm j
    let q : Fin n := ⟨k - 1, by omega⟩
    let π' : Equiv.Perm (Fin n) := (Equiv.swap p q).trans π
    have ⟨hhi_eq, hlo_eq⟩ := swap_initImage_eq π (by omega) hk_le hjS
    have hnt1 : n - (t + 1) = k - 1 := by omega
    have hS'_eq :
        (Finset.univ.filter (fun a : Fin n => a.val < n - (t + 1))).image π' = S.erase j := by
      rw [hnt1]
      exact hlo_eq
    have hS'_card : (S.erase j).card = k - 1 := by
      rw [Finset.card_erase_of_mem hjS, hS_card]
    have hS'_norm : ‖∑ x ∈ S.erase j, w x‖ ≤ 2 * (d : ℝ) + 1 :=
      norm_sum_le_of_good_weight w hw s hs (S.erase j) (by omega) (by omega) (by omega)
        lam' hlam' hsum' hvec'
    refine ⟨π', lam', ?_, ?_⟩
    · intro m hm_lo hm_hi
      by_cases hmk : k ≤ m
      · rw [hhi_eq m hmk]
        exact hbounds m hmk hm_hi
      · have hmeq : m = n - (t + 1) := by omega
        rw [hmeq, hS'_eq]
        exact hS'_norm
    · simp only [hS'_eq]
      exact ⟨hlam', hsum', hvec'⟩

/-- Complete Steinitz / Bárány–Grinberg signed rearrangement theorem in
dimension `d`: any finite family of unit-ball vectors in `ℝ^d` can be permuted
and signed so that every partial sum has Euclidean norm at most `2 * d + 1`. -/
private lemma steinitz_signed_rearrangement (d n : ℕ)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ (order : Equiv.Perm (Fin n)) (sign : Fin n → ℝ),
      (∀ i, sign i = -1 ∨ sign i = 1) ∧
      ∀ k ≤ n, ∀ j : Fin d,
        |∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
          sign i * v (order i) j| ≤ 2 * (d : ℝ) + 1 := by
  by_cases hn : n ≤ d + 1
  · refine ⟨Equiv.refl (Fin n), fun _ => 1, fun _ => Or.inr rfl, ?_⟩
    intro k hk j
    have hnorm :
        ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (1 : ℝ) • v i‖ ≤
          2 * (d : ℝ) + 1 := by
      calc
        ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (1 : ℝ) • v i‖
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), ‖(1 : ℝ) • v i‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            simpa using hv i
        _ = ((Finset.univ.filter (fun i : Fin n => i.val < k)).card : ℝ) := by simp
        _ = (k : ℝ) := by rw [OMA.R_arxiv_2611_03427_R1.card_filter_lt_le hk]
        _ ≤ (d : ℝ) + 1 := by exact_mod_cast hk.trans hn
        _ ≤ 2 * (d : ℝ) + 1 := by linarith
    simpa using
      OMA.R_arxiv_2611_03427_R1.abs_sum_mul_le_of_norm_sum_smul_le
        (Finset.univ.filter (fun i : Fin n => i.val < k))
        (fun _ => (1 : ℝ)) v hnorm j
  · have hn_gt : d + 1 < n := Nat.lt_of_not_ge hn
    obtain ⟨ε, hε, hbal⟩ := exists_balanced_signs v hv
    let w : Fin n → EuclideanSpace ℝ (Fin d) := fun i => ε i • v i
    have hw : ∀ i, ‖w i‖ ≤ 1 := by
      intro i
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |ε i| = 1 := by
        rcases hε i with h1 | h1 <;> simp [h1]
      rw [habs, one_mul]
      exact hv i
    obtain ⟨π, _, hbounds, _⟩ := backward_peeling w hw hbal hn_gt (n - (d + 1)) le_rfl
    refine ⟨π, fun i => ε (π i), fun i => hε (π i), ?_⟩
    intro k hk j
    have hnorm :
        ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
          ε (π i) • v (π i)‖ ≤ 2 * (d : ℝ) + 1 := by
      have hreidx :
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), ε (π i) • v (π i) =
            ∑ x ∈ (Finset.univ.filter (fun i : Fin n => i.val < k)).image π, w x :=
        OMA.R_arxiv_2611_03427_R1.sum_filter_comp_perm π w k
      rw [hreidx]
      by_cases hkd : d + 1 ≤ k
      · exact hbounds k (by omega) hk
      · calc
          ‖∑ x ∈ (Finset.univ.filter (fun i : Fin n => i.val < k)).image π, w x‖
              ≤ ∑ x ∈ (Finset.univ.filter (fun i : Fin n => i.val < k)).image π, ‖w x‖ :=
                norm_sum_le _ _
          _ ≤ ∑ _x ∈ (Finset.univ.filter (fun i : Fin n => i.val < k)).image π, (1 : ℝ) :=
              Finset.sum_le_sum fun x _ => hw x
          _ = (((Finset.univ.filter (fun i : Fin n => i.val < k)).image π).card : ℝ) := by simp
          _ = (k : ℝ) := by rw [card_initImage π hk]
          _ ≤ (d : ℝ) + 1 := by exact_mod_cast (le_of_lt (Nat.lt_of_not_ge hkd))
          _ ≤ 2 * (d : ℝ) + 1 := by linarith
    exact OMA.R_arxiv_2611_03427_R1.abs_sum_mul_le_of_norm_sum_smul_le
      (Finset.univ.filter (fun i : Fin n => i.val < k))
      (fun i => ε (π i)) (fun i => v (π i)) hnorm j

end OMA.Proof_arxiv_2611_03427_R1_H1

theorem OMA.solution : OMA.R_arxiv_2611_03427_R1.H1 := by
  intro D
  refine ⟨2 * (D : ℝ) + 1, by positivity, ?_⟩
  intro d _ hdD n v hv
  obtain ⟨order, sign, hsign, hbound⟩ :=
    OMA.Proof_arxiv_2611_03427_R1_H1.steinitz_signed_rearrangement d n v hv
  refine ⟨order, sign, hsign, ?_⟩
  intro k hk j
  have hmono : 2 * (d : ℝ) + 1 ≤ 2 * (D : ℝ) + 1 := by
    have : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdD
    linarith
  exact (hbound k hk j).trans hmono
