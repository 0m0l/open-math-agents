import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1
import Mathlib

-- Step Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H1.R1.H2: hypothesis H2 of reduction Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H1.R1
-- Credit: @meishijin10086

open scoped BigOperators Topology ENNReal NNReal ContDiff

private lemma mem_eball_one (z : ℝ) : z ∈ Metric.eball (0 : ℝ) 1 ↔ |z| < 1 := by
  simp [Metric.eball, edist_dist, ENNReal.ofReal_lt_one]

private lemma eball_one_eq_Ioo : Metric.eball (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 1 := by
  ext z
  rw [mem_eball_one, Set.mem_Ioo, abs_lt]

private def RatAnalytic (f : ℝ → ℝ) : Prop :=
  AnalyticOnNhd ℝ f (Metric.eball (0 : ℝ) 1) ∧
    ∀ k : ℕ, ∃ q : ℚ, iteratedDeriv k f 0 = (q : ℝ)

private lemma RatAnalytic.contDiffAt {f : ℝ → ℝ} (hf : RatAnalytic f) (k : ℕ) :
    ContDiffAt ℝ k f 0 :=
  ((hf.1 0 (Metric.mem_eball_self zero_lt_one)).contDiffAt).of_le (by exact_mod_cast le_top)

private lemma ratAnalytic_rat (q : ℚ) : RatAnalytic (fun _ => (q : ℝ)) :=
  ⟨analyticOnNhd_const, fun k =>
    ⟨if k = 0 then q else 0, by rw [iteratedDeriv_const]; split_ifs <;> simp⟩⟩

private lemma ratAnalytic_id : RatAnalytic (fun z : ℝ => z) :=
  ⟨analyticOnNhd_id, fun k =>
    ⟨if k = 1 then 1 else 0, by rw [iteratedDeriv_fun_id_zero]; split_ifs <;> simp⟩⟩

private lemma ratAnalytic_add {f g : ℝ → ℝ} (hf : RatAnalytic f) (hg : RatAnalytic g) :
    RatAnalytic (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, fun k => ?_⟩
  obtain ⟨qf, hqf⟩ := hf.2 k
  obtain ⟨qg, hqg⟩ := hg.2 k
  refine ⟨qf + qg, ?_⟩
  change iteratedDeriv k (f + g) 0 = _
  rw [iteratedDeriv_add (hf.contDiffAt k) (hg.contDiffAt k), hqf, hqg]
  push_cast
  rfl

private lemma ratAnalytic_mul {f g : ℝ → ℝ} (hf : RatAnalytic f) (hg : RatAnalytic g) :
    RatAnalytic (fun z => f z * g z) := by
  refine ⟨hf.1.mul hg.1, fun k => ?_⟩
  choose qf hqf using hf.2
  choose qg hqg using hg.2
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℚ) * qf i * qg (k - i), ?_⟩
  rw [iteratedDeriv_fun_mul (hf.contDiffAt k) (hg.contDiffAt k)]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hqf i, hqg (k - i)]

private lemma ratAnalytic_series {B : ℕ} {a : ℕ → ℕ} (ha : ∀ l, a l ≤ B) :
    RatAnalytic (fun z : ℝ => ∑' l : ℕ, (a l : ℝ) * z ^ l) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ (fun l => (a l : ℝ))
  have hsum : ∀ {y : ℝ}, |y| < 1 → Summable (fun l : ℕ => (a l : ℝ) * y ^ l) := by
    intro y hy
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (abs_nonneg y) hy).mul_left (B : ℝ)) fun l => ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha l) (pow_nonneg (abs_nonneg y) l)
  have hball : HasFPowerSeriesOnBall (fun z : ℝ => ∑' l : ℕ, (a l : ℝ) * z ^ l) p 0 1 :=
    { r_le := ENNReal.le_of_forall_nnreal_lt fun r hr => by
        have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
        refine FormalMultilinearSeries.le_radius_of_summable_norm p ?_
        refine Summable.of_nonneg_of_le
          (fun l => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg l))
          (fun l => ?_)
          ((summable_geometric_of_lt_one r.coe_nonneg hr1).mul_left (B : ℝ))
        rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha l) (pow_nonneg r.coe_nonneg l)
      r_pos := zero_lt_one
      hasSum := fun {y} hy => by
        have hy' : |y| < 1 := (mem_eball_one y).mp hy
        simpa only [zero_add, p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
          using (hsum hy').hasSum }
  refine ⟨hball.analyticOnNhd, fun k => ⟨(a k * k.factorial : ℕ), ?_⟩⟩
  have hat : AnalyticAt ℝ (fun z : ℝ => ∑' l : ℕ, (a l : ℝ) * z ^ l) 0 :=
    hball.analyticAt_of_mem (Metric.mem_eball_self zero_lt_one)
  have heq := hat.hasFPowerSeriesAt.eq_formalMultilinearSeries hball.hasFPowerSeriesAt
  have hcoeff := congrArg (fun s => s.coeff k) heq
  simp only [p, FormalMultilinearSeries.coeff_ofScalars] at hcoeff
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [(div_eq_iff hfac).mp hcoeff]
  push_cast
  rfl

private lemma ratAnalytic_eq_zero {f : ℝ → ℝ} (hf : RatAnalytic f)
    (h0 : ∀ k : ℕ, iteratedDeriv k f 0 = 0) :
    ∀ z : ℝ, |z| < 1 → f z = 0 := by
  have hat : AnalyticAt ℝ f 0 := hf.1 0 (Metric.mem_eball_self zero_lt_one)
  have hp : HasFPowerSeriesAt f (0 : FormalMultilinearSeries ℝ ℝ ℝ) 0 := by
    have h := hat.hasFPowerSeriesAt
    have hser : (fun n : ℕ => iteratedDeriv n f 0 / (n.factorial : ℝ)) = 0 := by
      ext n; simp [h0 n]
    rwa [hser, FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero ℝ ℝ] at h
  have hev : f =ᶠ[𝓝 0] 0 := hp.eventually_eq_zero
  have hconn : IsPreconnected (Metric.eball (0 : ℝ) 1) :=
    eball_one_eq_Ioo ▸ isPreconnected_Ioo
  have hzero := hf.1.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn
    (Metric.mem_eball_self zero_lt_one) hev
  intro z hz
  exact hzero ((mem_eball_one z).mpr hz)

private noncomputable def evalOne {k : ℕ} (c : Fin k → ℕ → ℕ) (x : ℝ) :
    MvPolynomial (Unit ⊕ Fin k) ℚ →ₐ[ℚ] ℝ :=
  MvPolynomial.aeval (Sum.elim (fun _ : Unit => x)
    (fun t : Fin k => ∑' l : ℕ, (c t l : ℝ) * x ^ l))

private def blockZeroSubmodule {k : ℕ} (c : Fin k → ℕ → ℕ) :
    Submodule ℚ (MvPolynomial (Unit ⊕ Fin k) ℚ) where
  carrier := {U | ∀ x : ℝ, |x| < 1 → evalOne c x U = 0}
  add_mem' {a b} ha hb x hx := by rw [map_add, ha x hx, hb x hx, add_zero]
  zero_mem' x _ := by simp
  smul_mem' q {a} ha x hx := by rw [AlgHom.map_smul_of_tower, ha x hx, smul_zero]

private lemma ratAnalytic_evalOne {k B : ℕ} {c : Fin k → ℕ → ℕ} (hbd : ∀ t l, c t l ≤ B)
    (U : MvPolynomial (Unit ⊕ Fin k) ℚ) :
    RatAnalytic (fun x : ℝ => evalOne c x U) := by
  induction U using MvPolynomial.induction_on with
  | C q =>
    simpa only [evalOne, MvPolynomial.aeval_C, eq_ratCast] using ratAnalytic_rat q
  | add P₁ P₂ h₁ h₂ =>
    simpa only [map_add] using ratAnalytic_add h₁ h₂
  | mul_X P₁ s h₁ =>
    have hs : RatAnalytic (fun x : ℝ =>
        (Sum.elim (fun _ : Unit => x)
          (fun t : Fin k => ∑' l : ℕ, (c t l : ℝ) * x ^ l)) s) := by
      rcases s with ⟨⟩ | t
      · simpa using ratAnalytic_id
      · simpa using ratAnalytic_series (hbd t)
    simpa only [evalOne, map_mul, MvPolynomial.aeval_X] using ratAnalytic_mul h₁ hs

private lemma block_basis_real_indep {k B : ℕ} {c : Fin k → ℕ → ℕ} (hbd : ∀ t l, c t l ≤ B)
    {α : Type*} (b₀ : Module.Basis α ℚ (MvPolynomial (Unit ⊕ Fin k) ℚ ⧸ blockZeroSubmodule c))
    (S₀ : Finset α) (r : α → ℝ)
    (hzero : ∀ x : ℝ, |x| < 1 →
      ∑ a ∈ S₀, r a * evalOne c x (Quotient.out (b₀ a)) = 0) :
    ∀ a ∈ S₀, r a = 0 := by
  classical
  let bR := Module.Basis.ofVectorSpace ℚ ℝ
  let SR : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℝ) :=
    S₀.biUnion (fun a => (bR.repr (r a)).support)
  have hr_decomp : ∀ a ∈ S₀, r a = ∑ u ∈ SR, bR u * (bR.repr (r a) u : ℝ) := by
    intro a ha
    have hsub : (bR.repr (r a)).support ⊆ SR :=
      Finset.subset_biUnion_of_mem (fun x => (bR.repr (r x)).support) ha
    have htot := bR.linearCombination_repr (r a)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at htot
    conv_lhs => rw [← htot]
    refine (Finset.sum_subset hsub ?_).trans ?_
    · intro u _ hu
      rw [Finsupp.notMem_support_iff.mp hu]
      simp
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Rat.smul_def, mul_comm]
  let Wu : Module.Basis.ofVectorSpaceIndex ℚ ℝ → MvPolynomial (Unit ⊕ Fin k) ℚ :=
    fun u => ∑ a ∈ S₀, (bR.repr (r a) u) • Quotient.out (b₀ a)
  let F : Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℝ → ℝ :=
    fun u x => evalOne c x (Wu u)
  have hWu_sum : ∀ x : ℝ, |x| < 1 → ∑ u ∈ SR, bR u * F u x = 0 := by
    intro x hx
    calc ∑ u ∈ SR, bR u * F u x
        = ∑ u ∈ SR, ∑ a ∈ S₀, (bR u * (bR.repr (r a) u : ℝ)) *
            evalOne c x (Quotient.out (b₀ a)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [F, Wu, map_sum, AlgHom.map_smul_of_tower, Rat.smul_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a ∈ S₀, (∑ u ∈ SR, bR u * (bR.repr (r a) u : ℝ)) *
            evalOne c x (Quotient.out (b₀ a)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ a ∈ S₀, r a * evalOne c x (Quotient.out (b₀ a)) := by
          refine Finset.sum_congr rfl fun a ha => by rw [← hr_decomp a ha]
      _ = 0 := hzero x hx
  have hH_ev : (fun x : ℝ => ∑ u ∈ SR, bR u * F u x) =ᶠ[𝓝 0] (0 : ℝ → ℝ) := by
    filter_upwards [Metric.eball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
    exact hWu_sum x ((mem_eball_one x).mp hx)
  have hWu_mem : ∀ u ∈ SR, Wu u ∈ blockZeroSubmodule c := by
    intro u hu
    have hderiv0 : ∀ m : ℕ, iteratedDeriv m (F u) 0 = 0 := by
      intro m
      have h0 := Filter.EventuallyEq.iteratedDeriv_eq m hH_ev
      rw [iteratedDeriv_const_zero] at h0
      have hcd : ∀ v ∈ SR, ContDiffAt ℝ m (fun x => bR v * F v x) 0 :=
        fun v _ => contDiffAt_const.mul ((ratAnalytic_evalOne hbd (Wu v)).contDiffAt m)
      rw [iteratedDeriv_fun_sum hcd] at h0
      simp_rw [iteratedDeriv_const_mul_field] at h0
      choose q hq using fun v => (ratAnalytic_evalOne hbd (Wu v)).2 m
      have hlin : ∑ v ∈ SR, (q v) • bR v = 0 := by
        calc ∑ v ∈ SR, (q v) • bR v
            = ∑ v ∈ SR, bR v * (q v : ℝ) := by
              refine Finset.sum_congr rfl fun v _ => by rw [Rat.smul_def, mul_comm]
          _ = ∑ v ∈ SR, bR v * iteratedDeriv m (F v) 0 := by
              refine Finset.sum_congr rfl fun v _ => by rw [hq v]
          _ = 0 := h0
      have hqu : q u = 0 := linearIndependent_iff'.mp bR.linearIndependent SR q hlin u hu
      rw [hq u, hqu, Rat.cast_zero]
    exact ratAnalytic_eq_zero (ratAnalytic_evalOne hbd (Wu u)) hderiv0
  intro a ha
  rw [hr_decomp a ha]
  refine Finset.sum_eq_zero fun u hu => ?_
  have hmk : ((blockZeroSubmodule c).mkQ (Wu u)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (hWu_mem u hu)
  have hlin0 : ∑ a' ∈ S₀, (bR.repr (r a') u) • b₀ a' = 0 := by
    rw [← hmk]
    dsimp only [Wu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_out]
  have hcoord : bR.repr (r a) u = 0 :=
    linearIndependent_iff'.mp b₀.linearIndependent S₀ (fun a' => bR.repr (r a') u) hlin0 a ha
  rw [hcoord, Rat.cast_zero, mul_zero]

private def splitBlockEquiv {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (i₀ : ι) :
    (({i : ι // i ≠ i₀} ⊕ Σ j : {i : ι // i ≠ i₀}, Fin (n j.1)) ⊕ (Unit ⊕ Fin (n i₀))) ≃
      (ι ⊕ Σ i : ι, Fin (n i)) where
  toFun
    | .inl (.inl j) => .inl j.1
    | .inl (.inr ⟨j, t⟩) => .inr ⟨j.1, t⟩
    | .inr (.inl ()) => .inl i₀
    | .inr (.inr t) => .inr ⟨i₀, t⟩
  invFun
    | .inl i => if h : i = i₀ then .inr (.inl ()) else .inl (.inl ⟨i, h⟩)
    | .inr ⟨i, t⟩ => if h : i = i₀ then .inr (.inr (h ▸ t)) else .inl (.inr ⟨⟨i, h⟩, t⟩)
  left_inv := by
    rintro ((j | ⟨j, t⟩) | (⟨⟩ | t))
    · simp [j.2]
    · simp [j.2]
    · simp
    · simp
  right_inv := by
    rintro (i | ⟨i, t⟩)
    · by_cases h : i = i₀ <;> simp [h]
    · by_cases h : i = i₀
      · subst h; simp
      · simp [h]

private lemma sep_ideal_card : ∀ (m : ℕ) (ι : Type) [Fintype ι], Fintype.card ι = m →
    ∀ (n B' : ι → ℕ) (c : ∀ i : ι, Fin (n i) → ℕ → ℕ),
      (∀ i t l, c i t l ≤ B' i) →
      ∀ T : MvPolynomial (ι ⊕ Σ i : ι, Fin (n i)) ℚ,
        (∀ z : ι → ℝ, (∀ i, |z i| < 1) →
          MvPolynomial.aeval (Sum.elim z
            (fun p : Σ i : ι, Fin (n i) => ∑' l : ℕ, (c p.1 p.2 l : ℝ) * (z p.1) ^ l)) T = 0) →
        T ∈ Ideal.span {T' | ∃ (i : ι) (U : MvPolynomial (Unit ⊕ Fin (n i)) ℚ),
          T' = MvPolynomial.rename
            (Sum.elim (fun _ => (Sum.inl i : ι ⊕ Σ j : ι, Fin (n j)))
              (fun t => Sum.inr ⟨i, t⟩)) U ∧
          ∀ x : ℝ, |x| < 1 →
            MvPolynomial.aeval (Sum.elim (fun _ => x)
              (fun t => ∑' l : ℕ, (c i t l : ℝ) * x ^ l)) U = 0}
  | 0, ι, _, hm, n, _, c, _, T, hT => by
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hm
    have : IsEmpty (Σ i : ι, Fin (n i)) := ⟨fun p => isEmptyElim p.1⟩
    let q : ℚ := MvPolynomial.isEmptyAlgEquiv ℚ (ι ⊕ Σ i : ι, Fin (n i)) T
    have hC : MvPolynomial.C q = T :=
      (MvPolynomial.isEmptyAlgEquiv ℚ (ι ⊕ Σ i : ι, Fin (n i))).symm_apply_apply T
    have h0 := hT isEmptyElim (fun i => isEmptyElim i)
    rw [← hC, MvPolynomial.aeval_C, eq_ratCast] at h0
    have hq : q = 0 := Rat.cast_eq_zero.mp h0
    rw [← hC, hq, map_zero]
    exact Submodule.zero_mem _
  | m + 1, ι, _, hm, n, B', c, hbd, T, hT => by
    classical
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let ι' := {i : ι // i ≠ i₀}
    have hcard' : Fintype.card ι' = m := by
      have heq : Finset.univ.filter (fun i : ι => i ≠ i₀) = (Finset.univ : Finset ι).erase i₀ := by
        ext i; simp [and_comm]
      have hc1 : Fintype.card ι' = (Finset.univ.filter (fun i : ι => i ≠ i₀)).card :=
        Fintype.card_subtype _
      have hc2 : ((Finset.univ : Finset ι).erase i₀).card = Fintype.card ι - 1 :=
        Finset.card_erase_of_mem (Finset.mem_univ i₀)
      rw [heq, hc2, hm] at hc1
      exact hc1
    let V := ι ⊕ Σ i : ι, Fin (n i)
    let V' := ι' ⊕ Σ j : ι', Fin (n j.1)
    let V₀ := Unit ⊕ Fin (n i₀)
    let e := splitBlockEquiv n i₀
    let emb' : V' → V := fun x => e (.inl x)
    let emb₀ : V₀ → V :=
      Sum.elim (fun _ => (Sum.inl i₀ : V)) (fun t => Sum.inr ⟨i₀, t⟩)
    have hemb₀ : ∀ y : V₀, e (.inr y) = emb₀ y := by
      rintro (⟨⟩ | t) <;> rfl
    let Ψ : MvPolynomial V' (MvPolynomial V₀ ℚ) →+* MvPolynomial V ℚ :=
      (MvPolynomial.rename e).toRingHom.comp (MvPolynomial.sumRingEquiv ℚ V' V₀).symm.toRingHom
    have hΨ_C : ∀ U : MvPolynomial V₀ ℚ, Ψ (MvPolynomial.C U) = MvPolynomial.rename emb₀ U := by
      intro U
      let Φ₁ : MvPolynomial V₀ ℚ →+* MvPolynomial V ℚ := Ψ.comp MvPolynomial.C
      change Φ₁ U = (MvPolynomial.rename emb₀).toRingHom U
      congr 1
      apply MvPolynomial.ringHom_ext'
      · ext q; simp [Φ₁, Ψ]
      · intro y
        simp only [Φ₁, Ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, MvPolynomial.sumRingEquiv_symm_C_X,
          MvPolynomial.rename_X, hemb₀]
    have hΨ_map : ∀ Q' : MvPolynomial V' ℚ,
        Ψ (MvPolynomial.map MvPolynomial.C Q') = MvPolynomial.rename emb' Q' := by
      intro Q'
      let Φ₂ : MvPolynomial V' ℚ →+* MvPolynomial V ℚ := Ψ.comp (MvPolynomial.map MvPolynomial.C)
      change Φ₂ Q' = (MvPolynomial.rename emb').toRingHom Q'
      congr 1
      apply MvPolynomial.ringHom_ext'
      · ext q; simp [Φ₂, Ψ]
      · intro x
        simp [Φ₂, Ψ, emb']
    let P : MvPolynomial V' (MvPolynomial V₀ ℚ) :=
      MvPolynomial.sumRingEquiv ℚ V' V₀ (MvPolynomial.rename e.symm T)
    have hΨP : Ψ P = T := by
      simp only [Ψ, P, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.symm_apply_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      simpa [MvPolynomial.rename_rename] using
        congrArg (fun f => MvPolynomial.rename f T) (Equiv.self_comp_symm e)
    let J := blockZeroSubmodule (c i₀)
    let b₀ := Module.Basis.ofVectorSpace ℚ (MvPolynomial V₀ ℚ ⧸ J)
    let S₀ : Finset (Module.Basis.ofVectorSpaceIndex ℚ (MvPolynomial V₀ ℚ ⧸ J)) :=
      P.support.biUnion (fun d => (b₀.repr (Submodule.Quotient.mk (P.coeff d))).support)
    let rem : (V' →₀ ℕ) → MvPolynomial V₀ ℚ := fun d =>
      P.coeff d - ∑ a ∈ S₀, (b₀.repr (Submodule.Quotient.mk (P.coeff d)) a) • Quotient.out (b₀ a)
    have hrem_mem : ∀ d ∈ P.support, rem d ∈ J := by
      intro d hd
      rw [← Submodule.Quotient.mk_eq_zero]
      change J.mkQ (rem d) = 0
      dsimp only [rem]
      rw [map_sub, map_sum]
      have hsub : (b₀.repr (Submodule.Quotient.mk (P.coeff d))).support ⊆ S₀ :=
        Finset.subset_biUnion_of_mem
          (fun x => (b₀.repr (Submodule.Quotient.mk (P.coeff x))).support) hd
      have htot := b₀.linearCombination_repr (Submodule.Quotient.mk (P.coeff d))
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at htot
      have hsum_eq : ∑ a ∈ S₀,
          J.mkQ ((b₀.repr (Submodule.Quotient.mk (P.coeff d)) a) •
            Quotient.out (b₀ a)) = Submodule.Quotient.mk (P.coeff d) := by
        conv_rhs => rw [← htot]
        symm
        refine (Finset.sum_subset hsub ?_).trans ?_
        · intro a _ ha
          rw [Finsupp.notMem_support_iff.mp ha]
          simp
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_out]
      rw [hsum_eq, Submodule.mkQ_apply, sub_self]
    let P' : Module.Basis.ofVectorSpaceIndex ℚ (MvPolynomial V₀ ℚ ⧸ J) → MvPolynomial V' ℚ :=
      fun a => ∑ d ∈ P.support,
        MvPolynomial.monomial d (b₀.repr (Submodule.Quotient.mk (P.coeff d)) a)
    have hP_decomp : P =
        (∑ d ∈ P.support, MvPolynomial.C (rem d) *
          MvPolynomial.map MvPolynomial.C (MvPolynomial.monomial d (1 : ℚ))) +
        ∑ a ∈ S₀, MvPolynomial.C (Quotient.out (b₀ a)) * MvPolynomial.map MvPolynomial.C (P' a) := by
      refine MvPolynomial.ext _ _ fun d => ?_
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, P', MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial, apply_ite MvPolynomial.C, map_one, map_zero,
        mul_ite, mul_one, mul_zero]
      by_cases hd : d ∈ P.support
      · have h1 : (∑ x ∈ P.support, if x = d then rem x else 0) = rem d := by
          rw [Finset.sum_eq_single d (fun x _ hxd => if_neg hxd) (fun h => (h hd).elim), if_pos rfl]
        have h2 : ∀ a, (∑ x ∈ P.support,
            if x = d then b₀.repr (Submodule.Quotient.mk (P.coeff x)) a else 0) =
            b₀.repr (Submodule.Quotient.mk (P.coeff d)) a := fun a => by
          rw [Finset.sum_eq_single d (fun x _ hxd => if_neg hxd) (fun h => (h hd).elim), if_pos rfl]
        rw [h1]
        simp_rw [h2]
        dsimp only [rem]
        have hsmul : ∑ a ∈ S₀,
            Quotient.out (b₀ a) * MvPolynomial.C (b₀.repr (Submodule.Quotient.mk (P.coeff d)) a) =
            ∑ a ∈ S₀, (b₀.repr (Submodule.Quotient.mk (P.coeff d)) a) • Quotient.out (b₀ a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_comm]
        rw [hsmul, sub_add_cancel]
      · have h0 : P.coeff d = 0 := Finsupp.notMem_support_iff.mp hd
        have h1 : (∑ x ∈ P.support, if x = d then rem x else 0) = 0 :=
          Finset.sum_eq_zero fun x hx =>
            if_neg (fun (hxd : x = d) => hd (hxd ▸ hx))
        have h2 : ∀ a, (∑ x ∈ P.support,
            if x = d then b₀.repr (Submodule.Quotient.mk (P.coeff x)) a else 0) = 0 :=
          fun a => Finset.sum_eq_zero fun x hx =>
            if_neg (fun (hxd : x = d) => hd (hxd ▸ hx))
        simp [h0, h1, h2]
    have hT_decomp : T =
        (∑ d ∈ P.support, MvPolynomial.rename emb₀ (rem d) *
          MvPolynomial.rename emb' (MvPolynomial.monomial d (1 : ℚ))) +
        ∑ a ∈ S₀, MvPolynomial.rename emb₀ (Quotient.out (b₀ a)) *
          MvPolynomial.rename emb' (P' a) := by
      rw [← hΨP]
      conv_lhs => rw [hP_decomp]
      simp only [map_add, map_sum, map_mul, hΨ_C, hΨ_map]
    let gens : Set (MvPolynomial V ℚ) :=
      {T' | ∃ (i : ι) (U : MvPolynomial (Unit ⊕ Fin (n i)) ℚ),
        T' = MvPolynomial.rename
          (Sum.elim (fun _ => (Sum.inl i : V)) (fun t => Sum.inr ⟨i, t⟩)) U ∧
        ∀ x : ℝ, |x| < 1 →
          MvPolynomial.aeval (Sum.elim (fun _ => x)
            (fun t => ∑' l : ℕ, (c i t l : ℝ) * x ^ l)) U = 0}
    have hfirst_mem : (∑ d ∈ P.support, MvPolynomial.rename emb₀ (rem d) *
        MvPolynomial.rename emb' (MvPolynomial.monomial d (1 : ℚ))) ∈ Ideal.span gens := by
      refine Submodule.sum_mem _ fun d hd => ?_
      refine Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
      exact ⟨i₀, rem d, rfl, hrem_mem d hd⟩
    have hP'_mem : ∀ a ∈ S₀, MvPolynomial.rename emb' (P' a) ∈ Ideal.span gens := by
      have hP'_vanish : ∀ z' : ι' → ℝ, (∀ j, |z' j| < 1) →
          ∀ a ∈ S₀, MvPolynomial.aeval (Sum.elim z'
            (fun p : Σ j : ι', Fin (n j.1) =>
              ∑' l : ℕ, (c p.1.1 p.2 l : ℝ) * (z' p.1) ^ l)) (P' a) = 0 := by
        intro z' hz'
        refine block_basis_real_indep (hbd i₀) b₀ S₀ _ (fun x hx => ?_)
        let z : ι → ℝ := fun i => if h : i = i₀ then x else z' ⟨i, h⟩
        have hz : ∀ i, |z i| < 1 := by
          intro i
          by_cases h : i = i₀
          · simp [z, h, hx]
          · simp [z, h, hz' ⟨i, h⟩]
        let evV : MvPolynomial V ℚ →ₐ[ℚ] ℝ :=
          MvPolynomial.aeval (Sum.elim z
            (fun p : Σ i : ι, Fin (n i) => ∑' l : ℕ, (c p.1 p.2 l : ℝ) * (z p.1) ^ l))
        have hev₀ : ∀ U : MvPolynomial V₀ ℚ,
            evV (MvPolynomial.rename emb₀ U) = evalOne (c i₀) x U := by
          intro U
          dsimp only [evV, evalOne]
          rw [MvPolynomial.aeval_rename]
          congr 1
          ext y
          rcases y with ⟨⟩ | t <;> simp [emb₀, z]
        have hev' : ∀ Q' : MvPolynomial V' ℚ,
            evV (MvPolynomial.rename emb' Q') =
              MvPolynomial.aeval (Sum.elim z'
                (fun p : Σ j : ι', Fin (n j.1) =>
                  ∑' l : ℕ, (c p.1.1 p.2 l : ℝ) * (z' p.1) ^ l)) Q' := by
          intro Q'
          dsimp only [evV]
          rw [MvPolynomial.aeval_rename]
          congr 1
          ext w
          rcases w with j | ⟨j, t⟩ <;> simp [emb', e, splitBlockEquiv, z, j.2]
        have hTz : evV T = 0 := hT z hz
        rw [hT_decomp, map_add, map_sum, map_sum] at hTz
        have h1z : (∑ d ∈ P.support, evV (MvPolynomial.rename emb₀ (rem d) *
            MvPolynomial.rename emb' (MvPolynomial.monomial d (1 : ℚ)))) = 0 := by
          refine Finset.sum_eq_zero fun d hd => ?_
          rw [map_mul, hev₀, (hrem_mem d hd) x hx, zero_mul]
        rw [h1z, zero_add] at hTz
        rw [← hTz]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, hev₀, hev', mul_comm]
      intro a ha
      have hmem' := sep_ideal_card m ι' hcard' (fun j => n j.1) (fun j => B' j.1)
        (fun j => c j.1) (fun j => hbd j.1) (P' a) (fun z' hz' => hP'_vanish z' hz' a ha)
      generalize P' a = Q' at hmem' ⊢
      induction hmem' using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨j, U, rfl, hU⟩ := hg
        refine Ideal.subset_span ⟨j.1, U, ?_, hU⟩
        have hfn : (emb' ∘ Sum.elim (fun _ : Unit => (Sum.inl j : V'))
              (fun t : Fin (n j.1) => Sum.inr ⟨j, t⟩)) =
            Sum.elim (fun _ : Unit => (Sum.inl j.1 : V))
              (fun t : Fin (n j.1) => Sum.inr ⟨j.1, t⟩) := by
          funext y
          rcases y with ⟨⟩ | t <;> rfl
        rw [MvPolynomial.rename_rename, hfn]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        rw [smul_eq_mul, map_mul]
        exact Ideal.mul_mem_left _ _ hx
    rw [hT_decomp]
    refine Submodule.add_mem _ hfirst_mem ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    exact Ideal.mul_mem_left _ _ (hP'_mem a ha)

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1.H2 := by
  intro ι _ n B' c hbd T hT
  exact sep_ideal_card (Fintype.card ι) ι rfl n B' c hbd T hT
