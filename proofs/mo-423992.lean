import OMAStatements.S_mo_423992

open MeasureTheory Filter Topology
open scoped BigOperators Pointwise

namespace MO423992

/-- The open unit cube `(0, 1)^N`. -/
def unitCube (N : ℕ) : Set (Fin N → ℝ) :=
  Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1

lemma measurableSet_unitCube (N : ℕ) : MeasurableSet (unitCube N) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

lemma volume_unitCube (N : ℕ) : volume (unitCube N) = 1 := by
  simp [unitCube, MeasureTheory.volume_pi_pi]

/-- Symmetric Selberg weight on `(0, 1)^N` using absolute differences `|x n - x m|`. -/
noncomputable def cubeWeight (N : ℕ) (α β γ : ℂ) (x : Fin N → ℝ) : ℂ :=
  (∏ i : Fin N, ((x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β)) *
    ∏ m : Fin N, ∏ n ∈ Finset.Ioi m, ((|x n - x m| : ℝ) : ℂ) ^ (2 * γ)

/-- Monomial Selberg integral over the unit cube `(0, 1)^N`. -/
noncomputable def cubeInt (N : ℕ) (a : Fin N → ℕ) (α β γ : ℂ) : ℂ :=
  ∫ x in unitCube N, (∏ i : Fin N, (x i : ℂ) ^ (a i)) * cubeWeight N α β γ x

/-- Norm bound `‖(r : ℂ) ^ z‖ ≤ 1` for `r ∈ [0, 1]` and `0 ≤ z.re`. -/
lemma norm_cpow_ofReal_le_one {r : ℝ} {z : ℂ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz : 0 ≤ z.re) :
    ‖(r : ℂ) ^ z‖ ≤ 1 := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · by_cases h0 : z = 0
    · simp [h0]
    · simp [Complex.zero_cpow h0]
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos hrpos]
    exact Real.rpow_le_one hr0 hr1 hz

lemma norm_cubeWeight_le_one {N : ℕ} {α β γ : ℂ} (hα : 0 ≤ α.re) (hβ : 0 ≤ β.re)
    (hγ : 0 ≤ γ.re) {x : Fin N → ℝ} (hx : x ∈ unitCube N) :
    ‖cubeWeight N α β γ x‖ ≤ 1 := by
  unfold cubeWeight
  rw [norm_mul, norm_prod, norm_prod]
  have h1 : ∏ i : Fin N, ‖(x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β‖ ≤ 1 := by
    refine Finset.prod_le_one (fun i _ => norm_nonneg _) fun i _ => ?_
    have hi := hx i (Set.mem_univ i)
    rw [norm_mul]
    have ha : ‖(x i : ℂ) ^ α‖ ≤ 1 := norm_cpow_ofReal_le_one hi.1.le hi.2.le hα
    have hb : ‖(((1 - x i : ℝ) : ℂ)) ^ β‖ ≤ 1 :=
      norm_cpow_ofReal_le_one (by linarith [hi.2]) (by linarith [hi.1]) hβ
    nlinarith [norm_nonneg ((x i : ℂ) ^ α), norm_nonneg ((((1 - x i : ℝ) : ℂ)) ^ β)]
  have h2 : ∏ m : Fin N, ‖∏ n ∈ Finset.Ioi m, ((|x n - x m| : ℝ) : ℂ) ^ (2 * γ)‖ ≤ 1 := by
    refine Finset.prod_le_one (fun m _ => norm_nonneg _) fun m _ => ?_
    rw [norm_prod]
    refine Finset.prod_le_one (fun n _ => norm_nonneg _) fun n _ => ?_
    have hm := hx m (Set.mem_univ m)
    have hn := hx n (Set.mem_univ n)
    have hdiff : |x n - x m| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hm.1, hm.2, hn.1, hn.2]
    have h2γ : 0 ≤ (2 * γ).re := by simp; linarith
    exact norm_cpow_ofReal_le_one (abs_nonneg _) hdiff h2γ
  nlinarith [Finset.prod_nonneg (s := (Finset.univ : Finset (Fin N))) (fun i _ => norm_nonneg ((x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β)),
    Finset.prod_nonneg (s := (Finset.univ : Finset (Fin N))) (fun m _ => norm_nonneg (∏ n ∈ Finset.Ioi m, ((|x n - x m| : ℝ) : ℂ) ^ (2 * γ)))]

lemma continuous_ofReal_cpow_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Continuous (fun r : ℝ => ((max r 0 : ℝ) : ℂ) ^ z) := by
  refine continuous_iff_continuousAt.mpr fun r => ?_
  by_cases hr : 0 < r
  · have hev : (fun t : ℝ => ((max t 0 : ℝ) : ℂ) ^ z) =ᶠ[𝓝 r] fun t : ℝ => (t : ℂ) ^ z := by
      filter_upwards [eventually_gt_nhds hr] with t ht
      rw [max_eq_left ht.le]
    refine ContinuousAt.congr ?_ hev.symm
    exact Complex.continuousAt_ofReal_cpow_const r z (Or.inr hr.ne')
  · push Not at hr
    by_cases hr0 : r < 0
    · have hev : (fun t : ℝ => ((max t 0 : ℝ) : ℂ) ^ z) =ᶠ[𝓝 r] fun _ => ((0 : ℝ) : ℂ) ^ z := by
        filter_upwards [eventually_lt_nhds hr0] with t ht
        rw [max_eq_right ht.le]
      exact continuousAt_const.congr hev.symm
    · have hreq : r = 0 := le_antisymm hr (not_lt.mp hr0)
      subst hreq
      have hz0 : z ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
      rw [ContinuousAt, max_self, Complex.ofReal_zero, Complex.zero_cpow hz0]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hpow : Tendsto (fun t : ℝ => |t| ^ z.re) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have h1 : ContinuousAt (fun u : ℝ => u ^ z.re) 0 :=
          Real.continuousAt_rpow_const 0 z.re (Or.inr hz.le)
        have h1' : Tendsto (fun u : ℝ => u ^ z.re) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa [Real.zero_rpow hz.ne'] using h1.tendsto
        exact h1'.comp (continuous_abs.continuousAt.tendsto.trans (by simp))
      filter_upwards [Metric.tendsto_nhds.mp hpow ε hε] with t ht
      rw [dist_zero_right] at ht ⊢
      by_cases ht0 : 0 < t
      · rw [max_eq_left ht0.le, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
          abs_of_pos ht0] at ht
        exact ht
      · push Not at ht0
        rw [max_eq_right ht0, Complex.ofReal_zero, Complex.zero_cpow hz0, norm_zero]
        exact hε

lemma continuous_abs_cpow_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Continuous (fun r : ℝ => ((|r| : ℝ) : ℂ) ^ z) := by
  have h : (fun r : ℝ => ((|r| : ℝ) : ℂ) ^ z) =
      (fun u : ℝ => ((max u 0 : ℝ) : ℂ) ^ z) ∘ abs := by
    ext r; simp
  rw [h]
  exact (continuous_ofReal_cpow_of_re_pos hz).comp continuous_abs

lemma measurable_cubeWeight (N : ℕ) (α β γ : ℂ) :
    Measurable (cubeWeight N α β γ) := by
  unfold cubeWeight
  refine Measurable.mul ?_ ?_
  · refine Finset.measurable_prod _ fun i _ => Measurable.mul ?_ ?_
    · exact (Complex.measurable_ofReal.comp (measurable_pi_apply i)).pow_const α
    · exact (Complex.measurable_ofReal.comp (measurable_const.sub (measurable_pi_apply i))).pow_const β
  · refine Finset.measurable_prod _ fun m _ => Finset.measurable_prod _ fun n _ => ?_
    exact (Complex.measurable_ofReal.comp
      (((measurable_pi_apply n).sub (measurable_pi_apply m)).abs)).pow_const (2 * γ)

lemma integrableOn_monomial_cubeWeight {N : ℕ} (a : Fin N → ℕ) {α β γ : ℂ}
    (hα : 0 ≤ α.re) (hβ : 0 ≤ β.re) (hγ : 0 ≤ γ.re) :
    IntegrableOn (fun x => (∏ i : Fin N, (x i : ℂ) ^ (a i)) * cubeWeight N α β γ x)
      (unitCube N) volume := by
  have hm : Measurable (fun x : Fin N → ℝ =>
      (∏ i : Fin N, (x i : ℂ) ^ (a i)) * cubeWeight N α β γ x) :=
    (Finset.measurable_prod _ fun i _ =>
      (Complex.measurable_ofReal.comp (measurable_pi_apply i)).pow_const _).mul
      (measurable_cubeWeight N α β γ)
  have hfin : volume (unitCube N) < ⊤ := by rw [volume_unitCube]; exact ENNReal.one_lt_top
  refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) hfin.ne) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube N)] with x hx
  rw [norm_mul, norm_prod]
  have hp : ∏ i : Fin N, ‖(x i : ℂ) ^ (a i)‖ ≤ 1 := by
    refine Finset.prod_le_one (fun i _ => norm_nonneg _) fun i _ => ?_
    have hi := hx i (Set.mem_univ i)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hi.1.le]
    exact pow_le_one₀ hi.1.le hi.2.le
  have hw := norm_cubeWeight_le_one hα hβ hγ hx
  nlinarith [Finset.prod_nonneg (s := (Finset.univ : Finset (Fin N))) (fun i _ => norm_nonneg ((x i : ℂ) ^ (a i))),
    norm_nonneg (cubeWeight N α β γ x)]

/-- Pairwise product over `m < n` of a symmetric function of `|x n - x m|` is invariant under
permutations of coordinates. -/
lemma prod_Ioi_abs_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (f : ℝ → ℂ) (x : Fin N → ℝ) :
    (∏ m : Fin N, ∏ n ∈ Finset.Ioi m, f |x (σ n) - x (σ m)|) =
      ∏ m : Fin N, ∏ n ∈ Finset.Ioi m, f |x n - x m| := by
  let S : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin N × Fin N)).filter fun p => p.1 < p.2
  have hmemS : ∀ p : Fin N × Fin N, p ∈ S ↔ p.1 < p.2 := by
    intro p; simp [S]
  have hsplit : ∀ g : Fin N × Fin N → ℂ,
      (∏ m : Fin N, ∏ n ∈ Finset.Ioi m, g (m, n)) = ∏ p ∈ S, g p := by
    intro g
    rw [← Finset.prod_sigma (s := (Finset.univ : Finset (Fin N))) (t := fun m => Finset.Ioi m)
      (f := fun p => g (p.1, p.2))]
    refine Finset.prod_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [hmemS]
      exact Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2
    · intro a _ b _ h
      cases a; cases b; cases h; rfl
    · intro q hq
      rw [hmemS] at hq
      exact ⟨⟨q.1, q.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hq⟩, rfl⟩
    · intro _ _; rfl
  rw [hsplit (fun p => f |x (σ p.2) - x (σ p.1)|), hsplit (fun p => f |x p.2 - x p.1|)]
  let g : Fin N × Fin N → Fin N × Fin N := fun p =>
    if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  refine Finset.prod_bij (fun p _ => g p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [hmemS] at hp ⊢
    dsimp only [g]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (fun heq => hp.ne (σ.injective heq.symm))
  · intro p₁ hp₁ p₂ hp₂ hEq
    rw [hmemS] at hp₁ hp₂
    dsimp only [g] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact Prod.ext (σ.injective (congrArg Prod.fst hEq)) (σ.injective (congrArg Prod.snd hEq))
    · have e1 : p₁.1 = p₂.2 := σ.injective (congrArg Prod.fst hEq)
      have e2 : p₁.2 = p₂.1 := σ.injective (congrArg Prod.snd hEq)
      exact absurd (e1 ▸ e2 ▸ hp₁) (lt_asymm hp₂)
    · have e1 : p₁.2 = p₂.1 := σ.injective (congrArg Prod.fst hEq)
      have e2 : p₁.1 = p₂.2 := σ.injective (congrArg Prod.snd hEq)
      exact absurd (e2 ▸ e1 ▸ hp₁) (lt_asymm hp₂)
    · exact Prod.ext (σ.injective (congrArg Prod.snd hEq)) (σ.injective (congrArg Prod.fst hEq))
  · intro q hq
    rw [hmemS] at hq
    by_cases h : σ.symm q.1 < σ.symm q.2
    · refine ⟨(σ.symm q.1, σ.symm q.2), (hmemS _).mpr h, ?_⟩
      simp [g, hq]
    · refine ⟨(σ.symm q.2, σ.symm q.1), (hmemS _).mpr (lt_of_le_of_ne (not_lt.mp h)
        (fun heq => hq.ne (σ.symm.injective heq.symm))), ?_⟩
      have hnot : ¬ q.2 < q.1 := not_lt.mpr hq.le
      simp [g, hnot]
  · intro p _
    dsimp only [g]
    split_ifs with h
    · rfl
    · rw [abs_sub_comm]

lemma cubeWeight_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (α β γ : ℂ) (x : Fin N → ℝ) :
    cubeWeight N α β γ (x ∘ σ) = cubeWeight N α β γ x := by
  unfold cubeWeight
  congr 1
  · exact Equiv.prod_comp σ (fun i => (x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β)
  · exact prod_Ioi_abs_perm σ (fun r => (r : ℂ) ^ (2 * γ)) x

/-- Permuting coordinates preserves `unitCube N`. -/
lemma perm_mem_unitCube {N : ℕ} (σ : Equiv.Perm (Fin N)) {x : Fin N → ℝ} :
    x ∘ σ ∈ unitCube N ↔ x ∈ unitCube N := by
  constructor
  · intro hx i _
    simpa using hx (σ.symm i) (Set.mem_univ _)
  · intro hx i _
    exact hx (σ i) (Set.mem_univ _)

/-- Measure-preserving permutation of coordinates on `Fin N → ℝ`. -/
lemma integral_unitCube_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (f : (Fin N → ℝ) → ℂ) :
    (∫ x in unitCube N, f (x ∘ σ)) = ∫ x in unitCube N, f x := by
  let e : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) σ.symm
  have he_apply : ∀ x : Fin N → ℝ, e x = x ∘ σ := by
    intro x; ext i
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) σ.symm
  have himg : e ⁻¹' unitCube N = unitCube N := by
    ext x; simp [he_apply, perm_mem_unitCube]
  have hset := hmp.setIntegral_preimage_emb e.measurableEmbedding f (unitCube N)
  rw [himg] at hset
  simpa [he_apply] using hset

lemma cubeInt_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (a : Fin N → ℕ) (α β γ : ℂ) :
    cubeInt N (a ∘ σ) α β γ = cubeInt N a α β γ := by
  unfold cubeInt
  rw [← integral_unitCube_comp_perm σ]
  refine setIntegral_congr_fun (measurableSet_unitCube N) fun x _ => ?_
  rw [cubeWeight_comp_perm]
  congr 1
  exact Equiv.prod_comp σ (fun i => (x i : ℂ) ^ (a i))

/-- Diagonals `{x | ∃ i ≠ j, x i = x j}` have measure zero in `Fin N → ℝ`. -/
lemma volume_diag_eq_zero (N : ℕ) :
    volume {x : Fin N → ℝ | ¬ Function.Injective x} = 0 := by
  have hsub : {x : Fin N → ℝ | ¬ Function.Injective x} ⊆
      ⋃ (i : Fin N) (j : Fin N) (_ : i ≠ j), {x : Fin N → ℝ | x i = x j} := by
    intro x hx
    simp only [Function.Injective, not_forall] at hx
    rcases hx with ⟨i, j, hij, hne⟩
    exact Set.mem_iUnion₂.mpr ⟨i, j, Set.mem_iUnion.mpr ⟨hne, hij⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hne => ?_)
  let L : Submodule ℝ (Fin N → ℝ) :=
    { carrier := {x | x i = x j}
      add_mem' := fun {a b} ha hb => by
        change a i + b i = a j + b j
        change a i = a j at ha
        change b i = b j at hb
        rw [ha, hb]
      zero_mem' := rfl
      smul_mem' := fun c {a} ha => by
        change c * a i = c * a j
        change a i = a j at ha
        rw [ha] }
  have hLne : L ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single i (1 : ℝ) : Fin N → ℝ) ∈ L := by rw [htop]; trivial
    have h1 : (Pi.single i (1 : ℝ) : Fin N → ℝ) i = (Pi.single i (1 : ℝ) : Fin N → ℝ) j := hmem
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne.symm] at h1
  exact Measure.addHaar_submodule volume L hLne

/-- On `OMA.S_mo_423992.simplex N`, `integrand` agrees with `p * cubeWeight`. -/
lemma integrand_eq_eval_mul_cubeWeight {N : ℕ} (p : MvPolynomial (Fin N) ℂ) (α β γ : ℂ)
    {x : Fin N → ℝ} (hx : x ∈ OMA.S_mo_423992.simplex N) :
    OMA.S_mo_423992.integrand N p α β γ x =
      MvPolynomial.eval (fun i => (x i : ℂ)) p * cubeWeight N α β γ x := by
  unfold OMA.S_mo_423992.integrand cubeWeight
  rw [mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun m _ => Finset.prod_congr rfl fun n hn => ?_
  have hlt : m < n := Finset.mem_Ioi.mp hn
  have hpos : 0 < x n - x m := sub_pos.mpr (hx.2 hlt)
  rw [abs_of_pos hpos]

/-- For a symmetric polynomial `p`, integrating over `unitCube N` equals `N!` times `selbergLike`. -/
lemma integral_unitCube_symm_eq_factorial_mul_selbergLike {N : ℕ}
    (p : MvPolynomial (Fin N) ℂ) (hp : p.IsSymmetric) {α β γ : ℂ}
    (hα : 0 ≤ α.re) (hβ : 0 ≤ β.re) (hγ : 0 ≤ γ.re) :
    (∫ x in unitCube N, MvPolynomial.eval (fun i => (x i : ℂ)) p * cubeWeight N α β γ x) =
      (N.factorial : ℂ) * OMA.S_mo_423992.selbergLike N p α β γ := by
  let F : (Fin N → ℝ) → ℂ := fun x =>
    MvPolynomial.eval (fun i => (x i : ℂ)) p * cubeWeight N α β γ x
  have hF_int : IntegrableOn F (unitCube N) volume := by
    have hF_eq : F = fun x =>
        ∑ d ∈ p.support, p.coeff d *
          ((∏ i : Fin N, (x i : ℂ) ^ (d i)) * cubeWeight N α β γ x) := by
      ext x
      simp only [F, MvPolynomial.eval_eq', Finset.sum_mul, mul_assoc]
    rw [hF_eq]
    exact integrable_finsetSum _ fun d _ =>
      (integrableOn_monomial_cubeWeight (fun i => d i) hα hβ hγ).const_mul _
  let S : Equiv.Perm (Fin N) → Set (Fin N → ℝ) := fun σ =>
    {x | x ∈ unitCube N ∧ StrictMono (x ∘ σ)}
  have hS_meas : ∀ σ, MeasurableSet (S σ) := by
    intro σ
    have hEq : S σ = unitCube N ∩ ⋂ (i : Fin N) (j : Fin N) (_ : i < j),
        {x : Fin N → ℝ | x (σ i) < x (σ j)} := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, StrictMono,
        Function.comp_apply]
    rw [hEq]
    refine (measurableSet_unitCube N).inter (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_)
    exact measurableSet_lt (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))
  have hS_disj : Set.PairwiseDisjoint (Set.univ : Set (Equiv.Perm (Fin N))) S := by
    intro σ₁ _ σ₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    apply hne
    have hcard : ∀ τ : Equiv.Perm (Fin N), StrictMono (x ∘ τ) →
        ∀ k : Fin N, (Finset.univ.filter fun j : Fin N => x j < x (τ k)).card = k.val := by
      intro τ hτ k
      have hEq : (Finset.univ.filter fun j : Fin N => x j < x (τ k)) =
          Finset.image τ (Finset.univ.filter fun m : Fin N => m < k) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj
          refine ⟨τ.symm j, ?_, τ.apply_symm_apply j⟩
          exact hτ.lt_iff_lt.mp (by simpa using hj)
        · rintro ⟨m, hm, rfl⟩
          exact hτ hm
      rw [hEq, Finset.card_image_of_injective _ τ.injective]
      have : (Finset.univ.filter fun m : Fin N => m < k) = Finset.Iio k := by ext; simp
      rw [this, Fin.card_Iio]
    apply Equiv.ext
    intro i
    have hc1 := hcard σ₁ hx1.2 (σ₁.symm (σ₂ i))
    have hc2 := hcard σ₂ hx2.2 i
    simp only [Equiv.apply_symm_apply] at hc1
    have hEq : σ₁.symm (σ₂ i) = i := Fin.ext (hc1.symm.trans hc2)
    have hEq' : σ₂ i = σ₁ i := by simpa using congrArg σ₁ hEq
    exact hEq'.symm
  have hU_ae : (⋃ σ : Equiv.Perm (Fin N), S σ) =ᵐ[volume] unitCube N := by
    have hsub : (⋃ σ : Equiv.Perm (Fin N), S σ) ⊆ unitCube N :=
      Set.iUnion_subset fun _ _ hx => hx.1
    have hdiff : unitCube N \ (⋃ σ : Equiv.Perm (Fin N), S σ) ⊆
        {x : Fin N → ℝ | ¬ Function.Injective x} := by
      intro x ⟨hxU, hxnot⟩ hinj
      apply hxnot
      let σ : Equiv.Perm (Fin N) := Tuple.sort x
      refine Set.mem_iUnion.mpr ⟨σ, hxU, ?_⟩
      exact (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp σ.injective)
    have hsub0 : (⋃ σ : Equiv.Perm (Fin N), S σ) \ unitCube N = ∅ :=
      Set.sdiff_eq_empty.mpr hsub
    exact Filter.EventuallyEq.symm (ae_eq_set.mpr
      ⟨measure_mono_null hdiff (volume_diag_eq_zero N), by rw [hsub0, measure_empty]⟩)
  have h1 : (∫ x in unitCube N, F x) = ∫ x in ⋃ σ : Equiv.Perm (Fin N), S σ, F x :=
    (setIntegral_congr_set hU_ae).symm
  rw [h1]
  have h2 : (∫ x in ⋃ σ : Equiv.Perm (Fin N), S σ, F x) =
      ∑ σ : Equiv.Perm (Fin N), ∫ x in S σ, F x := by
    have hUeq : (⋃ σ : Equiv.Perm (Fin N), S σ) =
        ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), S σ := by
      ext x; simp
    rw [hUeq]
    exact integral_biUnion_finset Finset.univ (fun σ _ => hS_meas σ)
      (fun σ₁ _ σ₂ _ hne => hS_disj trivial trivial hne)
      (fun σ _ => hF_int.mono_set (fun _ hx => hx.1))
  rw [h2]
  have h3 : ∀ σ : Equiv.Perm (Fin N),
      (∫ x in S σ, F x) = OMA.S_mo_423992.selbergLike N p α β γ := by
    intro σ
    let e : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) σ.symm
    have he_apply : ∀ x : Fin N → ℝ, e x = x ∘ σ := by
      intro x; ext i
      simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) σ.symm
    have hpre : e ⁻¹' OMA.S_mo_423992.simplex N = S σ := by
      ext x
      simp only [Set.mem_preimage, he_apply, OMA.S_mo_423992.simplex, S, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hI, hM⟩
        refine ⟨(perm_mem_unitCube σ).mp (fun i _ => hI i), hM⟩
      · rintro ⟨hU, hM⟩
        refine ⟨fun i => (perm_mem_unitCube σ).mpr hU i (Set.mem_univ i), hM⟩
    have hset := hmp.setIntegral_preimage_emb e.measurableEmbedding F (OMA.S_mo_423992.simplex N)
    rw [hpre] at hset
    have hF_perm : ∀ x, F (e x) = F x := by
      intro x
      rw [he_apply]
      dsimp only [F]
      rw [cubeWeight_comp_perm]
      congr 1
      have hsym := congrArg (MvPolynomial.eval (fun i => (x i : ℂ))) (hp σ)
      rw [MvPolynomial.eval_rename] at hsym
      exact hsym
    simp_rw [hF_perm] at hset
    rw [hset]
    unfold OMA.S_mo_423992.selbergLike
    have hmeas_simp : MeasurableSet (OMA.S_mo_423992.simplex N) := by
      have : OMA.S_mo_423992.simplex N = S (Equiv.refl (Fin N)) := by
        ext x; simp [OMA.S_mo_423992.simplex, S, unitCube]
      rw [this]; exact hS_meas _
    refine setIntegral_congr_fun hmeas_simp fun x hx => ?_
    exact (integrand_eq_eval_mul_cubeWeight p α β γ hx).symm
  simp_rw [h3, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- Algebraic quotient identity for `u ≠ v` and `q < p` used in the IBP symmetrization. -/
lemma sub_pow_div_sub_eq_sum {u v : ℂ} (huv : u ≠ v) {p q : ℕ} (hqp : q < p) :
    ((1 - u) * u ^ p * v ^ q - (1 - v) * v ^ p * u ^ q) / (u - v) =
      (∑ t ∈ Finset.range (p - q), u ^ (p - 1 - t) * v ^ (q + t)) -
        ∑ t ∈ Finset.range (p - q + 1), u ^ (p - t) * v ^ (q + t) := by
  have hne : u - v ≠ 0 := sub_ne_zero.mpr huv
  rw [div_eq_iff hne]
  have h1 : (∑ t ∈ Finset.range (p - q), u ^ (p - 1 - t) * v ^ (q + t)) * (u - v) =
      u ^ p * v ^ q - v ^ p * u ^ q := by
    have hfac : (∑ t ∈ Finset.range (p - q), u ^ (p - 1 - t) * v ^ (q + t)) =
        u ^ q * v ^ q * ∑ t ∈ Finset.range (p - q), u ^ (p - q - 1 - t) * v ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t < p - q := Finset.mem_range.mp ht
      have he1 : q + (p - q - 1 - t) = p - 1 - t := by omega
      calc
        u ^ (p - 1 - t) * v ^ (q + t)
            = (u ^ q * u ^ (p - q - 1 - t)) * (v ^ q * v ^ t) := by
              rw [← pow_add, ← pow_add, he1]
        _ = u ^ q * v ^ q * (u ^ (p - q - 1 - t) * v ^ t) := by ring
    rw [hfac, mul_assoc]
    have hgeo : (∑ t ∈ Finset.range (p - q), u ^ (p - q - 1 - t) * v ^ t) * (u - v) =
        u ^ (p - q) - v ^ (p - q) := by
      have hcomm : (∑ t ∈ Finset.range (p - q), u ^ (p - q - 1 - t) * v ^ t) =
          ∑ t ∈ Finset.range (p - q), u ^ t * v ^ (p - q - 1 - t) := by
        refine Finset.sum_bij (fun t _ => p - q - 1 - t) ?_ ?_ ?_ ?_
        · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)
        · intro t₁ ht₁ t₂ ht₂ h
          have h1 := Finset.mem_range.mp ht₁; have h2 := Finset.mem_range.mp ht₂; omega
        · intro s hs
          have hs' := Finset.mem_range.mp hs
          exact ⟨p - q - 1 - s, Finset.mem_range.mpr (by omega), by omega⟩
        · intro t ht
          have ht' := Finset.mem_range.mp ht
          have hsub : p - q - 1 - (p - q - 1 - t) = t := by omega
          rw [hsub]
      rw [hcomm, geom_sum₂_mul u v (p - q)]
    rw [hgeo]
    have hpq : q + (p - q) = p := by omega
    calc
      u ^ q * v ^ q * (u ^ (p - q) - v ^ (p - q))
          = (u ^ q * u ^ (p - q)) * v ^ q - (v ^ q * v ^ (p - q)) * u ^ q := by ring
      _ = u ^ p * v ^ q - v ^ p * u ^ q := by rw [← pow_add, ← pow_add, hpq]
  have h2 : (∑ t ∈ Finset.range (p - q + 1), u ^ (p - t) * v ^ (q + t)) * (u - v) =
      u ^ (p + 1) * v ^ q - v ^ (p + 1) * u ^ q := by
    have hfac : (∑ t ∈ Finset.range (p - q + 1), u ^ (p - t) * v ^ (q + t)) =
        u ^ q * v ^ q * ∑ t ∈ Finset.range (p - q + 1), u ^ (p - q - t) * v ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t < p - q + 1 := Finset.mem_range.mp ht
      have he1 : q + (p - q - t) = p - t := by omega
      calc
        u ^ (p - t) * v ^ (q + t)
            = (u ^ q * u ^ (p - q - t)) * (v ^ q * v ^ t) := by
              rw [← pow_add, ← pow_add, he1]
        _ = u ^ q * v ^ q * (u ^ (p - q - t) * v ^ t) := by ring
    rw [hfac, mul_assoc]
    have hgeo : (∑ t ∈ Finset.range (p - q + 1), u ^ (p - q - t) * v ^ t) * (u - v) =
        u ^ (p - q + 1) - v ^ (p - q + 1) := by
      have hcomm : (∑ t ∈ Finset.range (p - q + 1), u ^ (p - q - t) * v ^ t) =
          ∑ t ∈ Finset.range (p - q + 1), u ^ t * v ^ (p - q + 1 - 1 - t) := by
        refine Finset.sum_bij (fun t _ => p - q - t) ?_ ?_ ?_ ?_
        · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)
        · intro t₁ ht₁ t₂ ht₂ h
          have h1 := Finset.mem_range.mp ht₁; have h2 := Finset.mem_range.mp ht₂; omega
        · intro s hs
          have hs' := Finset.mem_range.mp hs
          exact ⟨p - q - s, Finset.mem_range.mpr (by omega), by omega⟩
        · intro t ht
          have ht' := Finset.mem_range.mp ht
          have hsub : p - q + 1 - 1 - (p - q - t) = t := by omega
          rw [hsub]
      rw [hcomm, geom_sum₂_mul u v (p - q + 1)]
    rw [hgeo]
    have hpq : q + (p - q + 1) = p + 1 := by omega
    calc
      u ^ q * v ^ q * (u ^ (p - q + 1) - v ^ (p - q + 1))
          = (u ^ q * u ^ (p - q + 1)) * v ^ q - (v ^ q * v ^ (p - q + 1)) * u ^ q := by ring
      _ = u ^ (p + 1) * v ^ q - v ^ (p + 1) * u ^ q := by rw [← pow_add, ← pow_add, hpq]
  calc
    (1 - u) * u ^ p * v ^ q - (1 - v) * v ^ p * u ^ q
        = (u ^ p * v ^ q - v ^ p * u ^ q) - (u ^ (p + 1) * v ^ q - v ^ (p + 1) * u ^ q) := by
          rw [pow_succ, pow_succ]; ring
    _ = ((∑ t ∈ Finset.range (p - q), u ^ (p - 1 - t) * v ^ (q + t)) -
          ∑ t ∈ Finset.range (p - q + 1), u ^ (p - t) * v ^ (q + t)) * (u - v) := by
          rw [sub_mul, h1, h2]

/-- Derivative of `u ↦ (|u - c| : ℂ) ^ (2 * γ)` for `1 < γ.re`. -/
lemma hasDerivAt_abs_sub_cpow {c : ℝ} {γ : ℂ} (hγ : 1 < γ.re) (u : ℝ) :
    HasDerivAt (fun t : ℝ => ((|t - c| : ℝ) : ℂ) ^ (2 * γ))
      (if u = c then 0 else 2 * γ * ((|u - c| : ℝ) : ℂ) ^ (2 * γ) / ((u - c : ℝ) : ℂ)) u := by
  have h2γ : 2 < (2 * γ).re := by simp; linarith
  have h2γ_ne : (2 * γ : ℂ) ≠ 0 := by intro h; rw [h] at h2γ; norm_num at h2γ
  by_cases huc : u = c
  · subst huc
    rw [if_pos rfl]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : ((|u - u| : ℝ) : ℂ) ^ (2 * γ) = 0 := by
      simp [Complex.zero_cpow h2γ_ne]
    have hfn : (fun t : ℝ => t⁻¹ • (((|u + t - u| : ℝ) : ℂ) ^ (2 * γ) -
        ((|u - u| : ℝ) : ℂ) ^ (2 * γ))) =
        fun t : ℝ => (t⁻¹ : ℝ) • ((|t| : ℝ) : ℂ) ^ (2 * γ) := by
      ext t; rw [add_sub_cancel_left, h0, sub_zero]
    rw [hfn, Metric.tendsto_nhds]
    intro ε hε
    have hexp : 0 < (2 * γ).re - 1 := by linarith
    have hpow : Tendsto (fun t : ℝ => |t| ^ ((2 * γ).re - 1)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h1 : ContinuousAt (fun r : ℝ => r ^ ((2 * γ).re - 1)) 0 :=
        Real.continuousAt_rpow_const 0 _ (Or.inr hexp.le)
      have h1' : Tendsto (fun r : ℝ => r ^ ((2 * γ).re - 1)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have ht := h1.tendsto
        rwa [Real.zero_rpow hexp.ne'] at ht
      exact h1'.comp (continuous_abs.continuousAt.tendsto.trans (by simp))
    filter_upwards [nhdsWithin_le_nhds (Metric.tendsto_nhds.mp hpow ε hε),
      self_mem_nhdsWithin] with t ht ht0
    have htn : t ≠ 0 := ht0
    rw [dist_zero_right] at ht ⊢
    rw [norm_smul, norm_inv, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr htn)]
    have hrpow : |t|⁻¹ * |t| ^ (2 * γ).re = |t| ^ ((2 * γ).re - 1) := by
      rw [Real.rpow_sub (abs_pos.mpr htn), Real.rpow_one, inv_mul_eq_div]
    rw [hrpow]
    rwa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)] at ht
  · rw [if_neg huc]
    rcases lt_or_gt_of_ne huc with hlt | hgt
    · -- u < c: locally |t - c| = c - t
      have hev : (fun t : ℝ => ((|t - c| : ℝ) : ℂ) ^ (2 * γ)) =ᶠ[𝓝 u]
          fun t : ℝ => (((c - t : ℝ) : ℂ)) ^ (2 * γ) := by
        filter_upwards [eventually_lt_nhds hlt] with t ht
        rw [abs_of_neg (sub_neg.mpr ht), neg_sub]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have hcsub : 0 < c - u := sub_pos.mpr hlt
      have hlin : HasDerivAt (fun t : ℝ => c - t) (-1 : ℝ) u :=
        (hasDerivAt_id u).const_sub c
      have hcp : HasDerivAt (fun r : ℝ => (r : ℂ) ^ (2 * γ))
          (2 * γ * (((c - u : ℝ) : ℂ)) ^ (2 * γ - 1)) (c - u) :=
        hasDerivAt_ofReal_cpow_const hcsub.ne' h2γ_ne
      refine (hcp.scomp u hlin).congr_deriv ?_
      have hne_cu : ((c - u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcsub.ne'
      have habs : |u - c| = c - u := by rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      have hneg : ((u - c : ℝ) : ℂ) = -((c - u : ℝ) : ℂ) := by push_cast; ring
      rw [habs, hneg, Complex.cpow_sub _ _ hne_cu, Complex.cpow_one, Complex.real_smul]
      push_cast; field_simp
    · -- u > c: locally |t - c| = t - c
      have hev : (fun t : ℝ => ((|t - c| : ℝ) : ℂ) ^ (2 * γ)) =ᶠ[𝓝 u]
          fun t : ℝ => (((t - c : ℝ) : ℂ)) ^ (2 * γ) := by
        filter_upwards [eventually_gt_nhds hgt] with t ht
        rw [abs_of_pos (sub_pos.mpr ht)]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have husub : 0 < u - c := sub_pos.mpr hgt
      have hlin : HasDerivAt (fun t : ℝ => t - c) (1 : ℝ) u :=
        (hasDerivAt_id u).sub_const c
      have hcp : HasDerivAt (fun r : ℝ => (r : ℂ) ^ (2 * γ))
          (2 * γ * (((u - c : ℝ) : ℂ)) ^ (2 * γ - 1)) (u - c) :=
        hasDerivAt_ofReal_cpow_const husub.ne' h2γ_ne
      refine (hcp.scomp u hlin).congr_deriv ?_
      have hne_uc : ((u - c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr husub.ne'
      rw [abs_of_pos husub, Complex.cpow_sub _ _ hne_uc, Complex.cpow_one, Complex.real_smul]
      push_cast; field_simp

/-- Continuous derivative bound for `u ↦ (|u - c| : ℂ) ^ (2 * γ)` on `[0, 1]`. -/
lemma continuous_deriv_abs_sub_cpow {c : ℝ} {γ : ℂ} (hγ : 1 < γ.re) :
    Continuous (fun u : ℝ =>
      if u = c then (0 : ℂ) else 2 * γ * ((|u - c| : ℝ) : ℂ) ^ (2 * γ) / ((u - c : ℝ) : ℂ)) := by
  have h2γ : 2 < (2 * γ).re := by simp; linarith
  refine continuous_iff_continuousAt.mpr fun u => ?_
  by_cases huc : u = c
  · subst huc
    rw [ContinuousAt, if_pos rfl, Metric.tendsto_nhds]
    intro ε hε
    have hexp : 0 < (2 * γ).re - 1 := by linarith
    have hpow : Tendsto (fun t : ℝ => 2 * ‖γ‖ * |t - u| ^ ((2 * γ).re - 1)) (𝓝 u) (𝓝 0) := by
      have h1 : ContinuousAt (fun r : ℝ => r ^ ((2 * γ).re - 1)) 0 :=
        Real.continuousAt_rpow_const 0 _ (Or.inr hexp.le)
      have h1' : Tendsto (fun r : ℝ => r ^ ((2 * γ).re - 1)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have ht := h1.tendsto
        rwa [Real.zero_rpow hexp.ne'] at ht
      have habs_t : Tendsto (fun t : ℝ => |t - u|) (𝓝 u) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ => |t - u|) :=
          continuous_abs.comp (continuous_id.sub continuous_const)
        simpa using (hc.continuousAt (x := u)).tendsto
      have h2 := h1'.comp habs_t
      simpa using h2.const_mul (2 * ‖γ‖)
    filter_upwards [Metric.tendsto_nhds.mp hpow ε hε] with t ht
    rw [dist_zero_right] at ht ⊢
    by_cases htu : t = u
    · simp [htu, hε]
    · rw [if_neg htu, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr (sub_ne_zero.mpr htu))]
      have hr : |t - u| ^ (2 * γ).re / |t - u| = |t - u| ^ ((2 * γ).re - 1) := by
        rw [Real.rpow_sub (abs_pos.mpr (sub_ne_zero.mpr htu)), Real.rpow_one]
      rw [mul_div_assoc, hr]
      rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _))] at ht
  · have hev : (fun t : ℝ =>
        if t = c then (0 : ℂ) else 2 * γ * ((|t - c| : ℝ) : ℂ) ^ (2 * γ) / ((t - c : ℝ) : ℂ)) =ᶠ[𝓝 u]
        fun t : ℝ => 2 * γ * ((|t - c| : ℝ) : ℂ) ^ (2 * γ) / ((t - c : ℝ) : ℂ) := by
      filter_upwards [eventually_ne_nhds huc] with t ht
      rw [if_neg ht]
    refine ContinuousAt.congr ?_ hev.symm
    have hc1 : ContinuousAt (fun t : ℝ => ((|t - c| : ℝ) : ℂ) ^ (2 * γ)) u :=
      (continuous_abs_cpow_of_re_pos (by linarith)).comp (continuous_id.sub continuous_const) |>.continuousAt
    have hc2 : ContinuousAt (fun t : ℝ => ((t - c : ℝ) : ℂ)) u :=
      (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousAt
    exact (continuousAt_const.mul hc1).div hc2 (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr huc))

/-- Auxiliary 1D derivative for integration by parts at coordinate `0` of `Fin (n + 1)`. -/
private lemma hasDerivAt_ibp_1d {n : ℕ} {a0 : ℕ} (ha0 : 1 ≤ a0) {α β γ : ℂ}
    (hα : 1 < α.re) (hβ : 1 < β.re) (hγ : 1 < γ.re) (y : Fin n → ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t : ℝ =>
        ((max t 0 : ℝ) : ℂ) ^ a0 * ((max t 0 : ℝ) : ℂ) ^ α *
        (((max (1 - t) 0 : ℝ) : ℂ) * ((max (1 - t) 0 : ℝ) : ℂ) ^ β) *
        ∏ j : Fin n, ((|t - y j| : ℝ) : ℂ) ^ (2 * γ))
      ((((α + (a0 : ℂ)) * (u : ℂ) ^ (a0 - 1) -
          (α + β + (a0 : ℂ) + 1) * (u : ℂ) ^ a0) *
          ((u : ℂ) ^ α * (((1 - u : ℝ) : ℂ)) ^ β)) *
          (∏ j : Fin n, ((|u - y j| : ℝ) : ℂ) ^ (2 * γ)) +
        ((u : ℂ) ^ a0 * (u : ℂ) ^ α * (((1 - u : ℝ) : ℂ) * (((1 - u : ℝ) : ℂ)) ^ β)) *
          (∑ j : Fin n,
            (if u = y j then (0 : ℂ) else
              2 * γ * ((|u - y j| : ℝ) : ℂ) ^ (2 * γ) / ((u - y j : ℝ) : ℂ)) *
              ∏ k ∈ Finset.univ.erase j, ((|u - y k| : ℝ) : ℂ) ^ (2 * γ)))
      u := by
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
  have h1u_ne : ((1 - u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu1.ne'
  have hα_ne : α ≠ 0 := by intro h; rw [h] at hα; norm_num at hα
  have hβ_ne : β ≠ 0 := by intro h; rw [h] at hβ; norm_num at hβ
  have h_max_t : (fun t : ℝ => ((max t 0 : ℝ) : ℂ)) =ᶠ[𝓝 u] (fun t : ℝ => (t : ℂ)) := by
    filter_upwards [eventually_gt_nhds hu0] with t ht
    rw [max_eq_left ht.le]
  have h_max_1t : (fun t : ℝ => ((max (1 - t) 0 : ℝ) : ℂ)) =ᶠ[𝓝 u]
      (fun t : ℝ => ((1 - t : ℝ) : ℂ)) := by
    filter_upwards [eventually_lt_nhds hu.2] with t ht
    rw [max_eq_left (sub_pos.mpr ht).le]
  have hd_u : HasDerivAt (fun t : ℝ => ((max t 0 : ℝ) : ℂ) ^ a0 * ((max t 0 : ℝ) : ℂ) ^ α)
      ((α + (a0 : ℂ)) * (u : ℂ) ^ (a0 - 1) * (u : ℂ) ^ α) u := by
    have hev : (fun t : ℝ => ((max t 0 : ℝ) : ℂ) ^ a0 * ((max t 0 : ℝ) : ℂ) ^ α) =ᶠ[𝓝 u]
        fun t : ℝ => (t : ℂ) ^ a0 * (t : ℂ) ^ α :=
      h_max_t.mono fun t ht => by simp only [ht]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ a0) ((a0 : ℂ) * (u : ℂ) ^ (a0 - 1)) u := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ a0) ((a0 : ℝ) * u ^ (a0 - 1)) u := hasDerivAt_pow a0 u
      simpa using h1.ofReal_comp
    have hd2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ α) (α * (u : ℂ) ^ (α - 1)) u :=
      hasDerivAt_ofReal_cpow_const hu0.ne' hα_ne
    refine (hd1.mul hd2).congr_deriv ?_
    rw [Complex.cpow_sub _ _ hu_ne, Complex.cpow_one]
    have hpow : (u : ℂ) ^ a0 = (u : ℂ) ^ (a0 - 1) * (u : ℂ) := by
      rw [← pow_succ, Nat.sub_add_cancel ha0]
    rw [hpow]; field_simp; ring
  have hd_1u : HasDerivAt
      (fun t : ℝ => ((max (1 - t) 0 : ℝ) : ℂ) * ((max (1 - t) 0 : ℝ) : ℂ) ^ β)
      (-(β + 1) * (((1 - u : ℝ) : ℂ)) ^ β) u := by
    have hev : (fun t : ℝ => ((max (1 - t) 0 : ℝ) : ℂ) * ((max (1 - t) 0 : ℝ) : ℂ) ^ β) =ᶠ[𝓝 u]
        fun t : ℝ => ((1 - t : ℝ) : ℂ) * (((1 - t : ℝ) : ℂ)) ^ β :=
      h_max_1t.mono fun t ht => by simp only [ht]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hlin_r : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) u :=
      (hasDerivAt_id u).const_sub (1 : ℝ)
    have hlin : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (-1 : ℂ) u := by
      simpa using hlin_r.ofReal_comp
    have hcp : HasDerivAt (fun t : ℝ => (((1 - t : ℝ) : ℂ)) ^ β)
        (-β * (((1 - u : ℝ) : ℂ)) ^ (β - 1)) u := by
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) ^ β) (β * (((1 - u : ℝ) : ℂ)) ^ (β - 1)) (1 - u) :=
        hasDerivAt_ofReal_cpow_const hu1.ne' hβ_ne
      refine (h1.scomp u hlin_r).congr_deriv ?_
      rw [Complex.real_smul]; push_cast; ring
    refine (hlin.mul hcp).congr_deriv ?_
    rw [Complex.cpow_sub _ _ h1u_ne, Complex.cpow_one]
    field_simp; ring
  have hd_prod : HasDerivAt (fun t : ℝ => ∏ j : Fin n, ((|t - y j| : ℝ) : ℂ) ^ (2 * γ))
      (∑ j : Fin n,
        (if u = y j then (0 : ℂ) else
          2 * γ * ((|u - y j| : ℝ) : ℂ) ^ (2 * γ) / ((u - y j : ℝ) : ℂ)) *
          ∏ k ∈ Finset.univ.erase j, ((|u - y k| : ℝ) : ℂ) ^ (2 * γ)) u := by
    have h := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin n)))
      (f := fun j (t : ℝ) => ((|t - y j| : ℝ) : ℂ) ^ (2 * γ))
      (f' := fun j => if u = y j then (0 : ℂ) else
        2 * γ * ((|u - y j| : ℝ) : ℂ) ^ (2 * γ) / ((u - y j : ℝ) : ℂ))
      (fun j _ => hasDerivAt_abs_sub_cpow hγ u)
    have hfun : (∏ i : Fin n, fun t : ℝ => ((|t - y i| : ℝ) : ℂ) ^ (2 * γ)) =
        fun t : ℝ => ∏ j : Fin n, ((|t - y j| : ℝ) : ℂ) ^ (2 * γ) := by
      ext t; simp
    rw [hfun] at h
    exact h.congr_deriv (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have hd_front := hd_u.mul hd_1u
  have hd_all := hd_front.mul hd_prod
  refine hd_all.congr_deriv ?_
  simp only [Pi.mul_apply, max_eq_left hu0.le, max_eq_left hu1.le]
  have hpow : (u : ℂ) ^ a0 = (u : ℂ) ^ (a0 - 1) * (u : ℂ) := by
    rw [← pow_succ, Nat.sub_add_cancel ha0]
  have h1u : ((1 - u : ℝ) : ℂ) = 1 - (u : ℂ) := by push_cast; rfl
  rw [hpow]
  -- expand only the front linear factor `((1 - u : ℝ) : ℂ)` outside the cpow!
  calc
    (((α + ↑a0) * ↑u ^ (a0 - 1) * ↑u ^ α * (↑(1 - u) * ↑(1 - u) ^ β) +
        ↑u ^ (a0 - 1) * ↑u * ↑u ^ α * (-(β + 1) * ↑(1 - u) ^ β)) *
        ∏ j : Fin n, ↑|u - y j| ^ (2 * γ) +
      ↑u ^ (a0 - 1) * ↑u * ↑u ^ α * (↑(1 - u) * ↑(1 - u) ^ β) *
        ∑ j : Fin n,
          (if u = y j then 0 else 2 * γ * ↑|u - y j| ^ (2 * γ) / ↑(u - y j)) *
            ∏ k ∈ Finset.univ.erase j, ↑|u - y k| ^ (2 * γ))
      = (((α + ↑a0) * ↑u ^ (a0 - 1) * ↑u ^ α * ((1 - (u : ℂ)) * ↑(1 - u) ^ β) +
          ↑u ^ (a0 - 1) * ↑u * ↑u ^ α * (-(β + 1) * ↑(1 - u) ^ β)) *
          ∏ j : Fin n, ↑|u - y j| ^ (2 * γ) +
        ↑u ^ (a0 - 1) * ↑u * ↑u ^ α * (↑(1 - u) * ↑(1 - u) ^ β) *
          ∑ j : Fin n,
            (if u = y j then 0 else 2 * γ * ↑|u - y j| ^ (2 * γ) / ↑(u - y j)) *
              ∏ k ∈ Finset.univ.erase j, ↑|u - y k| ^ (2 * γ)) := by rw [← h1u]
    _ = (((α + ↑a0) * ↑u ^ (a0 - 1) - (α + β + ↑a0 + 1) * (↑u ^ (a0 - 1) * ↑u)) *
          (↑u ^ α * ↑(1 - u) ^ β) * ∏ j : Fin n, ↑|u - y j| ^ (2 * γ) +
        ↑u ^ (a0 - 1) * ↑u * ↑u ^ α * (↑(1 - u) * ↑(1 - u) ^ β) *
          ∑ j : Fin n,
            (if u = y j then 0 else 2 * γ * ↑|u - y j| ^ (2 * γ) / ↑(u - y j)) *
              ∏ k ∈ Finset.univ.erase j, ↑|u - y k| ^ (2 * γ)) := by ring

/-- Splitting `cubeWeight` at coordinate `0 : Fin (n + 1)` via `Fin.cons u y`. -/
lemma cubeWeight_cons {n : ℕ} (α β γ : ℂ) (u : ℝ) (y : Fin n → ℝ) :
    cubeWeight (n + 1) α β γ (Fin.cons u y) =
      ((u : ℂ) ^ α * (((1 - u : ℝ) : ℂ)) ^ β) *
        (∏ j : Fin n, ((|u - y j| : ℝ) : ℂ) ^ (2 * γ)) *
        cubeWeight n α β γ y := by
  let z : Fin (n + 1) → ℝ := Fin.cons u y
  change cubeWeight (n + 1) α β γ z = _
  unfold cubeWeight
  have h1 : (∏ i : Fin (n + 1), ((z i : ℂ) ^ α * (((1 - z i : ℝ) : ℂ)) ^ β)) =
      ((u : ℂ) ^ α * (((1 - u : ℝ) : ℂ)) ^ β) *
        ∏ j : Fin n, ((y j : ℂ) ^ α * (((1 - y j : ℝ) : ℂ)) ^ β) := by
    rw [Fin.prod_univ_succ]
    simp only [z, Fin.cons_zero, Fin.cons_succ]
  have h2 : (∏ m : Fin (n + 1), ∏ n' ∈ Finset.Ioi m,
      ((|z n' - z m| : ℝ) : ℂ) ^ (2 * γ)) =
      (∏ n' ∈ Finset.Ioi (0 : Fin (n + 1)),
        ((|z n' - z 0| : ℝ) : ℂ) ^ (2 * γ)) *
      ∏ m : Fin n, ∏ n' ∈ Finset.Ioi m.succ,
        ((|z n' - z m.succ| : ℝ) : ℂ) ^ (2 * γ) :=
    Fin.prod_univ_succ _
  rw [h1, h2]
  have hIoi0 : (∏ n' ∈ Finset.Ioi (0 : Fin (n + 1)),
      ((|z n' - z 0| : ℝ) : ℂ) ^ (2 * γ)) =
      ∏ j : Fin n, ((|u - y j| : ℝ) : ℂ) ^ (2 * γ) := by
    have hEq : Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext i
      simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and]
      constructor
      · intro hi; exact ⟨i.pred hi.ne', Fin.succ_pred i hi.ne'⟩
      · rintro ⟨j, rfl⟩; exact Fin.succ_pos j
    rw [hEq, Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [z, abs_sub_comm]
  have hIoi_succ : ∀ m : Fin n,
      (∏ n' ∈ Finset.Ioi m.succ,
        ((|z n' - z m.succ| : ℝ) : ℂ) ^ (2 * γ)) =
      ∏ k ∈ Finset.Ioi m, ((|y k - y m| : ℝ) : ℂ) ^ (2 * γ) := by
    intro m
    have hEq : Finset.Ioi m.succ = (Finset.Ioi m).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext i
      simp only [Finset.mem_Ioi, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hi
        have hi0 : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le m.succ) hi).ne'
        refine ⟨i.pred hi0, ?_, Fin.succ_pred i hi0⟩
        exact Fin.succ_lt_succ_iff.mp (by simpa [Fin.succ_pred] using hi)
      · rintro ⟨k, hk, rfl⟩; exact Fin.succ_lt_succ_iff.mpr hk
    rw [hEq, Finset.prod_map]
    refine Finset.prod_congr rfl fun k _ => by simp [z]
  simp only [hIoi0, hIoi_succ]
  ring

/-- Volume-preserving splitting of `unitCube (n + 1)` into `Ioo 0 1 ×ˢ unitCube n`. -/
lemma integral_unitCube_succ {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℂ)
    (hf : IntegrableOn f (unitCube (n + 1)) volume) :
    (∫ x in unitCube (n + 1), f x) =
      ∫ y in unitCube n, ∫ u in Set.Ioo (0 : ℝ) 1, f (Fin.cons u y) := by
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he_symm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := by
    intro ⟨u, y⟩
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [e]
    · intro j; simp [e]
  have himg : e ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ unitCube n) = unitCube (n + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, unitCube, Set.mem_univ_pi, e,
      MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · rintro ⟨h0, hs⟩ i
      refine Fin.cases ?_ ?_ i
      · exact h0
      · intro j; exact hs j
    · intro hx
      exact ⟨hx 0, fun j => hx j.succ⟩
  have hset := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p => f (e.symm p))
    (Set.Ioo (0 : ℝ) 1 ×ˢ unitCube n)
  rw [himg] at hset
  simp only [MeasurableEquiv.symm_apply_apply] at hset
  rw [hset]
  have hf_prod : IntegrableOn (fun p : ℝ × (Fin n → ℝ) => f (e.symm p))
      (Set.Ioo (0 : ℝ) 1 ×ˢ unitCube n) volume := by
    have h1 := hmp.integrableOn_comp_preimage e.measurableEmbedding
      (f := fun p => f (e.symm p)) (s := Set.Ioo (0 : ℝ) 1 ×ˢ unitCube n)
    rw [himg] at h1
    have hcomp : ((fun p => f (e.symm p)) ∘ e) = f := by
      ext x; simp
    rw [hcomp] at h1
    exact h1.mp hf
  change Integrable (fun p : ℝ × (Fin n → ℝ) => f (e.symm p))
    ((volume.prod volume).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ unitCube n)) at hf_prod
  rw [← Measure.prod_restrict] at hf_prod
  change ∫ p, f (e.symm p) ∂((volume.prod volume).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ unitCube n)) = _
  rw [← Measure.prod_restrict, integral_prod_symm _ hf_prod]
  refine setIntegral_congr_fun (measurableSet_unitCube n) fun y _ =>
    setIntegral_congr_fun measurableSet_Ioo fun u _ => by rw [he_symm]

/-- Integrability of the singular quotient term `(if x 0 = x j.succ then 0 else ...)` on `unitCube`. -/
private lemma integrableOn_polar_term {n : ℕ} (a : Fin (n + 1) → ℕ) (j : Fin n)
    {α β γ : ℂ} (hα : 1 < α.re) (hβ : 1 < β.re) (hγ : 1 < γ.re) :
    IntegrableOn
      (fun x : Fin (n + 1) → ℝ =>
        if x 0 = x j.succ then (0 : ℂ) else
          2 * γ * (((1 - x 0 : ℝ) : ℂ) * (∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)) /
            ((x 0 - x j.succ : ℝ) : ℂ)) * cubeWeight (n + 1) α β γ x)
      (unitCube (n + 1)) volume := by
  have hmeas_eq : MeasurableSet {x : Fin (n + 1) → ℝ | x 0 = x j.succ} :=
    measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply j.succ)
  have hmeas : Measurable (fun x : Fin (n + 1) → ℝ =>
      if x 0 = x j.succ then (0 : ℂ) else
        2 * γ * (((1 - x 0 : ℝ) : ℂ) * (∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)) /
          ((x 0 - x j.succ : ℝ) : ℂ)) * cubeWeight (n + 1) α β γ x) := by
    refine Measurable.ite hmeas_eq measurable_const ?_
    refine ((measurable_const.mul ?_).mul (measurable_cubeWeight (n + 1) α β γ))
    refine Measurable.div ?_ ?_
    · refine (Complex.measurable_ofReal.comp (measurable_const.sub (measurable_pi_apply 0))).mul ?_
      exact Finset.measurable_prod _ fun i _ =>
        (Complex.measurable_ofReal.comp (measurable_pi_apply i)).pow_const _
    · exact Complex.measurable_ofReal.comp ((measurable_pi_apply 0).sub (measurable_pi_apply j.succ))
  have hfin : volume (unitCube (n + 1)) < ⊤ := by rw [volume_unitCube]; exact ENNReal.one_lt_top
  refine Integrable.mono' (integrableOn_const (C := 2 * ‖γ‖) hfin.ne) hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube (n + 1))] with x hx
  by_cases h0j : x 0 = x j.succ
  · rw [if_pos h0j, norm_zero]; positivity
  · rw [if_neg h0j]
    have h0 := hx 0 (Set.mem_univ 0)
    have hj := hx j.succ (Set.mem_univ j.succ)
    have hne : x 0 - x j.succ ≠ 0 := sub_ne_zero.mpr h0j
    have hdiff_pos : 0 < |x 0 - x j.succ| := abs_pos.mpr hne
    have hdiff_le : |x 0 - x j.succ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [h0.1, h0.2, hj.1, hj.2]
    -- Factor out the `(0, j.succ)` term from `cubeWeight` to cancel `|x 0 - x j.succ|`
    have hsplit : cubeWeight (n + 1) α β γ x =
        ((|x j.succ - x 0| : ℝ) : ℂ) ^ (2 * γ) *
        ((∏ i : Fin (n + 1), ((x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β)) *
          (∏ k ∈ (Finset.Ioi (0 : Fin (n + 1))).erase j.succ,
            ((|x k - x 0| : ℝ) : ℂ) ^ (2 * γ)) *
          (∏ m : Fin n, ∏ k ∈ Finset.Ioi m.succ, ((|x k - x m.succ| : ℝ) : ℂ) ^ (2 * γ))) := by
      unfold cubeWeight
      rw [Fin.prod_univ_succ (fun m => ∏ k ∈ Finset.Ioi m, ((|x k - x m| : ℝ) : ℂ) ^ (2 * γ))]
      have hmem : j.succ ∈ Finset.Ioi (0 : Fin (n + 1)) := Finset.mem_Ioi.mpr (Fin.succ_pos j)
      rw [← Finset.mul_prod_erase _ _ hmem]
      ring
    have hrest_le : ‖(∏ i : Fin (n + 1), ((x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β)) *
        (∏ k ∈ (Finset.Ioi (0 : Fin (n + 1))).erase j.succ,
          ((|x k - x 0| : ℝ) : ℂ) ^ (2 * γ)) *
        (∏ m : Fin n, ∏ k ∈ Finset.Ioi m.succ, ((|x k - x m.succ| : ℝ) : ℂ) ^ (2 * γ))‖ ≤ 1 := by
      rw [norm_mul, norm_mul, norm_prod, norm_prod, norm_prod]
      have ha : 0 ≤ α.re := by linarith
      have hb : 0 ≤ β.re := by linarith
      have hg : 0 ≤ (2 * γ).re := by simp; linarith
      have hb1 : ∏ i : Fin (n + 1), ‖(x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β‖ ≤ 1 := by
        refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_
        have hi := hx i (Set.mem_univ i)
        rw [norm_mul]
        have h1 : ‖(x i : ℂ) ^ α‖ ≤ 1 := norm_cpow_ofReal_le_one hi.1.le hi.2.le ha
        have h2 : ‖(((1 - x i : ℝ) : ℂ)) ^ β‖ ≤ 1 :=
          norm_cpow_ofReal_le_one (r := 1 - x i) (by linarith [hi.2]) (by linarith [hi.1]) hb
        nlinarith [norm_nonneg ((x i : ℂ) ^ α), norm_nonneg ((((1 - x i : ℝ) : ℂ)) ^ β)]
      have hb2 : ∏ k ∈ (Finset.Ioi (0 : Fin (n + 1))).erase j.succ,
          ‖((|x k - x 0| : ℝ) : ℂ) ^ (2 * γ)‖ ≤ 1 := by
        refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun k _ => ?_
        have hk := hx k (Set.mem_univ k)
        exact norm_cpow_ofReal_le_one (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [h0.1, h0.2, hk.1, hk.2], by linarith [h0.1, h0.2, hk.1, hk.2]⟩) hg
      have hb3 : ∏ m : Fin n, ‖∏ k ∈ Finset.Ioi m.succ, ((|x k - x m.succ| : ℝ) : ℂ) ^ (2 * γ)‖ ≤ 1 := by
        refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun m _ => ?_
        rw [norm_prod]
        refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun k _ => ?_
        have hm := hx m.succ (Set.mem_univ _)
        have hk := hx k (Set.mem_univ k)
        exact norm_cpow_ofReal_le_one (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [hm.1, hm.2, hk.1, hk.2], by linarith [hm.1, hm.2, hk.1, hk.2]⟩) hg
      have hnn1 : 0 ≤ ∏ i : Fin (n + 1), ‖(x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β‖ :=
        Finset.prod_nonneg fun _ _ => norm_nonneg _
      have hnn2 : 0 ≤ ∏ k ∈ (Finset.Ioi (0 : Fin (n + 1))).erase j.succ,
          ‖((|x k - x 0| : ℝ) : ℂ) ^ (2 * γ)‖ :=
        Finset.prod_nonneg fun _ _ => norm_nonneg _
      have hnn3 : 0 ≤ ∏ m : Fin n, ‖∏ k ∈ Finset.Ioi m.succ, ((|x k - x m.succ| : ℝ) : ℂ) ^ (2 * γ)‖ :=
        Finset.prod_nonneg fun _ _ => norm_nonneg _
      have h12 : (∏ i : Fin (n + 1), ‖(x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β‖) *
          (∏ k ∈ (Finset.Ioi (0 : Fin (n + 1))).erase j.succ,
            ‖((|x k - x 0| : ℝ) : ℂ) ^ (2 * γ)‖) ≤ 1 := by nlinarith
      nlinarith
    have hmon_le : ‖(((1 - x 0 : ℝ) : ℂ)) * ∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [h0.2]), norm_prod]
      have hp : ∏ i : Fin (n + 1), ‖(x i : ℂ) ^ (a i)‖ ≤ 1 := by
        refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_
        have hi := hx i (Set.mem_univ i)
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hi.1.le]
        exact pow_le_one₀ hi.1.le hi.2.le
      nlinarith [h0.1, h0.2, Finset.prod_nonneg (s := (Finset.univ : Finset (Fin (n + 1))))
        (fun i _ => norm_nonneg ((x i : ℂ) ^ (a i)))]
    have hpow_div : ‖((|x j.succ - x 0| : ℝ) : ℂ) ^ (2 * γ) / ((x 0 - x j.succ : ℝ) : ℂ)‖ ≤ 1 := by
      rw [abs_sub_comm, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hdiff_pos,
        Complex.norm_real, Real.norm_eq_abs, ← Real.rpow_sub_one hdiff_pos.ne']
      have hexp : 0 ≤ (2 * γ).re - 1 := by simp; linarith
      exact Real.rpow_le_one (abs_nonneg _) hdiff_le hexp
    rw [hsplit]
    have hrearr : 2 * γ * ((((1 - x 0 : ℝ) : ℂ) * ∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)) /
        ((x 0 - x j.succ : ℝ) : ℂ)) *
        (((|x j.succ - x 0| : ℝ) : ℂ) ^ (2 * γ) *
          ((∏ i : Fin (n + 1), ((x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β)) *
            (∏ k ∈ (Finset.Ioi (0 : Fin (n + 1))).erase j.succ,
              ((|x k - x 0| : ℝ) : ℂ) ^ (2 * γ)) *
            (∏ m : Fin n, ∏ k ∈ Finset.Ioi m.succ, ((|x k - x m.succ| : ℝ) : ℂ) ^ (2 * γ)))) =
      (2 * γ) *
        ((((1 - x 0 : ℝ) : ℂ) * ∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)) *
          ((((|x j.succ - x 0| : ℝ) : ℂ) ^ (2 * γ) / ((x 0 - x j.succ : ℝ) : ℂ)) *
            ((∏ i : Fin (n + 1), ((x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β)) *
              (∏ k ∈ (Finset.Ioi (0 : Fin (n + 1))).erase j.succ,
                ((|x k - x 0| : ℝ) : ℂ) ^ (2 * γ)) *
              (∏ m : Fin n, ∏ k ∈ Finset.Ioi m.succ, ((|x k - x m.succ| : ℝ) : ℂ) ^ (2 * γ))))) := by
      ring
    have hnnA := norm_nonneg ((((1 - x 0 : ℝ) : ℂ) * ∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)))
    have hnnB := norm_nonneg (((|x j.succ - x 0| : ℝ) : ℂ) ^ (2 * γ) / ((x 0 - x j.succ : ℝ) : ℂ))
    have hnnC := norm_nonneg ((∏ i : Fin (n + 1), ((x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β)) *
        (∏ k ∈ (Finset.Ioi (0 : Fin (n + 1))).erase j.succ,
          ((|x k - x 0| : ℝ) : ℂ) ^ (2 * γ)) *
        (∏ m : Fin n, ∏ k ∈ Finset.Ioi m.succ, ((|x k - x m.succ| : ℝ) : ℂ) ^ (2 * γ)))
    have hBC := mul_le_one₀ hpow_div hnnC hrest_le
    have hABC := mul_le_one₀ hmon_le (mul_nonneg hnnB hnnC) hBC
    calc
      ‖2 * γ * ((((1 - x 0 : ℝ) : ℂ) * ∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)) /
          ((x 0 - x j.succ : ℝ) : ℂ)) *
          (((|x j.succ - x 0| : ℝ) : ℂ) ^ (2 * γ) *
            ((∏ i : Fin (n + 1), ((x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β)) *
              (∏ k ∈ (Finset.Ioi (0 : Fin (n + 1))).erase j.succ,
                ((|x k - x 0| : ℝ) : ℂ) ^ (2 * γ)) *
              (∏ m : Fin n, ∏ k ∈ Finset.Ioi m.succ, ((|x k - x m.succ| : ℝ) : ℂ) ^ (2 * γ))))‖
          = (2 * ‖γ‖) *
              (‖(((1 - x 0 : ℝ) : ℂ) * ∏ i : Fin (n + 1), (x i : ℂ) ^ (a i))‖ *
                (‖((|x j.succ - x 0| : ℝ) : ℂ) ^ (2 * γ) / ((x 0 - x j.succ : ℝ) : ℂ)‖ *
                  ‖((∏ i : Fin (n + 1), ((x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β)) *
                    (∏ k ∈ (Finset.Ioi (0 : Fin (n + 1))).erase j.succ,
                      ((|x k - x 0| : ℝ) : ℂ) ^ (2 * γ)) *
                    (∏ m : Fin n, ∏ k ∈ Finset.Ioi m.succ,
                      ((|x k - x m.succ| : ℝ) : ℂ) ^ (2 * γ)))‖)) := by
            rw [hrearr]
            simp only [norm_mul, Complex.norm_ofNat]
      _ ≤ (2 * ‖γ‖) * 1 := mul_le_mul_of_nonneg_left hABC (by positivity)
      _ = 2 * ‖γ‖ := mul_one _

/-- The 1-line IBP recurrence at coordinate `0 : Fin (n + 1)` when `a 0 = max a ≥ 1`. -/
lemma cubeInt_ibp_zero {n : ℕ} (a : Fin (n + 1) → ℕ) (ha0 : 1 ≤ a 0)
    (hmax : ∀ i : Fin (n + 1), a i ≤ a 0) {α β γ : ℂ}
    (hα : 1 < α.re) (hβ : 1 < β.re) (hγ : 1 < γ.re) :
    let m : ℕ := (Finset.univ.filter fun i : Fin (n + 1) => a i = a 0).card
    (α + β + ((a 0 : ℂ) + 1) + ((2 * (n + 1) - m - 1 : ℕ) : ℂ) * γ) *
        cubeInt (n + 1) a α β γ =
      (α + (a 0 : ℂ)) * cubeInt (n + 1) (Function.update a 0 (a 0 - 1)) α β γ +
        γ * ∑ j ∈ Finset.univ.filter (fun j : Fin n => a j.succ < a 0),
          ((∑ t ∈ Finset.range (a 0 - a j.succ),
              cubeInt (n + 1)
                (Function.update (Function.update a 0 (a 0 - 1 - t)) j.succ (a j.succ + t))
                α β γ) -
            (∑ t ∈ Finset.Ico 1 (a 0 - a j.succ),
              cubeInt (n + 1)
                (Function.update (Function.update a 0 (a 0 - t)) j.succ (a j.succ + t))
                α β γ)) := by
  intro m
  -- Step 1: 1D FTC on `Ioo 0 1` for every `y ∈ unitCube n`, then integrate over `y ∈ unitCube n`.
  have h1d : ∀ y ∈ unitCube n,
      (∫ u in Set.Ioo (0 : ℝ) 1,
        ((((α + (a 0 : ℂ)) * (u : ℂ) ^ (a 0 - 1) -
            (α + β + (a 0 : ℂ) + 1) * (u : ℂ) ^ (a 0)) *
            ((u : ℂ) ^ α * (((1 - u : ℝ) : ℂ)) ^ β)) *
            (∏ j : Fin n, ((|u - y j| : ℝ) : ℂ) ^ (2 * γ)) +
          ((u : ℂ) ^ (a 0) * (u : ℂ) ^ α * (((1 - u : ℝ) : ℂ) * (((1 - u : ℝ) : ℂ)) ^ β)) *
            (∑ j : Fin n,
              (if u = y j then (0 : ℂ) else
                2 * γ * ((|u - y j| : ℝ) : ℂ) ^ (2 * γ) / ((u - y j : ℝ) : ℂ)) *
                ∏ k ∈ Finset.univ.erase j, ((|u - y k| : ℝ) : ℂ) ^ (2 * γ)))) = 0 := by
    intro y _
    let F : ℝ → ℂ := fun t =>
      ((max t 0 : ℝ) : ℂ) ^ (a 0) * ((max t 0 : ℝ) : ℂ) ^ α *
      (((max (1 - t) 0 : ℝ) : ℂ) * ((max (1 - t) 0 : ℝ) : ℂ) ^ β) *
      ∏ j : Fin n, ((|t - y j| : ℝ) : ℂ) ^ (2 * γ)
    let F' : ℝ → ℂ := fun u =>
      ((((α + (a 0 : ℂ)) * (u : ℂ) ^ (a 0 - 1) -
          (α + β + (a 0 : ℂ) + 1) * (u : ℂ) ^ (a 0)) *
          ((u : ℂ) ^ α * (((1 - u : ℝ) : ℂ)) ^ β)) *
          (∏ j : Fin n, ((|u - y j| : ℝ) : ℂ) ^ (2 * γ)) +
        ((u : ℂ) ^ (a 0) * (u : ℂ) ^ α * (((1 - u : ℝ) : ℂ) * (((1 - u : ℝ) : ℂ)) ^ β)) *
          (∑ j : Fin n,
            (if u = y j then (0 : ℂ) else
              2 * γ * ((|u - y j| : ℝ) : ℂ) ^ (2 * γ) / ((u - y j : ℝ) : ℂ)) *
              ∏ k ∈ Finset.univ.erase j, ((|u - y k| : ℝ) : ℂ) ^ (2 * γ)))
    have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
      refine Continuous.continuousOn ?_
      have h1 : Continuous (fun t : ℝ => ((max t 0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_id.max continuous_const)
      have h2 : Continuous (fun t : ℝ => ((max (1 - t) 0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).max continuous_const)
      have h3 : Continuous (fun t : ℝ => ((max t 0 : ℝ) : ℂ) ^ α) :=
        continuous_ofReal_cpow_of_re_pos (by linarith)
      have h4 : Continuous (fun t : ℝ => ((max (1 - t) 0 : ℝ) : ℂ) ^ β) :=
        (continuous_ofReal_cpow_of_re_pos (by linarith)).comp (continuous_const.sub continuous_id)
      have h5 : Continuous (fun t : ℝ => ∏ j : Fin n, ((|t - y j| : ℝ) : ℂ) ^ (2 * γ)) :=
        continuous_finsetProd _ fun j _ =>
          (continuous_abs_cpow_of_re_pos (by simp; linarith)).comp (continuous_id.sub continuous_const)
      exact (((h1.pow _).mul h3).mul (h2.mul h4)).mul h5
    have hF'_int : IntervalIntegrable F' volume 0 1 := by
      -- On `Icc 0 1`, `F'` agrees a.e. (on `Ioo 0 1`) with a continuous function on `Icc 0 1`!
      let G' : ℝ → ℂ := fun u =>
        ((((α + (a 0 : ℂ)) * (u : ℂ) ^ (a 0 - 1) -
            (α + β + (a 0 : ℂ) + 1) * (u : ℂ) ^ (a 0)) *
            (((max u 0 : ℝ) : ℂ) ^ α * ((max (1 - u) 0 : ℝ) : ℂ) ^ β)) *
            (∏ j : Fin n, ((|u - y j| : ℝ) : ℂ) ^ (2 * γ)) +
          ((u : ℂ) ^ (a 0) * ((max u 0 : ℝ) : ℂ) ^ α *
            (((1 - u : ℝ) : ℂ) * ((max (1 - u) 0 : ℝ) : ℂ) ^ β)) *
            (∑ j : Fin n,
              (if u = y j then (0 : ℂ) else
                2 * γ * ((|u - y j| : ℝ) : ℂ) ^ (2 * γ) / ((u - y j : ℝ) : ℂ)) *
                ∏ k ∈ Finset.univ.erase j, ((|u - y k| : ℝ) : ℂ) ^ (2 * γ)))
      have hG'_cont : Continuous G' := by
        have h1 : Continuous (fun u : ℝ => (u : ℂ)) := Complex.continuous_ofReal
        have h2 : Continuous (fun u : ℝ => ((1 - u : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)
        have h3 : Continuous (fun u : ℝ => ((max u 0 : ℝ) : ℂ) ^ α) :=
          continuous_ofReal_cpow_of_re_pos (by linarith)
        have h4 : Continuous (fun u : ℝ => ((max (1 - u) 0 : ℝ) : ℂ) ^ β) :=
          (continuous_ofReal_cpow_of_re_pos (by linarith)).comp (continuous_const.sub continuous_id)
        have h5 : Continuous (fun u : ℝ => ∏ j : Fin n, ((|u - y j| : ℝ) : ℂ) ^ (2 * γ)) :=
          continuous_finsetProd _ fun j _ =>
            (continuous_abs_cpow_of_re_pos (by simp; linarith)).comp (continuous_id.sub continuous_const)
        have h6 : Continuous (fun u : ℝ => ∑ j : Fin n,
            (if u = y j then (0 : ℂ) else
              2 * γ * ((|u - y j| : ℝ) : ℂ) ^ (2 * γ) / ((u - y j : ℝ) : ℂ)) *
              ∏ k ∈ Finset.univ.erase j, ((|u - y k| : ℝ) : ℂ) ^ (2 * γ)) :=
          continuous_finsetSum _ fun j _ =>
            (continuous_deriv_abs_sub_cpow hγ).mul
              (continuous_finsetProd _ fun k _ =>
                (continuous_abs_cpow_of_re_pos (by simp; linarith)).comp
                  (continuous_id.sub continuous_const))
        exact (((((continuous_const.mul (h1.pow _)).sub (continuous_const.mul (h1.pow _))).mul
          (h3.mul h4)).mul h5).add ((((h1.pow _).mul h3).mul (h2.mul h4)).mul h6))
      have hG'_int : IntervalIntegrable G' volume 0 1 := hG'_cont.intervalIntegrable 0 1
      refine hG'_int.congr_ae ?_
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hne1 : ∀ᵐ u ∂volume.restrict (Set.Ioc (0 : ℝ) 1), u ≠ 1 := by
        rw [ae_iff]
        have hsub : {u : ℝ | ¬ u ≠ 1} = ({1} : Set ℝ) := by ext; simp
        rw [hsub]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with u hu hu1
      have h0 : 0 < u := hu.1
      have h1 : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu.2 hu1)
      simp only [G', F', max_eq_left h0.le, max_eq_left h1.le]
    have hF0 : F 0 = 0 := by
      have hα0 : α ≠ 0 := by intro h; rw [h] at hα; norm_num at hα
      simp [F, Complex.zero_cpow hα0]
    have hF1 : F 1 = 0 := by
      have hβ0 : β ≠ 0 := by intro h; rw [h] at hβ; norm_num at hβ
      simp [F, Complex.zero_cpow hβ0]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
      hF_cont (fun u hu => hasDerivAt_ibp_1d ha0 hα hβ hγ y hu) hF'_int, hF1, hF0, sub_self]
  -- Step 2: Multiply by `(∏ j, y j ^ a j.succ) * cubeWeight n α β γ y` and integrate over `unitCube n`.
  let G : (Fin (n + 1) → ℝ) → ℂ := fun x =>
    ((α + (a 0 : ℂ)) * (∏ i : Fin (n + 1), (x i : ℂ) ^ (Function.update a 0 (a 0 - 1) i)) *
        cubeWeight (n + 1) α β γ x -
      (α + β + (a 0 : ℂ) + 1) * (∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)) *
        cubeWeight (n + 1) α β γ x) +
      ∑ j : Fin n,
        if x 0 = x j.succ then (0 : ℂ) else
          2 * γ * (((1 - x 0 : ℝ) : ℂ) * (∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)) /
            ((x 0 - x j.succ : ℝ) : ℂ)) * cubeWeight (n + 1) α β γ x
  have hG_int : IntegrableOn G (unitCube (n + 1)) volume := by
    refine Integrable.add ?_ ?_
    · refine Integrable.sub ?_ ?_
      · simpa [mul_assoc] using
          (integrableOn_monomial_cubeWeight (Function.update a 0 (a 0 - 1))
            (by linarith) (by linarith) (by linarith)).const_mul (α + (a 0 : ℂ))
      · simpa [mul_assoc] using
          (integrableOn_monomial_cubeWeight a (by linarith) (by linarith) (by linarith)).const_mul
            (α + β + (a 0 : ℂ) + 1)
    · exact integrable_finsetSum _ fun j _ => integrableOn_polar_term a j hα hβ hγ
  have hG_zero : (∫ x in unitCube (n + 1), G x) = 0 := by
    rw [integral_unitCube_succ G hG_int]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hmul : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        G (Fin.cons u y) =
          ((∏ j : Fin n, (y j : ℂ) ^ (a j.succ)) * cubeWeight n α β γ y) *
          ((((α + (a 0 : ℂ)) * (u : ℂ) ^ (a 0 - 1) -
              (α + β + (a 0 : ℂ) + 1) * (u : ℂ) ^ (a 0)) *
              ((u : ℂ) ^ α * (((1 - u : ℝ) : ℂ)) ^ β)) *
              (∏ j : Fin n, ((|u - y j| : ℝ) : ℂ) ^ (2 * γ)) +
            ((u : ℂ) ^ (a 0) * (u : ℂ) ^ α * (((1 - u : ℝ) : ℂ) * (((1 - u : ℝ) : ℂ)) ^ β)) *
              (∑ j : Fin n,
                (if u = y j then (0 : ℂ) else
                  2 * γ * ((|u - y j| : ℝ) : ℂ) ^ (2 * γ) / ((u - y j : ℝ) : ℂ)) *
                  ∏ k ∈ Finset.univ.erase j, ((|u - y k| : ℝ) : ℂ) ^ (2 * γ))) := by
      intro u _
      let z : Fin (n + 1) → ℝ := Fin.cons u y
      change G z = _
      dsimp only [G]
      have hp1 : (∏ i : Fin (n + 1), (z i : ℂ) ^ (a i)) =
          (u : ℂ) ^ (a 0) * ∏ j : Fin n, (y j : ℂ) ^ (a j.succ) := by
        rw [Fin.prod_univ_succ]; simp only [z, Fin.cons_zero, Fin.cons_succ]
      have hp2 : (∏ i : Fin (n + 1), (z i : ℂ) ^ (Function.update a 0 (a 0 - 1) i)) =
          (u : ℂ) ^ (a 0 - 1) * ∏ j : Fin n, (y j : ℂ) ^ (a j.succ) := by
        rw [Fin.prod_univ_succ]
        simp only [z, Fin.cons_zero, Fin.cons_succ, Function.update_self,
          Function.update_of_ne (Fin.succ_ne_zero _)]
      have hcw : cubeWeight (n + 1) α β γ z =
          ((u : ℂ) ^ α * (((1 - u : ℝ) : ℂ)) ^ β) *
            (∏ j : Fin n, ((|u - y j| : ℝ) : ℂ) ^ (2 * γ)) *
            cubeWeight n α β γ y := cubeWeight_cons α β γ u y
      rw [hcw, hp1, hp2]
      simp only [z, Fin.cons_zero, Fin.cons_succ]
      have hsum_eq :
          (∑ j : Fin n,
            if u = y j then (0 : ℂ) else
              2 * γ * (((1 - u : ℝ) : ℂ) * ((u : ℂ) ^ (a 0) * ∏ i : Fin n, (y i : ℂ) ^ (a i.succ)) /
                ((u - y j : ℝ) : ℂ)) *
                (((u : ℂ) ^ α * (((1 - u : ℝ) : ℂ)) ^ β) *
                  (∏ k : Fin n, ((|u - y k| : ℝ) : ℂ) ^ (2 * γ)) *
                  cubeWeight n α β γ y)) =
          ((∏ j : Fin n, (y j : ℂ) ^ (a j.succ)) * cubeWeight n α β γ y) *
          (((u : ℂ) ^ (a 0) * (u : ℂ) ^ α * (((1 - u : ℝ) : ℂ) * (((1 - u : ℝ) : ℂ)) ^ β)) *
            (∑ j : Fin n,
              (if u = y j then (0 : ℂ) else
                2 * γ * ((|u - y j| : ℝ) : ℂ) ^ (2 * γ) / ((u - y j : ℝ) : ℂ)) *
                ∏ k ∈ Finset.univ.erase j, ((|u - y k| : ℝ) : ℂ) ^ (2 * γ))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases huj : u = y j
        · simp [huj]
        · rw [if_neg huj, if_neg huj]
          have hprod_j : (∏ k : Fin n, ((|u - y k| : ℝ) : ℂ) ^ (2 * γ)) =
              ((|u - y j| : ℝ) : ℂ) ^ (2 * γ) *
                ∏ k ∈ Finset.univ.erase j, ((|u - y k| : ℝ) : ℂ) ^ (2 * γ) :=
            (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
          rw [hprod_j]; ring
      rw [hsum_eq]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hmul, integral_const_mul, h1d y hy, mul_zero]
  -- Step 3: Split `∫ G = 0` into main terms and polar terms.
  have hsplit_int :
      ((α + (a 0 : ℂ)) * cubeInt (n + 1) (Function.update a 0 (a 0 - 1)) α β γ -
        (α + β + (a 0 : ℂ) + 1) * cubeInt (n + 1) a α β γ) +
        ∑ j : Fin n, ∫ x in unitCube (n + 1),
          (if x 0 = x j.succ then (0 : ℂ) else
            2 * γ * (((1 - x 0 : ℝ) : ℂ) * (∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)) /
              ((x 0 - x j.succ : ℝ) : ℂ)) * cubeWeight (n + 1) α β γ x) = 0 := by
    have h1 := integrableOn_monomial_cubeWeight (Function.update a 0 (a 0 - 1))
      (α := α) (β := β) (γ := γ) (by linarith) (by linarith) (by linarith)
    have h2 := integrableOn_monomial_cubeWeight a
      (α := α) (β := β) (γ := γ) (by linarith) (by linarith) (by linarith)
    have h3 : IntegrableOn (fun x => ∑ j : Fin n,
        if x 0 = x j.succ then (0 : ℂ) else
          2 * γ * (((1 - x 0 : ℝ) : ℂ) * (∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)) /
            ((x 0 - x j.succ : ℝ) : ℂ)) * cubeWeight (n + 1) α β γ x)
        (unitCube (n + 1)) volume :=
      integrable_finsetSum _ fun j _ => integrableOn_polar_term a j hα hβ hγ
    have h1' : IntegrableOn (fun x => (α + (a 0 : ℂ)) *
        ((∏ i : Fin (n + 1), (x i : ℂ) ^ (Function.update a 0 (a 0 - 1) i)) *
          cubeWeight (n + 1) α β γ x)) (unitCube (n + 1)) volume := h1.const_mul (α + (a 0 : ℂ))
    have h2' : IntegrableOn (fun x => (α + β + (a 0 : ℂ) + 1) *
        ((∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)) * cubeWeight (n + 1) α β γ x))
        (unitCube (n + 1)) volume := h2.const_mul (α + β + (a 0 : ℂ) + 1)
    have h12 : IntegrableOn (fun x =>
        (α + (a 0 : ℂ)) * ((∏ i : Fin (n + 1), (x i : ℂ) ^ (Function.update a 0 (a 0 - 1) i)) *
            cubeWeight (n + 1) α β γ x) -
          (α + β + (a 0 : ℂ) + 1) * ((∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)) *
            cubeWeight (n + 1) α β γ x)) (unitCube (n + 1)) volume := h1'.sub h2'
    have hG_eq : G = fun x =>
        ((α + (a 0 : ℂ)) * ((∏ i : Fin (n + 1), (x i : ℂ) ^ (Function.update a 0 (a 0 - 1) i)) *
            cubeWeight (n + 1) α β γ x) -
          (α + β + (a 0 : ℂ) + 1) * ((∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)) *
            cubeWeight (n + 1) α β γ x)) +
        ∑ j : Fin n,
          if x 0 = x j.succ then (0 : ℂ) else
            2 * γ * (((1 - x 0 : ℝ) : ℂ) * (∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)) /
              ((x 0 - x j.succ : ℝ) : ℂ)) * cubeWeight (n + 1) α β γ x := by
      ext x; simp only [G, mul_assoc]
    rw [hG_eq] at hG_zero
    dsimp only at hG_zero
    rw [integral_add h12 h3, integral_sub h1' h2', integral_const_mul,
      integral_const_mul, integral_finsetSum _ (fun j _ => integrableOn_polar_term a j hα hβ hγ)]
      at hG_zero
    exact hG_zero
  -- Step 4: Evaluate each `j`-th polar integral by `swap 0 j.succ` symmetrization.
  have hpolar_eval : ∀ j : Fin n,
      (∫ x in unitCube (n + 1),
        if x 0 = x j.succ then (0 : ℂ) else
          2 * γ * (((1 - x 0 : ℝ) : ℂ) * (∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)) /
            ((x 0 - x j.succ : ℝ) : ℂ)) * cubeWeight (n + 1) α β γ x) =
      if a j.succ = a 0 then
        -γ * cubeInt (n + 1) a α β γ
      else
        γ * ((∑ t ∈ Finset.range (a 0 - a j.succ),
                cubeInt (n + 1)
                  (Function.update (Function.update a 0 (a 0 - 1 - t)) j.succ (a j.succ + t))
                  α β γ) -
              (∑ t ∈ Finset.Ico 1 (a 0 - a j.succ),
                cubeInt (n + 1)
                  (Function.update (Function.update a 0 (a 0 - t)) j.succ (a j.succ + t))
                  α β γ) -
              2 * cubeInt (n + 1) a α β γ) := by
    intro j
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j.succ
    let P : (Fin (n + 1) → ℝ) → ℂ := fun x =>
      if x 0 = x j.succ then (0 : ℂ) else
        2 * γ * (((1 - x 0 : ℝ) : ℂ) * (∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)) /
          ((x 0 - x j.succ : ℝ) : ℂ)) * cubeWeight (n + 1) α β γ x
    have hP_int : IntegrableOn P (unitCube (n + 1)) volume := integrableOn_polar_term a j hα hβ hγ
    have hP_swap : (∫ x in unitCube (n + 1), P (x ∘ σ)) = ∫ x in unitCube (n + 1), P x :=
      integral_unitCube_comp_perm σ P
    have hP_swap_int : IntegrableOn (fun x => P (x ∘ σ)) (unitCube (n + 1)) volume := by
      let e : (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
        MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm
      have he : ∀ x, e x = x ∘ σ := fun x => by
        ext i; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
      have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => ℝ) σ.symm
      have himg : e ⁻¹' unitCube (n + 1) = unitCube (n + 1) := by
        ext x; simp [he, perm_mem_unitCube]
      have h := (hmp.integrableOn_comp_preimage e.measurableEmbedding (f := P)
        (s := unitCube (n + 1))).mpr hP_int
      rw [himg] at h
      have hcomp : P ∘ e = fun x => P (x ∘ σ) := by ext x; simp [he]
      rwa [hcomp] at h
    have havg : (∫ x in unitCube (n + 1), P x) =
        ((2 : ℂ)⁻¹) * ∫ x in unitCube (n + 1), (P x + P (x ∘ σ)) := by
      rw [integral_add hP_int hP_swap_int, hP_swap]
      ring
    -- Helper: split `∏ i, x i ^ a i` into `x 0 ^ a 0 * x j.succ ^ a j.succ * rest`
    have hprod_split : ∀ (b : Fin (n + 1) → ℕ) (x : Fin (n + 1) → ℝ),
        (∏ i : Fin (n + 1), (x i : ℂ) ^ (b i)) =
          (x 0 : ℂ) ^ (b 0) * (x j.succ : ℂ) ^ (b j.succ) *
            ∏ k ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j.succ, (x k : ℂ) ^ (b k) := by
      intro b x
      have h0 : (0 : Fin (n + 1)) ∈ Finset.univ := Finset.mem_univ 0
      have hj : j.succ ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
        Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ h0, ← Finset.mul_prod_erase _ _ hj, mul_assoc]
    have hrest_swap : ∀ (x : Fin (n + 1) → ℝ),
        (∏ k ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j.succ, (x (σ k) : ℂ) ^ (a k)) =
          ∏ k ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j.succ, (x k : ℂ) ^ (a k) := by
      intro x
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk1 : k ≠ j.succ := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [σ, Equiv.swap_apply_of_ne_of_ne hk2 hk1]
    have hdiag_null : volume {x : Fin (n + 1) → ℝ | x 0 = x j.succ} = 0 := by
      refine measure_mono_null (fun x (hx : x 0 = x j.succ) (hinj : Function.Injective x) =>
          (Fin.succ_ne_zero j).symm (hinj hx))
        (volume_diag_eq_zero (n + 1))
    have hne_ae : ∀ᵐ x ∂volume.restrict (unitCube (n + 1)), x 0 ≠ x j.succ := by
      rw [ae_iff]
      have hsub : {x : Fin (n + 1) → ℝ | ¬ x 0 ≠ x j.succ} = {x | x 0 = x j.succ} := by ext; simp
      rw [hsub]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans hdiag_null.le) bot_le
    by_cases heq : a j.succ = a 0
    · rw [if_pos heq, havg]
      have hae : ∀ᵐ x ∂volume.restrict (unitCube (n + 1)),
          P x + P (x ∘ σ) =
            -(2 * γ) * ((∏ i : Fin (n + 1), (x i : ℂ) ^ (a i)) * cubeWeight (n + 1) α β γ x) := by
        filter_upwards [hne_ae] with x hxj
        have hxj' : x j.succ ≠ x 0 := Ne.symm hxj
        have h0s : (x ∘ σ) 0 = x j.succ := by simp [σ]
        have hjs : (x ∘ σ) j.succ = x 0 := by simp [σ]
        dsimp only [P]
        rw [if_neg hxj, h0s, hjs, if_neg hxj', cubeWeight_comp_perm]
        rw [hprod_split a x, hprod_split a (x ∘ σ), h0s, hjs]
        simp only [Function.comp_apply]
        rw [hrest_swap x, heq]
        have hne_c : ((x 0 : ℂ) - (x j.succ : ℂ)) ≠ 0 :=
          sub_ne_zero.mpr (Complex.ofReal_injective.ne hxj)
        have hneg_c : ((x j.succ - x 0 : ℝ) : ℂ) = -(((x 0 - x j.succ : ℝ) : ℂ)) := by
          push_cast; ring
        have hof : ((x 0 - x j.succ : ℝ) : ℂ) = (x 0 : ℂ) - (x j.succ : ℂ) := by push_cast; rfl
        have h1x0 : ((1 - x 0 : ℝ) : ℂ) = 1 - (x 0 : ℂ) := by push_cast; rfl
        have h1xj : ((1 - x j.succ : ℝ) : ℂ) = 1 - (x j.succ : ℂ) := by push_cast; rfl
        rw [hneg_c, hof, h1x0, h1xj]
        field_simp [hne_c]
        ring
      rw [integral_congr_ae hae, integral_const_mul]
      unfold cubeInt; ring
    · rw [if_neg heq, havg]
      have hlt : a j.succ < a 0 := lt_of_le_of_ne (hmax j.succ) heq
      have hupd_prod : ∀ (u0 uj : ℕ) (x : Fin (n + 1) → ℝ),
          (∏ i : Fin (n + 1), (x i : ℂ) ^
              (Function.update (Function.update a 0 u0) j.succ uj i)) =
            (x 0 : ℂ) ^ u0 * (x j.succ : ℂ) ^ uj *
              ∏ k ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j.succ, (x k : ℂ) ^ (a k) := by
        intro u0 uj x
        rw [hprod_split]
        have h0' : Function.update (Function.update a 0 u0) j.succ uj 0 = u0 := by
          rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Function.update_self]
        have hj' : Function.update (Function.update a 0 u0) j.succ uj j.succ = uj :=
          Function.update_self _ _ _
        rw [h0', hj']
        congr 1
        refine Finset.prod_congr rfl fun k hk => ?_
        have hk1 : k ≠ j.succ := (Finset.mem_erase.mp hk).1
        have hk2 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [Function.update_of_ne hk1, Function.update_of_ne hk2]
      have hae : ∀ᵐ x ∂volume.restrict (unitCube (n + 1)),
          P x + P (x ∘ σ) =
            (2 * γ) *
              ((∑ t ∈ Finset.range (a 0 - a j.succ),
                  (∏ i : Fin (n + 1), (x i : ℂ) ^
                    (Function.update (Function.update a 0 (a 0 - 1 - t)) j.succ (a j.succ + t) i)) *
                    cubeWeight (n + 1) α β γ x) -
                (∑ t ∈ Finset.range (a 0 - a j.succ + 1),
                  (∏ i : Fin (n + 1), (x i : ℂ) ^
                    (Function.update (Function.update a 0 (a 0 - t)) j.succ (a j.succ + t) i)) *
                    cubeWeight (n + 1) α β γ x)) := by
        filter_upwards [hne_ae] with x hxj
        have hxj' : x j.succ ≠ x 0 := Ne.symm hxj
        have h0s : (x ∘ σ) 0 = x j.succ := by simp [σ]
        have hjs : (x ∘ σ) j.succ = x 0 := by simp [σ]
        dsimp only [P]
        rw [if_neg hxj, h0s, hjs, if_neg hxj', cubeWeight_comp_perm]
        rw [hprod_split a x, hprod_split a (x ∘ σ), h0s, hjs]
        simp only [Function.comp_apply]
        rw [hrest_swap x]
        simp_rw [hupd_prod]
        set R := (∏ k ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j.succ, (x k : ℂ) ^ (a k)) *
          cubeWeight (n + 1) α β γ x
        have hne_c : (x 0 : ℂ) ≠ (x j.succ : ℂ) := Complex.ofReal_injective.ne hxj
        have hq := sub_pow_div_sub_eq_sum hne_c hlt
        have hneg_c : ((x j.succ - x 0 : ℝ) : ℂ) = -(((x 0 - x j.succ : ℝ) : ℂ)) := by
          push_cast; ring
        have hof : ((x 0 - x j.succ : ℝ) : ℂ) = (x 0 : ℂ) - (x j.succ : ℂ) := by push_cast; rfl
        have h1x0 : ((1 - x 0 : ℝ) : ℂ) = 1 - (x 0 : ℂ) := by push_cast; rfl
        have h1xj : ((1 - x j.succ : ℝ) : ℂ) = 1 - (x j.succ : ℂ) := by push_cast; rfl
        have hLHS_fac :
            2 * γ * (((1 - x 0 : ℝ) : ℂ) * ((x 0 : ℂ) ^ a 0 * (x j.succ : ℂ) ^ a j.succ *
              ∏ k ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j.succ, (x k : ℂ) ^ (a k)) /
              ((x 0 - x j.succ : ℝ) : ℂ)) * cubeWeight (n + 1) α β γ x +
            2 * γ * (((1 - x j.succ : ℝ) : ℂ) * ((x j.succ : ℂ) ^ a 0 * (x 0 : ℂ) ^ a j.succ *
              ∏ k ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j.succ, (x k : ℂ) ^ (a k)) /
              ((x j.succ - x 0 : ℝ) : ℂ)) * cubeWeight (n + 1) α β γ x =
            (2 * γ) *
              (((1 - (x 0 : ℂ)) * (x 0 : ℂ) ^ a 0 * (x j.succ : ℂ) ^ a j.succ -
                (1 - (x j.succ : ℂ)) * (x j.succ : ℂ) ^ a 0 * (x 0 : ℂ) ^ a j.succ) /
                ((x 0 : ℂ) - (x j.succ : ℂ))) * R := by
          rw [hneg_c, hof, h1x0, h1xj]
          have hsub_ne : (x 0 : ℂ) - (x j.succ : ℂ) ≠ 0 := sub_ne_zero.mpr hne_c
          dsimp only [R]; field_simp [hsub_ne]; ring
        have hRHS_fac :
            (2 * γ) *
              ((∑ t ∈ Finset.range (a 0 - a j.succ),
                  ((x 0 : ℂ) ^ (a 0 - 1 - t) * (x j.succ : ℂ) ^ (a j.succ + t) *
                    ∏ k ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j.succ, (x k : ℂ) ^ (a k)) *
                    cubeWeight (n + 1) α β γ x) -
                (∑ t ∈ Finset.range (a 0 - a j.succ + 1),
                  ((x 0 : ℂ) ^ (a 0 - t) * (x j.succ : ℂ) ^ (a j.succ + t) *
                    ∏ k ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j.succ, (x k : ℂ) ^ (a k)) *
                    cubeWeight (n + 1) α β γ x)) =
            (2 * γ) *
              ((∑ t ∈ Finset.range (a 0 - a j.succ),
                  (x 0 : ℂ) ^ (a 0 - 1 - t) * (x j.succ : ℂ) ^ (a j.succ + t)) -
                (∑ t ∈ Finset.range (a 0 - a j.succ + 1),
                  (x 0 : ℂ) ^ (a 0 - t) * (x j.succ : ℂ) ^ (a j.succ + t))) * R := by
          rw [mul_assoc (2 * γ), sub_mul, Finset.sum_mul, Finset.sum_mul]
          congr 1; congr 1
          · refine Finset.sum_congr rfl fun t _ => ?_; dsimp only [R]; ring
          · refine Finset.sum_congr rfl fun t _ => ?_; dsimp only [R]; ring
        rw [hLHS_fac, hRHS_fac, hq]
      rw [integral_congr_ae hae, integral_const_mul]
      have hint1 : IntegrableOn (fun x => ∑ t ∈ Finset.range (a 0 - a j.succ),
          (∏ i : Fin (n + 1), (x i : ℂ) ^
            (Function.update (Function.update a 0 (a 0 - 1 - t)) j.succ (a j.succ + t) i)) *
            cubeWeight (n + 1) α β γ x) (unitCube (n + 1)) volume :=
        integrable_finsetSum _ fun t _ =>
          integrableOn_monomial_cubeWeight _ (α := α) (β := β) (γ := γ)
            (by linarith) (by linarith) (by linarith)
      have hint2 : IntegrableOn (fun x => ∑ t ∈ Finset.range (a 0 - a j.succ + 1),
          (∏ i : Fin (n + 1), (x i : ℂ) ^
            (Function.update (Function.update a 0 (a 0 - t)) j.succ (a j.succ + t) i)) *
            cubeWeight (n + 1) α β γ x) (unitCube (n + 1)) volume :=
        integrable_finsetSum _ fun t _ =>
          integrableOn_monomial_cubeWeight _ (α := α) (β := β) (γ := γ)
            (by linarith) (by linarith) (by linarith)
      rw [integral_sub hint1 hint2,
        integral_finsetSum _ (fun t _ =>
          integrableOn_monomial_cubeWeight _ (α := α) (β := β) (γ := γ)
            (by linarith) (by linarith) (by linarith)),
        integral_finsetSum _ (fun t _ =>
          integrableOn_monomial_cubeWeight _ (α := α) (β := β) (γ := γ)
            (by linarith) (by linarith) (by linarith))]
      -- Split `range (a 0 - a j.succ + 1)` into `t = 0`, `t = a 0 - a j.succ`, and `Ico 1 (a 0 - a j.succ)`
      have hpos_d : 1 ≤ a 0 - a j.succ := by omega
      have hsum_split :
          (∑ t ∈ Finset.range (a 0 - a j.succ + 1),
            cubeInt (n + 1)
              (Function.update (Function.update a 0 (a 0 - t)) j.succ (a j.succ + t)) α β γ) =
          cubeInt (n + 1) a α β γ +
            cubeInt (n + 1) a α β γ +
            ∑ t ∈ Finset.Ico 1 (a 0 - a j.succ),
              cubeInt (n + 1)
                (Function.update (Function.update a 0 (a 0 - t)) j.succ (a j.succ + t)) α β γ := by
        rw [Finset.sum_range_succ]
        have htop : Function.update (Function.update a 0 (a 0 - (a 0 - a j.succ))) j.succ
            (a j.succ + (a 0 - a j.succ)) = a ∘ σ := by
          ext i
          by_cases hi1 : i = j.succ
          · subst hi1; simp [σ]; omega
          · by_cases hi0 : i = 0
            · subst hi0
              rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Function.update_self]
              simp [σ]; omega
            · rw [Function.update_of_ne hi1, Function.update_of_ne hi0]
              simp [σ, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
        rw [htop, cubeInt_comp_perm σ a]
        have hrange : Finset.range (a 0 - a j.succ) = insert 0 (Finset.Ico 1 (a 0 - a j.succ)) := by
          ext t
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hrange, Finset.sum_insert (by simp)]
        have hzero : Function.update (Function.update a 0 (a 0 - 0)) j.succ (a j.succ + 0) = a := by
          ext i
          by_cases hi1 : i = j.succ
          · subst hi1; simp
          · by_cases hi0 : i = 0
            · subst hi0; rw [Function.update_of_ne hi1, Function.update_self]; simp
            · rw [Function.update_of_ne hi1, Function.update_of_ne hi0]
        rw [hzero]
        ring
      change (2 : ℂ)⁻¹ * (2 * γ *
        ((∑ t ∈ Finset.range (a 0 - a j.succ),
            cubeInt (n + 1)
              (Function.update (Function.update a 0 (a 0 - 1 - t)) j.succ (a j.succ + t)) α β γ) -
          (∑ t ∈ Finset.range (a 0 - a j.succ + 1),
            cubeInt (n + 1)
              (Function.update (Function.update a 0 (a 0 - t)) j.succ (a j.succ + t)) α β γ))) = _
      rw [hsum_split]; ring
  -- Step 5: Substitute `hpolar_eval` into `hsplit_int` and count `m`!
  simp_rw [hpolar_eval] at hsplit_int
  have hsum_ite :
      (∑ j : Fin n,
        if a j.succ = a 0 then
          -γ * cubeInt (n + 1) a α β γ
        else
          γ * ((∑ t ∈ Finset.range (a 0 - a j.succ),
                  cubeInt (n + 1)
                    (Function.update (Function.update a 0 (a 0 - 1 - t)) j.succ (a j.succ + t))
                    α β γ) -
                (∑ t ∈ Finset.Ico 1 (a 0 - a j.succ),
                  cubeInt (n + 1)
                    (Function.update (Function.update a 0 (a 0 - t)) j.succ (a j.succ + t))
                    α β γ) -
                2 * cubeInt (n + 1) a α β γ)) =
      -((Finset.univ.filter fun j : Fin n => a j.succ = a 0).card : ℂ) * γ *
          cubeInt (n + 1) a α β γ -
        2 * ((Finset.univ.filter fun j : Fin n => a j.succ < a 0).card : ℂ) * γ *
          cubeInt (n + 1) a α β γ +
        γ * ∑ j ∈ Finset.univ.filter (fun j : Fin n => a j.succ < a 0),
          ((∑ t ∈ Finset.range (a 0 - a j.succ),
              cubeInt (n + 1)
                (Function.update (Function.update a 0 (a 0 - 1 - t)) j.succ (a j.succ + t))
                α β γ) -
            (∑ t ∈ Finset.Ico 1 (a 0 - a j.succ),
              cubeInt (n + 1)
                (Function.update (Function.update a 0 (a 0 - t)) j.succ (a j.succ + t))
                α β γ)) := by
    rw [Finset.sum_ite]
    have hfilt_ne : (Finset.univ.filter fun j : Fin n => ¬ a j.succ = a 0) =
        Finset.univ.filter fun j : Fin n => a j.succ < a 0 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => lt_of_le_of_ne (hmax j.succ) h, ne_of_lt⟩
    rw [hfilt_ne, Finset.sum_const, nsmul_eq_mul]
    have hsplit2 :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => a j.succ < a 0),
          γ * ((∑ t ∈ Finset.range (a 0 - a j.succ),
                  cubeInt (n + 1)
                    (Function.update (Function.update a 0 (a 0 - 1 - t)) j.succ (a j.succ + t))
                    α β γ) -
                (∑ t ∈ Finset.Ico 1 (a 0 - a j.succ),
                  cubeInt (n + 1)
                    (Function.update (Function.update a 0 (a 0 - t)) j.succ (a j.succ + t))
                    α β γ) -
                2 * cubeInt (n + 1) a α β γ)) =
        γ * (∑ j ∈ Finset.univ.filter (fun j : Fin n => a j.succ < a 0),
          ((∑ t ∈ Finset.range (a 0 - a j.succ),
              cubeInt (n + 1)
                (Function.update (Function.update a 0 (a 0 - 1 - t)) j.succ (a j.succ + t))
                α β γ) -
            (∑ t ∈ Finset.Ico 1 (a 0 - a j.succ),
              cubeInt (n + 1)
                (Function.update (Function.update a 0 (a 0 - t)) j.succ (a j.succ + t))
                α β γ))) -
        2 * ((Finset.univ.filter fun j : Fin n => a j.succ < a 0).card : ℂ) * γ *
          cubeInt (n + 1) a α β γ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsplit2]; ring
  rw [hsum_ite] at hsplit_int
  -- Count identities: `m = 1 + card_eq`, `card_eq + card_lt = n`, so `card_eq + 2 * card_lt = 2*(n+1) - m - 1`
  set cEq := (Finset.univ.filter fun j : Fin n => a j.succ = a 0).card
  set cLt := (Finset.univ.filter fun j : Fin n => a j.succ < a 0).card
  have hm_eq : m = cEq + 1 := by
    dsimp only [m, cEq]
    have hcard : (Finset.univ.filter fun i : Fin (n + 1) => a i = a 0) =
        insert 0 ((Finset.univ.filter fun j : Fin n => a j.succ = a 0).map
          ⟨Fin.succ, Fin.succ_injective _⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp [Fin.succ_ne_zero]
    rw [hcard, Finset.card_insert_of_notMem (by simp), Finset.card_map]
  have hsum_card : cEq + cLt = n := by
    dsimp only [cEq, cLt]
    have hfilt : (Finset.univ.filter fun j : Fin n => a j.succ < a 0) =
        Finset.univ.filter fun j : Fin n => ¬ a j.succ = a 0 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ne_of_lt, fun h => lt_of_le_of_ne (hmax j.succ) h⟩
    rw [hfilt, ← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
      Finset.filter_union_filter_not_eq, Finset.card_univ, Fintype.card_fin]
  have hnat_coeff : cEq + 2 * cLt = 2 * (n + 1) - m - 1 := by omega
  have hC_coeff : (cEq : ℂ) + 2 * (cLt : ℂ) = ((2 * (n + 1) - m - 1 : ℕ) : ℂ) := by
    exact_mod_cast hnat_coeff
  have hfin_eq :
      (α + β + ((a 0 : ℂ) + 1) + ((cEq : ℂ) + 2 * (cLt : ℂ)) * γ) *
          cubeInt (n + 1) a α β γ =
        (α + (a 0 : ℂ)) * cubeInt (n + 1) (Function.update a 0 (a 0 - 1)) α β γ +
          γ * ∑ j ∈ Finset.univ.filter (fun j : Fin n => a j.succ < a 0),
            ((∑ t ∈ Finset.range (a 0 - a j.succ),
                cubeInt (n + 1)
                  (Function.update (Function.update a 0 (a 0 - 1 - t)) j.succ (a j.succ + t))
                  α β γ) -
              (∑ t ∈ Finset.Ico 1 (a 0 - a j.succ),
                cubeInt (n + 1)
                  (Function.update (Function.update a 0 (a 0 - t)) j.succ (a j.succ + t))
                  α β γ)) := by
    linear_combination -hsplit_int
  rwa [hC_coeff] at hfin_eq

/-- Index set for the partial Pochhammer denominator up to lexicographic level `(k, m)`. -/
def denomSet (N k m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range k) ×ˢ (Finset.range N)).filter
    (fun p => p.1 + 1 < k ∨ (p.1 + 1 = k ∧ p.2 + 1 ≤ m))

/-- Linear factor `(α + β + (p.1 + 2) + (2N - p.2 - 2) * γ)` for `p ∈ range M ×ˢ range N`. -/
def denomFactor (N : ℕ) (p : ℕ × ℕ) (α β γ : ℂ) : ℂ :=
  α + β + ((p.1 + 2 : ℕ) : ℂ) + ((2 * N - p.2 - 2 : ℕ) : ℂ) * γ

/-- Product of linear factors over a `Finset (ℕ × ℕ)`. -/
def denomProd (N : ℕ) (S : Finset (ℕ × ℕ)) (α β γ : ℂ) : ℂ :=
  ∏ p ∈ S, denomFactor N p α β γ

lemma differentiable_denomProd (N : ℕ) (S : Finset (ℕ × ℕ)) :
    Differentiable ℂ (fun z : ℂ × ℂ × ℂ => denomProd N S z.1 z.2.1 z.2.2) := by
  unfold denomProd denomFactor
  refine Finset.induction_on S ?_ ?_
  · simp [differentiable_const]
  · intro p s hp ih
    simp_rw [Finset.prod_insert hp]
    have h1 : Differentiable ℂ (fun z : ℂ × ℂ × ℂ => z.1) := differentiable_fst
    have h2 : Differentiable ℂ (fun z : ℂ × ℂ × ℂ => z.2.1) := differentiable_fst.comp differentiable_snd
    have h3 : Differentiable ℂ (fun z : ℂ × ℂ × ℂ => z.2.2) := differentiable_snd.comp differentiable_snd
    exact (((h1.add h2).add (differentiable_const _)).add ((differentiable_const _).mul h3)).mul ih

/-- Maximum entry of `a : Fin N → ℕ`. -/
def maxExp {N : ℕ} (a : Fin N → ℕ) : ℕ :=
  Finset.univ.sup a

/-- Multiplicity of `maxExp a` in `a : Fin N → ℕ`. -/
def maxMult {N : ℕ} (a : Fin N → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin N => a i = maxExp a).card

lemma denomSet_subset_erase {N k m k' m' : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (_hmN : m ≤ N)
    (hlex : k' < k ∨ (k' = k ∧ m' < m)) :
    denomSet N k' m' ⊆ (denomSet N k m).erase (k - 1, m - 1) := by
  intro p hp
  simp only [denomSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range] at hp ⊢
  rcases hp with ⟨⟨hp1, hp2⟩, hcond⟩
  refine ⟨?_, ⟨by omega, hp2⟩, ?_⟩
  · intro heq
    have e1 : p.1 = k - 1 := congrArg Prod.fst heq
    have e2 : p.2 = m - 1 := congrArg Prod.snd heq
    omega
  · omega

lemma mem_denomSet_top {N k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hmN : m ≤ N) :
    (k - 1, m - 1) ∈ denomSet N k m := by
  simp only [denomSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩

lemma denomSet_subset_rect {N k m M : ℕ} (hk : k ≤ M) :
    denomSet N k m ⊆ Finset.range M ×ˢ Finset.range N := by
  intro p hp
  simp only [denomSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  exact ⟨lt_of_lt_of_le hp.1.1 hk, hp.1.2⟩

/-- Core induction: for every `a : Fin N → ℕ`, multiplying `cubeInt N a` by
`denomProd N (denomSet N (maxExp a) (maxMult a))` yields an entire function times `cubeInt N 0`. -/
lemma exists_entire_denomSet_mul_cubeInt :
    ∀ {N : ℕ} (a : Fin N → ℕ),
      ∃ Q : ℂ × ℂ × ℂ → ℂ, Differentiable ℂ Q ∧
        ∀ α β γ : ℂ, 1 < α.re → 1 < β.re → 1 < γ.re →
          denomProd N (denomSet N (maxExp a) (maxMult a)) α β γ * cubeInt N a α β γ =
            Q (α, β, γ) * cubeInt N 0 α β γ := by
  intro N a
  -- Strong induction on the natural measure `K = maxExp a * (N + 1) + maxMult a`!
  suffices h : ∀ (K : ℕ) (b : Fin N → ℕ), maxExp b * (N + 1) + maxMult b ≤ K →
      ∃ Q : ℂ × ℂ × ℂ → ℂ, Differentiable ℂ Q ∧
        ∀ α β γ : ℂ, 1 < α.re → 1 < β.re → 1 < γ.re →
          denomProd N (denomSet N (maxExp b) (maxMult b)) α β γ * cubeInt N b α β γ =
            Q (α, β, γ) * cubeInt N 0 α β γ by
    exact h (maxExp a * (N + 1) + maxMult a) a le_rfl
  intro K
  induction K with
  | zero =>
    intro b hK
    have hmax0 : maxExp b = 0 := by
      by_contra h
      have : 1 ≤ maxExp b := Nat.one_le_iff_ne_zero.mpr h
      nlinarith
    have hb0 : b = 0 := by
      ext i
      have : b i ≤ maxExp b := Finset.le_sup (Finset.mem_univ i)
      simp only [Pi.zero_apply]; omega
    subst hb0
    refine ⟨fun _ => 1, differentiable_const _, fun α β γ _ _ _ => ?_⟩
    simp [denomProd, denomSet, hmax0]
  | succ K ih =>
    intro b hK
    by_cases hmax0 : maxExp b = 0
    · have hb0 : b = 0 := by
        ext i
        have : b i ≤ maxExp b := Finset.le_sup (Finset.mem_univ i)
        simp only [Pi.zero_apply]; omega
      subst hb0
      refine ⟨fun _ => 1, differentiable_const _, fun α β γ _ _ _ => ?_⟩
      simp [denomProd, denomSet, hmax0]
    · -- `N ≥ 1` since `maxExp b ≥ 1`
      cases N with
      | zero =>
        exfalso; apply hmax0; simp [maxExp]
      | succ n =>
        have hk : 1 ≤ maxExp b := Nat.one_le_iff_ne_zero.mpr hmax0
        -- Pick an index `i₀` attaining `maxExp b`
        have hex : ∃ i₀ : Fin (n + 1), b i₀ = maxExp b := by
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty b
          exact ⟨i₀, hi₀.symm⟩
        rcases hex with ⟨i₀, hi₀⟩
        let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
        let c : Fin (n + 1) → ℕ := b ∘ σ
        have hc0 : c 0 = maxExp b := by simp [c, σ, hi₀]
        have hmax_eq : maxExp c = maxExp b := by
          apply le_antisymm
          · exact Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ (σ i))
          · rw [← hc0]; exact Finset.le_sup (Finset.mem_univ 0)
        have hmult_eq : maxMult c = maxMult b := by
          unfold maxMult
          rw [hmax_eq]
          have hEq : (Finset.univ.filter fun i : Fin (n + 1) => c i = maxExp b) =
              (Finset.univ.filter fun i : Fin (n + 1) => b i = maxExp b).map σ.symm.toEmbedding := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Equiv.toEmbedding_apply]
            constructor
            · intro h; exact ⟨σ i, h, by simp⟩
            · rintro ⟨j, hj, rfl⟩; simpa [c] using hj
          rw [hEq, Finset.card_map]
        have hm_pos : 1 ≤ maxMult c := by
          unfold maxMult
          exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [hc0, hmax_eq]⟩⟩
        have hm_le : maxMult c ≤ n + 1 := by
          unfold maxMult
          exact (Finset.card_le_univ _).trans (by simp)
        -- Helper: for any child `d` with `(maxExp d, maxMult d) <lex (maxExp c, maxMult c)`,
        -- produce an entire `Q_d` with `denomProd (erase top) * cubeInt d = Q_d * cubeInt 0`.
        have child_ih : ∀ d : Fin (n + 1) → ℕ,
            (maxExp d < maxExp c ∨ (maxExp d = maxExp c ∧ maxMult d < maxMult c)) →
            ∃ Qd : ℂ × ℂ × ℂ → ℂ, Differentiable ℂ Qd ∧
              ∀ α β γ : ℂ, 1 < α.re → 1 < β.re → 1 < γ.re →
                denomProd (n + 1) ((denomSet (n + 1) (maxExp c) (maxMult c)).erase
                    (maxExp c - 1, maxMult c - 1)) α β γ * cubeInt (n + 1) d α β γ =
                  Qd (α, β, γ) * cubeInt (n + 1) 0 α β γ := by
          intro d hlex
          have hd_le_K : maxExp d * (n + 1 + 1) + maxMult d ≤ K := by
            have hmd_le : maxMult d ≤ n + 1 := (Finset.card_le_univ _).trans (by simp)
            rcases hlex with hlt | ⟨heq, hmlt⟩
            · rw [hmax_eq] at hlt
              have h1 : maxExp d + 1 ≤ maxExp b := hlt
              have h2 : maxExp d * (n + 2) + maxMult d < maxExp b * (n + 2) + maxMult b := by
                nlinarith
              have hK' : maxExp b * (n + 2) + maxMult b ≤ K + 1 := by simpa [add_assoc] using hK
              have : maxExp d * (n + 2) + maxMult d ≤ K := by omega
              simpa [add_assoc] using this
            · rw [hmax_eq] at heq; rw [hmult_eq] at hmlt
              rw [heq]
              have hK' : maxExp b * (n + 2) + maxMult b ≤ K + 1 := by simpa [add_assoc] using hK
              have : maxExp b * (n + 2) + maxMult d ≤ K := by omega
              simpa [add_assoc] using this
          obtain ⟨Qd0, hQd0_diff, hQd0_eq⟩ := ih d hd_le_K
          let S_sub := denomSet (n + 1) (maxExp d) (maxMult d)
          let S_er := (denomSet (n + 1) (maxExp c) (maxMult c)).erase (maxExp c - 1, maxMult c - 1)
          have hsub : S_sub ⊆ S_er := denomSet_subset_erase (by omega) hm_pos hm_le hlex
          refine ⟨fun z => denomProd (n + 1) (S_er \ S_sub) z.1 z.2.1 z.2.2 * Qd0 z,
            (differentiable_denomProd _ _).mul hQd0_diff, fun α β γ hα hβ hγ => ?_⟩
          have hprod : denomProd (n + 1) S_er α β γ =
              denomProd (n + 1) (S_er \ S_sub) α β γ * denomProd (n + 1) S_sub α β γ := by
            unfold denomProd
            exact (Finset.prod_sdiff hsub).symm
          rw [hprod, mul_assoc, hQd0_eq α β γ hα hβ hγ]
          ring
        -- Check that decreasing `c 0` strictly lowers `(maxExp, maxMult)`
        have hlex_drop : ∀ (u0 : ℕ), u0 < c 0 →
            maxExp (Function.update c 0 u0) < maxExp c ∨
              (maxExp (Function.update c 0 u0) = maxExp c ∧
                maxMult (Function.update c 0 u0) < maxMult c) := by
          intro u0 hu0
          have hle : maxExp (Function.update c 0 u0) ≤ maxExp c := by
            refine Finset.sup_le fun i _ => ?_
            by_cases hi : i = 0
            · subst hi; rw [Function.update_self]; rw [hmax_eq, ← hc0]; exact hu0.le
            · rw [Function.update_of_ne hi]; exact Finset.le_sup (Finset.mem_univ i)
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl hlt
          · refine Or.inr ⟨heq, ?_⟩
            unfold maxMult
            rw [heq]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              by_cases h0 : i = 0
              · subst h0; rw [Function.update_self] at hi; omega
              · rwa [Function.update_of_ne h0] at hi
            · intro hEq
              have h0mem : (0 : Fin (n + 1)) ∈ Finset.univ.filter (fun i => c i = maxExp c) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [hc0, hmax_eq]⟩
              rw [← hEq] at h0mem
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self] at h0mem
              omega
        -- Same when updating BOTH `0` to `u0 < c 0` and `j.succ` to `uj < c 0`!
        have hlex_drop2 : ∀ (j : Fin n) (u0 uj : ℕ), u0 < c 0 → uj < c 0 →
            let d := Function.update (Function.update c 0 u0) j.succ uj
            maxExp d < maxExp c ∨ (maxExp d = maxExp c ∧ maxMult d < maxMult c) := by
          intro j u0 uj hu0 huj d
          have hle : maxExp d ≤ maxExp c := by
            refine Finset.sup_le fun i _ => ?_
            by_cases hij : i = j.succ
            · subst hij; simp only [d, Function.update_self]; rw [hmax_eq, ← hc0]; exact huj.le
            · by_cases hi0 : i = 0
              · subst hi0
                simp only [d, Function.update_of_ne (Fin.succ_ne_zero j).symm, Function.update_self]
                rw [hmax_eq, ← hc0]; exact hu0.le
              · simp only [d, Function.update_of_ne hij, Function.update_of_ne hi0]
                exact Finset.le_sup (Finset.mem_univ i)
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl hlt
          · refine Or.inr ⟨heq, ?_⟩
            unfold maxMult
            rw [heq]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              by_cases hij : i = j.succ
              · subst hij; simp only [d, Function.update_self] at hi; omega
              · by_cases hi0 : i = 0
                · subst hi0
                  simp only [d, Function.update_of_ne (Fin.succ_ne_zero j).symm,
                    Function.update_self] at hi
                  omega
                · simpa only [d, Function.update_of_ne hij, Function.update_of_ne hi0] using hi
            · intro hEq
              have h0mem : (0 : Fin (n + 1)) ∈ Finset.univ.filter (fun i => c i = maxExp c) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [hc0, hmax_eq]⟩
              rw [← hEq] at h0mem
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, d,
                Function.update_of_ne (Fin.succ_ne_zero j).symm, Function.update_self] at h0mem
              omega
        -- Obtain entire functions for every child in `cubeInt_ibp_zero c`
        obtain ⟨Q0, hQ0_diff, hQ0_eq⟩ := child_ih (Function.update c 0 (c 0 - 1))
          (hlex_drop (c 0 - 1) (by omega))
        have hchild1 : ∀ j ∈ Finset.univ.filter (fun j : Fin n => c j.succ < c 0),
            ∀ t ∈ Finset.range (c 0 - c j.succ),
              ∃ Q : ℂ × ℂ × ℂ → ℂ, Differentiable ℂ Q ∧
                ∀ α β γ : ℂ, 1 < α.re → 1 < β.re → 1 < γ.re →
                  denomProd (n + 1) ((denomSet (n + 1) (maxExp c) (maxMult c)).erase
                      (maxExp c - 1, maxMult c - 1)) α β γ *
                    cubeInt (n + 1)
                      (Function.update (Function.update c 0 (c 0 - 1 - t)) j.succ (c j.succ + t))
                      α β γ = Q (α, β, γ) * cubeInt (n + 1) 0 α β γ := by
          intro j hj t ht
          have hlt : c j.succ < c 0 := (Finset.mem_filter.mp hj).2
          have ht' : t < c 0 - c j.succ := Finset.mem_range.mp ht
          exact child_ih _ (hlex_drop2 j (c 0 - 1 - t) (c j.succ + t) (by omega) (by omega))
        have hchild2 : ∀ j ∈ Finset.univ.filter (fun j : Fin n => c j.succ < c 0),
            ∀ t ∈ Finset.Ico 1 (c 0 - c j.succ),
              ∃ Q : ℂ × ℂ × ℂ → ℂ, Differentiable ℂ Q ∧
                ∀ α β γ : ℂ, 1 < α.re → 1 < β.re → 1 < γ.re →
                  denomProd (n + 1) ((denomSet (n + 1) (maxExp c) (maxMult c)).erase
                      (maxExp c - 1, maxMult c - 1)) α β γ *
                    cubeInt (n + 1)
                      (Function.update (Function.update c 0 (c 0 - t)) j.succ (c j.succ + t))
                      α β γ = Q (α, β, γ) * cubeInt (n + 1) 0 α β γ := by
          intro j hj t ht
          have hlt : c j.succ < c 0 := (Finset.mem_filter.mp hj).2
          have ht' := Finset.mem_Ico.mp ht
          exact child_ih _ (hlex_drop2 j (c 0 - t) (c j.succ + t) (by omega) (by omega))
        classical
        let Q1 : Fin n → ℕ → ℂ × ℂ × ℂ → ℂ := fun j t =>
          if h : j ∈ Finset.univ.filter (fun j : Fin n => c j.succ < c 0) ∧
              t ∈ Finset.range (c 0 - c j.succ) then
            (hchild1 j h.1 t h.2).choose
          else fun _ => 0
        let Q2 : Fin n → ℕ → ℂ × ℂ × ℂ → ℂ := fun j t =>
          if h : j ∈ Finset.univ.filter (fun j : Fin n => c j.succ < c 0) ∧
              t ∈ Finset.Ico 1 (c 0 - c j.succ) then
            (hchild2 j h.1 t h.2).choose
          else fun _ => 0
        let Qtot : ℂ × ℂ × ℂ → ℂ := fun z =>
          (z.1 + (c 0 : ℂ)) * Q0 z +
            z.2.2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n => c j.succ < c 0),
              ((∑ t ∈ Finset.range (c 0 - c j.succ), Q1 j t z) -
                (∑ t ∈ Finset.Ico 1 (c 0 - c j.succ), Q2 j t z))
        have hQtot_diff : Differentiable ℂ Qtot := by
          refine ((differentiable_fst.add (differentiable_const _)).mul hQ0_diff).add ?_
          refine (differentiable_snd.comp differentiable_snd).mul ?_
          refine Differentiable.fun_sum fun j hj => Differentiable.sub ?_ ?_
          · refine Differentiable.fun_sum fun t ht => ?_
            have hcond : j ∈ Finset.univ.filter (fun j : Fin n => c j.succ < c 0) ∧
                t ∈ Finset.range (c 0 - c j.succ) := ⟨hj, ht⟩
            have hEq : Q1 j t = (hchild1 j hj t ht).choose := by simp only [Q1, dif_pos hcond]
            rw [hEq]; exact (hchild1 j hj t ht).choose_spec.1
          · refine Differentiable.fun_sum fun t ht => ?_
            have hcond : j ∈ Finset.univ.filter (fun j : Fin n => c j.succ < c 0) ∧
                t ∈ Finset.Ico 1 (c 0 - c j.succ) := ⟨hj, ht⟩
            have hEq : Q2 j t = (hchild2 j hj t ht).choose := by simp only [Q2, dif_pos hcond]
            rw [hEq]; exact (hchild2 j hj t ht).choose_spec.1
        refine ⟨Qtot, hQtot_diff, fun α β γ hα hβ hγ => ?_⟩
        rw [← hmax_eq, ← hmult_eq, ← cubeInt_comp_perm σ b]
        change denomProd (n + 1) (denomSet (n + 1) (maxExp c) (maxMult c)) α β γ *
            cubeInt (n + 1) c α β γ = Qtot (α, β, γ) * cubeInt (n + 1) 0 α β γ
        -- Peel off the top factor `(maxExp c - 1, maxMult c - 1)` from `denomProd`
        have htop_mem : (maxExp c - 1, maxMult c - 1) ∈ denomSet (n + 1) (maxExp c) (maxMult c) :=
          mem_denomSet_top (by omega) hm_pos hm_le
        have hpeel : denomProd (n + 1) (denomSet (n + 1) (maxExp c) (maxMult c)) α β γ =
            denomProd (n + 1) ((denomSet (n + 1) (maxExp c) (maxMult c)).erase
                (maxExp c - 1, maxMult c - 1)) α β γ *
              (α + β + ((c 0 : ℂ) + 1) + ((2 * (n + 1) - maxMult c - 1 : ℕ) : ℂ) * γ) := by
          unfold denomProd
          rw [mul_comm, ← Finset.mul_prod_erase _ _ htop_mem]
          congr 1
          unfold denomFactor
          have he1 : maxExp c - 1 + 2 = c 0 + 1 := by omega
          have he2 : 2 * (n + 1) - (maxMult c - 1) - 2 = 2 * (n + 1) - maxMult c - 1 := by omega
          rw [he1, he2]; push_cast; ring
        have hibp := cubeInt_ibp_zero c (by omega)
          (fun i => by rw [hc0, ← hmax_eq]; exact Finset.le_sup (Finset.mem_univ i)) hα hβ hγ
        have hm_c : (Finset.univ.filter fun i : Fin (n + 1) => c i = c 0).card = maxMult c := by
          unfold maxMult; rw [hc0, hmax_eq]
        dsimp only at hibp
        rw [hm_c] at hibp
        rw [hpeel, mul_assoc, hibp]
        set D := denomProd (n + 1) ((denomSet (n + 1) (maxExp c) (maxMult c)).erase
            (maxExp c - 1, maxMult c - 1)) α β γ
        rw [mul_add, ← mul_assoc, mul_comm D (α + (c 0 : ℂ)), mul_assoc, hQ0_eq α β γ hα hβ hγ]
        rw [mul_left_comm D γ, Finset.mul_sum]
        have hsum_child :
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => c j.succ < c 0),
              D * ((∑ t ∈ Finset.range (c 0 - c j.succ),
                  cubeInt (n + 1)
                    (Function.update (Function.update c 0 (c 0 - 1 - t)) j.succ (c j.succ + t))
                    α β γ) -
                (∑ t ∈ Finset.Ico 1 (c 0 - c j.succ),
                  cubeInt (n + 1)
                    (Function.update (Function.update c 0 (c 0 - t)) j.succ (c j.succ + t))
                    α β γ))) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => c j.succ < c 0),
              ((∑ t ∈ Finset.range (c 0 - c j.succ), Q1 j t (α, β, γ)) -
                (∑ t ∈ Finset.Ico 1 (c 0 - c j.succ), Q2 j t (α, β, γ)))) *
              cubeInt (n + 1) 0 α β γ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, sub_mul, Finset.sum_mul, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun t ht => ?_
            have hcond : j ∈ Finset.univ.filter (fun j : Fin n => c j.succ < c 0) ∧
                t ∈ Finset.range (c 0 - c j.succ) := ⟨hj, ht⟩
            have hEq : Q1 j t = (hchild1 j hj t ht).choose := by simp only [Q1, dif_pos hcond]
            rw [hEq]
            exact (hchild1 j hj t ht).choose_spec.2 α β γ hα hβ hγ
          · refine Finset.sum_congr rfl fun t ht => ?_
            have hcond : j ∈ Finset.univ.filter (fun j : Fin n => c j.succ < c 0) ∧
                t ∈ Finset.Ico 1 (c 0 - c j.succ) := ⟨hj, ht⟩
            have hEq : Q2 j t = (hchild2 j hj t ht).choose := by simp only [Q2, dif_pos hcond]
            rw [hEq]
            exact (hchild2 j hj t ht).choose_spec.2 α β γ hα hβ hγ
        rw [hsum_child]
        dsimp only [Qtot]
        ring

/-- Full rectangular Pochhammer denominator `∏_{j < N} ∏_{r < M} (α + β + 2 + r + (N - 1 + j) * γ)`. -/
def rectDenom (N M : ℕ) (α β γ : ℂ) : ℂ :=
  denomProd N (Finset.range M ×ˢ Finset.range N) α β γ

/-- For every symmetric polynomial `p : MvPolynomial (Fin N) ℂ`, there exist `M : ℕ` and an entire
function `Q : ℂ × ℂ × ℂ → ℂ` such that for `Re α, Re β, Re γ > 1`,
`rectDenom N M α β γ * (N! * selbergLike N p α β γ) = Q (α, β, γ) * cubeInt N 0 α β γ`. -/
lemma exists_entire_rectDenom_mul_selbergLike {N : ℕ} (p : MvPolynomial (Fin N) ℂ)
    (hp : p.IsSymmetric) :
    ∃ (M : ℕ) (Q : ℂ × ℂ × ℂ → ℂ), Differentiable ℂ Q ∧
      ∀ α β γ : ℂ, 1 < α.re → 1 < β.re → 1 < γ.re →
        rectDenom N M α β γ * ((N.factorial : ℂ) * OMA.S_mo_423992.selbergLike N p α β γ) =
          Q (α, β, γ) * cubeInt N 0 α β γ := by
  let M : ℕ := p.support.sup fun d => maxExp (fun i : Fin N => d i)
  have hterm : ∀ d ∈ p.support,
      ∃ Qd : ℂ × ℂ × ℂ → ℂ, Differentiable ℂ Qd ∧
        ∀ α β γ : ℂ, 1 < α.re → 1 < β.re → 1 < γ.re →
          rectDenom N M α β γ * cubeInt N (fun i => d i) α β γ =
            Qd (α, β, γ) * cubeInt N 0 α β γ := by
    intro d hd
    obtain ⟨Q0, hQ0_diff, hQ0_eq⟩ := exists_entire_denomSet_mul_cubeInt (fun i : Fin N => d i)
    let S_sub := denomSet N (maxExp (fun i : Fin N => d i)) (maxMult (fun i : Fin N => d i))
    let S_all := Finset.range M ×ˢ Finset.range N
    have hsub : S_sub ⊆ S_all := denomSet_subset_rect (Finset.le_sup (f := fun d => maxExp (fun i => d i)) hd)
    refine ⟨fun z => denomProd N (S_all \ S_sub) z.1 z.2.1 z.2.2 * Q0 z,
      (differentiable_denomProd _ _).mul hQ0_diff, fun α β γ hα hβ hγ => ?_⟩
    have hprod : rectDenom N M α β γ =
        denomProd N (S_all \ S_sub) α β γ * denomProd N S_sub α β γ := by
      unfold rectDenom denomProd
      exact (Finset.prod_sdiff hsub).symm
    rw [hprod, mul_assoc, hQ0_eq α β γ hα hβ hγ]
    ring
  classical
  let Qd : (Fin N →₀ ℕ) → ℂ × ℂ × ℂ → ℂ := fun d =>
    if h : d ∈ p.support then (hterm d h).choose else fun _ => 0
  refine ⟨M, fun z => ∑ d ∈ p.support, p.coeff d * Qd d z, ?_, fun α β γ hα hβ hγ => ?_⟩
  · refine Differentiable.fun_sum fun d hd => (differentiable_const _).mul ?_
    have hEq : Qd d = (hterm d hd).choose := by simp only [Qd, dif_pos hd]
    rw [hEq]; exact (hterm d hd).choose_spec.1
  · rw [← integral_unitCube_symm_eq_factorial_mul_selbergLike p hp (by linarith) (by linarith) (by linarith)]
    have hexp : (∫ x in unitCube N, MvPolynomial.eval (fun i => (x i : ℂ)) p * cubeWeight N α β γ x) =
        ∑ d ∈ p.support, p.coeff d * cubeInt N (fun i => d i) α β γ := by
      have hfn : (fun x : Fin N → ℝ =>
          MvPolynomial.eval (fun i => (x i : ℂ)) p * cubeWeight N α β γ x) =
        fun x => ∑ d ∈ p.support, p.coeff d *
          ((∏ i : Fin N, (x i : ℂ) ^ (d i)) * cubeWeight N α β γ x) := by
        ext x
        simp only [MvPolynomial.eval_eq', Finset.sum_mul, mul_assoc]
      rw [hfn, integral_finsetSum _ (fun d _ =>
        (integrableOn_monomial_cubeWeight (fun i => d i) (by linarith) (by linarith) (by linarith)).const_mul _)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [integral_const_mul]; rfl
    rw [hexp, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hEq : Qd d = (hterm d hd).choose := by simp only [Qd, dif_pos hd]
    rw [hEq, ← mul_assoc, mul_comm (rectDenom N M α β γ) (p.coeff d), mul_assoc,
      (hterm d hd).choose_spec.2 α β γ hα hβ hγ, mul_assoc]

/-- Aomoto's `α ↦ α + 1` shift law for `cubeInt N 0`, proved directly by specializing
`cubeInt_ibp_zero` to the `0-1` indicator exponent tuples `1^m 0^{N-m}`. -/
lemma cubeInt_alpha_add_one (N : ℕ) {α β γ : ℂ}
    (hα : 1 < α.re) (hβ : 1 < β.re) (hγ : 1 < γ.re) :
    (∏ j ∈ Finset.range N, (α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ)) *
        cubeInt N 0 (α + 1) β γ =
      (∏ j ∈ Finset.range N, (α + 1 + (j : ℂ) * γ)) * cubeInt N 0 α β γ := by
  cases N with
  | zero => simp [cubeInt, cubeWeight]
  | succ n =>
    -- Indicator exponent tuple `ind m` has `m` ones at `0..m-1` and zeros elsewhere.
    let ind : ℕ → Fin (n + 1) → ℕ := fun m i => if i.val < m then 1 else 0
    have hstep : ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 →
        (α + β + 2 + ((2 * (n + 1) - m - 1 : ℕ) : ℂ) * γ) * cubeInt (n + 1) (ind m) α β γ =
          (α + 1 + ((n + 1 - m : ℕ) : ℂ) * γ) * cubeInt (n + 1) (ind (m - 1)) α β γ := by
      intro m hm1 hmn
      have h0 : ind m 0 = 1 := by
        dsimp only [ind]
        exact if_pos (by simp only [Fin.val_zero]; omega)
      have ha0 : 1 ≤ ind m 0 := by rw [h0]
      have hmax : ∀ i : Fin (n + 1), ind m i ≤ ind m 0 := by
        intro i; rw [h0]; dsimp only [ind]; split_ifs <;> omega
      have hibp := cubeInt_ibp_zero (ind m) ha0 hmax hα hβ hγ
      dsimp only at hibp
      have hm_card : (Finset.univ.filter fun i : Fin (n + 1) => ind m i = ind m 0).card = m := by
        rw [h0]
        have hEq : (Finset.univ.filter fun i : Fin (n + 1) => ind m i = 1) =
            Finset.univ.filter fun i : Fin (n + 1) => i.val < m := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ind]; split_ifs <;> simp [*]
        rw [hEq]
        have hbij : (Finset.univ.filter fun i : Fin (n + 1) => i.val < m).card = (Finset.range m).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro k hk
            have hk' : k < m := Finset.mem_range.mp hk
            exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      -- `Function.update (ind m) 0 0` is a permutation of `ind (m - 1)`!
      have hupd_perm : ∀ i₀ : Fin (n + 1), i₀.val < m →
          cubeInt (n + 1) (Function.update (ind m) i₀ 0) α β γ =
            cubeInt (n + 1) (ind (m - 1)) α β γ := by
        intro i₀ hi₀
        let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀ ⟨m - 1, by omega⟩
        rw [← cubeInt_comp_perm τ (ind (m - 1))]
        congr 1
        ext i
        by_cases h1 : i = i₀
        · subst h1
          simp [τ, ind]
        · by_cases h2 : i = ⟨m - 1, by omega⟩
          · subst h2
            rw [Function.update_of_ne h1]
            simp only [Function.comp_apply, τ, Equiv.swap_apply_right, ind]
            have : i₀.val ≠ m - 1 := fun h => h1 (Fin.ext h.symm)
            have : i₀.val < m - 1 := by omega
            have : m - 1 < m := by omega
            simp [*]
          · rw [Function.update_of_ne h1]
            simp only [Function.comp_apply, τ, Equiv.swap_apply_of_ne_of_ne h1 h2, ind]
            have hne : i.val ≠ m - 1 := fun h => h2 (Fin.ext h)
            by_cases hlt : i.val < m
            · have : i.val < m - 1 := by omega
              simp [hlt, this]
            · have : ¬ i.val < m - 1 := by omega
              simp [hlt, this]
      have hfilt_lt : (Finset.univ.filter fun j : Fin n => ind m j.succ < ind m 0).card = n + 1 - m := by
        rw [h0]
        have hEq : (Finset.univ.filter fun j : Fin n => ind m j.succ < 1) =
            Finset.univ.filter fun j : Fin n => ¬ (j.succ : ℕ) < m := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ind]
          by_cases h : j.succ.val < m
          · rw [if_pos h]; exact ⟨fun h1 => absurd h1 (by omega), fun h2 => absurd h h2⟩
          · rw [if_neg h]; exact ⟨fun _ => h, fun _ => Nat.zero_lt_one⟩
        rw [hEq]
        have hbij : (Finset.univ.filter fun j : Fin n => ¬ j.succ.val < m).card =
            (Finset.Ico (m - 1) n).card := by
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj
            have hj' := (Finset.mem_filter.mp hj).2
            simp only [Fin.val_succ] at hj'
            exact Finset.mem_Ico.mpr ⟨by omega, j.isLt⟩
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro k hk
            rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
            refine ⟨⟨k, hk2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            simp only [Fin.val_succ]; omega
        rw [hbij, Nat.card_Ico]; omega
      rw [hm_card, h0] at hibp
      have h1_sub : (1 : ℕ) - 1 = 0 := rfl
      have h0ltm : (0 : Fin (n + 1)).val < m := by simp only [Fin.val_zero]; omega
      rw [h1_sub, hupd_perm 0 h0ltm] at hibp
      have hsum_j :
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => ind m j.succ < 1),
            ((∑ t ∈ Finset.range (1 - ind m j.succ),
                cubeInt (n + 1)
                  (Function.update (Function.update (ind m) 0 (0 - t)) j.succ (ind m j.succ + t))
                  α β γ) -
              (∑ t ∈ Finset.Ico 1 (1 - ind m j.succ),
                cubeInt (n + 1)
                  (Function.update (Function.update (ind m) 0 (1 - t)) j.succ (ind m j.succ + t))
                  α β γ))) =
          ((n + 1 - m : ℕ) : ℂ) * cubeInt (n + 1) (ind (m - 1)) α β γ := by
        have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin n => ind m j.succ < 1),
            ((∑ t ∈ Finset.range (1 - ind m j.succ),
                cubeInt (n + 1)
                  (Function.update (Function.update (ind m) 0 (0 - t)) j.succ (ind m j.succ + t))
                  α β γ) -
              (∑ t ∈ Finset.Ico 1 (1 - ind m j.succ),
                cubeInt (n + 1)
                  (Function.update (Function.update (ind m) 0 (1 - t)) j.succ (ind m j.succ + t))
                  α β γ)) =
            cubeInt (n + 1) (ind (m - 1)) α β γ := by
          intro j hj
          have hj0 : ind m j.succ = 0 := by
            have := (Finset.mem_filter.mp hj).2; omega
          rw [hj0]
          simp only [Nat.sub_zero, Finset.sum_range_one, zero_add, Finset.Ico_self,
            Finset.sum_empty, sub_zero]
          have hEq_fn : Function.update (Function.update (ind m) 0 0) j.succ 0 =
              Function.update (ind m) 0 0 := by
            ext i
            by_cases hi : i = j.succ
            · subst hi; rw [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero j), hj0]
            · rw [Function.update_of_ne hi]
          rw [hEq_fn, hupd_perm 0 h0ltm]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        congr 1
        exact_mod_cast (by simpa [h0] using hfilt_lt)
      rw [hsum_j] at hibp
      convert hibp using 1 <;> push_cast <;> ring
    -- Multiply `hstep m` over `m = 1, ..., n + 1` by induction on `k ≤ n + 1`!
    have hind : ∀ k : ℕ, k ≤ n + 1 →
        (∏ r ∈ Finset.range k, (α + β + 2 + ((2 * (n + 1) - (r + 1) - 1 : ℕ) : ℂ) * γ)) *
            cubeInt (n + 1) (ind k) α β γ =
          (∏ r ∈ Finset.range k, (α + 1 + ((n + 1 - (r + 1) : ℕ) : ℂ) * γ)) *
            cubeInt (n + 1) (ind 0) α β γ := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc,
          hstep (k + 1) (by omega) hk]
        have hk0 : k + 1 - 1 = k := by omega
        rw [hk0]
        calc
          (∏ r ∈ Finset.range k, (α + β + 2 + ((2 * (n + 1) - (r + 1) - 1 : ℕ) : ℂ) * γ)) *
              ((α + 1 + ((n + 1 - (k + 1) : ℕ) : ℂ) * γ) * cubeInt (n + 1) (ind k) α β γ)
              = (α + 1 + ((n + 1 - (k + 1) : ℕ) : ℂ) * γ) *
                  ((∏ r ∈ Finset.range k, (α + β + 2 + ((2 * (n + 1) - (r + 1) - 1 : ℕ) : ℂ) * γ)) *
                    cubeInt (n + 1) (ind k) α β γ) := by ring
          _ = (α + 1 + ((n + 1 - (k + 1) : ℕ) : ℂ) * γ) *
                ((∏ r ∈ Finset.range k, (α + 1 + ((n + 1 - (r + 1) : ℕ) : ℂ) * γ)) *
                  cubeInt (n + 1) (ind 0) α β γ) := by rw [ih (by omega)]
          _ = _ := by ring
    have hfull := hind (n + 1) le_rfl
    have hind0 : ind 0 = 0 := by ext i; simp [ind]
    have hindN : cubeInt (n + 1) (ind (n + 1)) α β γ = cubeInt (n + 1) 0 (α + 1) β γ := by
      unfold cubeInt
      refine setIntegral_congr_fun (measurableSet_unitCube (n + 1)) fun x hx => ?_
      have h1 : (∏ i : Fin (n + 1), (x i : ℂ) ^ (ind (n + 1) i)) = ∏ i : Fin (n + 1), (x i : ℂ) :=
        Finset.prod_congr rfl fun i _ => by simp [ind, i.isLt]
      have h0' : (∏ i : Fin (n + 1), (x i : ℂ) ^ ((0 : Fin (n + 1) → ℕ) i)) = 1 := by simp
      rw [h1, h0', one_mul]
      unfold cubeWeight
      rw [← mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have hxi : (x i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hx i (Set.mem_univ i)).1.ne'
      rw [Complex.cpow_add _ _ hxi, Complex.cpow_one]; ring
    rw [hind0, hindN] at hfull
    have hrev1 : (∏ r ∈ Finset.range (n + 1),
        (α + β + 2 + ((2 * (n + 1) - (r + 1) - 1 : ℕ) : ℂ) * γ)) =
        ∏ j ∈ Finset.range (n + 1), (α + β + 2 + ((n + 1 - 1 + j : ℕ) : ℂ) * γ) := by
      refine Finset.prod_bij (fun r _ => n - r) ?_ ?_ ?_ ?_
      · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
      · intro r₁ hr₁ r₂ hr₂ h
        have h1 := Finset.mem_range.mp hr₁; have h2 := Finset.mem_range.mp hr₂; omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        have hr' := Finset.mem_range.mp hr
        have heq : 2 * (n + 1) - (r + 1) - 1 = n + 1 - 1 + (n - r) := by omega
        rw [heq]
    have hrev2 : (∏ r ∈ Finset.range (n + 1),
        (α + 1 + ((n + 1 - (r + 1) : ℕ) : ℂ) * γ)) =
        ∏ j ∈ Finset.range (n + 1), (α + 1 + (j : ℂ) * γ) := by
      refine Finset.prod_bij (fun r _ => n - r) ?_ ?_ ?_ ?_
      · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
      · intro r₁ hr₁ r₂ hr₂ h
        have h1 := Finset.mem_range.mp hr₁; have h2 := Finset.mem_range.mp hr₂; omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        have hr' := Finset.mem_range.mp hr
        have heq : n + 1 - (r + 1) = n - r := by omega
        rw [heq]
    rwa [hrev1, hrev2] at hfull

/-- Symmetry `x_i ↦ 1 - x_i` on `unitCube N` exchanges `α` and `β`. -/
lemma cubeInt_zero_symm (N : ℕ) (α β γ : ℂ) :
    cubeInt N 0 α β γ = cubeInt N 0 β α γ := by
  unfold cubeInt
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
  let e : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ =>
      (Homeomorph.subLeft (1 : ℝ)).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := by
    have h1 : MeasurePreserving (fun (a : Fin N → ℝ) (i : Fin N) => 1 - a i)
        (Measure.pi fun _ : Fin N => (volume : Measure ℝ))
        (Measure.pi fun _ : Fin N => (volume : Measure ℝ)) :=
      MeasureTheory.measurePreserving_pi (fun _ : Fin N => (volume : Measure ℝ))
        (fun _ : Fin N => (volume : Measure ℝ))
        (f := fun _ (x : ℝ) => 1 - x)
        (fun _ => Measure.measurePreserving_sub_left volume (1 : ℝ))
    exact h1
  have he_apply : ∀ x : Fin N → ℝ, e x = fun i => 1 - x i := fun _ => rfl
  have himg : e ⁻¹' unitCube N = unitCube N := by
    ext x
    simp only [Set.mem_preimage, he_apply, unitCube, Set.mem_univ_pi, Set.mem_Ioo]
    exact ⟨fun h i => ⟨by linarith [(h i).2], by linarith [(h i).1]⟩,
      fun h i => ⟨by linarith [(h i).2], by linarith [(h i).1]⟩⟩
  have hset := hmp.setIntegral_preimage_emb e.measurableEmbedding (cubeWeight N β α γ) (unitCube N)
  rw [himg] at hset
  rw [← hset]
  refine setIntegral_congr_fun (measurableSet_unitCube N) fun x _ => ?_
  rw [he_apply]
  unfold cubeWeight
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : 1 - (1 - x i) = x i := by ring
    rw [h1, mul_comm]
  · refine Finset.prod_congr rfl fun m _ => Finset.prod_congr rfl fun n _ => ?_
    have hsub : (1 - x n) - (1 - x m) = -(x n - x m) := by ring
    rw [hsub, abs_neg]

/-- Real symmetric Selberg weight on `(0, 1)^N`. -/
noncomputable def cubeWeightReal (N : ℕ) (a b c : ℝ) (x : Fin N → ℝ) : ℝ :=
  (∏ i : Fin N, (x i ^ a * (1 - x i) ^ b)) *
    ∏ m : Fin N, ∏ n ∈ Finset.Ioi m, |x n - x m| ^ (2 * c)

/-- Real Selberg integral over the unit cube `(0, 1)^N`. -/
noncomputable def cubeIntReal (N : ℕ) (a b c : ℝ) : ℝ :=
  ∫ x in unitCube N, cubeWeightReal N a b c x

/-- Complex Selberg product formula (equals `cubeInt N 0 α β γ = N! * S_N[1](α, β, γ)`). -/
noncomputable def selbergRHS (N : ℕ) (α β γ : ℂ) : ℂ :=
  ∏ j ∈ Finset.range N,
    (Complex.Gamma (α + 1 + (j : ℂ) * γ) *
      Complex.Gamma (β + 1 + (j : ℂ) * γ) *
      Complex.Gamma (1 + ((j + 1 : ℕ) : ℂ) * γ)) /
    (Complex.Gamma (α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ) *
      Complex.Gamma (1 + γ))

/-- Real Selberg product formula. -/
noncomputable def selbergRHSReal (N : ℕ) (a b c : ℝ) : ℝ :=
  ∏ j ∈ Finset.range N,
    (Real.Gamma (a + 1 + (j : ℝ) * c) *
      Real.Gamma (b + 1 + (j : ℝ) * c) *
      Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) * c)) /
    (Real.Gamma (a + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c) *
      Real.Gamma (1 + c))

lemma cubeWeightReal_nonneg {N : ℕ} {a b c : ℝ} {x : Fin N → ℝ} (hx : x ∈ unitCube N) :
    0 ≤ cubeWeightReal N a b c x := by
  unfold cubeWeightReal
  refine mul_nonneg ?_ ?_
  · refine Finset.prod_nonneg fun i _ => ?_
    have hi := hx i (Set.mem_univ i)
    exact mul_nonneg (Real.rpow_nonneg hi.1.le _) (Real.rpow_nonneg (by linarith [hi.2]) _)
  · refine Finset.prod_nonneg fun m _ => Finset.prod_nonneg fun n _ => ?_
    exact Real.rpow_nonneg (abs_nonneg _) _

lemma cubeWeightReal_le_one {N : ℕ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {x : Fin N → ℝ} (hx : x ∈ unitCube N) :
    cubeWeightReal N a b c x ≤ 1 := by
  unfold cubeWeightReal
  have h1 : ∏ i : Fin N, (x i ^ a * (1 - x i) ^ b) ≤ 1 := by
    refine Finset.prod_le_one (fun i _ => ?_) fun i _ => ?_
    · have hi := hx i (Set.mem_univ i)
      exact mul_nonneg (Real.rpow_nonneg hi.1.le _) (Real.rpow_nonneg (by linarith [hi.2]) _)
    · have hi := hx i (Set.mem_univ i)
      exact mul_le_one₀ (Real.rpow_le_one hi.1.le hi.2.le ha)
        (Real.rpow_nonneg (by linarith [hi.2]) _)
        (Real.rpow_le_one (by linarith [hi.2]) (by linarith [hi.1]) hb)
  have h2 : ∏ m : Fin N, ∏ n ∈ Finset.Ioi m, |x n - x m| ^ (2 * c) ≤ 1 := by
    refine Finset.prod_le_one (fun m _ => Finset.prod_nonneg fun n _ => Real.rpow_nonneg (abs_nonneg _) _)
      fun m _ => Finset.prod_le_one (fun n _ => Real.rpow_nonneg (abs_nonneg _) _) fun n _ => ?_
    have hm := hx m (Set.mem_univ m)
    have hn := hx n (Set.mem_univ n)
    have hdiff : |x n - x m| ≤ 1 := abs_le.mpr ⟨by linarith [hm.1, hm.2, hn.1, hn.2],
      by linarith [hm.1, hm.2, hn.1, hn.2]⟩
    exact Real.rpow_le_one (abs_nonneg _) hdiff (by linarith)
  exact mul_le_one₀ h1
    (Finset.prod_nonneg fun m _ => Finset.prod_nonneg fun n _ => Real.rpow_nonneg (abs_nonneg _) _) h2

lemma measurable_cubeWeightReal (N : ℕ) (a b c : ℝ) :
    Measurable (cubeWeightReal N a b c) := by
  unfold cubeWeightReal
  refine Measurable.mul ?_ ?_
  · refine Finset.measurable_prod _ fun i _ => Measurable.mul ?_ ?_
    · exact (measurable_pi_apply i).pow_const a
    · exact (measurable_const.sub (measurable_pi_apply i)).pow_const b
  · refine Finset.measurable_prod _ fun m _ => Finset.measurable_prod _ fun n _ => ?_
    exact (((measurable_pi_apply n).sub (measurable_pi_apply m)).abs).pow_const (2 * c)

lemma integrableOn_cubeWeightReal {N : ℕ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    IntegrableOn (cubeWeightReal N a b c) (unitCube N) volume := by
  have hfin : volume (unitCube N) < ⊤ := by rw [volume_unitCube]; exact ENNReal.one_lt_top
  refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) hfin.ne)
    (measurable_cubeWeightReal N a b c).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube N)] with x hx
  rw [Real.norm_of_nonneg (cubeWeightReal_nonneg hx)]
  exact cubeWeightReal_le_one ha hb hc hx

lemma ofReal_cubeWeightReal {N : ℕ} {a b c : ℝ} {x : Fin N → ℝ} (hx : x ∈ unitCube N) :
    (cubeWeightReal N a b c x : ℂ) = cubeWeight N (a : ℂ) (b : ℂ) (c : ℂ) x := by
  unfold cubeWeightReal cubeWeight
  rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hi := hx i (Set.mem_univ i)
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hi.1.le, Complex.ofReal_cpow (by linarith [hi.2])]
  · refine Finset.prod_congr rfl fun m _ => ?_
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun n _ => ?_
    have h2c : ((2 * c : ℝ) : ℂ) = 2 * (c : ℂ) := by push_cast; rfl
    rw [Complex.ofReal_cpow (abs_nonneg _), h2c]

lemma ofReal_cubeIntReal (N : ℕ) (a b c : ℝ) :
    (cubeIntReal N a b c : ℂ) = cubeInt N 0 (a : ℂ) (b : ℂ) (c : ℂ) := by
  unfold cubeIntReal cubeInt
  have hof : (∫ x in unitCube N, (cubeWeightReal N a b c x : ℂ)) =
      ((∫ x in unitCube N, cubeWeightReal N a b c x : ℝ) : ℂ) :=
    integral_ofReal
  rw [← hof]
  refine setIntegral_congr_fun (measurableSet_unitCube N) fun x hx => ?_
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
  exact ofReal_cubeWeightReal hx

lemma ofReal_selbergRHSReal (N : ℕ) (a b c : ℝ) :
    (selbergRHSReal N a b c : ℂ) = selbergRHS N (a : ℂ) (b : ℂ) (c : ℂ) := by
  unfold selbergRHSReal selbergRHS
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [← Complex.Gamma_ofReal]
  push_cast
  rfl

lemma cubeWeightReal_pos {N : ℕ} {a b c : ℝ} {x : Fin N → ℝ}
    (hx : x ∈ unitCube N) (hinj : Function.Injective x) :
    0 < cubeWeightReal N a b c x := by
  unfold cubeWeightReal
  refine mul_pos ?_ ?_
  · refine Finset.prod_pos fun i _ => ?_
    have hi := hx i (Set.mem_univ i)
    exact mul_pos (Real.rpow_pos_of_pos hi.1 _) (Real.rpow_pos_of_pos (by linarith [hi.2]) _)
  · refine Finset.prod_pos fun m _ => Finset.prod_pos fun n hn => ?_
    have hne : m ≠ n := (Finset.mem_Ioi.mp hn).ne
    have hdiff : 0 < |x n - x m| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hne (hinj h).symm))
    exact Real.rpow_pos_of_pos hdiff _

lemma cubeIntReal_pos (N : ℕ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 < cubeIntReal N a b c := by
  unfold cubeIntReal
  have hnn : 0 ≤ᵐ[volume.restrict (unitCube N)] cubeWeightReal N a b c := by
    filter_upwards [ae_restrict_mem (measurableSet_unitCube N)] with x hx
    exact cubeWeightReal_nonneg hx
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (integrableOn_cubeWeightReal ha hb hc)]
  have hsub : unitCube N \ {x : Fin N → ℝ | ¬ Function.Injective x} ⊆
      Function.support (cubeWeightReal N a b c) ∩ unitCube N := by
    intro x ⟨hxU, hxinj⟩
    refine ⟨?_, hxU⟩
    rw [Function.mem_support]
    exact (cubeWeightReal_pos hxU (not_not.mp hxinj)).ne'
  have hvol : volume (unitCube N \ {x : Fin N → ℝ | ¬ Function.Injective x}) = 1 := by
    rw [measure_sdiff_null (volume_diag_eq_zero N), volume_unitCube]
  calc
    (0 : ENNReal) < 1 := zero_lt_one
    _ = volume (unitCube N \ {x : Fin N → ℝ | ¬ Function.Injective x}) := hvol.symm
    _ ≤ volume (Function.support (cubeWeightReal N a b c) ∩ unitCube N) := measure_mono hsub

lemma selbergRHSReal_pos (N : ℕ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 < selbergRHSReal N a b c := by
  unfold selbergRHSReal
  refine Finset.prod_pos fun j _ => div_pos ?_ ?_
  · refine mul_pos (mul_pos ?_ ?_) ?_
    · exact Real.Gamma_pos_of_pos (by positivity)
    · exact Real.Gamma_pos_of_pos (by positivity)
    · exact Real.Gamma_pos_of_pos (by positivity)
  · exact mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by linarith))

lemma cubeIntReal_symm (N : ℕ) (a b c : ℝ) :
    cubeIntReal N a b c = cubeIntReal N b a c := by
  apply Complex.ofReal_injective
  rw [ofReal_cubeIntReal, ofReal_cubeIntReal, cubeInt_zero_symm]

lemma selbergRHSReal_symm (N : ℕ) (a b c : ℝ) :
    selbergRHSReal N a b c = selbergRHSReal N b a c := by
  unfold selbergRHSReal
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 : a + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c = b + a + 2 + ((N - 1 + j : ℕ) : ℝ) * c := by ring
  rw [h1, mul_comm (Real.Gamma (a + 1 + (j : ℝ) * c)) (Real.Gamma (b + 1 + (j : ℝ) * c))]

/-- Hölder log-convexity of `a ↦ Real.log (cubeIntReal N a b c)` on `[0, ∞)`. -/
lemma convexOn_log_cubeIntReal (N : ℕ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun a => Real.log (cubeIntReal N a b c)) := by
  refine ⟨convex_Ici 0, fun a₁ ha₁ a₂ ha₂ t₁ t₂ ht₁ ht₂ ht12 => ?_⟩
  simp only [Set.mem_Ici] at ha₁ ha₂
  by_cases h1 : t₁ = 0
  · have h2 : t₂ = 1 := by linarith
    simp [h1, h2]
  by_cases h2 : t₂ = 0
  · have h1' : t₁ = 1 := by linarith
    simp [h2, h1']
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁ (Ne.symm h1)
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂ (Ne.symm h2)
  have ha_comb : 0 ≤ t₁ * a₁ + t₂ * a₂ := by positivity
  let p : ℝ := t₁⁻¹
  let q : ℝ := t₂⁻¹
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, by simp [p, q, ht12]⟩
    have : t₁ < 1 := by linarith
    exact one_lt_inv_iff₀.mpr ⟨ht₁_pos, this⟩
  let f : (Fin N → ℝ) → ℝ := fun x => (cubeWeightReal N a₁ b c x) ^ t₁
  let g : (Fin N → ℝ) → ℝ := fun x => (cubeWeightReal N a₂ b c x) ^ t₂
  have hf_nn : 0 ≤ᵐ[volume.restrict (unitCube N)] f := by
    filter_upwards [ae_restrict_mem (measurableSet_unitCube N)] with x hx
    exact Real.rpow_nonneg (cubeWeightReal_nonneg hx) _
  have hg_nn : 0 ≤ᵐ[volume.restrict (unitCube N)] g := by
    filter_upwards [ae_restrict_mem (measurableSet_unitCube N)] with x hx
    exact Real.rpow_nonneg (cubeWeightReal_nonneg hx) _
  have hfin : volume (unitCube N) < ⊤ := by rw [volume_unitCube]; exact ENNReal.one_lt_top
  have : IsFiniteMeasure (volume.restrict (unitCube N)) := ⟨by simpa using hfin⟩
  have hf_memLp : MemLp f (ENNReal.ofReal p) (volume.restrict (unitCube N)) := by
    refine MemLp.of_bound ((measurable_cubeWeightReal N a₁ b c).pow_const t₁).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitCube N)] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (cubeWeightReal_nonneg hx) _)]
    exact Real.rpow_le_one (cubeWeightReal_nonneg hx) (cubeWeightReal_le_one ha₁ hb hc hx) ht₁
  have hg_memLp : MemLp g (ENNReal.ofReal q) (volume.restrict (unitCube N)) := by
    refine MemLp.of_bound ((measurable_cubeWeightReal N a₂ b c).pow_const t₂).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitCube N)] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (cubeWeightReal_nonneg hx) _)]
    exact Real.rpow_le_one (cubeWeightReal_nonneg hx) (cubeWeightReal_le_one ha₂ hb hc hx) ht₂
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf_nn hg_nn hf_memLp hg_memLp
  have hprod_eq : ∀ x ∈ unitCube N, cubeWeightReal N (t₁ * a₁ + t₂ * a₂) b c x = f x * g x := by
    intro x hx
    dsimp only [f, g]
    unfold cubeWeightReal
    have hnnA1 : 0 ≤ ∏ i : Fin N, (x i ^ a₁ * (1 - x i) ^ b) :=
      Finset.prod_nonneg fun i _ => mul_nonneg
        (Real.rpow_nonneg (hx i (Set.mem_univ i)).1.le _)
        (Real.rpow_nonneg (by linarith [(hx i (Set.mem_univ i)).2]) _)
    have hnnA2 : 0 ≤ ∏ i : Fin N, (x i ^ a₂ * (1 - x i) ^ b) :=
      Finset.prod_nonneg fun i _ => mul_nonneg
        (Real.rpow_nonneg (hx i (Set.mem_univ i)).1.le _)
        (Real.rpow_nonneg (by linarith [(hx i (Set.mem_univ i)).2]) _)
    have hnnB : 0 ≤ ∏ m : Fin N, ∏ n ∈ Finset.Ioi m, |x n - x m| ^ (2 * c) :=
      Finset.prod_nonneg fun m _ => Finset.prod_nonneg fun n _ => Real.rpow_nonneg (abs_nonneg _) _
    rw [Real.mul_rpow hnnA1 hnnB, Real.mul_rpow hnnA2 hnnB]
    have hB : (∏ m : Fin N, ∏ n ∈ Finset.Ioi m, |x n - x m| ^ (2 * c)) ^ t₁ *
        (∏ m : Fin N, ∏ n ∈ Finset.Ioi m, |x n - x m| ^ (2 * c)) ^ t₂ =
        ∏ m : Fin N, ∏ n ∈ Finset.Ioi m, |x n - x m| ^ (2 * c) := by
      by_cases hB0 : (∏ m : Fin N, ∏ n ∈ Finset.Ioi m, |x n - x m| ^ (2 * c)) = 0
      · rw [hB0, Real.zero_rpow ht₁_pos.ne', zero_mul]
      · rw [← Real.rpow_add (lt_of_le_of_ne hnnB (Ne.symm hB0)), ht12, Real.rpow_one]
    have hA : (∏ i : Fin N, (x i ^ a₁ * (1 - x i) ^ b)) ^ t₁ *
        (∏ i : Fin N, (x i ^ a₂ * (1 - x i) ^ b)) ^ t₂ =
        ∏ i : Fin N, (x i ^ (t₁ * a₁ + t₂ * a₂) * (1 - x i) ^ b) := by
      have hrp1 : (∏ i : Fin N, (x i ^ a₁ * (1 - x i) ^ b)) ^ t₁ =
          ∏ i : Fin N, (x i ^ a₁ * (1 - x i) ^ b) ^ t₁ :=
        (Real.finsetProd_rpow Finset.univ (fun i : Fin N => x i ^ a₁ * (1 - x i) ^ b)
          (fun i _ => mul_nonneg (Real.rpow_nonneg (hx i (Set.mem_univ i)).1.le _)
            (Real.rpow_nonneg (by linarith [(hx i (Set.mem_univ i)).2]) _)) t₁).symm
      have hrp2 : (∏ i : Fin N, (x i ^ a₂ * (1 - x i) ^ b)) ^ t₂ =
          ∏ i : Fin N, (x i ^ a₂ * (1 - x i) ^ b) ^ t₂ :=
        (Real.finsetProd_rpow Finset.univ (fun i : Fin N => x i ^ a₂ * (1 - x i) ^ b)
          (fun i _ => mul_nonneg (Real.rpow_nonneg (hx i (Set.mem_univ i)).1.le _)
            (Real.rpow_nonneg (by linarith [(hx i (Set.mem_univ i)).2]) _)) t₂).symm
      rw [hrp1, hrp2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi := hx i (Set.mem_univ i)
      have h1x : 0 < 1 - x i := by linarith [hi.2]
      rw [Real.mul_rpow (Real.rpow_nonneg hi.1.le _) (Real.rpow_nonneg h1x.le _),
        Real.mul_rpow (Real.rpow_nonneg hi.1.le _) (Real.rpow_nonneg h1x.le _),
        ← Real.rpow_mul hi.1.le, ← Real.rpow_mul hi.1.le,
        ← Real.rpow_mul h1x.le, ← Real.rpow_mul h1x.le]
      calc
        x i ^ (a₁ * t₁) * (1 - x i) ^ (b * t₁) * (x i ^ (a₂ * t₂) * (1 - x i) ^ (b * t₂))
            = (x i ^ (a₁ * t₁) * x i ^ (a₂ * t₂)) * ((1 - x i) ^ (b * t₁) * (1 - x i) ^ (b * t₂)) := by ring
        _ = x i ^ (a₁ * t₁ + a₂ * t₂) * (1 - x i) ^ (b * t₁ + b * t₂) := by
              rw [← Real.rpow_add hi.1, ← Real.rpow_add h1x]
        _ = x i ^ (t₁ * a₁ + t₂ * a₂) * (1 - x i) ^ b := by
              congr 1
              · congr 1; ring
              · have : b * t₁ + b * t₂ = b := by nlinarith
                rw [this]
    calc
      (∏ i : Fin N, (x i ^ (t₁ * a₁ + t₂ * a₂) * (1 - x i) ^ b)) *
          ∏ m : Fin N, ∏ n ∈ Finset.Ioi m, |x n - x m| ^ (2 * c)
          = ((∏ i : Fin N, (x i ^ a₁ * (1 - x i) ^ b)) ^ t₁ *
              (∏ i : Fin N, (x i ^ a₂ * (1 - x i) ^ b)) ^ t₂) *
            ((∏ m : Fin N, ∏ n ∈ Finset.Ioi m, |x n - x m| ^ (2 * c)) ^ t₁ *
              (∏ m : Fin N, ∏ n ∈ Finset.Ioi m, |x n - x m| ^ (2 * c)) ^ t₂) := by rw [hA, hB]
      _ = _ := by ring
  have hfp : ∀ x ∈ unitCube N, f x ^ p = cubeWeightReal N a₁ b c x := by
    intro x hx
    dsimp only [f, p]
    rw [← Real.rpow_mul (cubeWeightReal_nonneg hx), mul_inv_cancel₀ ht₁_pos.ne', Real.rpow_one]
  have hgq : ∀ x ∈ unitCube N, g x ^ q = cubeWeightReal N a₂ b c x := by
    intro x hx
    dsimp only [g, q]
    rw [← Real.rpow_mul (cubeWeightReal_nonneg hx), mul_inv_cancel₀ ht₂_pos.ne', Real.rpow_one]
  have hLHS : cubeIntReal N (t₁ * a₁ + t₂ * a₂) b c = ∫ x in unitCube N, f x * g x :=
    setIntegral_congr_fun (measurableSet_unitCube N) hprod_eq
  have hI1 : (∫ x in unitCube N, f x ^ p) = cubeIntReal N a₁ b c :=
    setIntegral_congr_fun (measurableSet_unitCube N) hfp
  have hI2 : (∫ x in unitCube N, g x ^ q) = cubeIntReal N a₂ b c :=
    setIntegral_congr_fun (measurableSet_unitCube N) hgq
  have hle : cubeIntReal N (t₁ * a₁ + t₂ * a₂) b c ≤
      cubeIntReal N a₁ b c ^ t₁ * cubeIntReal N a₂ b c ^ t₂ := by
    rw [hLHS]
    calc
      ∫ x in unitCube N, f x * g x
          ≤ (∫ x in unitCube N, f x ^ p) ^ (1 / p) * (∫ x in unitCube N, g x ^ q) ^ (1 / q) := hholder
      _ = cubeIntReal N a₁ b c ^ t₁ * cubeIntReal N a₂ b c ^ t₂ := by
            rw [hI1, hI2]
            simp [p, q]
  have hposC := cubeIntReal_pos N (t₁ * a₁ + t₂ * a₂) b c ha_comb hb hc
  have hpos1 := cubeIntReal_pos N a₁ b c ha₁ hb hc
  have hpos2 := cubeIntReal_pos N a₂ b c ha₂ hb hc
  calc
    Real.log (cubeIntReal N (t₁ • a₁ + t₂ • a₂) b c)
        = Real.log (cubeIntReal N (t₁ * a₁ + t₂ * a₂) b c) := by simp [smul_eq_mul]
    _ ≤ Real.log (cubeIntReal N a₁ b c ^ t₁ * cubeIntReal N a₂ b c ^ t₂) :=
          Real.log_le_log hposC hle
    _ = Real.log (cubeIntReal N a₁ b c ^ t₁) + Real.log (cubeIntReal N a₂ b c ^ t₂) :=
          Real.log_mul (Real.rpow_pos_of_pos hpos1 _).ne' (Real.rpow_pos_of_pos hpos2 _).ne'
    _ = t₁ • Real.log (cubeIntReal N a₁ b c) + t₂ • Real.log (cubeIntReal N a₂ b c) := by
          rw [Real.log_rpow hpos1, Real.log_rpow hpos2]; simp [smul_eq_mul]

/-- Real Aomoto `a ↦ a + 1` shift law for `cubeIntReal`. -/
lemma cubeIntReal_alpha_add_one (N : ℕ) {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    (∏ j ∈ Finset.range N, (a + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)) *
        cubeIntReal N (a + 1) b c =
      (∏ j ∈ Finset.range N, (a + 1 + (j : ℝ) * c)) * cubeIntReal N a b c := by
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_cubeIntReal, ofReal_cubeIntReal]
  have h := cubeInt_alpha_add_one N (α := (a : ℂ)) (β := (b : ℂ)) (γ := (c : ℂ))
    (by simpa using ha) (by simpa using hb) (by simpa using hc)
  simpa using h

/-- `a ↦ a + 1` shift law for `selbergRHSReal`. -/
lemma selbergRHSReal_alpha_add_one (N : ℕ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∏ j ∈ Finset.range N, (a + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)) *
        selbergRHSReal N (a + 1) b c =
      (∏ j ∈ Finset.range N, (a + 1 + (j : ℝ) * c)) * selbergRHSReal N a b c := by
  unfold selbergRHSReal
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 : a + 1 + 1 + (j : ℝ) * c = (a + 1 + (j : ℝ) * c) + 1 := by ring
  have h2 : a + 1 + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c =
      (a + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c) + 1 := by ring
  have hp1 : 0 < a + 1 + (j : ℝ) * c := by positivity
  have hp2 : 0 < a + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c := by positivity
  have hg2 : Real.Gamma (a + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c) ≠ 0 :=
    (Real.Gamma_pos_of_pos hp2).ne'
  have hgc : Real.Gamma (1 + c) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [h1, h2, Real.Gamma_add_one hp1.ne', Real.Gamma_add_one hp2.ne']
  field_simp [hp2.ne', hg2, hgc]

/-- `a ↦ a + 1` periodicity of the real Selberg ratio for `1 < a, 1 < b, 1 < c`. -/
lemma ratio_alpha_add_one (N : ℕ) {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    cubeIntReal N (a + 1) b c / selbergRHSReal N (a + 1) b c =
      cubeIntReal N a b c / selbergRHSReal N a b c := by
  have h1 := cubeIntReal_alpha_add_one N ha hb hc
  have h2 := selbergRHSReal_alpha_add_one N a b c (by linarith) (by linarith) (by linarith)
  have hP_pos : 0 < ∏ j ∈ Finset.range N, (a + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c) :=
    Finset.prod_pos fun j _ => by positivity
  have hs1 := (selbergRHSReal_pos N (a + 1) b c (by linarith) (by linarith) (by linarith)).ne'
  have hs0 := (selbergRHSReal_pos N a b c (by linarith) (by linarith) (by linarith)).ne'
  rw [div_eq_div_iff hs1 hs0]
  have hmul : (∏ j ∈ Finset.range N, (a + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)) *
      (cubeIntReal N (a + 1) b c * selbergRHSReal N a b c) =
      (∏ j ∈ Finset.range N, (a + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)) *
      (cubeIntReal N a b c * selbergRHSReal N (a + 1) b c) := by
    calc
      (∏ j ∈ Finset.range N, (a + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)) *
          (cubeIntReal N (a + 1) b c * selbergRHSReal N a b c)
          = ((∏ j ∈ Finset.range N, (a + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)) *
              cubeIntReal N (a + 1) b c) * selbergRHSReal N a b c := by ring
      _ = (∏ j ∈ Finset.range N, (a + 1 + (j : ℝ) * c)) * cubeIntReal N a b c *
            selbergRHSReal N a b c := by rw [h1]
      _ = cubeIntReal N a b c *
            ((∏ j ∈ Finset.range N, (a + 1 + (j : ℝ) * c)) * selbergRHSReal N a b c) := by ring
      _ = cubeIntReal N a b c *
            ((∏ j ∈ Finset.range N, (a + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)) *
              selbergRHSReal N (a + 1) b c) := by rw [← h2]
      _ = _ := by ring
  exact mul_left_cancel₀ hP_pos.ne' hmul

lemma ratio_alpha_add_nat (N : ℕ) {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (k : ℕ) :
    cubeIntReal N (a + (k : ℝ)) b c / selbergRHSReal N (a + (k : ℝ)) b c =
      cubeIntReal N a b c / selbergRHSReal N a b c := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [← add_assoc, ratio_alpha_add_one N (by linarith [Nat.cast_nonneg (α := ℝ) k]) hb hc, ih]

/-- Helper: `log ((n + u) / (n + v)) → 0` as `n → ∞`. -/
private lemma tendsto_log_add_div_add (u v : ℝ) :
    Tendsto (fun n : ℕ => Real.log (((n : ℝ) + u) / ((n : ℝ) + v))) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun n : ℕ => 1 + u * ((n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul u)
  have hden : Tendsto (fun n : ℕ => 1 + v * ((n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul v)
  have hdiv : Tendsto (fun n : ℕ => (1 + u * ((n : ℝ))⁻¹) / (1 + v * ((n : ℝ))⁻¹)) atTop (𝓝 1) := by
    simpa [Pi.div_def] using hnum.div hden one_ne_zero
  have hlog : Tendsto (fun n : ℕ => Real.log ((1 + u * ((n : ℝ))⁻¹) / (1 + v * ((n : ℝ))⁻¹)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have heq : (1 + u * ((n : ℝ))⁻¹) / (1 + v * ((n : ℝ))⁻¹) = ((n : ℝ) + u) / ((n : ℝ) + v) := by
    field_simp [hnpos.ne']
  rw [heq]

/-- Slope sandwich for `log ∘ Real.Gamma`: for `1 < x` and `0 < δ < 1`,
`δ * log (x - 1) ≤ log Γ(x + δ) - log Γ(x) ≤ δ * log x`. -/
private lemma log_Gamma_diff_bounds {x δ : ℝ} (hx : 1 < x) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ * Real.log (x - 1) ≤ Real.log (Real.Gamma (x + δ)) - Real.log (Real.Gamma x) ∧
      Real.log (Real.Gamma (x + δ)) - Real.log (Real.Gamma x) ≤ δ * Real.log x := by
  have hconv : ConvexOn ℝ (Set.Ioi 0) (fun t => Real.log (Real.Gamma t)) := Real.convexOn_log_Gamma
  have hx1_pos : 0 < x - 1 := by linarith
  have hx_pos : 0 < x := by linarith
  have hG1 : Real.log (Real.Gamma x) - Real.log (Real.Gamma (x - 1)) = Real.log (x - 1) := by
    have hga : Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
      have heq : x = (x - 1) + 1 := by ring
      conv_lhs => rw [heq]
      exact Real.Gamma_add_one hx1_pos.ne'
    rw [hga, Real.log_mul hx1_pos.ne' (Real.Gamma_pos_of_pos hx1_pos).ne']
    ring
  have hG2 : Real.log (Real.Gamma (x + 1)) - Real.log (Real.Gamma x) = Real.log x := by
    rw [Real.Gamma_add_one hx_pos.ne', Real.log_mul hx_pos.ne' (Real.Gamma_pos_of_pos hx_pos).ne']
    ring
  constructor
  · have hs := hconv.secant_mono_aux3 (x := x - 1) (y := x) (z := x + δ)
      hx1_pos (show 0 < x + δ by linarith) (by linarith) (by linarith)
    have hs' := hconv.secant_mono_aux2 (x := x - 1) (y := x) (z := x + δ)
      hx1_pos (show 0 < x + δ by linarith) (by linarith) (by linarith)
    have htr : (Real.log (Real.Gamma x) - Real.log (Real.Gamma (x - 1))) / (x - (x - 1)) ≤
        (Real.log (Real.Gamma (x + δ)) - Real.log (Real.Gamma x)) / (x + δ - x) := hs'.trans hs
    have hsub1 : x - (x - 1) = 1 := by ring
    have hsub2 : x + δ - x = δ := by ring
    rw [hsub1, hsub2, div_one, hG1] at htr
    exact (le_div_iff₀ hδ0).mp htr |> fun h => by linarith
  · have hs := hconv.secant_mono_aux2 (x := x) (y := x + δ) (z := x + 1)
      hx_pos (show 0 < x + 1 by linarith) (by linarith) (by linarith)
    have hsub1 : x + δ - x = δ := by ring
    have hsub2 : x + 1 - x = 1 := by ring
    rw [hsub1, hsub2, div_one, hG2] at hs
    exact (div_le_iff₀ hδ0).mp hs |> fun h => by linarith

/-- Bohr–Mollerup `a`-independence of the Selberg ratio for `1 < a, 1 < b, 1 < c`. -/
lemma ratio_alpha_indep (N : ℕ) {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    cubeIntReal N a b c / selbergRHSReal N a b c =
      cubeIntReal N 2 b c / selbergRHSReal N 2 b c := by
  -- First reduce `a > 1` to `a' ∈ (1, 2]` by shifting by a natural number!
  suffices h12 : ∀ a' : ℝ, 1 < a' → a' ≤ 2 →
      cubeIntReal N a' b c / selbergRHSReal N a' b c =
        cubeIntReal N 2 b c / selbergRHSReal N 2 b c by
    let k : ℕ := Nat.floor (a - 1)
    by_cases hle2 : a ≤ 2
    · exact h12 a ha hle2
    · -- Shift down by `k` if `a - k > 1`, or `k - 1` if `a - k = 1`
      by_cases heq : a - (k : ℝ) = 1
      · have ha_eq : a = 2 + ((k - 1 : ℕ) : ℝ) := by
          have hk1 : 1 ≤ k := Nat.le_floor (by norm_num; linarith : ((1 : ℕ) : ℝ) ≤ a - 1)
          have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk1
          linarith
        rw [ha_eq, ratio_alpha_add_nat N (by norm_num) hb hc (k - 1)]
      · have hkf : (k : ℝ) ≤ a - 1 := Nat.floor_le (by linarith)
        have hkf2 : a - 1 < (k : ℝ) + 1 := Nat.lt_floor_add_one (a - 1)
        let a' : ℝ := a - (k : ℝ)
        have ha'1 : 1 < a' := lt_of_le_of_ne (by linarith) (Ne.symm heq)
        have ha'2 : a' ≤ 2 := by linarith
        have ha_eq : a = a' + (k : ℝ) := by dsimp only [a']; ring
        rw [ha_eq, ratio_alpha_add_nat N ha'1 hb hc k]
        exact h12 a' ha'1 ha'2
  intro a' ha'1 ha'2
  rcases eq_or_lt_of_le ha'2 with rfl | ha'lt
  · rfl
  let δ : ℝ := a' - 1
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith
  let g : ℝ → ℝ := fun x => Real.log (cubeIntReal N x b c)
  let h : ℝ → ℝ := fun x => Real.log (selbergRHSReal N x b c)
  have hg_conv : ConvexOn ℝ (Set.Ici 0) g := convexOn_log_cubeIntReal N (by linarith) (by linarith)
  -- `g (n + 1) - g n → 0` as `n → ∞`
  have hg_step : ∀ n : ℕ, 2 ≤ n →
      g ((n : ℝ) + 1) - g (n : ℝ) =
        ∑ j ∈ Finset.range N,
          Real.log (((n : ℝ) + 1 + (j : ℝ) * c) /
            ((n : ℝ) + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)) := by
    intro n hn
    have hn1 : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hshift := cubeIntReal_alpha_add_one N hn1 hb hc
    have hP_pos : 0 < ∏ j ∈ Finset.range N, ((n : ℝ) + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c) :=
      Finset.prod_pos fun j _ => by positivity
    have hI0 := cubeIntReal_pos N (n : ℝ) b c (by linarith) (by linarith) (by linarith)
    have hI1 := cubeIntReal_pos N ((n : ℝ) + 1) b c (by linarith) (by linarith) (by linarith)
    have hdiv : cubeIntReal N ((n : ℝ) + 1) b c / cubeIntReal N (n : ℝ) b c =
        ∏ j ∈ Finset.range N,
          (((n : ℝ) + 1 + (j : ℝ) * c) / ((n : ℝ) + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)) := by
      rw [Finset.prod_div_distrib, div_eq_div_iff hI0.ne' hP_pos.ne']
      linarith
    dsimp only [g]
    rw [← Real.log_div hI1.ne' hI0.ne', hdiv, Real.log_prod]
    intro j _
    exact (div_pos (by positivity) (by positivity)).ne'
  have hg_step_lim : Tendsto (fun n : ℕ => g ((n : ℝ) + 1) - g (n : ℝ)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range N,
        Real.log (((n : ℝ) + (1 + (j : ℝ) * c)) /
          ((n : ℝ) + (b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)))) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range N, (0 : ℝ) := by simp
      rw [h0]
      exact tendsto_finsetSum _ fun j _ =>
        tendsto_log_add_div_add (1 + (j : ℝ) * c) (b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [hg_step n hn]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : (n : ℝ) + (1 + (j : ℝ) * c) = (n : ℝ) + 1 + (j : ℝ) * c := by ring
    have e2 : (n : ℝ) + (b + 2 + ((N - 1 + j : ℕ) : ℝ) * c) =
        (n : ℝ) + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c := by ring
    rw [e1, e2]
  have hg_step_lim2 : Tendsto (fun n : ℕ => g ((n : ℝ) + 2) - g ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hcomp := hg_step_lim.comp (tendsto_add_atTop_nat 1)
    refine hcomp.congr fun n => ?_
    dsimp only [Function.comp_def]
    push_cast
    have e1 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [e1]
  -- By convexity of `g`, `g (n + 1 + δ) - g (n + 1) → 0`
  have hg_delta_lim : Tendsto (fun n : ℕ => g ((n : ℝ) + 1 + δ) - g ((n : ℝ) + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hg_step_lim.const_mul δ) (by simpa using hg_step_lim2.const_mul δ) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n _
      have hs1 := hg_conv.secant_mono_aux2 (x := (n : ℝ)) (y := (n : ℝ) + 1) (z := (n : ℝ) + 1 + δ)
        (show (0 : ℝ) ≤ (n : ℝ) by positivity) (show (0 : ℝ) ≤ (n : ℝ) + 1 + δ by positivity)
        (by linarith) (by linarith)
      have hs2 := hg_conv.secant_mono_aux3 (x := (n : ℝ)) (y := (n : ℝ) + 1) (z := (n : ℝ) + 1 + δ)
        (show (0 : ℝ) ≤ (n : ℝ) by positivity) (show (0 : ℝ) ≤ (n : ℝ) + 1 + δ by positivity)
        (by linarith) (by linarith)
      have htr := hs1.trans hs2
      have hsub1 : (n : ℝ) + 1 - (n : ℝ) = 1 := by ring
      have hsub2 : (n : ℝ) + 1 + δ - ((n : ℝ) + 1) = δ := by ring
      rw [hsub1, hsub2, div_one] at htr
      have := (le_div_iff₀ hδ0).mp htr
      linarith
    · filter_upwards [eventually_ge_atTop 2] with n _
      have hs := hg_conv.secant_mono_aux2 (x := (n : ℝ) + 1) (y := (n : ℝ) + 1 + δ) (z := (n : ℝ) + 2)
        (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) (show (0 : ℝ) ≤ (n : ℝ) + 2 by positivity)
        (by linarith) (by linarith)
      have hsub1 : (n : ℝ) + 1 + δ - ((n : ℝ) + 1) = δ := by ring
      have hsub2 : (n : ℝ) + 2 - ((n : ℝ) + 1) = 1 := by ring
      rw [hsub1, hsub2, div_one] at hs
      have := (div_le_iff₀ hδ0).mp hs
      linarith
  -- Same for `h`: `h (n + 1 + δ) - h (n + 1) → 0` and `h (n + 2) - h (n + 1) → 0`!
  have hh_diff_eq : ∀ (x d : ℝ), 0 ≤ x → 0 ≤ d →
      h (x + d) - h x =
        ∑ j ∈ Finset.range N,
          ((Real.log (Real.Gamma (x + 1 + (j : ℝ) * c + d)) -
              Real.log (Real.Gamma (x + 1 + (j : ℝ) * c))) -
            (Real.log (Real.Gamma (x + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c + d)) -
              Real.log (Real.Gamma (x + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)))) := by
    intro x d hx hd
    dsimp only [h]
    have hpos1 := selbergRHSReal_pos N (x + d) b c (by linarith) (by linarith) (by linarith)
    have hpos0 := selbergRHSReal_pos N x b c hx (by linarith) (by linarith)
    rw [← Real.log_div hpos1.ne' hpos0.ne']
    unfold selbergRHSReal
    rw [← Finset.prod_div_distrib, Real.log_prod]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have p1 : 0 < Real.Gamma (x + d + 1 + (j : ℝ) * c) := Real.Gamma_pos_of_pos (by positivity)
      have p2 : 0 < Real.Gamma (x + 1 + (j : ℝ) * c) := Real.Gamma_pos_of_pos (by positivity)
      have p3 : 0 < Real.Gamma (x + d + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c) :=
        Real.Gamma_pos_of_pos (by positivity)
      have p4 : 0 < Real.Gamma (x + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c) :=
        Real.Gamma_pos_of_pos (by positivity)
      have pb : 0 < Real.Gamma (b + 1 + (j : ℝ) * c) := Real.Gamma_pos_of_pos (by positivity)
      have pc1 : 0 < Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) * c) := Real.Gamma_pos_of_pos (by positivity)
      have pc0 : 0 < Real.Gamma (1 + c) := Real.Gamma_pos_of_pos (by linarith)
      have hsimp :
          ((Real.Gamma (x + d + 1 + (j : ℝ) * c) * Real.Gamma (b + 1 + (j : ℝ) * c) *
              Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) * c)) /
            (Real.Gamma (x + d + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c) * Real.Gamma (1 + c))) /
          ((Real.Gamma (x + 1 + (j : ℝ) * c) * Real.Gamma (b + 1 + (j : ℝ) * c) *
              Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) * c)) /
            (Real.Gamma (x + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c) * Real.Gamma (1 + c))) =
          (Real.Gamma (x + 1 + (j : ℝ) * c + d) / Real.Gamma (x + 1 + (j : ℝ) * c)) /
            (Real.Gamma (x + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c + d) /
              Real.Gamma (x + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)) := by
        have e1 : x + d + 1 + (j : ℝ) * c = x + 1 + (j : ℝ) * c + d := by ring
        have e2 : x + d + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c =
            x + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c + d := by ring
        rw [e1, e2]
        field_simp [p2.ne', p3.ne', p4.ne', pb.ne', pc1.ne', pc0.ne']
      have p1' : 0 < Real.Gamma (x + 1 + (j : ℝ) * c + d) := by
        have e1 : x + 1 + (j : ℝ) * c + d = x + d + 1 + (j : ℝ) * c := by ring
        rw [e1]; exact p1
      have p3' : 0 < Real.Gamma (x + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c + d) := by
        have e2 : x + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c + d =
            x + d + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c := by ring
        rw [e2]; exact p3
      rw [hsimp, Real.log_div (div_pos p1' p2).ne' (div_pos p3' p4).ne',
        Real.log_div p1'.ne' p2.ne', Real.log_div p3'.ne' p4.ne']
    · intro j _
      have hnum : 0 < (Real.Gamma (x + d + 1 + (j : ℝ) * c) * Real.Gamma (b + 1 + (j : ℝ) * c) *
          Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) * c)) /
        (Real.Gamma (x + d + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c) * Real.Gamma (1 + c)) :=
        div_pos (mul_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
          (Real.Gamma_pos_of_pos (by positivity))) (Real.Gamma_pos_of_pos (by positivity)))
          (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by linarith)))
      have hden : 0 < (Real.Gamma (x + 1 + (j : ℝ) * c) * Real.Gamma (b + 1 + (j : ℝ) * c) *
          Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) * c)) /
        (Real.Gamma (x + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c) * Real.Gamma (1 + c)) :=
        div_pos (mul_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
          (Real.Gamma_pos_of_pos (by positivity))) (Real.Gamma_pos_of_pos (by positivity)))
          (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by linarith)))
      exact (div_pos hnum hden).ne'
  have hh_delta_lim : Tendsto (fun n : ℕ => h ((n : ℝ) + 1 + δ) - h ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hlow : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range N,
        δ * Real.log (((n : ℝ) + (1 + (j : ℝ) * c)) /
          ((n : ℝ) + (b + 3 + ((N - 1 + j : ℕ) : ℝ) * c)))) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range N, (0 : ℝ) := by simp
      rw [h0]
      exact tendsto_finsetSum _ fun j _ => by
        simpa using (tendsto_log_add_div_add (1 + (j : ℝ) * c)
          (b + 3 + ((N - 1 + j : ℕ) : ℝ) * c)).const_mul δ
    have hhigh : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range N,
        δ * Real.log (((n : ℝ) + (2 + (j : ℝ) * c)) /
          ((n : ℝ) + (b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)))) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range N, (0 : ℝ) := by simp
      rw [h0]
      exact tendsto_finsetSum _ fun j _ => by
        simpa using (tendsto_log_add_div_add (2 + (j : ℝ) * c)
          (b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)).const_mul δ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      rw [hh_diff_eq ((n : ℝ) + 1) δ (by positivity) hδ0.le]
      refine Finset.sum_le_sum fun j _ => ?_
      have b1 := (log_Gamma_diff_bounds (x := (n : ℝ) + 1 + 1 + (j : ℝ) * c)
        (by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn,
          show (0 : ℝ) ≤ (j : ℝ) * c by positivity]) hδ0 hδ1).1
      have b2 := (log_Gamma_diff_bounds (x := (n : ℝ) + 1 + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)
        (by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn,
          show (0 : ℝ) ≤ ((N - 1 + j : ℕ) : ℝ) * c by positivity]) hδ0 hδ1).2
      have hlog_sub : δ * Real.log (((n : ℝ) + (1 + (j : ℝ) * c)) /
          ((n : ℝ) + (b + 3 + ((N - 1 + j : ℕ) : ℝ) * c))) =
          δ * Real.log ((n : ℝ) + 1 + 1 + (j : ℝ) * c - 1) -
            δ * Real.log ((n : ℝ) + 1 + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c) := by
        rw [Real.log_div (by positivity) (by positivity)]
        have e1 : (n : ℝ) + (1 + (j : ℝ) * c) = (n : ℝ) + 1 + 1 + (j : ℝ) * c - 1 := by ring
        have e2 : (n : ℝ) + (b + 3 + ((N - 1 + j : ℕ) : ℝ) * c) =
            (n : ℝ) + 1 + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c := by ring
        rw [e1, e2]; ring
      linarith
    · filter_upwards [eventually_ge_atTop 2] with n hn
      rw [hh_diff_eq ((n : ℝ) + 1) δ (by positivity) hδ0.le]
      refine Finset.sum_le_sum fun j _ => ?_
      have b1 := (log_Gamma_diff_bounds (x := (n : ℝ) + 1 + 1 + (j : ℝ) * c)
        (by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn,
          show (0 : ℝ) ≤ (j : ℝ) * c by positivity]) hδ0 hδ1).2
      have b2 := (log_Gamma_diff_bounds (x := (n : ℝ) + 1 + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)
        (by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn,
          show (0 : ℝ) ≤ ((N - 1 + j : ℕ) : ℝ) * c by positivity]) hδ0 hδ1).1
      have hlog_sub : δ * Real.log (((n : ℝ) + (2 + (j : ℝ) * c)) /
          ((n : ℝ) + (b + 2 + ((N - 1 + j : ℕ) : ℝ) * c))) =
          δ * Real.log ((n : ℝ) + 1 + 1 + (j : ℝ) * c) -
            δ * Real.log ((n : ℝ) + 1 + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c - 1) := by
        rw [Real.log_div (by positivity) (by positivity)]
        have e1 : (n : ℝ) + (2 + (j : ℝ) * c) = (n : ℝ) + 1 + 1 + (j : ℝ) * c := by ring
        have e2 : (n : ℝ) + (b + 2 + ((N - 1 + j : ℕ) : ℝ) * c) =
            (n : ℝ) + 1 + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c - 1 := by ring
        rw [e1, e2]; ring
      linarith
  have hh_step_lim : Tendsto (fun n : ℕ => h ((n : ℝ) + 2) - h ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range N,
        Real.log (((n : ℝ) + (2 + (j : ℝ) * c)) /
          ((n : ℝ) + (b + 3 + ((N - 1 + j : ℕ) : ℝ) * c)))) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range N, (0 : ℝ) := by simp
      rw [h0]
      exact tendsto_finsetSum _ fun j _ =>
        tendsto_log_add_div_add (2 + (j : ℝ) * c) (b + 3 + ((N - 1 + j : ℕ) : ℝ) * c)
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n _
    have heq : (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 := by ring
    rw [heq, hh_diff_eq ((n : ℝ) + 1) 1 (by positivity) zero_le_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    have p1 : 0 < (n : ℝ) + 1 + 1 + (j : ℝ) * c := by positivity
    have p2 : 0 < (n : ℝ) + 1 + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c := by positivity
    rw [Real.Gamma_add_one p1.ne', Real.Gamma_add_one p2.ne',
      Real.log_mul p1.ne' (Real.Gamma_pos_of_pos p1).ne',
      Real.log_mul p2.ne' (Real.Gamma_pos_of_pos p2).ne',
      Real.log_div (by positivity) (by positivity)]
    have e1 : (n : ℝ) + (2 + (j : ℝ) * c) = (n : ℝ) + 1 + 1 + (j : ℝ) * c := by ring
    have e2 : (n : ℝ) + (b + 3 + ((N - 1 + j : ℕ) : ℝ) * c) =
        (n : ℝ) + 1 + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c := by ring
    rw [e1, e2]; ring
  -- Now compare constant `log R(a') - log R(2)` with the sequence tending to `0`!
  have hconst_eq : ∀ n : ℕ,
      (g a' - h a') - (g 2 - h 2) =
        (g ((n : ℝ) + 1 + δ) - g ((n : ℝ) + 1)) - (g ((n : ℝ) + 2) - g ((n : ℝ) + 1)) -
          ((h ((n : ℝ) + 1 + δ) - h ((n : ℝ) + 1)) - (h ((n : ℝ) + 2) - h ((n : ℝ) + 1))) := by
    intro n
    have hp1 := ratio_alpha_add_nat N ha'1 hb hc n
    have hp2 := ratio_alpha_add_nat N (by norm_num : (1 : ℝ) < 2) hb hc n
    have hlog1 : g (a' + (n : ℝ)) - h (a' + (n : ℝ)) = g a' - h a' := by
      dsimp only [g, h]
      rw [← Real.log_div (cubeIntReal_pos N (a' + (n : ℝ)) b c (by positivity) (by linarith) (by linarith)).ne'
            (selbergRHSReal_pos N (a' + (n : ℝ)) b c (by positivity) (by linarith) (by linarith)).ne',
        ← Real.log_div (cubeIntReal_pos N a' b c (by linarith) (by linarith) (by linarith)).ne'
            (selbergRHSReal_pos N a' b c (by linarith) (by linarith) (by linarith)).ne', hp1]
    have hlog2 : g (2 + (n : ℝ)) - h (2 + (n : ℝ)) = g 2 - h 2 := by
      dsimp only [g, h]
      rw [← Real.log_div (cubeIntReal_pos N (2 + (n : ℝ)) b c (by positivity) (by linarith) (by linarith)).ne'
            (selbergRHSReal_pos N (2 + (n : ℝ)) b c (by positivity) (by linarith) (by linarith)).ne',
        ← Real.log_div (cubeIntReal_pos N 2 b c (by norm_num) (by linarith) (by linarith)).ne'
            (selbergRHSReal_pos N 2 b c (by norm_num) (by linarith) (by linarith)).ne', hp2]
    have e1 : a' + (n : ℝ) = (n : ℝ) + 1 + δ := by dsimp only [δ]; ring
    have e2 : 2 + (n : ℝ) = (n : ℝ) + 2 := by ring
    rw [e1] at hlog1; rw [e2] at hlog2
    linarith
  have hlim0 : Tendsto (fun _n : ℕ => (g a' - h a') - (g 2 - h 2)) atTop (𝓝 0) := by
    have hcomb := ((hg_delta_lim.sub hg_step_lim2).sub (hh_delta_lim.sub hh_step_lim))
    have h0 : (0 : ℝ) - 0 - (0 - 0) = 0 := by ring
    rw [h0] at hcomb
    exact hcomb.congr fun n => (hconst_eq n).symm
  have hzero : (g a' - h a') - (g 2 - h 2) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim0
  have hlog_eq : Real.log (cubeIntReal N a' b c / selbergRHSReal N a' b c) =
      Real.log (cubeIntReal N 2 b c / selbergRHSReal N 2 b c) := by
    rw [Real.log_div (cubeIntReal_pos N a' b c (by linarith) (by linarith) (by linarith)).ne'
          (selbergRHSReal_pos N a' b c (by linarith) (by linarith) (by linarith)).ne',
      Real.log_div (cubeIntReal_pos N 2 b c (by norm_num) (by linarith) (by linarith)).ne'
          (selbergRHSReal_pos N 2 b c (by norm_num) (by linarith) (by linarith)).ne']
    dsimp only [g, h] at hzero
    linarith
  have hpA := div_pos (cubeIntReal_pos N a' b c (by linarith) (by linarith) (by linarith))
    (selbergRHSReal_pos N a' b c (by linarith) (by linarith) (by linarith))
  have hpB := div_pos (cubeIntReal_pos N 2 b c (by norm_num) (by linarith) (by linarith))
    (selbergRHSReal_pos N 2 b c (by norm_num) (by linarith) (by linarith))
  exact Real.log_injOn_pos hpA hpB hlog_eq

/-- Real Selberg ratio is independent of BOTH `a > 1` and `b > 1`. -/
lemma ratio_indep_alpha_beta (N : ℕ) {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    cubeIntReal N a b c / selbergRHSReal N a b c =
      cubeIntReal N 2 2 c / selbergRHSReal N 2 2 c := by
  calc
    cubeIntReal N a b c / selbergRHSReal N a b c
        = cubeIntReal N 2 b c / selbergRHSReal N 2 b c := ratio_alpha_indep N ha hb hc
    _ = cubeIntReal N b 2 c / selbergRHSReal N b 2 c := by
          rw [cubeIntReal_symm, selbergRHSReal_symm]
    _ = cubeIntReal N 2 2 c / selbergRHSReal N 2 2 c := ratio_alpha_indep N hb (by norm_num) hc

/-- Elementary 3-line bound: `u ^ ε * |Real.log u| ≤ 1 / ε` for `0 < ε` and `u ∈ (0, 1]`. -/
lemma rpow_mul_abs_log_le {ε u : ℝ} (hε : 0 < ε) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u ^ ε * |Real.log u| ≤ 1 / ε := by
  have hlog_le : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  rw [abs_of_nonpos hlog_le]
  let t : ℝ := ε * (-Real.log u)
  have ht_le : t ≤ Real.exp t := le_trans (by linarith : t ≤ t + 1) (Real.add_one_le_exp t)
  have hexp : Real.exp t = (u ^ ε)⁻¹ := by
    rw [Real.rpow_def_of_pos hu0, ← Real.exp_neg]
    congr 1; dsimp only [t]; ring
  rw [hexp] at ht_le
  have hmul : u ^ ε * t ≤ 1 := by
    calc
      u ^ ε * t ≤ u ^ ε * (u ^ ε)⁻¹ :=
        mul_le_mul_of_nonneg_left ht_le (Real.rpow_pos_of_pos hu0 _).le
      _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hu0 _).ne'
  rw [le_div_iff₀ hε]
  dsimp only [t] at hmul
  linarith

/-- Helper: `α ↦ cubeInt N 0 α β γ` is holomorphic on `{α | 0 < α.re}` when `0 ≤ β.re, 0 ≤ γ.re`. -/
lemma differentiableOn_cubeInt_alpha (N : ℕ) {β γ : ℂ} (hβ : 0 ≤ β.re) (hγ : 0 ≤ γ.re) :
    DifferentiableOn ℂ (fun α => cubeInt N 0 α β γ) {α : ℂ | 0 < α.re} := by
  intro α₀ hα₀
  have hα₀' : 0 < α₀.re := hα₀
  let δ : ℝ := α₀.re / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hball : Metric.ball α₀ δ ∈ 𝓝 α₀ := Metric.ball_mem_nhds α₀ hδ
  have hre_ball : ∀ α ∈ Metric.ball α₀ δ, δ < α.re := by
    intro α hα
    have hdist : |α.re - α₀.re| ≤ ‖α - α₀‖ := by
      have := Complex.abs_re_le_norm (α - α₀)
      simpa using this
    have hlt : ‖α - α₀‖ < δ := by simpa [dist_eq_norm] using hα
    have := (abs_lt.mp (lt_of_le_of_lt hdist hlt)).1
    dsimp only [δ] at this ⊢; linarith
  let F : ℂ → (Fin N → ℝ) → ℂ := fun α x => cubeWeight N α β γ x
  let F' : ℂ → (Fin N → ℝ) → ℂ := fun α x =>
    (∑ i : Fin N, Complex.log (x i : ℂ)) * cubeWeight N α β γ x
  have hfin : volume (unitCube N) < ⊤ := by rw [volume_unitCube]; exact ENNReal.one_lt_top
  have hF_meas : ∀ᶠ α in 𝓝 α₀, AEStronglyMeasurable (F α) (volume.restrict (unitCube N)) :=
    Filter.Eventually.of_forall fun α => (measurable_cubeWeight N α β γ).aestronglyMeasurable
  have hF_int : Integrable (F α₀) (volume.restrict (unitCube N)) := by
    have h := integrableOn_monomial_cubeWeight (fun _ : Fin N => 0) (α := α₀) (β := β) (γ := γ)
      hα₀'.le hβ hγ
    simpa [IntegrableOn, F] using h
  have hF'_meas : AEStronglyMeasurable (F' α₀) (volume.restrict (unitCube N)) := by
    refine ((Finset.measurable_sum _ fun i _ =>
      Complex.measurable_log.comp (Complex.measurable_ofReal.comp (measurable_pi_apply i))).mul
      (measurable_cubeWeight N α₀ β γ)).aestronglyMeasurable
  have hbound_int : Integrable (fun _ : Fin N → ℝ => (N : ℝ) / δ) (volume.restrict (unitCube N)) :=
    integrableOn_const (C := (N : ℝ) / δ) hfin.ne
  have hbound : ∀ᵐ x ∂volume.restrict (unitCube N), ∀ α ∈ Metric.ball α₀ δ, ‖F' α x‖ ≤ (N : ℝ) / δ := by
    filter_upwards [ae_restrict_mem (measurableSet_unitCube N)] with x hx α hα
    have hαre : δ < α.re := hre_ball α hα
    dsimp only [F']
    rw [norm_mul]
    have htri : ‖∑ i : Fin N, Complex.log (x i : ℂ)‖ * ‖cubeWeight N α β γ x‖ ≤
        ∑ i : Fin N, ‖Complex.log (x i : ℂ)‖ * ‖cubeWeight N α β γ x‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
    refine htri.trans ?_
    have hterm : ∀ i : Fin N, ‖Complex.log (x i : ℂ)‖ * ‖cubeWeight N α β γ x‖ ≤ 1 / δ := by
      intro i
      have hi := hx i (Set.mem_univ i)
      have hlog : ‖Complex.log (x i : ℂ)‖ = |Real.log (x i)| := by
        rw [← Complex.ofReal_log hi.1.le, Complex.norm_real, Real.norm_eq_abs]
      -- Bound `‖cubeWeight‖ ≤ (x i)^α.re ≤ (x i)^δ` by separating factor `i`
      have hcw_le : ‖cubeWeight N α β γ x‖ ≤ x i ^ δ := by
        unfold cubeWeight
        rw [norm_mul, norm_prod, norm_prod]
        have hpart2 : ∏ m : Fin N, ‖∏ n ∈ Finset.Ioi m, ((|x n - x m| : ℝ) : ℂ) ^ (2 * γ)‖ ≤ 1 := by
          refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun m _ => ?_
          rw [norm_prod]
          refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun n _ => ?_
          have hm := hx m (Set.mem_univ m)
          have hn := hx n (Set.mem_univ n)
          exact norm_cpow_ofReal_le_one (abs_nonneg _)
            (abs_le.mpr ⟨by linarith [hm.1, hm.2, hn.1, hn.2], by linarith [hm.1, hm.2, hn.1, hn.2]⟩)
            (by simp; linarith)
        have hpart1 : ∏ k : Fin N, ‖(x k : ℂ) ^ α * (((1 - x k : ℝ) : ℂ)) ^ β‖ ≤ x i ^ δ := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          have hrest : ∏ k ∈ Finset.univ.erase i, ‖(x k : ℂ) ^ α * (((1 - x k : ℝ) : ℂ)) ^ β‖ ≤ 1 := by
            refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun k _ => ?_
            have hk := hx k (Set.mem_univ k)
            rw [norm_mul]
            exact mul_le_one₀ (norm_cpow_ofReal_le_one hk.1.le hk.2.le (by linarith))
              (norm_nonneg _) (norm_cpow_ofReal_le_one (r := 1 - x k)
                (by linarith [hk.2]) (by linarith [hk.1]) hβ)
          have hith : ‖(x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β‖ ≤ x i ^ δ := by
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hi.1]
            have hbi : ‖(((1 - x i : ℝ) : ℂ)) ^ β‖ ≤ 1 :=
              norm_cpow_ofReal_le_one (r := 1 - x i) (by linarith [hi.2]) (by linarith [hi.1]) hβ
            have hpow : x i ^ α.re ≤ x i ^ δ :=
              Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2.le hαre.le
            calc
              x i ^ α.re * ‖(((1 - x i : ℝ) : ℂ)) ^ β‖ ≤ x i ^ α.re * 1 :=
                mul_le_mul_of_nonneg_left hbi (Real.rpow_nonneg hi.1.le _)
              _ = x i ^ α.re := mul_one _
              _ ≤ x i ^ δ := hpow
          calc
            ‖(x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β‖ *
                ∏ k ∈ Finset.univ.erase i, ‖(x k : ℂ) ^ α * (((1 - x k : ℝ) : ℂ)) ^ β‖
                ≤ x i ^ δ * 1 := mul_le_mul hith hrest
                  (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.rpow_nonneg hi.1.le _)
            _ = x i ^ δ := mul_one _
        calc
          (∏ k : Fin N, ‖(x k : ℂ) ^ α * (((1 - x k : ℝ) : ℂ)) ^ β‖) *
              (∏ m : Fin N, ‖∏ n ∈ Finset.Ioi m, ((|x n - x m| : ℝ) : ℂ) ^ (2 * γ)‖)
              ≤ x i ^ δ * 1 := mul_le_mul hpart1 hpart2
                (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.rpow_nonneg hi.1.le _)
          _ = x i ^ δ := mul_one _
      rw [hlog]
      calc
        |Real.log (x i)| * ‖cubeWeight N α β γ x‖ ≤ |Real.log (x i)| * x i ^ δ :=
          mul_le_mul_of_nonneg_left hcw_le (abs_nonneg _)
        _ = x i ^ δ * |Real.log (x i)| := mul_comm _ _
        _ ≤ 1 / δ := rpow_mul_abs_log_le hδ hi.1 hi.2.le
    calc
      ∑ i : Fin N, ‖Complex.log (x i : ℂ)‖ * ‖cubeWeight N α β γ x‖
          ≤ ∑ _i : Fin N, (1 / δ) := Finset.sum_le_sum fun i _ => hterm i
      _ = (N : ℝ) / δ := by simp [div_eq_mul_inv]
  have hderiv : ∀ᵐ x ∂volume.restrict (unitCube N), ∀ α ∈ Metric.ball α₀ δ,
      HasDerivAt (fun z => F z x) (F' α x) α := by
    filter_upwards [ae_restrict_mem (measurableSet_unitCube N)] with x hx α _
    dsimp only [F, F']
    unfold cubeWeight
    have hprod : HasDerivAt
        (fun z : ℂ => ∏ i : Fin N, ((x i : ℂ) ^ z * (((1 - x i : ℝ) : ℂ)) ^ β))
        ((∑ i : Fin N, Complex.log (x i : ℂ)) *
          ∏ i : Fin N, ((x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β)) α := by
      have h1 := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin N)))
        (f := fun i (z : ℂ) => (x i : ℂ) ^ z * (((1 - x i : ℝ) : ℂ)) ^ β)
        (f' := fun i => Complex.log (x i : ℂ) * ((x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β))
        (fun i _ => by
          have hxi : (x i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hx i (Set.mem_univ i)).1.ne'
          have hc := ((hasDerivAt_id α).const_cpow (c := (x i : ℂ)) (Or.inl hxi)).mul_const
            ((((1 - x i : ℝ) : ℂ)) ^ β)
          exact hc.congr_deriv (by dsimp only [id]; ring))
      have hfun : (∏ i : Fin N, fun z : ℂ => (x i : ℂ) ^ z * (((1 - x i : ℝ) : ℂ)) ^ β) =
          fun z : ℂ => ∏ i : Fin N, ((x i : ℂ) ^ z * (((1 - x i : ℝ) : ℂ)) ^ β) := by
        ext z; simp
      rw [hfun] at h1
      refine h1.congr_deriv ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpeel : (∏ k : Fin N, ((x k : ℂ) ^ α * (((1 - x k : ℝ) : ℂ)) ^ β)) =
          ((x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β) *
            ∏ k ∈ Finset.univ.erase i, ((x k : ℂ) ^ α * (((1 - x k : ℝ) : ℂ)) ^ β) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
      rw [hpeel]; ring
    exact (hprod.mul_const _).congr_deriv (by ring)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
    hbound hbound_int hderiv).2
  have heq : (fun α => ∫ x in unitCube N, F α x) = fun α => cubeInt N 0 α β γ := by
    ext α; simp [F, cubeInt]
  rw [heq] at hres
  exact hres.differentiableAt.differentiableWithinAt

/-- `β ↦ cubeInt N 0 α β γ` is holomorphic on `{β | 0 < β.re}` when `0 ≤ α.re, 0 ≤ γ.re`. -/
lemma differentiableOn_cubeInt_beta (N : ℕ) {α γ : ℂ} (hα : 0 ≤ α.re) (hγ : 0 ≤ γ.re) :
    DifferentiableOn ℂ (fun β => cubeInt N 0 α β γ) {β : ℂ | 0 < β.re} := by
  have heq : (fun β => cubeInt N 0 α β γ) = fun β => cubeInt N 0 β α γ := by
    ext β; exact cubeInt_zero_symm N α β γ
  rw [heq]
  exact differentiableOn_cubeInt_alpha N hα hγ

/-- `γ ↦ cubeInt N 0 α β γ` is holomorphic on `{γ | 0 < γ.re}` when `0 ≤ α.re, 0 ≤ β.re`. -/
lemma differentiableOn_cubeInt_gamma (N : ℕ) {α β : ℂ} (hα : 0 ≤ α.re) (hβ : 0 ≤ β.re) :
    DifferentiableOn ℂ (fun γ => cubeInt N 0 α β γ) {γ : ℂ | 0 < γ.re} := by
  intro γ₀ hγ₀
  have hγ₀' : 0 < γ₀.re := hγ₀
  let δ : ℝ := γ₀.re / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hball : Metric.ball γ₀ δ ∈ 𝓝 γ₀ := Metric.ball_mem_nhds γ₀ hδ
  have hre_ball : ∀ γ ∈ Metric.ball γ₀ δ, δ < γ.re := by
    intro γ hγ
    have hdist : |γ.re - γ₀.re| ≤ ‖γ - γ₀‖ := by
      have := Complex.abs_re_le_norm (γ - γ₀)
      simpa using this
    have hlt : ‖γ - γ₀‖ < δ := by simpa [dist_eq_norm] using hγ
    have := (abs_lt.mp (lt_of_le_of_lt hdist hlt)).1
    dsimp only [δ] at this ⊢; linarith
  let S : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin N × Fin N)).filter fun p => p.1 < p.2
  let F : ℂ → (Fin N → ℝ) → ℂ := fun γ x => cubeWeight N α β γ x
  let F' : ℂ → (Fin N → ℝ) → ℂ := fun γ x =>
    (∑ p ∈ S, 2 * Complex.log ((|x p.2 - x p.1| : ℝ) : ℂ)) * cubeWeight N α β γ x
  have hfin : volume (unitCube N) < ⊤ := by rw [volume_unitCube]; exact ENNReal.one_lt_top
  have hF_meas : ∀ᶠ γ in 𝓝 γ₀, AEStronglyMeasurable (F γ) (volume.restrict (unitCube N)) :=
    Filter.Eventually.of_forall fun γ => (measurable_cubeWeight N α β γ).aestronglyMeasurable
  have hF_int : Integrable (F γ₀) (volume.restrict (unitCube N)) := by
    have h := integrableOn_monomial_cubeWeight (fun _ : Fin N => 0) (α := α) (β := β) (γ := γ₀)
      hα hβ hγ₀'.le
    simpa [IntegrableOn, F] using h
  have hF'_meas : AEStronglyMeasurable (F' γ₀) (volume.restrict (unitCube N)) := by
    refine ((Finset.measurable_sum _ fun p _ =>
      measurable_const.mul (Complex.measurable_log.comp (Complex.measurable_ofReal.comp
        (((measurable_pi_apply p.2).sub (measurable_pi_apply p.1)).abs)))).mul
      (measurable_cubeWeight N α β γ₀)).aestronglyMeasurable
  have hinj_ae : ∀ᵐ x ∂volume.restrict (unitCube N), Function.Injective x := by
    rw [ae_iff]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (volume_diag_eq_zero N).le) bot_le
  have hprod_S : ∀ (γ : ℂ) (x : Fin N → ℝ),
      (∏ m : Fin N, ∏ n ∈ Finset.Ioi m, ((|x n - x m| : ℝ) : ℂ) ^ (2 * γ)) =
        ∏ p ∈ S, ((|x p.2 - x p.1| : ℝ) : ℂ) ^ (2 * γ) := by
    intro γ x
    rw [← Finset.prod_sigma (s := (Finset.univ : Finset (Fin N))) (t := fun m => Finset.Ioi m)
      (f := fun p => ((|x p.2 - x p.1| : ℝ) : ℂ) ^ (2 * γ))]
    refine Finset.prod_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2⟩
    · intro a _ b _ h; cases a; cases b; cases h; rfl
    · intro q hq
      have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      exact ⟨⟨q.1, q.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hlt⟩, rfl⟩
    · intro _ _; rfl
  let C : ℝ := (S.card : ℝ) * (2 / δ)
  have hbound_int : Integrable (fun _ : Fin N → ℝ => C) (volume.restrict (unitCube N)) :=
    integrableOn_const (C := C) hfin.ne
  have hbound : ∀ᵐ x ∂volume.restrict (unitCube N), ∀ γ ∈ Metric.ball γ₀ δ, ‖F' γ x‖ ≤ C := by
    filter_upwards [ae_restrict_mem (measurableSet_unitCube N), hinj_ae] with x hx hinj γ hγ
    have hγre : δ < γ.re := hre_ball γ hγ
    dsimp only [F']
    rw [norm_mul]
    have htri : ‖∑ p ∈ S, 2 * Complex.log ((|x p.2 - x p.1| : ℝ) : ℂ)‖ * ‖cubeWeight N α β γ x‖ ≤
        ∑ p ∈ S, ‖2 * Complex.log ((|x p.2 - x p.1| : ℝ) : ℂ)‖ * ‖cubeWeight N α β γ x‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
    refine htri.trans ?_
    have hterm : ∀ p ∈ S, ‖2 * Complex.log ((|x p.2 - x p.1| : ℝ) : ℂ)‖ *
        ‖cubeWeight N α β γ x‖ ≤ 2 / δ := by
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hd_pos : 0 < |x p.2 - x p.1| :=
        abs_pos.mpr (sub_ne_zero.mpr (fun h => hlt.ne (hinj h).symm))
      have hp1 := hx p.1 (Set.mem_univ _)
      have hp2 := hx p.2 (Set.mem_univ _)
      have hd_le : |x p.2 - x p.1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hp1.1, hp1.2, hp2.1, hp2.2], by linarith [hp1.1, hp1.2, hp2.1, hp2.2]⟩
      have hlog : ‖2 * Complex.log ((|x p.2 - x p.1| : ℝ) : ℂ)‖ = 2 * |Real.log (|x p.2 - x p.1|)| := by
        rw [norm_mul, Complex.norm_ofNat, ← Complex.ofReal_log hd_pos.le,
          Complex.norm_real, Real.norm_eq_abs]
      have hcw_le : ‖cubeWeight N α β γ x‖ ≤ |x p.2 - x p.1| ^ δ := by
        unfold cubeWeight
        rw [hprod_S, norm_mul, norm_prod, norm_prod]
        have hpart1 : ∏ i : Fin N, ‖(x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β‖ ≤ 1 := by
          refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_
          have hi := hx i (Set.mem_univ i)
          rw [norm_mul]
          exact mul_le_one₀ (norm_cpow_ofReal_le_one hi.1.le hi.2.le hα) (norm_nonneg _)
            (norm_cpow_ofReal_le_one (r := 1 - x i) (by linarith [hi.2]) (by linarith [hi.1]) hβ)
        have hpart2 : ∏ q ∈ S, ‖((|x q.2 - x q.1| : ℝ) : ℂ) ^ (2 * γ)‖ ≤ |x p.2 - x p.1| ^ δ := by
          rw [← Finset.mul_prod_erase _ _ hp]
          have hrest : ∏ q ∈ S.erase p, ‖((|x q.2 - x q.1| : ℝ) : ℂ) ^ (2 * γ)‖ ≤ 1 := by
            refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun q _ => ?_
            have hq1 := hx q.1 (Set.mem_univ _); have hq2 := hx q.2 (Set.mem_univ _)
            exact norm_cpow_ofReal_le_one (abs_nonneg _)
              (abs_le.mpr ⟨by linarith [hq1.1, hq1.2, hq2.1, hq2.2],
                by linarith [hq1.1, hq1.2, hq2.1, hq2.2]⟩) (by simp; linarith)
          have hpth : ‖((|x p.2 - x p.1| : ℝ) : ℂ) ^ (2 * γ)‖ ≤ |x p.2 - x p.1| ^ δ := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hd_pos]
            exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le (by simp; linarith)
          calc
            ‖((|x p.2 - x p.1| : ℝ) : ℂ) ^ (2 * γ)‖ *
                ∏ q ∈ S.erase p, ‖((|x q.2 - x q.1| : ℝ) : ℂ) ^ (2 * γ)‖
                ≤ |x p.2 - x p.1| ^ δ * 1 := mul_le_mul hpth hrest
                  (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.rpow_nonneg hd_pos.le _)
            _ = |x p.2 - x p.1| ^ δ := mul_one _
        calc
          (∏ i : Fin N, ‖(x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β‖) *
              (∏ q ∈ S, ‖((|x q.2 - x q.1| : ℝ) : ℂ) ^ (2 * γ)‖)
              ≤ 1 * |x p.2 - x p.1| ^ δ := mul_le_mul hpart1 hpart2
                (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
          _ = |x p.2 - x p.1| ^ δ := one_mul _
      rw [hlog]
      calc
        2 * |Real.log (|x p.2 - x p.1|)| * ‖cubeWeight N α β γ x‖
            ≤ 2 * |Real.log (|x p.2 - x p.1|)| * |x p.2 - x p.1| ^ δ :=
              mul_le_mul_of_nonneg_left hcw_le (by positivity)
        _ = 2 * (|x p.2 - x p.1| ^ δ * |Real.log (|x p.2 - x p.1|)|) := by ring
        _ ≤ 2 * (1 / δ) := mul_le_mul_of_nonneg_left (rpow_mul_abs_log_le hδ hd_pos hd_le) (by norm_num)
        _ = 2 / δ := by ring
    calc
      ∑ p ∈ S, ‖2 * Complex.log ((|x p.2 - x p.1| : ℝ) : ℂ)‖ * ‖cubeWeight N α β γ x‖
          ≤ ∑ _p ∈ S, (2 / δ) := Finset.sum_le_sum hterm
      _ = C := by simp [C]
  have hderiv : ∀ᵐ x ∂volume.restrict (unitCube N), ∀ γ ∈ Metric.ball γ₀ δ,
      HasDerivAt (fun z => F z x) (F' γ x) γ := by
    filter_upwards [ae_restrict_mem (measurableSet_unitCube N), hinj_ae] with x _ hinj γ _
    dsimp only [F, F']
    have hF_eq : (fun z : ℂ => cubeWeight N α β z x) =
        fun z : ℂ => (∏ i : Fin N, ((x i : ℂ) ^ α * (((1 - x i : ℝ) : ℂ)) ^ β)) *
          ∏ p ∈ S, ((|x p.2 - x p.1| : ℝ) : ℂ) ^ (2 * z) := by
      ext z; unfold cubeWeight; rw [hprod_S]
    rw [hF_eq]
    have hprod : HasDerivAt
        (fun z : ℂ => ∏ p ∈ S, ((|x p.2 - x p.1| : ℝ) : ℂ) ^ (2 * z))
        ((∑ p ∈ S, 2 * Complex.log ((|x p.2 - x p.1| : ℝ) : ℂ)) *
          ∏ p ∈ S, ((|x p.2 - x p.1| : ℝ) : ℂ) ^ (2 * γ)) γ := by
      have h1 := HasDerivAt.finsetProd (u := S)
        (f := fun p (z : ℂ) => ((|x p.2 - x p.1| : ℝ) : ℂ) ^ (2 * z))
        (f' := fun p => 2 * Complex.log ((|x p.2 - x p.1| : ℝ) : ℂ) *
          ((|x p.2 - x p.1| : ℝ) : ℂ) ^ (2 * γ))
        (fun p hp => by
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have hd_ne : ((|x p.2 - x p.1| : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (abs_pos.mpr (sub_ne_zero.mpr (fun h => hlt.ne (hinj h).symm))).ne'
          have hlin : HasDerivAt (fun z : ℂ => 2 * z) 2 γ := by
            simpa using (hasDerivAt_id γ).const_mul (2 : ℂ)
          exact (hlin.const_cpow (Or.inl hd_ne)).congr_deriv (by ring))
      have hfun : (∏ p ∈ S, fun z : ℂ => ((|x p.2 - x p.1| : ℝ) : ℂ) ^ (2 * z)) =
          fun z : ℂ => ∏ p ∈ S, ((|x p.2 - x p.1| : ℝ) : ℂ) ^ (2 * z) := by
        ext z; simp
      rw [hfun] at h1
      refine h1.congr_deriv ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpeel : (∏ q ∈ S, ((|x q.2 - x q.1| : ℝ) : ℂ) ^ (2 * γ)) =
          ((|x p.2 - x p.1| : ℝ) : ℂ) ^ (2 * γ) *
            ∏ q ∈ S.erase p, ((|x q.2 - x q.1| : ℝ) : ℂ) ^ (2 * γ) :=
        (Finset.mul_prod_erase S _ hp).symm
      rw [hpeel]; ring
    refine (hprod.const_mul _).congr_deriv ?_
    unfold cubeWeight; rw [hprod_S]; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
    hbound hbound_int hderiv).2
  have heq : (fun γ => ∫ x in unitCube N, F γ x) = fun γ => cubeInt N 0 α β γ := by
    ext γ; simp [F, cubeInt]
  rw [heq] at hres
  exact hres.differentiableAt.differentiableWithinAt

/-- Helper: `Complex.Gamma ∘ affine` is differentiable whenever real part is positive. -/
private lemma differentiableAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z :=
  Complex.differentiableAt_Gamma z fun m hm => by
    have : z.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
    linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma differentiableOn_finsetProd {ι : Type*} (s : Finset ι) (U : Set ℂ)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma differentiableOn_selbergRHS_alpha (N : ℕ) {β γ : ℂ} (hβ : 0 ≤ β.re) (hγ : 0 ≤ γ.re) :
    DifferentiableOn ℂ (fun α => selbergRHS N α β γ) {α : ℂ | 0 < α.re} := by
  unfold selbergRHS
  refine differentiableOn_finsetProd _ _ _ fun j _ α hα => ?_
  have hα' : 0 < α.re := hα
  have h1 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + 1 + (j : ℂ) * γ)) α := by
    have ha : DifferentiableAt ℂ (fun z : ℂ => z + 1 + (j : ℂ) * γ) α :=
      ((differentiableAt_id.add (differentiableAt_const _)).add (differentiableAt_const _))
    exact (differentiableAt_Gamma_of_re_pos (by simp; nlinarith [Nat.cast_nonneg (α := ℝ) j])).comp α ha
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ)) α := by
    have ha : DifferentiableAt ℂ (fun z : ℂ => z + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ) α :=
      (((differentiableAt_id.add (differentiableAt_const _)).add (differentiableAt_const _)).add
        (differentiableAt_const _))
    exact (differentiableAt_Gamma_of_re_pos
      (by simp; nlinarith [Nat.cast_nonneg (α := ℝ) (N - 1 + j)])).comp α ha
  have hne : Complex.Gamma (α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ) * Complex.Gamma (1 + γ) ≠ 0 :=
    mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp; nlinarith [Nat.cast_nonneg (α := ℝ) (N - 1 + j)]))
      (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  exact (((h1.mul (differentiableAt_const _)).mul (differentiableAt_const _)).div
    (h2.mul (differentiableAt_const _)) hne).differentiableWithinAt

lemma differentiableOn_selbergRHS_beta (N : ℕ) {α γ : ℂ} (hα : 0 ≤ α.re) (hγ : 0 ≤ γ.re) :
    DifferentiableOn ℂ (fun β => selbergRHS N α β γ) {β : ℂ | 0 < β.re} := by
  have heq : (fun β => selbergRHS N α β γ) = fun β => selbergRHS N β α γ := by
    ext β; unfold selbergRHS
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ = β + α + 2 + ((N - 1 + j : ℕ) : ℂ) * γ := by ring
    rw [h1, mul_comm (Complex.Gamma (α + 1 + (j : ℂ) * γ)) (Complex.Gamma (β + 1 + (j : ℂ) * γ))]
  rw [heq]
  exact differentiableOn_selbergRHS_alpha N hα hγ

lemma differentiableOn_selbergRHS_gamma (N : ℕ) {α β : ℂ} (hα : 0 ≤ α.re) (hβ : 0 ≤ β.re) :
    DifferentiableOn ℂ (fun γ => selbergRHS N α β γ) {γ : ℂ | 0 < γ.re} := by
  unfold selbergRHS
  refine differentiableOn_finsetProd _ _ _ fun j _ γ hγ => ?_
  have hγ' : 0 < γ.re := hγ
  have h1 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (α + 1 + (j : ℂ) * z)) γ :=
    (differentiableAt_Gamma_of_re_pos (by simp; nlinarith [Nat.cast_nonneg (α := ℝ) j])).comp γ
      ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (β + 1 + (j : ℂ) * z)) γ :=
    (differentiableAt_Gamma_of_re_pos (by simp; nlinarith [Nat.cast_nonneg (α := ℝ) j])).comp γ
      ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
  have h3 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (1 + ((j + 1 : ℕ) : ℂ) * z)) γ :=
    (differentiableAt_Gamma_of_re_pos (by simp; nlinarith [Nat.cast_nonneg (α := ℝ) j])).comp γ
      ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
  have h4 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * z)) γ :=
    (differentiableAt_Gamma_of_re_pos
      (by simp; nlinarith [Nat.cast_nonneg (α := ℝ) (N - 1 + j)])).comp γ
      ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
  have h5 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (1 + z)) γ :=
    (differentiableAt_Gamma_of_re_pos (by simp; linarith)).comp γ
      ((differentiableAt_const _).add differentiableAt_id)
  have hne : Complex.Gamma (α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ) * Complex.Gamma (1 + γ) ≠ 0 :=
    mul_ne_zero
      (Complex.Gamma_ne_zero_of_re_pos (by simp; nlinarith [Nat.cast_nonneg (α := ℝ) (N - 1 + j)]))
      (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  exact (((h1.mul h2).mul h3).div (h4.mul h5) hne).differentiableWithinAt

/-- 1D identity theorem on a half-plane `{z : ℂ | c < z.re}` from agreement on `{r : ℝ | 1 < r}`
(when `c < 2`). -/
lemma eqOn_halfPlane_of_eq_real_gt_one {c : ℝ} (hc : c < 2) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | c < z.re})
    (hg : DifferentiableOn ℂ g {z : ℂ | c < z.re})
    (hreal : ∀ r : ℝ, 1 < r → f (r : ℂ) = g (r : ℂ)) :
    Set.EqOn f g {z : ℂ | c < z.re} := by
  let U : Set ℂ := {z : ℂ | c < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change c < (a • x + b • y).re
    change c < x.re at hx; change c < y.re at hy
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hca : a * c + b * c = c := by nlinarith
    have hlt1 : a * c ≤ a * x.re := mul_le_mul_of_nonneg_left hx.le ha
    have hlt2 : b * c ≤ b * y.re := mul_le_mul_of_nonneg_left hy.le hb
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have : a * c < a * x.re := mul_lt_mul_of_pos_left hx ha'
      linarith
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  have h2U : (2 : ℂ) ∈ U := by change c < (2 : ℂ).re; simpa using hc
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), f z = g z := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    rcases hV with ⟨W, hW_open, h2W, hsub⟩
    rcases Metric.isOpen_iff.mp hW_open (2 : ℂ) h2W with ⟨ε, hε, hball⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let r : ℝ := 2 + ((k : ℝ) + 1)⁻¹
    have hr1 : 1 < r := by dsimp only [r]; linarith [inv_pos.mpr hk_pos]
    have hne : (r : ℂ) ≠ (2 : ℂ) := by
      intro heq
      have : r = 2 := Complex.ofReal_injective heq
      dsimp only [r] at this
      linarith [inv_pos.mpr hk_pos]
    have hdist : dist (r : ℂ) (2 : ℂ) < ε := by
      have : (r : ℂ) - (2 : ℂ) = (((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)) := by dsimp only [r]; push_cast; ring
      rw [dist_eq_norm, this, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
      rw [inv_lt_comm₀ hk_pos hε]
      have h1 : 1 / ε = ε⁻¹ := one_div ε
      linarith
    exact ⟨(r : ℂ), hsub ⟨hball hdist, hne⟩, hreal r hr1⟩
  exact (hf.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hU_open) hU_conn h2U hfreq

/-- DCT continuity of `b ↦ cubeIntReal N a b c` at `b = 0⁺`. -/
lemma tendsto_cubeIntReal_beta_zero (N : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Tendsto (fun b : ℝ => cubeIntReal N a b c) (𝓝[>] (0 : ℝ)) (𝓝 (cubeIntReal N a 0 c)) := by
  have hfin : volume (unitCube N) < ⊤ := by rw [volume_unitCube]; exact ENNReal.one_lt_top
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
    (integrableOn_const (C := (1 : ℝ)) hfin.ne) ?_
  · exact Filter.Eventually.of_forall fun b => (measurable_cubeWeightReal N a b c).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with b hb
    filter_upwards [ae_restrict_mem (measurableSet_unitCube N)] with x hx
    rw [Real.norm_of_nonneg (cubeWeightReal_nonneg hx)]
    exact cubeWeightReal_le_one ha hb.le hc hx
  · filter_upwards [ae_restrict_mem (measurableSet_unitCube N)] with x hx
    unfold cubeWeightReal
    refine Tendsto.mul_const _ ?_
    refine tendsto_finsetProd _ fun i _ => ?_
    refine Tendsto.const_mul _ ?_
    have h1x : 0 < 1 - x i := by linarith [(hx i (Set.mem_univ i)).2]
    have hc_rpow : ContinuousAt (fun b : ℝ => (1 - x i) ^ b) 0 :=
      (Real.continuous_const_rpow h1x.ne').continuousAt
    exact hc_rpow.tendsto.mono_left nhdsWithin_le_nhds

/-- Continuity of `b ↦ selbergRHSReal N a b c` at `b = 0⁺`. -/
lemma tendsto_selbergRHSReal_beta_zero (N : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Tendsto (fun b : ℝ => selbergRHSReal N a b c) (𝓝[>] (0 : ℝ)) (𝓝 (selbergRHSReal N a 0 c)) := by
  have hGamma_cont : ∀ s : ℝ, 0 < s → ContinuousAt Real.Gamma s := by
    intro s hs
    have h1 : ContinuousAt (fun t : ℝ => (Complex.Gamma (t : ℂ)).re) s :=
      Complex.continuous_re.continuousAt.comp
        ((differentiableAt_Gamma_of_re_pos (by simpa using hs)).continuousAt.comp
          Complex.continuous_ofReal.continuousAt)
    have heq : (fun t : ℝ => (Complex.Gamma (t : ℂ)).re) = Real.Gamma := by
      ext t; rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    rwa [heq] at h1
  unfold selbergRHSReal
  refine tendsto_finsetProd _ fun j _ => ?_
  refine Tendsto.div ?_ ?_ ?_
  · refine Tendsto.mul_const _ (Tendsto.const_mul _ ?_)
    have hpos : 0 < (0 : ℝ) + 1 + (j : ℝ) * c := by positivity
    have hlin : Continuous (fun b : ℝ => b + 1 + (j : ℝ) * c) :=
      (continuous_id.add continuous_const).add continuous_const
    have hc1 : ContinuousAt (fun b : ℝ => Real.Gamma (b + 1 + (j : ℝ) * c)) 0 :=
      ContinuousAt.comp (f := fun b : ℝ => b + 1 + (j : ℝ) * c) (g := Real.Gamma)
        (hGamma_cont _ hpos) (hlin.continuousAt (x := (0 : ℝ)))
    exact hc1.tendsto.mono_left nhdsWithin_le_nhds
  · refine Tendsto.mul_const _ ?_
    have hpos : 0 < a + (0 : ℝ) + 2 + ((N - 1 + j : ℕ) : ℝ) * c := by positivity
    have hlin : Continuous (fun b : ℝ => a + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c) :=
      ((continuous_const.add continuous_id).add continuous_const).add continuous_const
    have hc2 : ContinuousAt (fun b : ℝ => Real.Gamma (a + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c)) 0 :=
      ContinuousAt.comp (f := fun b : ℝ => a + b + 2 + ((N - 1 + j : ℕ) : ℝ) * c) (g := Real.Gamma)
        (hGamma_cont _ hpos) (hlin.continuousAt (x := (0 : ℝ)))
    exact hc2.tendsto.mono_left nhdsWithin_le_nhds
  · exact (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by linarith))).ne'

/-- Real `β = 0` simplex rescaling step `x_i = t * u_i`:
`cubeIntReal (n + 1) a 0 c = (a + 1 + n * c)⁻¹ * cubeIntReal n a (2 * c) c`. -/
lemma cubeIntReal_beta_zero_step (n : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    cubeIntReal (n + 1) a 0 c = (a + 1 + (n : ℝ) * c)⁻¹ * cubeIntReal n a (2 * c) c := by
  -- Express `cubeIntReal m a b c` as `m! * ∫ x in simplex m, cubeWeightReal m a b c x`
  have hfact : ∀ (m : ℕ) (a' b' c' : ℝ), 0 ≤ a' → 0 ≤ b' → 0 ≤ c' →
      cubeIntReal m a' b' c' =
        (m.factorial : ℝ) * ∫ x in OMA.S_mo_423992.simplex m, cubeWeightReal m a' b' c' x := by
    intro m a' b' c' ha' hb' hc'
    apply Complex.ofReal_injective
    push_cast
    have hof : (∫ x in OMA.S_mo_423992.simplex m, (cubeWeightReal m a' b' c' x : ℂ)) =
        ((∫ x in OMA.S_mo_423992.simplex m, cubeWeightReal m a' b' c' x : ℝ) : ℂ) :=
      integral_ofReal
    rw [ofReal_cubeIntReal, ← hof]
    have hsym := integral_unitCube_symm_eq_factorial_mul_selbergLike (N := m)
      (1 : MvPolynomial (Fin m) ℂ) (by intro σ; simp)
      (α := (a' : ℂ)) (β := (b' : ℂ)) (γ := (c' : ℂ))
      (by simpa using ha') (by simpa using hb') (by simpa using hc')
    have hLHS : cubeInt m 0 (a' : ℂ) (b' : ℂ) (c' : ℂ) =
        ∫ x in unitCube m, MvPolynomial.eval (fun i => (x i : ℂ)) (1 : MvPolynomial (Fin m) ℂ) *
          cubeWeight m (a' : ℂ) (b' : ℂ) (c' : ℂ) x := by
      unfold cubeInt; simp
    rw [hLHS, hsym]
    congr 1
    unfold OMA.S_mo_423992.selbergLike
    have hmeas_s : MeasurableSet (OMA.S_mo_423992.simplex m) := by
      have hEq : OMA.S_mo_423992.simplex m = unitCube m ∩
          ⋂ (i : Fin m) (j : Fin m) (_ : i < j), {x : Fin m → ℝ | x i < x j} := by
        ext x
        simp only [OMA.S_mo_423992.simplex, unitCube, Set.mem_ofPred_eq, Set.mem_inter_iff,
          Set.mem_univ_pi, Set.mem_Ioo, Set.mem_iInter, StrictMono]
      rw [hEq]
      exact (measurableSet_unitCube m).inter (MeasurableSet.iInter fun i =>
        MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))
    refine setIntegral_congr_fun hmeas_s fun x hx => ?_
    rw [integrand_eq_eval_mul_cubeWeight (1 : MvPolynomial (Fin m) ℂ) _ _ _ hx, map_one, one_mul]
    have hxU : x ∈ unitCube m := fun i _ => hx.1 i
    exact (ofReal_cubeWeightReal hxU).symm
  rw [hfact (n + 1) a 0 c ha.le le_rfl hc.le, hfact n a (2 * c) c ha.le (by linarith) hc.le]
  -- Split off `t = x (Fin.last n)` using `MeasurableEquiv.piFinSuccAbove ... (Fin.last n)`
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have he_symm_last : ∀ (t : ℝ) (y : Fin n → ℝ), e.symm (t, y) (Fin.last n) = t := by
    intro t y; simp [e]
  have he_symm_cast : ∀ (t : ℝ) (y : Fin n → ℝ) (i : Fin n),
      e.symm (t, y) (Fin.castSucc i) = y i := by
    intro t y i
    have h1 : Fin.castSucc i = (Fin.last n).succAbove i := (congrFun Fin.succAbove_last i).symm
    rw [h1]
    simp [e]
  have he_fst : ∀ x : Fin (n + 1) → ℝ, (e x).1 = x (Fin.last n) := fun _ => rfl
  have he_snd : ∀ (x : Fin (n + 1) → ℝ) (i : Fin n), (e x).2 i = x (Fin.castSucc i) := fun x i => by
    change x ((Fin.last n).succAbove i) = x (Fin.castSucc i)
    rw [Fin.succAbove_last]
  let T : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ p.1 • OMA.S_mo_423992.simplex n}
  have hpre : e ⁻¹' T = OMA.S_mo_423992.simplex (n + 1) := by
    ext x
    simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, he_fst, Set.mem_Ioo, Set.mem_smul_set,
      OMA.S_mo_423992.simplex]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, u, ⟨huI, huM⟩, htu⟩
      have hcast : ∀ i : Fin n, x (Fin.castSucc i) = x (Fin.last n) * u i := by
        intro i
        have := congrFun htu i
        rw [he_snd] at this
        simpa [Pi.smul_apply, smul_eq_mul] using this.symm
      refine ⟨fun k => ?_, ?_⟩
      · refine Fin.lastCases ⟨ht0, ht1⟩ (fun i => ?_) k
        rw [hcast i]
        exact ⟨mul_pos ht0 (huI i).1, by nlinarith [(huI i).2]⟩
      · intro k₁ k₂ hk
        revert hk
        refine Fin.lastCases ?_ (fun i₂ => ?_) k₂
        · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun i₁ _ => ?_) k₁
          rw [hcast i₁]; nlinarith [(huI i₁).2]
        · refine Fin.lastCases (fun h => absurd h (not_lt.mpr (Fin.le_last _))) (fun i₁ h => ?_) k₁
          rw [hcast i₁, hcast i₂]
          exact mul_lt_mul_of_pos_left (huM (Fin.castSucc_lt_castSucc_iff.mp h)) ht0
    · rintro ⟨hxI, hxM⟩
      have ht0 : 0 < x (Fin.last n) := (hxI (Fin.last n)).1
      refine ⟨hxI (Fin.last n), fun i => x (Fin.castSucc i) / x (Fin.last n), ⟨?_, ?_⟩, ?_⟩
      · intro i
        have hlt : x (Fin.castSucc i) < x (Fin.last n) := hxM (Fin.castSucc_lt_last i)
        exact ⟨div_pos (hxI _).1 ht0, (div_lt_one ht0).mpr hlt⟩
      · intro i₁ i₂ hij
        exact div_lt_div_of_pos_right (hxM (Fin.castSucc_lt_castSucc_iff.mpr hij)) ht0
      · ext i
        rw [he_snd]
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_div_cancel₀ _ ht0.ne'
  have hmeas_simp_succ : MeasurableSet (OMA.S_mo_423992.simplex (n + 1)) := by
    have hEq : OMA.S_mo_423992.simplex (n + 1) = unitCube (n + 1) ∩
        ⋂ (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : i < j), {x : Fin (n + 1) → ℝ | x i < x j} := by
      ext x
      simp only [OMA.S_mo_423992.simplex, unitCube, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_univ_pi, Set.mem_Ioo, Set.mem_iInter, StrictMono]
    rw [hEq]
    exact (measurableSet_unitCube (n + 1)).inter (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))
  have hset := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun p => cubeWeightReal (n + 1) a 0 c (e.symm p)) T
  rw [hpre] at hset
  simp only [MeasurableEquiv.symm_apply_apply] at hset
  have hT_meas : MeasurableSet T := by
    have h1 : T = e.symm ⁻¹' OMA.S_mo_423992.simplex (n + 1) := by
      ext p; simp [← hpre]
    rw [h1]
    exact e.symm.measurable hmeas_simp_succ
  have h_int_T : IntegrableOn (fun p => cubeWeightReal (n + 1) a 0 c (e.symm p)) T volume := by
    have h1 := hmp.integrableOn_comp_preimage e.measurableEmbedding
      (f := fun p => cubeWeightReal (n + 1) a 0 c (e.symm p)) (s := T)
    rw [hpre] at h1
    have hcomp : ((fun p => cubeWeightReal (n + 1) a 0 c (e.symm p)) ∘ e) =
        cubeWeightReal (n + 1) a 0 c := by ext x; simp
    rw [hcomp] at h1
    exact h1.mp ((integrableOn_cubeWeightReal ha.le le_rfl hc.le).mono_set (fun x hx i _ => hx.1 i))
  have hfub : (∫ x in OMA.S_mo_423992.simplex (n + 1), cubeWeightReal (n + 1) a 0 c x) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        ∫ y in t • OMA.S_mo_423992.simplex n, cubeWeightReal (n + 1) a 0 c (e.symm (t, y)) := by
    rw [hset, ← integral_indicator hT_meas]
    change ∫ p, T.indicator (fun p => cubeWeightReal (n + 1) a 0 c (e.symm p)) p ∂(volume.prod volume) = _
    have h_int_ind : Integrable (T.indicator (fun p => cubeWeightReal (n + 1) a 0 c (e.symm p)))
        (volume.prod volume) := (integrable_indicator_iff hT_meas).mpr h_int_T
    rw [integral_prod _ h_int_ind]
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      have hmeas_ts : MeasurableSet (t • OMA.S_mo_423992.simplex n) := by
        have hEq : t • OMA.S_mo_423992.simplex n = {y : Fin n → ℝ | (t, y) ∈ T} := by
          ext y
          simp only [Set.mem_ofPred_eq, T]
          exact ⟨fun hy => ⟨ht, hy⟩, fun h => h.2⟩
        rw [hEq]
        exact hT_meas.preimage (measurable_const.prodMk measurable_id)
      rw [← integral_indicator hmeas_ts]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      by_cases hy : y ∈ t • OMA.S_mo_423992.simplex n
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show (t, y) ∈ T from ⟨ht, hy⟩)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show (t, y) ∉ T from fun h => hy h.2)]
    · rw [Set.indicator_of_notMem ht]
      have hzero : ∀ y : Fin n → ℝ,
          T.indicator (fun p => cubeWeightReal (n + 1) a 0 c (e.symm p)) (t, y) = 0 := fun y =>
        Set.indicator_of_notMem (show (t, y) ∉ T from fun h => ht h.1) _
      simp [hzero]
  -- Evaluate inner integral via `y = t • u` (`Measure.integral_comp_smul_of_nonneg`)!
  have hinner : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∫ y in t • OMA.S_mo_423992.simplex n, cubeWeightReal (n + 1) a 0 c (e.symm (t, y))) =
        t ^ ((n + 1 : ℝ) * (a + 1 + (n : ℝ) * c) - 1) *
          ∫ u in OMA.S_mo_423992.simplex n, cubeWeightReal n a (2 * c) c u := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hmeas_s : MeasurableSet (OMA.S_mo_423992.simplex n) := by
      have hEq : OMA.S_mo_423992.simplex n = unitCube n ∩
          ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {x : Fin n → ℝ | x i < x j} := by
        ext x
        simp only [OMA.S_mo_423992.simplex, unitCube, Set.mem_ofPred_eq, Set.mem_inter_iff,
          Set.mem_univ_pi, Set.mem_Ioo, Set.mem_iInter, StrictMono]
      rw [hEq]
      exact (measurableSet_unitCube n).inter (MeasurableSet.iInter fun i =>
        MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))
    have hmeas_ts : MeasurableSet (t • OMA.S_mo_423992.simplex n) := by
      have hEq : t • OMA.S_mo_423992.simplex n = (fun y : Fin n → ℝ => t⁻¹ • y) ⁻¹' OMA.S_mo_423992.simplex n := by
        ext y
        simp only [Set.mem_smul_set, Set.mem_preimage]
        constructor
        · rintro ⟨u, hu, rfl⟩; simpa [smul_smul, inv_mul_cancel₀ ht0.ne'] using hu
        · intro hy; exact ⟨t⁻¹ • y, hy, by simp [smul_smul, mul_inv_cancel₀ ht0.ne']⟩
      rw [hEq]
      exact hmeas_s.preimage (measurable_id.const_smul t⁻¹)
    rw [← integral_indicator hmeas_ts]
    let g : (Fin n → ℝ) → ℝ :=
      (t • OMA.S_mo_423992.simplex n).indicator fun y => cubeWeightReal (n + 1) a 0 c (e.symm (t, y))
    have hsmul := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin n → ℝ)) g t (hR := ht0.le)
    rw [Module.finrank_fin_fun ℝ, smul_eq_mul] at hsmul
    have hchg : (∫ y, g y) = t ^ n * ∫ u, g (t • u) := by
      rw [hsmul, ← mul_assoc, mul_inv_cancel₀ (pow_pos ht0 n).ne', one_mul]
    change ∫ y, g y = _
    rw [hchg]
    have hg_eval : ∀ u : Fin n → ℝ, g (t • u) =
        (OMA.S_mo_423992.simplex n).indicator
          (fun u => t ^ ((n + 1 : ℝ) * a + (n : ℝ) * (n + 1 : ℝ) * c) *
            cubeWeightReal n a (2 * c) c u) u := by
      intro u
      dsimp only [g]
      have hmem_iff : t • u ∈ t • OMA.S_mo_423992.simplex n ↔ u ∈ OMA.S_mo_423992.simplex n :=
        ⟨fun ⟨v, hv, hvu⟩ => by
          have : v = u := smul_right_injective (Fin n → ℝ) ht0.ne' hvu
          rwa [← this], fun hu => ⟨u, hu, rfl⟩⟩
      by_cases hu : u ∈ OMA.S_mo_423992.simplex n
      · rw [Set.indicator_of_mem (hmem_iff.mpr hu), Set.indicator_of_mem hu]
        unfold cubeWeightReal
        -- Factor out `t^a` from each `x_i^a`, `(1-x_i)^0 = 1`
        have hP1 : (∏ i : Fin (n + 1), (e.symm (t, t • u) i ^ a * (1 - e.symm (t, t • u) i) ^ (0 : ℝ))) =
            t ^ ((n + 1 : ℝ) * a) * ∏ i : Fin n, u i ^ a := by
          simp only [Real.rpow_zero, mul_one]
          rw [Fin.prod_univ_castSucc, he_symm_last]
          have hcast : ∀ i : Fin n, e.symm (t, t • u) (Fin.castSucc i) ^ a = t ^ a * u i ^ a := by
            intro i
            rw [he_symm_cast, Pi.smul_apply, smul_eq_mul, Real.mul_rpow ht0.le (hu.1 i).1.le]
          simp_rw [hcast, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have htpow : (t ^ a) ^ n * t ^ a = t ^ ((n + 1 : ℝ) * a) := by
            rw [← Real.rpow_natCast (t ^ a) n, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
            congr 1; ring
          calc
            (t ^ a) ^ n * (∏ i : Fin n, u i ^ a) * t ^ a
                = ((t ^ a) ^ n * t ^ a) * ∏ i : Fin n, u i ^ a := by ring
            _ = t ^ ((n + 1 : ℝ) * a) * ∏ i : Fin n, u i ^ a := by rw [htpow]
        -- Factor out `t^(2c)` from every pair `m < k` in `Fin (n + 1)`
        have hP2 : (∏ m : Fin (n + 1), ∏ k ∈ Finset.Ioi m,
            |e.symm (t, t • u) k - e.symm (t, t • u) m| ^ (2 * c)) =
            t ^ ((n : ℝ) * (n + 1 : ℝ) * c) *
              (∏ i : Fin n, (1 - u i) ^ (2 * c)) *
              (∏ m : Fin n, ∏ k ∈ Finset.Ioi m, |u k - u m| ^ (2 * c)) := by
          rw [Fin.prod_univ_castSucc]
          have hlast_empty : Finset.Ioi (Fin.last n) = ∅ := by
            ext k; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false]
            exact not_lt.mpr (Fin.le_last k)
          rw [hlast_empty, Finset.prod_empty, mul_one]
          have hsplit_m : ∀ m : Fin n,
              (∏ k ∈ Finset.Ioi (Fin.castSucc m),
                |e.symm (t, t • u) k - e.symm (t, t • u) (Fin.castSucc m)| ^ (2 * c)) =
              (t ^ (2 * c) * (1 - u m) ^ (2 * c)) *
                ∏ k ∈ Finset.Ioi m, (t ^ (2 * c) * |u k - u m| ^ (2 * c)) := by
            intro m
            have hmem_last : Fin.last n ∈ Finset.Ioi (Fin.castSucc m) :=
              Finset.mem_Ioi.mpr (Fin.castSucc_lt_last m)
            rw [← Finset.mul_prod_erase _ _ hmem_last]
            congr 1
            · rw [he_symm_last, he_symm_cast, Pi.smul_apply, smul_eq_mul]
              have heq : t - t * u m = t * (1 - u m) := by ring
              rw [heq, abs_mul, abs_of_pos ht0, abs_of_pos (sub_pos.mpr (hu.1 m).2),
                Real.mul_rpow ht0.le (sub_pos.mpr (hu.1 m).2).le]
            · symm
              refine Finset.prod_bij (fun k _ => Fin.castSucc k) ?_ ?_ ?_ ?_
              · intro k hk
                exact Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last k).ne,
                  Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Ioi.mp hk))⟩
              · intro _ _ _ _ h; exact Fin.castSucc_inj.mp h
              · intro k hk
                rcases Finset.mem_erase.mp hk with ⟨hne, hgt⟩
                have hk_lt : k.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt)
                  (fun h => hne (Fin.ext h))
                refine ⟨⟨k.val, hk_lt⟩, Finset.mem_Ioi.mpr ?_, Fin.ext rfl⟩
                have hgt' : m.castSucc < k := Finset.mem_Ioi.mp hgt
                exact Fin.mk_lt_mk.mpr (Fin.lt_def.mp hgt')
              · intro k _
                rw [he_symm_cast, he_symm_cast, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
                have heq : t * u k - t * u m = t * (u k - u m) := by ring
                rw [heq, abs_mul, abs_of_pos ht0, Real.mul_rpow ht0.le (abs_nonneg _)]
          simp_rw [hsplit_m, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hcard_sum : ∑ m : Fin n, (Finset.Ioi m).card = n * (n - 1) / 2 := by
            have h1 : ∀ m : Fin n, (Finset.Ioi m).card = n - 1 - m.val := by
              intro m
              have hEq : (Finset.Ioi m).card = (Finset.Ioo m.val n).card := by
                refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
                · intro k hk
                  have hlt : m < k := Finset.mem_Ioi.mp hk
                  exact Finset.mem_Ioo.mpr ⟨Fin.lt_def.mp hlt, k.isLt⟩
                · intro _ _ _ _ h; exact Fin.ext h
                · intro j hj
                  rcases Finset.mem_Ioo.mp hj with ⟨h1, h2⟩
                  exact ⟨⟨j, h2⟩, Finset.mem_Ioi.mpr h1, rfl⟩
              rw [hEq, Nat.card_Ioo]; omega
            simp_rw [h1]
            have hsum_range : (∑ m : Fin n, (n - 1 - m.val)) = ∑ j ∈ Finset.range n, j := by
              rw [Fin.sum_univ_eq_sum_range (fun m => n - 1 - m) n]
              refine Finset.sum_bij (fun m _ => n - 1 - m) ?_ ?_ ?_ ?_
              · intro m hm; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega)
              · intro m₁ hm₁ m₂ hm₂ h
                have h1 := Finset.mem_range.mp hm₁; have h2 := Finset.mem_range.mp hm₂; omega
              · intro j hj
                have hj' := Finset.mem_range.mp hj
                exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
              · intro _ _; rfl
            rw [hsum_range, Finset.sum_range_id]
          have hpow_tot : (t ^ (2 * c)) ^ n * (∏ m : Fin n, (t ^ (2 * c)) ^ (Finset.Ioi m).card) =
              t ^ ((n : ℝ) * (n + 1 : ℝ) * c) := by
            rw [Finset.prod_pow_eq_pow_sum, hcard_sum, ← pow_add, ← Real.rpow_natCast (t ^ (2 * c)),
              ← Real.rpow_mul ht0.le]
            congr 1
            have h2div : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
              have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
              exact Nat.mul_div_cancel' heven
            have hnat : 2 * (n + n * (n - 1) / 2) = n * (n + 1) := by
              rw [mul_add, h2div]
              cases n with
              | zero => simp
              | succ k => simp; ring
            have hreal : ((n + n * (n - 1) / 2 : ℕ) : ℝ) * 2 = (n : ℝ) * ((n : ℝ) + 1) := by
              have := congrArg (Nat.cast (R := ℝ)) hnat
              push_cast at this ⊢; linarith
            calc
              2 * c * ((n + n * (n - 1) / 2 : ℕ) : ℝ)
                  = (((n + n * (n - 1) / 2 : ℕ) : ℝ) * 2) * c := by ring
              _ = (n : ℝ) * ((n : ℝ) + 1) * c := by rw [hreal]
          calc
            (t ^ (2 * c)) ^ n * (∏ x : Fin n, (1 - u x) ^ (2 * c)) *
                ((∏ x : Fin n, (t ^ (2 * c)) ^ (Finset.Ioi x).card) *
                  ∏ x : Fin n, ∏ k ∈ Finset.Ioi x, |u k - u x| ^ (2 * c))
                = ((t ^ (2 * c)) ^ n * ∏ x : Fin n, (t ^ (2 * c)) ^ (Finset.Ioi x).card) *
                    (∏ x : Fin n, (1 - u x) ^ (2 * c)) *
                    (∏ x : Fin n, ∏ k ∈ Finset.Ioi x, |u k - u x| ^ (2 * c)) := by ring
            _ = t ^ ((n : ℝ) * (n + 1 : ℝ) * c) * (∏ x : Fin n, (1 - u x) ^ (2 * c)) *
                  (∏ x : Fin n, ∏ k ∈ Finset.Ioi x, |u k - u x| ^ (2 * c)) := by rw [hpow_tot]
        rw [hP1, hP2]
        have hprod_u : (∏ i : Fin n, u i ^ a) * (∏ i : Fin n, (1 - u i) ^ (2 * c)) =
            ∏ i : Fin n, (u i ^ a * (1 - u i) ^ (2 * c)) := (Finset.prod_mul_distrib).symm
        calc
          t ^ ((n + 1 : ℝ) * a) * (∏ i : Fin n, u i ^ a) *
              (t ^ ((n : ℝ) * (n + 1 : ℝ) * c) * (∏ i : Fin n, (1 - u i) ^ (2 * c)) *
                ∏ m : Fin n, ∏ k ∈ Finset.Ioi m, |u k - u m| ^ (2 * c))
              = (t ^ ((n + 1 : ℝ) * a) * t ^ ((n : ℝ) * (n + 1 : ℝ) * c)) *
                  (((∏ i : Fin n, u i ^ a) * (∏ i : Fin n, (1 - u i) ^ (2 * c))) *
                    ∏ m : Fin n, ∏ k ∈ Finset.Ioi m, |u k - u m| ^ (2 * c)) := by ring
          _ = t ^ ((n + 1 : ℝ) * a + (n : ℝ) * (n + 1 : ℝ) * c) *
                ((∏ i : Fin n, (u i ^ a * (1 - u i) ^ (2 * c))) *
                  ∏ m : Fin n, ∏ k ∈ Finset.Ioi m, |u k - u m| ^ (2 * c)) := by
                rw [← Real.rpow_add ht0, hprod_u]
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp hu), Set.indicator_of_notMem hu]
    simp_rw [hg_eval]
    rw [integral_indicator hmeas_s, integral_const_mul, ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast t n, ← Real.rpow_add ht0]
    congr 1; ring
  rw [hfub, setIntegral_congr_fun measurableSet_Ioo hinner, integral_mul_const]
  -- Evaluate `∫ t in Ioo 0 1, t ^ (E - 1) = 1 / E`!
  let E : ℝ := (n + 1 : ℝ) * (a + 1 + (n : ℝ) * c)
  have hE : 0 < E := by dsimp only [E]; positivity
  have ht_int : (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (E - 1)) = E⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [integral_rpow (Or.inl (by linarith : -1 < E - 1))]
    have hE1 : E - 1 + 1 = E := by ring
    rw [hE1, Real.one_rpow, Real.zero_rpow hE.ne', sub_zero, one_div]
  rw [ht_int]
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℝ)) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac]
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have ha_nc : a + 1 + (n : ℝ) * c ≠ 0 := by positivity
  dsimp only [E]
  field_simp [hn1, ha_nc]

/-- Exact matching `β = 0` identity for `selbergRHSReal`. -/
lemma selbergRHSReal_beta_zero_step (n : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    selbergRHSReal (n + 1) a 0 c = (a + 1 + (n : ℝ) * c)⁻¹ * selbergRHSReal n a (2 * c) c := by
  unfold selbergRHSReal
  have hden_ne : ∀ j ∈ Finset.range n,
      Real.Gamma (a + 2 * c + 2 + ((n - 1 + j : ℕ) : ℝ) * c) * Real.Gamma (1 + c) ≠ 0 :=
    fun j _ => (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by linarith))).ne'
  have hden_ne' : ∀ j ∈ Finset.range (n + 1),
      Real.Gamma (a + 0 + 2 + ((n + 1 - 1 + j : ℕ) : ℝ) * c) * Real.Gamma (1 + c) ≠ 0 :=
    fun j _ => (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by linarith))).ne'
  -- Split numerator and denominator products separately
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  -- Simplify `(n + 1 - 1 + j)` and `(n - 1 + j)`
  have hA : (∏ j ∈ Finset.range (n + 1), Real.Gamma (a + 1 + (j : ℝ) * c)) =
      (∏ j ∈ Finset.range n, Real.Gamma (a + 1 + (j : ℝ) * c)) * Real.Gamma (a + 1 + (n : ℝ) * c) :=
    Finset.prod_range_succ _ n
  have hC : (∏ j ∈ Finset.range (n + 1), Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) * c)) =
      (∏ j ∈ Finset.range n, Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) * c)) *
        Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) * c) :=
    Finset.prod_range_succ _ n
  have hB : (∏ j ∈ Finset.range (n + 1), Real.Gamma (0 + 1 + (j : ℝ) * c)) *
      Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) * c) =
      (∏ j ∈ Finset.range n, Real.Gamma (2 * c + 1 + (j : ℝ) * c)) * Real.Gamma (1 + c) := by
    cases n with
    | zero => simp [Real.Gamma_one]
    | succ k =>
      rw [Finset.prod_range_succ' _ (k + 1)]
      have h0 : Real.Gamma (0 + 1 + ((0 : ℕ) : ℝ) * c) = 1 := by simp [Real.Gamma_one]
      rw [h0, mul_one, Finset.prod_range_succ' _ k]
      have h1 : Real.Gamma (0 + 1 + (((0 + 1 : ℕ) : ℝ)) * c) = Real.Gamma (1 + c) := by
        push_cast; ring_nf
      rw [h1]
      have hshift : (∏ j ∈ Finset.range k, Real.Gamma (0 + 1 + (((j + 1 + 1 : ℕ) : ℝ)) * c)) *
          Real.Gamma (1 + ((k + 1 + 1 : ℕ) : ℝ) * c) =
          ∏ j ∈ Finset.range (k + 1), Real.Gamma (2 * c + 1 + (j : ℝ) * c) := by
        rw [Finset.prod_range_succ]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_; congr 1; push_cast; ring
        · congr 1; push_cast; ring
      calc
        (∏ j ∈ Finset.range k, Real.Gamma (0 + 1 + (((j + 1 + 1 : ℕ) : ℝ)) * c)) *
            Real.Gamma (1 + c) * Real.Gamma (1 + ((k + 1 + 1 : ℕ) : ℝ) * c)
            = ((∏ j ∈ Finset.range k, Real.Gamma (0 + 1 + (((j + 1 + 1 : ℕ) : ℝ)) * c)) *
                Real.Gamma (1 + ((k + 1 + 1 : ℕ) : ℝ) * c)) * Real.Gamma (1 + c) := by ring
        _ = (∏ j ∈ Finset.range (k + 1), Real.Gamma (2 * c + 1 + (j : ℝ) * c)) *
              Real.Gamma (1 + c) := by rw [hshift]
  have hD : (∏ j ∈ Finset.range (n + 1), Real.Gamma (a + 0 + 2 + ((n + 1 - 1 + j : ℕ) : ℝ) * c)) =
      Real.Gamma (a + 2 + (n : ℝ) * c) *
        ∏ j ∈ Finset.range n, Real.Gamma (a + 2 * c + 2 + ((n - 1 + j : ℕ) : ℝ) * c) := by
    rw [Finset.prod_range_succ']
    have h0 : Real.Gamma (a + 0 + 2 + ((n + 1 - 1 + 0 : ℕ) : ℝ) * c) =
        Real.Gamma (a + 2 + (n : ℝ) * c) := by
      congr 1; simp
    rw [h0, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    cases n with
    | zero => exact (Nat.not_lt_zero j (Finset.mem_range.mp ‹_›)).elim
    | succ k =>
      have e1 : k + 1 + 1 - 1 + (j + 1) = k + j + 2 := by omega
      have e2 : k + 1 - 1 + j = k + j := by omega
      rw [e1, e2]; push_cast; ring
  have hGamma_step : Real.Gamma (a + 2 + (n : ℝ) * c) =
      (a + 1 + (n : ℝ) * c) * Real.Gamma (a + 1 + (n : ℝ) * c) := by
    have heq : a + 2 + (n : ℝ) * c = (a + 1 + (n : ℝ) * c) + 1 := by ring
    rw [heq, Real.Gamma_add_one (by positivity)]
  rw [hA, hC, hD, hGamma_step, pow_succ]
  have hp1 : Real.Gamma (1 + c) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hp2 : Real.Gamma (a + 1 + (n : ℝ) * c) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hp3 : a + 1 + (n : ℝ) * c ≠ 0 := by positivity
  have hp4 : (∏ j ∈ Finset.range n, Real.Gamma (a + 2 * c + 2 + ((n - 1 + j : ℕ) : ℝ) * c)) ≠ 0 :=
    (Finset.prod_pos fun j _ => Real.Gamma_pos_of_pos (by positivity)).ne'
  have hp5 : Real.Gamma (1 + c) ^ n ≠ 0 := pow_ne_zero n hp1
  calc
    (∏ j ∈ Finset.range n, Real.Gamma (a + 1 + (j : ℝ) * c)) * Real.Gamma (a + 1 + (n : ℝ) * c) *
        (∏ j ∈ Finset.range (n + 1), Real.Gamma (0 + 1 + (j : ℝ) * c)) *
        ((∏ j ∈ Finset.range n, Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) * c)) *
          Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) * c)) /
        ((a + 1 + (n : ℝ) * c) * Real.Gamma (a + 1 + (n : ℝ) * c) *
          (∏ j ∈ Finset.range n, Real.Gamma (a + 2 * c + 2 + ((n - 1 + j : ℕ) : ℝ) * c)) *
          (Real.Gamma (1 + c) ^ n * Real.Gamma (1 + c)))
        = (∏ j ∈ Finset.range n, Real.Gamma (a + 1 + (j : ℝ) * c)) *
            Real.Gamma (a + 1 + (n : ℝ) * c) *
            ((∏ j ∈ Finset.range (n + 1), Real.Gamma (0 + 1 + (j : ℝ) * c)) *
              Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) * c)) *
            (∏ j ∈ Finset.range n, Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) * c)) /
          ((a + 1 + (n : ℝ) * c) * Real.Gamma (a + 1 + (n : ℝ) * c) *
            (∏ j ∈ Finset.range n, Real.Gamma (a + 2 * c + 2 + ((n - 1 + j : ℕ) : ℝ) * c)) *
            (Real.Gamma (1 + c) ^ n * Real.Gamma (1 + c))) := by ring
    _ = (∏ j ∈ Finset.range n, Real.Gamma (a + 1 + (j : ℝ) * c)) *
            Real.Gamma (a + 1 + (n : ℝ) * c) *
            ((∏ j ∈ Finset.range n, Real.Gamma (2 * c + 1 + (j : ℝ) * c)) * Real.Gamma (1 + c)) *
            (∏ j ∈ Finset.range n, Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) * c)) /
          ((a + 1 + (n : ℝ) * c) * Real.Gamma (a + 1 + (n : ℝ) * c) *
            (∏ j ∈ Finset.range n, Real.Gamma (a + 2 * c + 2 + ((n - 1 + j : ℕ) : ℝ) * c)) *
            (Real.Gamma (1 + c) ^ n * Real.Gamma (1 + c))) := by rw [hB]
    _ = (a + 1 + (n : ℝ) * c)⁻¹ *
          ((∏ j ∈ Finset.range n, Real.Gamma (a + 1 + (j : ℝ) * c)) *
            (∏ j ∈ Finset.range n, Real.Gamma (2 * c + 1 + (j : ℝ) * c)) *
            (∏ j ∈ Finset.range n, Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) * c)) /
            ((∏ j ∈ Finset.range n, Real.Gamma (a + 2 * c + 2 + ((n - 1 + j : ℕ) : ℝ) * c)) *
              Real.Gamma (1 + c) ^ n)) := by
          set PA := ∏ j ∈ Finset.range n, Real.Gamma (a + 1 + (j : ℝ) * c)
          set PB := ∏ j ∈ Finset.range n, Real.Gamma (2 * c + 1 + (j : ℝ) * c)
          set PC := ∏ j ∈ Finset.range n, Real.Gamma (1 + ((j + 1 : ℕ) : ℝ) * c)
          set PD := ∏ j ∈ Finset.range n, Real.Gamma (a + 2 * c + 2 + ((n - 1 + j : ℕ) : ℝ) * c)
          field_simp [hp1, hp2, hp3, hp4, hp5]

/-- Selberg's exact integral formula for all real `a, b, c > 1`. -/
lemma cubeIntReal_eq_selbergRHSReal :
    ∀ (N : ℕ) {a b c : ℝ}, 1 < a → 1 < b → 1 < c →
      cubeIntReal N a b c = selbergRHSReal N a b c := by
  intro N
  induction N with
  | zero =>
    intro a b c _ _ _
    simp [cubeIntReal, cubeWeightReal, selbergRHSReal, Measure.real, volume_unitCube]
  | succ n ih =>
    intro a b c ha hb hc
    -- Let `C = cubeIntReal (n + 1) 2 2 c / selbergRHSReal (n + 1) 2 2 c`.
    let C : ℝ := cubeIntReal (n + 1) 2 2 c / selbergRHSReal (n + 1) 2 2 c
    -- First show `cubeInt (n + 1) 0 2 β c = C * selbergRHS (n + 1) 2 β c` for ALL `0 < β.re`!
    have hbeta_pos : ∀ β : ℂ, 0 < β.re →
        cubeInt (n + 1) 0 2 β (c : ℂ) = (C : ℂ) * selbergRHS (n + 1) 2 β (c : ℂ) := by
      have hEqOn := eqOn_halfPlane_of_eq_real_gt_one (c := 0) (by norm_num)
        (differentiableOn_cubeInt_beta (n + 1) (α := 2) (γ := (c : ℂ)) (by norm_num) (by simp; linarith))
        ((differentiableOn_selbergRHS_beta (n + 1) (α := 2) (γ := (c : ℂ))
          (by norm_num) (by simp; linarith)).const_mul (C : ℂ))
        (fun r hr => by
          have hrat := ratio_indep_alpha_beta (n + 1) (by norm_num : (1 : ℝ) < 2) hr hc
          have hs_ne := (selbergRHSReal_pos (n + 1) 2 r c (by norm_num) (by linarith) (by linarith)).ne'
          have hreal : cubeIntReal (n + 1) 2 r c = C * selbergRHSReal (n + 1) 2 r c := by
            dsimp only [C]; rw [← hrat, div_mul_cancel₀ _ hs_ne]
          have := congrArg (fun x : ℝ => (x : ℂ)) hreal
          push_cast at this
          rw [ofReal_cubeIntReal, ofReal_selbergRHSReal] at this
          simpa using this)
      exact fun β hβ => hEqOn hβ
    -- Restrict to real `b' > 0` and pass `b' → 0⁺`!
    have hb_real : ∀ b' : ℝ, 0 < b' →
        cubeIntReal (n + 1) 2 b' c = C * selbergRHSReal (n + 1) 2 b' c := by
      intro b' hb'
      apply Complex.ofReal_injective
      push_cast
      rw [ofReal_cubeIntReal, ofReal_selbergRHSReal]
      simpa using hbeta_pos (b' : ℂ) (by simpa using hb')
    have hlim1 := tendsto_cubeIntReal_beta_zero (n + 1) (a := 2) (c := c) (by norm_num) (by linarith)
    have hlim2 := (tendsto_selbergRHSReal_beta_zero (n + 1) (a := 2) (c := c)
      (by norm_num) (by linarith)).const_mul C
    have h0 : cubeIntReal (n + 1) 2 0 c = C * selbergRHSReal (n + 1) 2 0 c :=
      tendsto_nhds_unique (hlim1.congr' (by
        filter_upwards [self_mem_nhdsWithin] with b' hb'
        exact hb_real b' hb')) hlim2
    -- Apply the `β = 0` rescaling step and the induction hypothesis at `(2, 2*c, c)`!
    rw [cubeIntReal_beta_zero_step n (by norm_num) (by linarith),
      selbergRHSReal_beta_zero_step n (by norm_num) (by linarith),
      ih (a := 2) (b := 2 * c) (c := c) (by norm_num) (by linarith) hc] at h0
    have hpos_rhs : 0 < (2 + 1 + (n : ℝ) * c)⁻¹ * selbergRHSReal n 2 (2 * c) c :=
      mul_pos (inv_pos.mpr (by positivity))
        (selbergRHSReal_pos n 2 (2 * c) c (by norm_num) (by linarith) (by linarith))
    have hC1 : C = 1 := by
      have : (1 : ℝ) * ((2 + 1 + (n : ℝ) * c)⁻¹ * selbergRHSReal n 2 (2 * c) c) =
          C * ((2 + 1 + (n : ℝ) * c)⁻¹ * selbergRHSReal n 2 (2 * c) c) := by
        simpa [one_mul, mul_assoc] using h0
      exact (mul_right_cancel₀ hpos_rhs.ne' this).symm
    have hrat := ratio_indep_alpha_beta (n + 1) ha hb hc
    have h1 : cubeIntReal (n + 1) a b c / selbergRHSReal (n + 1) a b c = 1 := hrat.trans hC1
    exact (div_eq_one_iff_eq (selbergRHSReal_pos (n + 1) a b c (by linarith) (by linarith) (by linarith)).ne').mp h1

/-- Selberg's exact integral formula on `{1 < α.re, 1 < β.re, 1 < γ.re}` via three sequential
1D identity-theorem extensions. -/
theorem cubeInt_zero_eq_selbergRHS (N : ℕ) {α β γ : ℂ}
    (hα : 1 < α.re) (hβ : 1 < β.re) (hγ : 1 < γ.re) :
    cubeInt N 0 α β γ = selbergRHS N α β γ := by
  have hsub : {z : ℂ | 1 < z.re} ⊆ {z : ℂ | 0 < z.re} := fun z (hz : 1 < z.re) =>
    show (0 : ℝ) < z.re by linarith
  -- Step 1: Complex `α` (`1 < α.re`), real `b, c > 1`
  have h1 : ∀ {α' : ℂ}, 1 < α'.re → ∀ {b c : ℝ}, 1 < b → 1 < c →
      cubeInt N 0 α' (b : ℂ) (c : ℂ) = selbergRHS N α' (b : ℂ) (c : ℂ) := by
    intro α' hα' b c hb hc
    have hEq := eqOn_halfPlane_of_eq_real_gt_one (c := 1) (by norm_num)
      ((differentiableOn_cubeInt_alpha N (β := (b : ℂ)) (γ := (c : ℂ))
        (by simp; linarith) (by simp; linarith)).mono hsub)
      ((differentiableOn_selbergRHS_alpha N (β := (b : ℂ)) (γ := (c : ℂ))
        (by simp; linarith) (by simp; linarith)).mono hsub)
      (fun a ha => by
        rw [← ofReal_cubeIntReal, ← ofReal_selbergRHSReal,
          cubeIntReal_eq_selbergRHSReal N ha hb hc])
    exact hEq hα'
  -- Step 2: Complex `α, β` (`1 < α.re, 1 < β.re`), real `c > 1`
  have h2 : ∀ {α' β' : ℂ}, 1 < α'.re → 1 < β'.re → ∀ {c : ℝ}, 1 < c →
      cubeInt N 0 α' β' (c : ℂ) = selbergRHS N α' β' (c : ℂ) := by
    intro α' β' hα' hβ' c hc
    have hEq := eqOn_halfPlane_of_eq_real_gt_one (c := 1) (by norm_num)
      ((differentiableOn_cubeInt_beta N (α := α') (γ := (c : ℂ))
        (by linarith) (by simp; linarith)).mono hsub)
      ((differentiableOn_selbergRHS_beta N (α := α') (γ := (c : ℂ))
        (by linarith) (by simp; linarith)).mono hsub)
      (fun b hb => h1 hα' hb hc)
    exact hEq hβ'
  -- Step 3: Complex `α, β, γ` (`1 < α.re, 1 < β.re, 1 < γ.re`)
  have hEq := eqOn_halfPlane_of_eq_real_gt_one (c := 1) (by norm_num)
    ((differentiableOn_cubeInt_gamma N (α := α) (β := β)
      (by linarith) (by linarith)).mono hsub)
    ((differentiableOn_selbergRHS_gamma N (α := α) (β := β)
      (by linarith) (by linarith)).mono hsub)
    (fun c hc => h2 hα hβ hc)
  exact hEq hγ

/-- For every `z : ℂ` with `0 < z.re`,
`Complex.Gamma (z + 1) * Complex.sin (Real.pi * z) = Real.pi * z * (Complex.Gamma (1 - z))⁻¹`,
including at positive integer values of `z` where both sides vanish. -/
lemma Gamma_add_one_mul_sin_pi {z : ℂ} (hz : 0 < z.re) :
    Complex.Gamma (z + 1) * Complex.sin (Real.pi * z) =
      (Real.pi : ℂ) * z * (Complex.Gamma (1 - z))⁻¹ := by
  have hz_ne : z ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
  rw [Complex.Gamma_add_one z hz_ne]
  by_cases hsin : Complex.sin (Real.pi * z) = 0
  · rw [hsin, mul_zero]
    rcases Complex.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hzk : z = (k : ℂ) := by
      have : (Real.pi : ℂ) * z = (Real.pi : ℂ) * (k : ℂ) := by rw [hk]; ring
      exact mul_left_cancel₀ hpi this
    have hk_pos : 0 < k := by
      have : (0 : ℝ) < (k : ℝ) := by simpa [hzk] using hz
      exact_mod_cast this
    have hk1 : 0 ≤ k - 1 := by omega
    have h1z : (1 : ℂ) - z = -(((k - 1).toNat : ℕ) : ℂ) := by
      rw [hzk]
      have hnat : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg hk1
      have hc : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
        exact_mod_cast hnat
      rw [hc]; ring
    rw [h1z, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero]
  · have hrefl := Complex.Gamma_mul_Gamma_one_sub z
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hG1_ne : Complex.Gamma (1 - z) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hrefl
      exact div_ne_zero hpi hsin hrefl.symm
    have hG_sin : Complex.Gamma z * Complex.sin (Real.pi * z) =
        (Real.pi : ℂ) * (Complex.Gamma (1 - z))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hG1_ne]
      calc
        Complex.Gamma z * Complex.sin (Real.pi * z) * Complex.Gamma (1 - z)
            = (Complex.Gamma z * Complex.Gamma (1 - z)) * Complex.sin (Real.pi * z) := by ring
        _ = ((Real.pi : ℂ) / Complex.sin (Real.pi * z)) * Complex.sin (Real.pi * z) := by rw [hrefl]
        _ = (Real.pi : ℂ) := div_mul_cancel₀ _ hsin
    calc
      z * Complex.Gamma z * Complex.sin (Real.pi * z)
          = z * (Complex.Gamma z * Complex.sin (Real.pi * z)) := by ring
      _ = z * ((Real.pi : ℂ) * (Complex.Gamma (1 - z))⁻¹) := by rw [hG_sin]
      _ = (Real.pi : ℂ) * z * (Complex.Gamma (1 - z))⁻¹ := by ring

/-- Rising factorial absorption into `Complex.Gamma`:
for `0 < z.re` and `M : ℕ`, `(∏ r ∈ range M, (z + r)) * Γ(z) = Γ(z + M)`. -/
lemma prod_add_nat_mul_Gamma {z : ℂ} (hz : 0 < z.re) :
    ∀ M : ℕ, (∏ r ∈ Finset.range M, (z + (r : ℂ))) * Complex.Gamma z =
      Complex.Gamma (z + (M : ℂ)) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_range_succ, mul_assoc, mul_comm (z + (M : ℂ)), ← mul_assoc, ih]
    have hne : z + (M : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) M]
    have hstep := Complex.Gamma_add_one (z + (M : ℂ)) hne
    have hadd : z + ((M + 1 : ℕ) : ℂ) = z + (M : ℂ) + 1 := by push_cast; ring
    rw [hadd, hstep]
    ring

/-- Factoring `rectDenom N M α β γ` by `j ∈ range N` and `r ∈ range M`. -/
lemma rectDenom_eq_prod_prod (N M : ℕ) (α β γ : ℂ) :
    rectDenom N M α β γ =
      ∏ j ∈ Finset.range N,
        ∏ r ∈ Finset.range M, ((α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ) + (r : ℂ)) := by
  unfold rectDenom denomProd denomFactor
  rw [Finset.prod_product, Finset.prod_comm]
  cases N with
  | zero => simp
  | succ n =>
    refine Finset.prod_bij (fun l _ => n - l) ?_ ?_ ?_ ?_
    · intro l hl; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hl; omega)
    · intro l₁ hl₁ l₂ hl₂ h
      have h1 := Finset.mem_range.mp hl₁; have h2 := Finset.mem_range.mp hl₂; omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro l hl
      have hl' := Finset.mem_range.mp hl
      refine Finset.prod_congr rfl fun r _ => ?_
      have he : 2 * (n + 1) - l - 2 = n + 1 - 1 + (n - l) := by omega
      rw [he]
      push_cast; ring

/-- The explicit entire function `J(α, β, γ)` solving `selbergLike * sineProd = J`. -/
noncomputable def entireJ (N M : ℕ) (Q : ℂ × ℂ × ℂ → ℂ) (z : ℂ × ℂ × ℂ) : ℂ :=
  let α := z.1
  let β := z.2.1
  let γ := z.2.2
  (Q (α, β, γ) / (N.factorial : ℂ)) *
    ∏ j ∈ Finset.range N,
      ((Real.pi : ℂ) ^ 3 * (α + (j : ℂ) * γ) * (β + (j : ℂ) * γ) * (((j + 1 : ℕ) : ℂ) * γ) *
        (Complex.Gamma (1 - (α + (j : ℂ) * γ)))⁻¹ *
        (Complex.Gamma (1 - (β + (j : ℂ) * γ)))⁻¹ *
        (Complex.Gamma (1 - ((j + 1 : ℕ) : ℂ) * γ))⁻¹ *
        (Complex.Gamma (α + β + 2 + (M : ℂ) + ((N - 1 + j : ℕ) : ℂ) * γ))⁻¹ *
        (Complex.Gamma (1 + γ))⁻¹)

private lemma differentiable_finsetProd_triple {ι : Type*} (s : Finset ι)
    (f : ι → ℂ × ℂ × ℂ → ℂ) (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiable_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma differentiable_entireJ (N M : ℕ) {Q : ℂ × ℂ × ℂ → ℂ} (hQ : Differentiable ℂ Q) :
    Differentiable ℂ (entireJ N M Q) := by
  unfold entireJ
  have h1 : Differentiable ℂ (fun z : ℂ × ℂ × ℂ => z.1) := differentiable_fst
  have h2 : Differentiable ℂ (fun z : ℂ × ℂ × ℂ => z.2.1) := differentiable_fst.comp differentiable_snd
  have h3 : Differentiable ℂ (fun z : ℂ × ℂ × ℂ => z.2.2) := differentiable_snd.comp differentiable_snd
  have hG : Differentiable ℂ (fun w : ℂ => (Complex.Gamma w)⁻¹) := Complex.differentiable_one_div_Gamma
  have hQ' : Differentiable ℂ (fun z : ℂ × ℂ × ℂ => Q (z.1, z.2.1, z.2.2) / (N.factorial : ℂ)) := by
    have h1 : Differentiable ℂ (fun z : ℂ × ℂ × ℂ => Q z * ((N.factorial : ℂ)⁻¹)) :=
      hQ.mul (differentiable_const _)
    simpa [div_eq_mul_inv] using h1
  refine hQ'.mul (differentiable_finsetProd_triple _ _ fun j _ => ?_)
  have hαj : Differentiable ℂ (fun z : ℂ × ℂ × ℂ => z.1 + (j : ℂ) * z.2.2) :=
    h1.add ((differentiable_const _).mul h3)
  have hβj : Differentiable ℂ (fun z : ℂ × ℂ × ℂ => z.2.1 + (j : ℂ) * z.2.2) :=
    h2.add ((differentiable_const _).mul h3)
  have hγj : Differentiable ℂ (fun z : ℂ × ℂ × ℂ => ((j + 1 : ℕ) : ℂ) * z.2.2) :=
    (differentiable_const _).mul h3
  have hsum : Differentiable ℂ (fun z : ℂ × ℂ × ℂ =>
      z.1 + z.2.1 + 2 + (M : ℂ) + ((N - 1 + j : ℕ) : ℂ) * z.2.2) :=
    (((h1.add h2).add (differentiable_const _)).add (differentiable_const _)).add
      ((differentiable_const _).mul h3)
  have h1γ : Differentiable ℂ (fun z : ℂ × ℂ × ℂ => 1 + z.2.2) :=
    (differentiable_const _).add h3
  exact (((((((((differentiable_const _).mul hαj).mul hβj).mul hγj).mul
    (hG.comp ((differentiable_const _).sub hαj))).mul
    (hG.comp ((differentiable_const _).sub hβj))).mul
    (hG.comp ((differentiable_const _).sub hγj))).mul
    (hG.comp hsum)).mul (hG.comp h1γ))

/-- Agreement `selbergLike * sineProd = entireJ` on the positive region `1 < α.re, 1 < β.re, 1 < γ.re`. -/
lemma selbergLike_mul_sineProd_eq_entireJ_of_re_gt_one {N M : ℕ}
    (p : MvPolynomial (Fin N) ℂ) (Q : ℂ × ℂ × ℂ → ℂ)
    (hQ : ∀ α β γ : ℂ, 1 < α.re → 1 < β.re → 1 < γ.re →
      rectDenom N M α β γ * ((N.factorial : ℂ) * OMA.S_mo_423992.selbergLike N p α β γ) =
        Q (α, β, γ) * cubeInt N 0 α β γ)
    {α β γ : ℂ} (hα : 1 < α.re) (hβ : 1 < β.re) (hγ : 1 < γ.re) :
    OMA.S_mo_423992.selbergLike N p α β γ * OMA.S_mo_423992.sineProd N α β γ =
      entireJ N M Q (α, β, γ) := by
  have hfac_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hrect_ne : rectDenom N M α β γ ≠ 0 := by
    rw [rectDenom_eq_prod_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun r _ => ?_
    intro h0
    have := congrArg Complex.re h0
    simp at this
    nlinarith [Nat.cast_nonneg (α := ℝ) (N - 1 + j), Nat.cast_nonneg (α := ℝ) r]
  have hmain := hQ α β γ hα hβ hγ
  rw [cubeInt_zero_eq_selbergRHS N hα hβ hγ] at hmain
  -- Show `selbergRHS N α β γ * sineProd N α β γ = rectDenom N M α β γ * (∏ j, ...)`!
  have hprod_eq : selbergRHS N α β γ * OMA.S_mo_423992.sineProd N α β γ =
      rectDenom N M α β γ *
        ∏ j ∈ Finset.range N,
          ((Real.pi : ℂ) ^ 3 * (α + (j : ℂ) * γ) * (β + (j : ℂ) * γ) * (((j + 1 : ℕ) : ℂ) * γ) *
            (Complex.Gamma (1 - (α + (j : ℂ) * γ)))⁻¹ *
            (Complex.Gamma (1 - (β + (j : ℂ) * γ)))⁻¹ *
            (Complex.Gamma (1 - ((j + 1 : ℕ) : ℂ) * γ))⁻¹ *
            (Complex.Gamma (α + β + 2 + (M : ℂ) + ((N - 1 + j : ℕ) : ℂ) * γ))⁻¹ *
            (Complex.Gamma (1 + γ))⁻¹) := by
    rw [rectDenom_eq_prod_prod]
    unfold selbergRHS OMA.S_mo_423992.sineProd OMA.S_mo_423992.s
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hz1 : 0 < (α + (j : ℂ) * γ).re := by simp; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hz2 : 0 < (β + (j : ℂ) * γ).re := by simp; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hz3 : 0 < (((j + 1 : ℕ) : ℂ) * γ).re := by simp; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hzD : 0 < (α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ).re := by
      simp; nlinarith [Nat.cast_nonneg (α := ℝ) (N - 1 + j)]
    have h1 := Gamma_add_one_mul_sin_pi hz1
    have h2 := Gamma_add_one_mul_sin_pi hz2
    have h3 := Gamma_add_one_mul_sin_pi hz3
    have hP := prod_add_nat_mul_Gamma hzD M
    have he1 : α + 1 + (j : ℂ) * γ = (α + (j : ℂ) * γ) + 1 := by ring
    have he2 : β + 1 + (j : ℂ) * γ = (β + (j : ℂ) * γ) + 1 := by ring
    have he3 : 1 + ((j + 1 : ℕ) : ℂ) * γ = ((j + 1 : ℕ) : ℂ) * γ + 1 := by ring
    have he3' : ((j : ℂ) + 1) * γ = ((j + 1 : ℕ) : ℂ) * γ := by push_cast; ring
    have heD : α + β + 2 + (M : ℂ) + ((N - 1 + j : ℕ) : ℂ) * γ =
        (α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ) + (M : ℂ) := by ring
    have hGD_ne : Complex.Gamma (α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos hzD
    have hGDM_ne : Complex.Gamma (α + β + 2 + (M : ℂ) + ((N - 1 + j : ℕ) : ℂ) * γ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by
        simp; nlinarith [Nat.cast_nonneg (α := ℝ) (N - 1 + j), Nat.cast_nonneg (α := ℝ) M])
    have hG1γ_ne : Complex.Gamma (1 + γ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [he1, he2, he3, he3', heD]
    have hnum : (Complex.Gamma (α + (j : ℂ) * γ + 1) * Complex.Gamma (β + (j : ℂ) * γ + 1) *
        Complex.Gamma (((j + 1 : ℕ) : ℂ) * γ + 1)) *
        (Complex.sin (Real.pi * (α + (j : ℂ) * γ)) *
         Complex.sin (Real.pi * (β + (j : ℂ) * γ)) *
         Complex.sin (Real.pi * (((j + 1 : ℕ) : ℂ) * γ))) =
        (Real.pi : ℂ) ^ 3 * (α + (j : ℂ) * γ) * (β + (j : ℂ) * γ) * (((j + 1 : ℕ) : ℂ) * γ) *
          (Complex.Gamma (1 - (α + (j : ℂ) * γ)))⁻¹ *
          (Complex.Gamma (1 - (β + (j : ℂ) * γ)))⁻¹ *
          (Complex.Gamma (1 - ((j + 1 : ℕ) : ℂ) * γ))⁻¹ := by
      calc
        _ = (Complex.Gamma (α + (j : ℂ) * γ + 1) * Complex.sin (Real.pi * (α + (j : ℂ) * γ))) *
            (Complex.Gamma (β + (j : ℂ) * γ + 1) * Complex.sin (Real.pi * (β + (j : ℂ) * γ))) *
            (Complex.Gamma (((j + 1 : ℕ) : ℂ) * γ + 1) * Complex.sin (Real.pi * (((j + 1 : ℕ) : ℂ) * γ))) := by ring
        _ = ((Real.pi : ℂ) * (α + (j : ℂ) * γ) * (Complex.Gamma (1 - (α + (j : ℂ) * γ)))⁻¹) *
            ((Real.pi : ℂ) * (β + (j : ℂ) * γ) * (Complex.Gamma (1 - (β + (j : ℂ) * γ)))⁻¹) *
            ((Real.pi : ℂ) * (((j + 1 : ℕ) : ℂ) * γ) * (Complex.Gamma (1 - ((j + 1 : ℕ) : ℂ) * γ))⁻¹) := by
              rw [h1, h2, h3]
        _ = _ := by ring
    have hpoch : (∏ r ∈ Finset.range M, (α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ + (r : ℂ))) *
        (Complex.Gamma ((α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ) + (M : ℂ)))⁻¹ =
        (Complex.Gamma (α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ))⁻¹ := by
      rw [← hP, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (by
          intro h0; rw [h0, zero_mul] at hP
          rw [← heD] at hP; exact hGDM_ne hP.symm), one_mul]
    rw [div_mul_eq_mul_div, hnum]
    set Num := (Real.pi : ℂ) ^ 3 * (α + (j : ℂ) * γ) * (β + (j : ℂ) * γ) * (((j + 1 : ℕ) : ℂ) * γ) *
      (Complex.Gamma (1 - (α + (j : ℂ) * γ)))⁻¹ *
      (Complex.Gamma (1 - (β + (j : ℂ) * γ)))⁻¹ *
      (Complex.Gamma (1 - ((j + 1 : ℕ) : ℂ) * γ))⁻¹
    calc
      Num / (Complex.Gamma (α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ) * Complex.Gamma (1 + γ))
          = Num * (Complex.Gamma (α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ))⁻¹ *
              (Complex.Gamma (1 + γ))⁻¹ := by rw [div_eq_mul_inv, mul_inv]; ring
      _ = Num * ((∏ r ∈ Finset.range M, (α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ + (r : ℂ))) *
            (Complex.Gamma (α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ + (M : ℂ)))⁻¹) *
            (Complex.Gamma (1 + γ))⁻¹ := by rw [hpoch]
      _ = (∏ r ∈ Finset.range M, (α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ + (r : ℂ))) *
            (Num * (Complex.Gamma (α + β + 2 + ((N - 1 + j : ℕ) : ℂ) * γ + (M : ℂ)))⁻¹ *
              (Complex.Gamma (1 + γ))⁻¹) := by ring
  have hmul_eq : (rectDenom N M α β γ * (N.factorial : ℂ)) *
      (OMA.S_mo_423992.selbergLike N p α β γ * OMA.S_mo_423992.sineProd N α β γ) =
      (rectDenom N M α β γ * (N.factorial : ℂ)) * entireJ N M Q (α, β, γ) := by
    set ProdJ := ∏ j ∈ Finset.range N,
      ((Real.pi : ℂ) ^ 3 * (α + (j : ℂ) * γ) * (β + (j : ℂ) * γ) * (((j + 1 : ℕ) : ℂ) * γ) *
        (Complex.Gamma (1 - (α + (j : ℂ) * γ)))⁻¹ *
        (Complex.Gamma (1 - (β + (j : ℂ) * γ)))⁻¹ *
        (Complex.Gamma (1 - ((j + 1 : ℕ) : ℂ) * γ))⁻¹ *
        (Complex.Gamma (α + β + 2 + (M : ℂ) + ((N - 1 + j : ℕ) : ℂ) * γ))⁻¹ *
        (Complex.Gamma (1 + γ))⁻¹)
    calc
      (rectDenom N M α β γ * (N.factorial : ℂ)) *
          (OMA.S_mo_423992.selbergLike N p α β γ * OMA.S_mo_423992.sineProd N α β γ)
          = (rectDenom N M α β γ * ((N.factorial : ℂ) * OMA.S_mo_423992.selbergLike N p α β γ)) *
              OMA.S_mo_423992.sineProd N α β γ := by ring
      _ = Q (α, β, γ) * (selbergRHS N α β γ * OMA.S_mo_423992.sineProd N α β γ) := by
            rw [hmain]; ring
      _ = Q (α, β, γ) * (rectDenom N M α β γ * ProdJ) := by rw [hprod_eq]
      _ = (rectDenom N M α β γ * (N.factorial : ℂ)) * ((Q (α, β, γ) / (N.factorial : ℂ)) * ProdJ) := by
            field_simp [hfac_ne]
      _ = (rectDenom N M α β γ * (N.factorial : ℂ)) * entireJ N M Q (α, β, γ) := rfl
  exact mul_left_cancel₀ (mul_ne_zero hrect_ne hfac_ne) hmul_eq

/-- Positive real base `W N x ∈ (0, 1]` on `simplex N` collecting all shift powers `(α+t, β+t, γ+t)`. -/
noncomputable def shiftBase (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  (∏ n : Fin N, x n * (1 - x n)) *
    ∏ m : Fin N, ∏ n ∈ Finset.Ioi m, (x n - x m) ^ 2

lemma shiftBase_pos {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ OMA.S_mo_423992.simplex N) :
    0 < shiftBase N x := by
  unfold shiftBase
  refine mul_pos ?_ ?_
  · refine Finset.prod_pos fun n _ => mul_pos (hx.1 n).1 (sub_pos.mpr (hx.1 n).2)
  · refine Finset.prod_pos fun m _ => Finset.prod_pos fun n hn =>
      sq_pos_of_pos (sub_pos.mpr (hx.2 (Finset.mem_Ioi.mp hn)))

lemma shiftBase_le_one {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ OMA.S_mo_423992.simplex N) :
    shiftBase N x ≤ 1 := by
  unfold shiftBase
  have h1 : ∏ n : Fin N, x n * (1 - x n) ≤ 1 :=
    Finset.prod_le_one (fun n _ => mul_nonneg (hx.1 n).1.le (sub_pos.mpr (hx.1 n).2).le)
      fun n _ => mul_le_one₀ (hx.1 n).2.le (sub_pos.mpr (hx.1 n).2).le (by linarith [(hx.1 n).1])
  have h2 : ∏ m : Fin N, ∏ n ∈ Finset.Ioi m, (x n - x m) ^ 2 ≤ 1 :=
    Finset.prod_le_one (fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _)
      fun m _ => Finset.prod_le_one (fun _ _ => sq_nonneg _) fun n hn => by
        have hpos : 0 < x n - x m := sub_pos.mpr (hx.2 (Finset.mem_Ioi.mp hn))
        have hle1 : x n - x m ≤ 1 := by linarith [(hx.1 n).2, (hx.1 m).1]
        nlinarith
  exact mul_le_one₀ h1
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _) h2

lemma measurable_shiftBase (N : ℕ) : Measurable (shiftBase N) := by
  unfold shiftBase
  refine Measurable.mul ?_ ?_
  · exact Finset.measurable_prod _ fun n _ =>
      (measurable_pi_apply n).mul (measurable_const.sub (measurable_pi_apply n))
  · exact Finset.measurable_prod _ fun m _ => Finset.measurable_prod _ fun n _ =>
      ((measurable_pi_apply n).sub (measurable_pi_apply m)).pow_const 2

/-- Helper: finite product of `(f i : ℂ) ^ t` for nonnegative real `f i` equals `(∏ f i : ℂ) ^ t`. -/
private lemma prod_ofReal_cpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (t : ℂ) :
    (∏ i ∈ s, ((f i : ℝ) : ℂ) ^ t) = (((∏ i ∈ s, f i : ℝ) : ℂ)) ^ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha0 hs0]

/-- Key factorization on `simplex N`:
`integrand N p (α₀ + t) (β₀ + t) (γ₀ + t) x = integrand N p α₀ β₀ γ₀ x * (shiftBase N x : ℂ) ^ t`. -/
lemma integrand_shift_eq {N : ℕ} (p : MvPolynomial (Fin N) ℂ) (α₀ β₀ γ₀ t : ℂ)
    {x : Fin N → ℝ} (hx : x ∈ OMA.S_mo_423992.simplex N) :
    OMA.S_mo_423992.integrand N p (α₀ + t) (β₀ + t) (γ₀ + t) x =
      OMA.S_mo_423992.integrand N p α₀ β₀ γ₀ x * ((shiftBase N x : ℝ) : ℂ) ^ t := by
  unfold OMA.S_mo_423992.integrand shiftBase
  have h1 : (∏ n : Fin N, ((x n : ℂ) ^ (α₀ + t) * (((1 - x n : ℝ) : ℂ)) ^ (β₀ + t))) =
      (∏ n : Fin N, ((x n : ℂ) ^ α₀ * (((1 - x n : ℝ) : ℂ)) ^ β₀)) *
        (((∏ n : Fin N, x n * (1 - x n) : ℝ) : ℂ)) ^ t := by
    rw [← prod_ofReal_cpow Finset.univ (fun n => x n * (1 - x n))
      (fun n _ => mul_nonneg (hx.1 n).1.le (sub_pos.mpr (hx.1 n).2).le) t,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ => ?_
    have hxn : (x n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hx.1 n).1.ne'
    have h1xn : ((1 - x n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr (hx.1 n).2).ne'
    rw [Complex.cpow_add _ _ hxn, Complex.cpow_add _ _ h1xn,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (hx.1 n).1.le (sub_pos.mpr (hx.1 n).2).le]
    ring
  have h2 : (∏ m : Fin N, ∏ n ∈ Finset.Ioi m, (((x n - x m : ℝ) : ℂ)) ^ (2 * (γ₀ + t))) =
      (∏ m : Fin N, ∏ n ∈ Finset.Ioi m, (((x n - x m : ℝ) : ℂ)) ^ (2 * γ₀)) *
        (((∏ m : Fin N, ∏ n ∈ Finset.Ioi m, (x n - x m) ^ 2 : ℝ) : ℂ)) ^ t := by
    rw [← prod_ofReal_cpow Finset.univ (fun m => ∏ n ∈ Finset.Ioi m, (x n - x m) ^ 2)
      (fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _) t, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [← prod_ofReal_cpow (Finset.Ioi m) (fun n => (x n - x m) ^ 2) (fun _ _ => sq_nonneg _) t,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n hn => ?_
    have hpos : 0 < x n - x m := sub_pos.mpr (hx.2 (Finset.mem_Ioi.mp hn))
    have hne : ((x n - x m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hadd : 2 * (γ₀ + t) = 2 * γ₀ + 2 * t := by ring
    have hsq : (((x n - x m : ℝ) : ℂ)) ^ (2 * t) = (((((x n - x m) ^ 2 : ℝ) : ℂ))) ^ t := by
      have h2t : (2 : ℂ) * t = ((2 : ℕ) : ℂ) * t := by norm_num
      rw [h2t, Complex.cpow_nat_mul, sq, sq, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hpos.le hpos.le]
    rw [hadd, Complex.cpow_add _ _ hne, hsq]
  have hnn1 : 0 ≤ ∏ n : Fin N, x n * (1 - x n) :=
    Finset.prod_nonneg fun n _ => mul_nonneg (hx.1 n).1.le (sub_pos.mpr (hx.1 n).2).le
  have hnn2 : 0 ≤ ∏ m : Fin N, ∏ n ∈ Finset.Ioi m, (x n - x m) ^ 2 :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _
  rw [h1, h2, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hnn1 hnn2]
  ring

/-- 1D analytic continuation along `t ↦ (α₀ + t, β₀ + t, γ₀ + t)` (`Re t ≥ 0`) for ANY
`(α₀, β₀, γ₀)` where `integrand N p α₀ β₀ γ₀` is integrable on `simplex N`. -/
theorem selbergLike_mul_sineProd_eq_entireJ {N M : ℕ}
    (p : MvPolynomial (Fin N) ℂ) (Q : ℂ × ℂ × ℂ → ℂ) (hQ_diff : Differentiable ℂ Q)
    (hQ : ∀ α β γ : ℂ, 1 < α.re → 1 < β.re → 1 < γ.re →
      rectDenom N M α β γ * ((N.factorial : ℂ) * OMA.S_mo_423992.selbergLike N p α β γ) =
        Q (α, β, γ) * cubeInt N 0 α β γ)
    (α₀ β₀ γ₀ : ℂ)
    (hint : IntegrableOn (OMA.S_mo_423992.integrand N p α₀ β₀ γ₀) (OMA.S_mo_423992.simplex N)) :
    OMA.S_mo_423992.selbergLike N p α₀ β₀ γ₀ * OMA.S_mo_423992.sineProd N α₀ β₀ γ₀ =
      entireJ N M Q (α₀, β₀, γ₀) := by
  have hmeas_s : MeasurableSet (OMA.S_mo_423992.simplex N) := by
    have hEq : OMA.S_mo_423992.simplex N = unitCube N ∩
        ⋂ (i : Fin N) (j : Fin N) (_ : i < j), {x : Fin N → ℝ | x i < x j} := by
      ext x
      simp only [OMA.S_mo_423992.simplex, unitCube, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_univ_pi, Set.mem_Ioo, Set.mem_iInter, StrictMono]
    rw [hEq]
    exact (measurableSet_unitCube N).inter (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))
  let F : ℂ → (Fin N → ℝ) → ℂ := fun t x =>
    OMA.S_mo_423992.integrand N p α₀ β₀ γ₀ x * ((shiftBase N x : ℝ) : ℂ) ^ t
  let F' : ℂ → (Fin N → ℝ) → ℂ := fun t x =>
    OMA.S_mo_423992.integrand N p α₀ β₀ γ₀ x * ((shiftBase N x : ℝ) : ℂ) ^ t *
      Complex.log ((shiftBase N x : ℝ) : ℂ)
  have hsel_eq : ∀ t : ℂ, OMA.S_mo_423992.selbergLike N p (α₀ + t) (β₀ + t) (γ₀ + t) =
      ∫ x in OMA.S_mo_423992.simplex N, F t x := fun t =>
    setIntegral_congr_fun hmeas_s fun x hx => integrand_shift_eq p α₀ β₀ γ₀ t hx
  -- Step 1: `t ↦ ∫ F t` is holomorphic on `{t : ℂ | 0 < t.re}`!
  have hsel_diff : DifferentiableOn ℂ
      (fun t => OMA.S_mo_423992.selbergLike N p (α₀ + t) (β₀ + t) (γ₀ + t)) {t : ℂ | 0 < t.re} := by
    have heq : (fun t => OMA.S_mo_423992.selbergLike N p (α₀ + t) (β₀ + t) (γ₀ + t)) =
        fun t => ∫ x in OMA.S_mo_423992.simplex N, F t x := funext hsel_eq
    rw [heq]
    intro t₀ ht₀
    have ht₀' : 0 < t₀.re := ht₀
    let δ : ℝ := t₀.re / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hball : Metric.ball t₀ δ ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hδ
    have hre_ball : ∀ t ∈ Metric.ball t₀ δ, δ < t.re := by
      intro t ht
      have hdist : |t.re - t₀.re| ≤ ‖t - t₀‖ := by simpa using Complex.abs_re_le_norm (t - t₀)
      have hlt : ‖t - t₀‖ < δ := by simpa [dist_eq_norm] using ht
      have := (abs_lt.mp (lt_of_le_of_lt hdist hlt)).1
      dsimp only [δ] at this ⊢; linarith
    have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t)
        (volume.restrict (OMA.S_mo_423992.simplex N)) :=
      Filter.Eventually.of_forall fun t =>
        hint.aestronglyMeasurable.mul
          ((Complex.measurable_ofReal.comp (measurable_shiftBase N)).pow_const t).aestronglyMeasurable
    have hF_int : Integrable (F t₀) (volume.restrict (OMA.S_mo_423992.simplex N)) := by
      refine Integrable.mono' hint.norm
        (hint.aestronglyMeasurable.mul
          ((Complex.measurable_ofReal.comp (measurable_shiftBase N)).pow_const t₀).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hmeas_s] with x hx
      dsimp only [F]
      rw [norm_mul]
      have hle := norm_cpow_ofReal_le_one (shiftBase_pos hx).le (shiftBase_le_one hx) ht₀'.le
      calc
        ‖OMA.S_mo_423992.integrand N p α₀ β₀ γ₀ x‖ * ‖((shiftBase N x : ℝ) : ℂ) ^ t₀‖
            ≤ ‖OMA.S_mo_423992.integrand N p α₀ β₀ γ₀ x‖ * 1 :=
              mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        _ = ‖OMA.S_mo_423992.integrand N p α₀ β₀ γ₀ x‖ := mul_one _
    have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (OMA.S_mo_423992.simplex N)) :=
      (hint.aestronglyMeasurable.mul
        ((Complex.measurable_ofReal.comp (measurable_shiftBase N)).pow_const t₀).aestronglyMeasurable).mul
        (Complex.measurable_log.comp (Complex.measurable_ofReal.comp (measurable_shiftBase N))).aestronglyMeasurable
    have hbound_int : Integrable (fun x => (1 / δ) * ‖OMA.S_mo_423992.integrand N p α₀ β₀ γ₀ x‖)
        (volume.restrict (OMA.S_mo_423992.simplex N)) := hint.norm.const_mul (1 / δ)
    have hbound : ∀ᵐ x ∂volume.restrict (OMA.S_mo_423992.simplex N), ∀ t ∈ Metric.ball t₀ δ,
        ‖F' t x‖ ≤ (1 / δ) * ‖OMA.S_mo_423992.integrand N p α₀ β₀ γ₀ x‖ := by
      filter_upwards [ae_restrict_mem hmeas_s] with x hx t ht
      have htre : δ < t.re := hre_ball t ht
      have hWpos := shiftBase_pos hx
      have hWle := shiftBase_le_one hx
      dsimp only [F']
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hWpos,
        ← Complex.ofReal_log hWpos.le, Complex.norm_real, Real.norm_eq_abs]
      have hpow : shiftBase N x ^ t.re ≤ shiftBase N x ^ δ :=
        Real.rpow_le_rpow_of_exponent_ge hWpos hWle htre.le
      have hprod_le : shiftBase N x ^ t.re * |Real.log (shiftBase N x)| ≤ 1 / δ := by
        calc
          shiftBase N x ^ t.re * |Real.log (shiftBase N x)|
              ≤ shiftBase N x ^ δ * |Real.log (shiftBase N x)| :=
                mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
          _ ≤ 1 / δ := rpow_mul_abs_log_le hδ hWpos hWle
      calc
        ‖OMA.S_mo_423992.integrand N p α₀ β₀ γ₀ x‖ * shiftBase N x ^ t.re * |Real.log (shiftBase N x)|
            = (shiftBase N x ^ t.re * |Real.log (shiftBase N x)|) *
                ‖OMA.S_mo_423992.integrand N p α₀ β₀ γ₀ x‖ := by ring
        _ ≤ (1 / δ) * ‖OMA.S_mo_423992.integrand N p α₀ β₀ γ₀ x‖ :=
              mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
    have hderiv : ∀ᵐ x ∂volume.restrict (OMA.S_mo_423992.simplex N), ∀ t ∈ Metric.ball t₀ δ,
        HasDerivAt (fun z => F z x) (F' t x) t := by
      filter_upwards [ae_restrict_mem hmeas_s] with x hx t _
      have hWne : ((shiftBase N x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (shiftBase_pos hx).ne'
      have hc := ((hasDerivAt_id t).const_cpow (c := ((shiftBase N x : ℝ) : ℂ)) (Or.inl hWne)).const_mul
        (OMA.S_mo_423992.integrand N p α₀ β₀ γ₀ x)
      exact hc.congr_deriv (by dsimp only [F', id]; ring)
    exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
      hbound hbound_int hderiv).2).differentiableAt.differentiableWithinAt
  -- Step 2: Both `Φ` and `Ψ` are holomorphic on `{t : ℂ | 0 < t.re}` and agree for large real `t`!
  let Φ : ℂ → ℂ := fun t =>
    OMA.S_mo_423992.selbergLike N p (α₀ + t) (β₀ + t) (γ₀ + t) *
      OMA.S_mo_423992.sineProd N (α₀ + t) (β₀ + t) (γ₀ + t)
  let Ψ : ℂ → ℂ := fun t => entireJ N M Q (α₀ + t, β₀ + t, γ₀ + t)
  have hsine_diff : Differentiable ℂ (fun t : ℂ => OMA.S_mo_423992.sineProd N (α₀ + t) (β₀ + t) (γ₀ + t)) := by
    unfold OMA.S_mo_423992.sineProd OMA.S_mo_423992.s
    have hprod : ∀ s : Finset ℕ, Differentiable ℂ (fun t : ℂ => ∏ j ∈ s,
        Complex.sin (Real.pi * (α₀ + t + (j : ℂ) * (γ₀ + t))) *
        Complex.sin (Real.pi * (β₀ + t + (j : ℂ) * (γ₀ + t))) *
        Complex.sin (Real.pi * (((j : ℂ) + 1) * (γ₀ + t)))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [differentiable_const]
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        have h1 : Differentiable ℂ (fun t : ℂ => Complex.sin (Real.pi * (α₀ + t + (a : ℂ) * (γ₀ + t)))) :=
          Complex.differentiable_sin.comp ((differentiable_const _).mul
            (((differentiable_const _).add differentiable_id).add
              ((differentiable_const _).mul ((differentiable_const _).add differentiable_id))))
        have h2 : Differentiable ℂ (fun t : ℂ => Complex.sin (Real.pi * (β₀ + t + (a : ℂ) * (γ₀ + t)))) :=
          Complex.differentiable_sin.comp ((differentiable_const _).mul
            (((differentiable_const _).add differentiable_id).add
              ((differentiable_const _).mul ((differentiable_const _).add differentiable_id))))
        have h3 : Differentiable ℂ (fun t : ℂ => Complex.sin (Real.pi * (((a : ℂ) + 1) * (γ₀ + t)))) :=
          Complex.differentiable_sin.comp ((differentiable_const _).mul
            ((differentiable_const _).mul ((differentiable_const _).add differentiable_id)))
        exact ((h1.mul h2).mul h3).mul ih
    exact hprod (Finset.range N)
  have hΦ_diff : DifferentiableOn ℂ Φ {t : ℂ | 0 < t.re} :=
    hsel_diff.mul hsine_diff.differentiableOn
  have hΨ_diff : Differentiable ℂ Ψ := by
    have hlin : Differentiable ℂ (fun t : ℂ => (α₀ + t, β₀ + t, γ₀ + t)) :=
      ((differentiable_const _).add differentiable_id).prodMk
        (((differentiable_const _).add differentiable_id).prodMk
          ((differentiable_const _).add differentiable_id))
    exact (differentiable_entireJ N M hQ_diff).comp hlin
  -- Identity theorem on `{t : ℂ | 0 < t.re}` using large real `r > R`
  let R : ℝ := max 2 (max (2 - α₀.re) (max (2 - β₀.re) (2 - γ₀.re)))
  have hR_pos : 0 < R := by
    have : (2 : ℝ) ≤ R := le_max_left _ _
    linarith
  have hEqOn : Set.EqOn Φ Ψ {t : ℂ | 0 < t.re} := by
    let U : Set ℂ := {t : ℂ | 0 < t.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hU_conv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      change (0 : ℝ) < (a • x + b • y).re
      change (0 : ℝ) < x.re at hx; change (0 : ℝ) < y.re at hy
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith
    have hRU : ((R + 1 : ℝ) : ℂ) ∈ U := by change (0 : ℝ) < R + 1; linarith
    have hfreq : ∃ᶠ t in 𝓝[≠] ((R + 1 : ℝ) : ℂ), Φ t = Ψ t := by
      rw [Filter.frequently_iff]
      intro V hV
      rw [mem_nhdsWithin] at hV
      rcases hV with ⟨W, hW_open, hRW, hsub⟩
      rcases Metric.isOpen_iff.mp hW_open _ hRW with ⟨ε, hε, hball⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      let r : ℝ := (R + 1) + ((k : ℝ) + 1)⁻¹
      have hne : (r : ℂ) ≠ ((R + 1 : ℝ) : ℂ) := by
        intro heq
        have : r = R + 1 := Complex.ofReal_injective heq
        dsimp only [r] at this
        linarith [inv_pos.mpr hk_pos]
      have hdist : dist (r : ℂ) ((R + 1 : ℝ) : ℂ) < ε := by
        have : (r : ℂ) - ((R + 1 : ℝ) : ℂ) = (((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)) := by
          dsimp only [r]; push_cast; ring
        rw [dist_eq_norm, this, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
        rw [inv_lt_comm₀ hk_pos hε]
        have h1 : 1 / ε = ε⁻¹ := one_div ε
        linarith
      have hαr : 1 < (α₀ + (r : ℂ)).re := by
        have h2a : 2 - α₀.re ≤ R := (le_max_left _ _).trans (le_max_right _ _)
        simp only [Complex.add_re, Complex.ofReal_re, r]
        linarith [inv_pos.mpr hk_pos]
      have hβr : 1 < (β₀ + (r : ℂ)).re := by
        have h2b : 2 - β₀.re ≤ R :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        simp only [Complex.add_re, Complex.ofReal_re, r]
        linarith [inv_pos.mpr hk_pos]
      have hγr : 1 < (γ₀ + (r : ℂ)).re := by
        have h2c : 2 - γ₀.re ≤ R :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        simp only [Complex.add_re, Complex.ofReal_re, r]
        linarith [inv_pos.mpr hk_pos]
      exact ⟨(r : ℂ), hsub ⟨hball hdist, hne⟩,
        selbergLike_mul_sineProd_eq_entireJ_of_re_gt_one p Q hQ hαr hβr hγr⟩
    exact (hΦ_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
      (hΨ_diff.differentiableOn.analyticOnNhd hU_open) hU_conv.isPreconnected hRU hfreq
  -- Step 3: Pass `r → 0⁺` along `ℝ_{>0}` by DCT!
  have hsel_lim : Tendsto
      (fun r : ℝ => OMA.S_mo_423992.selbergLike N p (α₀ + (r : ℂ)) (β₀ + (r : ℂ)) (γ₀ + (r : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (OMA.S_mo_423992.selbergLike N p α₀ β₀ γ₀)) := by
    have heq : (fun r : ℝ =>
        OMA.S_mo_423992.selbergLike N p (α₀ + (r : ℂ)) (β₀ + (r : ℂ)) (γ₀ + (r : ℂ))) =
        fun r : ℝ => ∫ x in OMA.S_mo_423992.simplex N, F (r : ℂ) x := funext fun r => hsel_eq (r : ℂ)
    rw [heq]
    have h0_eq : OMA.S_mo_423992.selbergLike N p α₀ β₀ γ₀ =
        ∫ x in OMA.S_mo_423992.simplex N, F 0 x := by simpa using hsel_eq 0
    rw [h0_eq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖OMA.S_mo_423992.integrand N p α₀ β₀ γ₀ x‖) ?_ ?_ hint.norm ?_
    · exact Filter.Eventually.of_forall fun r =>
        hint.aestronglyMeasurable.mul
          ((Complex.measurable_ofReal.comp (measurable_shiftBase N)).pow_const (r : ℂ)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [ae_restrict_mem hmeas_s] with x hx
      dsimp only [F]
      rw [norm_mul]
      have hle := norm_cpow_ofReal_le_one (shiftBase_pos hx).le (shiftBase_le_one hx)
        (by simpa using hr.le : (0 : ℝ) ≤ (r : ℂ).re)
      calc
        ‖OMA.S_mo_423992.integrand N p α₀ β₀ γ₀ x‖ * ‖((shiftBase N x : ℝ) : ℂ) ^ (r : ℂ)‖
            ≤ ‖OMA.S_mo_423992.integrand N p α₀ β₀ γ₀ x‖ * 1 :=
              mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        _ = ‖OMA.S_mo_423992.integrand N p α₀ β₀ γ₀ x‖ := mul_one _
    · filter_upwards [ae_restrict_mem hmeas_s] with x hx
      dsimp only [F]
      refine Tendsto.const_mul _ ?_
      have hWne : ((shiftBase N x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (shiftBase_pos hx).ne'
      have hc : ContinuousAt (fun t : ℂ => ((shiftBase N x : ℝ) : ℂ) ^ t) 0 :=
        ((hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl hWne)).continuousAt
      have hc' : ContinuousAt (fun r : ℝ => ((shiftBase N x : ℝ) : ℂ) ^ (r : ℂ)) 0 :=
        ContinuousAt.comp (f := Complex.ofReal) (g := fun t : ℂ => ((shiftBase N x : ℝ) : ℂ) ^ t)
          hc (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ)))
      exact hc'.tendsto.mono_left nhdsWithin_le_nhds
  have hΦ_lim : Tendsto (fun r : ℝ => Φ (r : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (Φ 0)) := by
    have hsine_lim : Tendsto
        (fun r : ℝ => OMA.S_mo_423992.sineProd N (α₀ + (r : ℂ)) (β₀ + (r : ℂ)) (γ₀ + (r : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (OMA.S_mo_423992.sineProd N (α₀ + 0) (β₀ + 0) (γ₀ + 0))) :=
      (hsine_diff.continuous.comp Complex.continuous_ofReal).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact (by simpa [Φ] using hsel_lim.mul hsine_lim)
  have hΨ_lim : Tendsto (fun r : ℝ => Ψ (r : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (Ψ 0)) :=
    (hΨ_diff.continuous.comp Complex.continuous_ofReal).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : Φ 0 = Ψ 0 :=
    tendsto_nhds_unique (hΦ_lim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hEqOn (show (0 : ℝ) < (r : ℂ).re by simpa using hr))) hΨ_lim
  simpa [Φ, Ψ] using h0

end MO423992

theorem OMA.solution : type_of% @OMA.S_mo_423992.main := by
  intro N p hp
  obtain ⟨M, Q, hQ_diff, hQ_eq⟩ := MO423992.exists_entire_rectDenom_mul_selbergLike p hp
  exact ⟨MO423992.entireJ N M Q, MO423992.differentiable_entireJ N M hQ_diff,
    fun α β γ hint => MO423992.selbergLike_mul_sineProd_eq_entireJ p Q hQ_diff hQ_eq α β γ hint⟩
