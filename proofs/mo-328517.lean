import OMAStatements.S_mo_328517
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.Rat

open scoped ENNReal

namespace OMA_mo_328517

noncomputable abbrev H := lp (fun _ : ℝ => ℂ) 2

noncomputable def e (r : ℝ) : H :=
  lp.single 2 r (1 : ℂ)

lemma e_apply (r x : ℝ) : (e r) x = if x = r then 1 else 0 := by
  simp [e, lp.single_apply, Pi.single_apply, eq_comm]

lemma e_apply_self (r : ℝ) : (e r) r = 1 := by
  simp [e, lp.single_apply]

lemma e_ne_zero (r : ℝ) : e r ≠ 0 := by
  intro h
  have h1 := congr_arg (fun y : H => y r) h
  simp [e_apply_self] at h1

lemma norm_e (r : ℝ) : ‖e r‖ = 1 := by
  simp [e, lp.norm_single]

lemma memℓp_mul (f : ℝ → ℂ) (C : ℝ) (hC : ∀ r, ‖f r‖ ≤ C) (x : H) :
    Memℓp (fun r => f r * x r) 2 := by
  have hx := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hx ⊢
  refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
    (hx.mul_left ((max C 0) ^ (2 : ℝ≥0∞).toReal))
  simp only [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  gcongr
  exact le_trans (hC r) (le_max_left _ _)

lemma norm_mul_le (f : ℝ → ℂ) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ r, ‖f r‖ ≤ C) (x : H) :
    ‖(⟨fun r => f r * x r, memℓp_mul f C hC x⟩ : H)‖ ≤ C * ‖x‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hy_pow := lp.norm_rpow_eq_tsum h2 (⟨fun r => f r * x r, memℓp_mul f C hC x⟩ : H)
  have hx_pow := lp.norm_rpow_eq_tsum h2 x
  have hsum_y : Summable (fun r => ‖f r * x r‖ ^ (2 : ℝ≥0∞).toReal) := by
    have := memℓp_mul f C hC x
    rwa [memℓp_gen_iff h2] at this
  have hsum_x : Summable (fun r => ‖x r‖ ^ (2 : ℝ≥0∞).toReal) := by
    have := lp.memℓp x
    rwa [memℓp_gen_iff h2] at this
  have hle : ‖(⟨fun r => f r * x r, memℓp_mul f C hC x⟩ : H)‖ ^ (2 : ℝ≥0∞).toReal ≤
      (C * ‖x‖) ^ (2 : ℝ≥0∞).toReal := by
    rw [hy_pow, Real.mul_rpow hC0 (norm_nonneg x), hx_pow, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun r => ?_) hsum_y (hsum_x.mul_left _)
    simp only [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    gcongr
    exact hC r
  by_contra hlt
  push Not at hlt
  have hlt' : (C * ‖x‖) ^ (2 : ℝ≥0∞).toReal <
      ‖(⟨fun r => f r * x r, memℓp_mul f C hC x⟩ : H)‖ ^ (2 : ℝ≥0∞).toReal :=
    Real.rpow_lt_rpow (by positivity) hlt h2
  linarith

noncomputable def multOp (f : ℝ → ℂ) (hf : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C) : H →L[ℂ] H :=
  let C := max (Classical.choose hf) 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC : ∀ r, ‖f r‖ ≤ C := fun r => le_trans (Classical.choose_spec hf r) (le_max_left _ _)
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun r => f r * x r, memℓp_mul f C hC x⟩
      map_add' := fun x y => by ext r; change f r * (x r + y r) = f r * x r + f r * y r; ring
      map_smul' := fun c x => by ext r; simp [mul_left_comm] }
    C (norm_mul_le f C hC0 hC)

lemma multOp_apply (f : ℝ → ℂ) (hf : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C) (x : H) (r : ℝ) :
    (multOp f hf x) r = f r * x r := rfl

lemma multOp_star (f : ℝ → ℂ) (hf : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C) :
    star (multOp f hf) = multOp (fun r => star (f r))
      ⟨Classical.choose hf, fun r => by simpa using Classical.choose_spec hf r⟩ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  refine ext_inner_left ℂ (fun y => ?_)
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [lp.inner_eq_tsum, multOp_apply, RCLike.inner_apply, map_mul, Complex.star_def]
  congr 1
  ext r
  ring

def isMult (T : H →L[ℂ] H) : Prop :=
  ∃ f : ℝ → ℂ, (∃ C : ℝ, ∀ r, ‖f r‖ ≤ C) ∧ ∀ x r, (T x) r = f r * x r

noncomputable def M : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {T | isMult T}
  mul_mem' := by
    rintro T₁ T₂ ⟨f₁, ⟨C₁, hC₁⟩, h₁⟩ ⟨f₂, ⟨C₂, hC₂⟩, h₂⟩
    refine ⟨fun r => f₁ r * f₂ r, ⟨max C₁ 0 * max C₂ 0, fun r => ?_⟩, fun x r => ?_⟩
    · rw [norm_mul]
      exact mul_le_mul (le_trans (hC₁ r) (le_max_left _ _)) (le_trans (hC₂ r) (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
    · simp [h₁, h₂, mul_assoc]
  one_mem' := ⟨fun _ => 1, ⟨1, fun _ => by simp⟩, fun x r => by simp⟩
  add_mem' := by
    rintro T₁ T₂ ⟨f₁, ⟨C₁, hC₁⟩, h₁⟩ ⟨f₂, ⟨C₂, hC₂⟩, h₂⟩
    refine ⟨fun r => f₁ r + f₂ r, ⟨C₁ + C₂, fun r => ?_⟩, fun x r => ?_⟩
    · exact le_trans (norm_add_le _ _) (add_le_add (hC₁ r) (hC₂ r))
    · simp [h₁, h₂, add_mul]
  zero_mem' := ⟨fun _ => 0, ⟨0, fun _ => by simp⟩, fun x r => by simp⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, ⟨‖c‖, fun _ => le_rfl⟩, fun x r => by
    simp [Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro T ⟨f, hf, hT⟩
    have hEq : T = multOp f hf := by ext x r; exact hT x r
    rw [hEq, multOp_star]
    exact ⟨fun r => star (f r), ⟨Classical.choose hf, fun r => by simpa using Classical.choose_spec hf r⟩,
      fun x r => rfl⟩

def isContMult (T : H →L[ℂ] H) : Prop :=
  ∃ f : ℝ → ℂ, Continuous f ∧ (∃ C : ℝ, ∀ r, ‖f r‖ ≤ C) ∧ ∀ x r, (T x) r = f r * x r

noncomputable def U : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {T | isContMult T}
  mul_mem' := by
    rintro T₁ T₂ ⟨f₁, hc₁, ⟨C₁, hC₁⟩, h₁⟩ ⟨f₂, hc₂, ⟨C₂, hC₂⟩, h₂⟩
    refine ⟨fun r => f₁ r * f₂ r, hc₁.mul hc₂, ⟨max C₁ 0 * max C₂ 0, fun r => ?_⟩, fun x r => ?_⟩
    · rw [norm_mul]
      exact mul_le_mul (le_trans (hC₁ r) (le_max_left _ _)) (le_trans (hC₂ r) (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
    · simp [h₁, h₂, mul_assoc]
  one_mem' := ⟨fun _ => 1, continuous_const, ⟨1, fun _ => by simp⟩, fun x r => by simp⟩
  add_mem' := by
    rintro T₁ T₂ ⟨f₁, hc₁, ⟨C₁, hC₁⟩, h₁⟩ ⟨f₂, hc₂, ⟨C₂, hC₂⟩, h₂⟩
    refine ⟨fun r => f₁ r + f₂ r, hc₁.add hc₂, ⟨C₁ + C₂, fun r => ?_⟩, fun x r => ?_⟩
    · exact le_trans (norm_add_le _ _) (add_le_add (hC₁ r) (hC₂ r))
    · simp [h₁, h₂, add_mul]
  zero_mem' := ⟨fun _ => 0, continuous_const, ⟨0, fun _ => by simp⟩, fun x r => by simp⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, continuous_const, ⟨‖c‖, fun _ => le_rfl⟩, fun x r => by
    simp [Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro T ⟨f, hc, hf, hT⟩
    have hEq : T = multOp f hf := by ext x r; exact hT x r
    rw [hEq, multOp_star]
    exact ⟨fun r => star (f r), hc.star,
      ⟨Classical.choose hf, fun r => by simpa using Classical.choose_spec hf r⟩, fun x r => rfl⟩

lemma U_le_M : U ≤ M := by
  rintro T ⟨f, _, hf, hT⟩
  exact ⟨f, hf, hT⟩

noncomputable def projOp (r₀ : ℝ) : H →L[ℂ] H :=
  multOp (fun r => if r = r₀ then 1 else 0) ⟨1, fun r => by split_ifs <;> simp⟩

lemma projOp_mem_M (r₀ : ℝ) : projOp r₀ ∈ M :=
  ⟨fun r => if r = r₀ then 1 else 0, ⟨1, fun r => by dsimp; split_ifs <;> simp⟩, fun _ _ => rfl⟩

lemma projOp_apply (r₀ : ℝ) (x : H) (r : ℝ) :
    (projOp r₀ x) r = if r = r₀ then x r₀ else 0 := by
  change (if r = r₀ then (1 : ℂ) else 0) * x r = _
  split_ifs with h
  · subst h; simp
  · simp

lemma projOp_eq_smul_e (r₀ : ℝ) (x : H) : projOp r₀ x = (x r₀) • e r₀ := by
  ext r
  simp [projOp_apply, e_apply]

lemma projOp_e (r₀ : ℝ) : projOp r₀ (e r₀) = e r₀ := by
  rw [projOp_eq_smul_e, e_apply_self, one_smul]

lemma M_comm (A B : H →L[ℂ] H) (hA : A ∈ M) (hB : B ∈ M) : A * B = B * A := by
  rcases hA with ⟨f, _, hf⟩
  rcases hB with ⟨g, _, hg⟩
  ext x r
  simp [hf, hg, mul_left_comm]

lemma M_isVonNeumann : OMA.S_mo_328517.IsVonNeumannAlgebra M := by
  intro T hT
  refine ⟨fun r => (T (e r)) r, ⟨‖T‖, fun r => ?_⟩, fun x r => ?_⟩
  · calc ‖(T (e r)) r‖ ≤ ‖T (e r)‖ := lp.norm_apply_le_norm (by norm_num) (T (e r)) r
      _ ≤ ‖T‖ * ‖e r‖ := T.le_opNorm (e r)
      _ = ‖T‖ := by rw [norm_e, mul_one]
  · have hcomm : T * projOp r = projOp r * T :=
      hT (projOp r) (fun A hA => M_comm A (projOp r) hA (projOp_mem_M r))
    have h1 := congr_arg (fun L : H →L[ℂ] H => (L x) r) hcomm
    change (T (projOp r x)) r = (projOp r (T x)) r at h1
    rw [projOp_apply, if_pos rfl] at h1
    rw [← h1, projOp_eq_smul_e, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma not_hasSeparating_M : ¬ OMA.S_mo_328517.HasSeparatingVector M := by
  rintro ⟨v, hv⟩
  have hsum : Summable (fun r => ‖v r‖ ^ (2 : ℝ≥0∞).toReal) := by
    have := lp.memℓp v
    rwa [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at this
  have hcnt : (Function.support (fun r => ‖v r‖ ^ (2 : ℝ≥0∞).toReal)).Countable :=
    hsum.countable_support
  have hnot : ¬ (Set.univ : Set ℝ).Countable := by
    rw [Set.countable_univ_iff]
    intro hc
    have h1 : Cardinal.mk ℝ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    rw [Cardinal.mk_real] at h1
    exact not_lt_of_ge h1 Cardinal.aleph0_lt_continuum
  have hex : ∃ r₀ : ℝ, r₀ ∉ Function.support (fun r => ‖v r‖ ^ (2 : ℝ≥0∞).toReal) := by
    by_contra hall
    push Not at hall
    exact hnot (hcnt.mono (fun r _ => hall r))
  obtain ⟨r₀, hr₀⟩ := hex
  simp only [Function.mem_support, ne_eq, not_not] at hr₀
  have hvr₀ : v r₀ = 0 := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2, Real.rpow_two, sq_eq_zero_iff] at hr₀
    exact norm_eq_zero.mp hr₀
  have hP0 : projOp r₀ v = 0 := by
    rw [projOp_eq_smul_e, hvr₀, zero_smul]
  have hPeq : projOp r₀ = 0 := hv (projOp r₀) (projOp_mem_M r₀) hP0
  have he0 : e r₀ = 0 := by
    rw [← projOp_e r₀, hPeq]
    rfl
  exact e_ne_zero r₀ he0

lemma hasSeparating_U : OMA.S_mo_328517.HasSeparatingVector U := by
  obtain ⟨q, hq_surj⟩ := exists_surjective_nat ℚ
  let r : ℕ → ℝ := fun n => (q n : ℝ)
  have hsum : Summable (fun n : ℕ => (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) • e (r n)) := by
    apply Summable.of_norm
    have : (fun n : ℕ => ‖(((1 / 2 : ℝ) ^ n : ℝ) : ℂ) • e (r n)‖) = fun n : ℕ => (1 / 2 : ℝ) ^ n := by
      ext n
      rw [norm_smul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [this]
    exact summable_geometric_two
  let v : H := ∑' n : ℕ, (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) • e (r n)
  refine ⟨v, fun B hB hBv => ?_⟩
  rcases hB with ⟨f, hf_cont, hf_bdd, hBf⟩
  have hf_zero_rat : ∀ n : ℕ, f (r n) = 0 := by
    intro n
    have hvn_re : (v (r n)).re > 0 := by
      have heval := (lp.evalCLM ℂ (fun _ : ℝ => ℂ) 2 (r n)).map_tsum hsum
      have hre_cont : Continuous Complex.reCLM := Complex.reCLM.continuous
      have hre := Complex.reCLM.map_tsum ((lp.evalCLM ℂ (fun _ : ℝ => ℂ) 2 (r n)).summable hsum)
      change (Complex.reCLM (lp.evalCLM ℂ (fun _ : ℝ => ℂ) 2 (r n) v)) > 0
      rw [heval, hre]
      have hterm_nonneg : ∀ k : ℕ, 0 ≤ Complex.reCLM
          (lp.evalCLM ℂ (fun _ : ℝ => ℂ) 2 (r n) ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ) • e (r k))) := by
        intro k
        change 0 ≤ ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ) * (e (r k)) (r n)).re
        rw [e_apply]
        split_ifs
        · simp only [mul_one, Complex.ofReal_re]; positivity
        · simp
      have hterm_n : Complex.reCLM
          (lp.evalCLM ℂ (fun _ : ℝ => ℂ) 2 (r n) ((((1 / 2 : ℝ) ^ n : ℝ) : ℂ) • e (r n))) =
          (1 / 2 : ℝ) ^ n := by
        change ((((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * (e (r n)) (r n)).re = _
        rw [e_apply_self, mul_one, Complex.ofReal_re]
      have hsum_re : Summable (fun k : ℕ => Complex.reCLM
          (lp.evalCLM ℂ (fun _ : ℝ => ℂ) 2 (r n) ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ) • e (r k)))) :=
        Complex.reCLM.summable ((lp.evalCLM ℂ (fun _ : ℝ => ℂ) 2 (r n)).summable hsum)
      calc (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        _ = Complex.reCLM (lp.evalCLM ℂ (fun _ : ℝ => ℂ) 2 (r n)
            ((((1 / 2 : ℝ) ^ n : ℝ) : ℂ) • e (r n))) := hterm_n.symm
        _ ≤ ∑' k : ℕ, Complex.reCLM (lp.evalCLM ℂ (fun _ : ℝ => ℂ) 2 (r n)
            ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ) • e (r k))) := hsum_re.le_tsum n (fun k _ => hterm_nonneg k)
    have hvn_ne : v (r n) ≠ 0 := by
      intro h0
      rw [h0] at hvn_re
      simp at hvn_re
    have h0 := congr_arg (fun y : H => y (r n)) hBv
    rw [hBf v (r n)] at h0
    simp only [lp.coeFn_zero, Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right hvn_ne
  have hf_zero : ∀ x : ℝ, f x = 0 := by
    have hdense : Dense (Set.range r) := by
      have : Set.range r = Set.range ((↑) : ℚ → ℝ) := by
        ext x
        simp only [Set.mem_range, r]
        exact ⟨fun ⟨n, hn⟩ => ⟨q n, hn⟩, fun ⟨a, ha⟩ => by
          obtain ⟨n, rfl⟩ := hq_surj a
          exact ⟨n, ha⟩⟩
      rw [this]
      exact Rat.denseRange_cast
    intro x
    exact congr_fun (hf_cont.ext_on hdense continuous_const (by
      rintro y ⟨n, rfl⟩; exact hf_zero_rat n)) x
  ext x t
  simp [hBf x t, hf_zero t]

lemma exists_cont_interp (F : Finset ℝ) (g : ℝ → ℂ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ r, ‖g r‖ ≤ C) :
    ∃ f : ℝ → ℂ, Continuous f ∧ (∀ r, ‖f r‖ ≤ C) ∧ (∀ a ∈ F, f a = g a) := by
  classical
  have hd_ex : ∃ d : ℝ, 0 < d ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → 2 * d ≤ |a - b| := by
    let pairs := (F ×ˢ F).filter (fun p => p.1 ≠ p.2)
    by_cases hp : pairs.Nonempty
    · let imgs : Finset ℝ := pairs.image (fun p => |p.1 - p.2|)
      let m := imgs.min' (hp.image _)
      have hm_pos : 0 < m := by
        obtain ⟨p, hp_mem, hp_eq⟩ := Finset.mem_image.mp (Finset.min'_mem imgs (hp.image _))
        change 0 < imgs.min' (hp.image _)
        rw [← hp_eq]
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp_mem).2
        exact abs_pos.mpr (sub_ne_zero.mpr hne)
      refine ⟨m / 2, by linarith, fun a ha b hb hab => ?_⟩
      have hle : m ≤ |a - b| := Finset.min'_le imgs |a - b|
        (Finset.mem_image.mpr
          ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun a ha b hb hab => ?_⟩
      exact absurd ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩ hp
  obtain ⟨d, hd_pos, hd_sep⟩ := hd_ex
  let φ : ℝ → ℝ → ℝ := fun a x => max 0 (1 - |x - a| / d)
  let f : ℝ → ℂ := fun x => ∑ a ∈ F, (φ a x : ℂ) * g a
  have hφ_cont : ∀ a, Continuous (φ a) := fun a =>
    continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const d))
  have hφ_nonneg : ∀ a x, 0 ≤ φ a x := fun a x => le_max_left _ _
  have hφ_le_one : ∀ a x, φ a x ≤ 1 := fun a x =>
    max_le zero_le_one (by linarith [div_nonneg (abs_nonneg (x - a)) hd_pos.le])
  have hφ_self : ∀ a, φ a a = 1 := fun a => by simp [φ]
  have hφ_zero : ∀ a x, d ≤ |x - a| → φ a x = 0 := fun a x h => by
    simp only [φ, max_eq_left_iff]
    have : 1 ≤ |x - a| / d := (one_le_div hd_pos).mpr h
    linarith
  refine ⟨f, continuous_finsetSum F (fun a _ => (Complex.continuous_ofReal.comp (hφ_cont a)).mul continuous_const),
    fun x => ?_, fun a ha => ?_⟩
  · by_cases hex : ∃ a ∈ F, φ a x ≠ 0
    · obtain ⟨a, ha, hne⟩ := hex
      have hlt : |x - a| < d := by
        by_contra hge
        push Not at hge
        exact hne (hφ_zero a x hge)
      have hsum_eq : f x = (φ a x : ℂ) * g a := by
        simp only [f]
        refine Finset.sum_eq_single a (fun b hb hba => ?_) (fun h => absurd ha h)
        have hsep := hd_sep a ha b hb hba.symm
        have hge : d ≤ |x - b| := by
          have htri : |a - b| ≤ |x - a| + |x - b| := by
            have : a - b = -(x - a) + (x - b) := by ring
            rw [this]
            exact le_trans (abs_add_le _ _) (by rw [abs_neg])
          linarith
        simp [hφ_zero b x hge]
      rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ_nonneg a x)]
      calc φ a x * ‖g a‖ ≤ 1 * C := mul_le_mul (hφ_le_one a x) (hC a) (norm_nonneg _) zero_le_one
        _ = C := one_mul C
    · push Not at hex
      have h0 : f x = 0 := Finset.sum_eq_zero (fun a ha => by simp [hex a ha])
      rw [h0, norm_zero]
      exact hC0
  · simp only [f]
    rw [Finset.sum_eq_single a]
    · simp [hφ_self a]
    · intro b hb hba
      have hsep := hd_sep a ha b hb hba.symm
      have hge : d ≤ |a - b| := by linarith
      simp [hφ_zero b a hge]
    · intro h; exact absurd ha h

lemma U_isSOTDense : OMA.S_mo_328517.IsSOTDenseIn U M := by
  classical
  intro A hA s ε hε
  rcases hA with ⟨g, ⟨C₀, hC₀⟩, hAg⟩
  let C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC : ∀ r, ‖g r‖ ≤ C := fun r => le_trans (hC₀ r) (le_max_left _ _)
  let δ : ℝ := (ε / (2 * C + 1)) ^ 2
  have hδ : 0 < δ := by positivity
  have hF_ex : ∀ x ∈ s, ∃ Fx : Finset ℝ,
      ∑' r : ↥((Fx : Set ℝ)ᶜ), ‖x r.1‖ ^ (2 : ℝ) < δ := by
    intro x _
    have hx : Summable (fun r : ℝ => ‖x r‖ ^ (2 : ℝ)) := by
      have := lp.memℓp x
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at this
      simpa using this
    have htend : Filter.Tendsto (fun t : Finset ℝ => ∑ b ∈ t, ‖x b‖ ^ (2 : ℝ))
        Filter.atTop (nhds (∑' b : ℝ, ‖x b‖ ^ (2 : ℝ))) := hx.hasSum
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨Fx, hFx⟩ := htend δ hδ
    refine ⟨Fx, ?_⟩
    have hle : ∑' r : ↥((Fx : Set ℝ)ᶜ), ‖x r.1‖ ^ (2 : ℝ) =
        (∑' r : ℝ, ‖x r‖ ^ (2 : ℝ)) - ∑ r ∈ Fx, ‖x r‖ ^ (2 : ℝ) := by
      have hsplit := hx.sum_add_tsum_compl (s := Fx)
      linarith
    rw [hle]
    have hdist := hFx Fx le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  choose Fx hFx using hF_ex
  let F : Finset ℝ := s.attach.biUnion (fun x => Fx x.1 x.2)
  obtain ⟨f, hf_cont, hf_bdd, hf_eq⟩ := exists_cont_interp F g C hC0 hC
  let B : H →L[ℂ] H := multOp f ⟨C, hf_bdd⟩
  refine ⟨B, ⟨f, hf_cont, ⟨C, hf_bdd⟩, fun _ _ => rfl⟩, fun x hx => ?_⟩
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hnorm_sq : ‖(B - A) x‖ ^ (2 : ℝ) = ∑' r : ℝ, ‖f r - g r‖ ^ (2 : ℝ) * ‖x r‖ ^ (2 : ℝ) := by
    have := lp.norm_rpow_eq_tsum h2 ((B - A) x)
    rw [h2eq] at this
    rw [this]
    congr 1
    ext r
    change ‖(B x) r - (A x) r‖ ^ (2 : ℝ) = _
    rw [multOp_apply, hAg x r, ← sub_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hsum_full : Summable (fun r : ℝ => ‖f r - g r‖ ^ (2 : ℝ) * ‖x r‖ ^ (2 : ℝ)) := by
    have := lp.memℓp ((B - A) x)
    rw [memℓp_gen_iff h2, h2eq] at this
    convert this using 1
    ext r
    change _ = ‖(B x) r - (A x) r‖ ^ (2 : ℝ)
    rw [multOp_apply, hAg x r, ← sub_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hsum_x : Summable (fun r : ℝ => ‖x r‖ ^ (2 : ℝ)) := by
    have := lp.memℓp x
    rw [memℓp_gen_iff h2, h2eq] at this
    exact this
  have hFx_sub : Fx x hx ⊆ F := fun r hr =>
    Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, hr⟩
  have hbound : ‖(B - A) x‖ ^ (2 : ℝ) < ε ^ (2 : ℝ) := by
    rw [hnorm_sq, ← hsum_full.sum_add_tsum_compl (s := Fx x hx)]
    have hzero : ∑ r ∈ Fx x hx, ‖f r - g r‖ ^ (2 : ℝ) * ‖x r‖ ^ (2 : ℝ) = 0 :=
      Finset.sum_eq_zero (fun r hr => by simp [hf_eq r (hFx_sub hr)])
    rw [hzero, zero_add]
    have hle_compl : ∑' r : ↥((Fx x hx : Set ℝ)ᶜ), ‖f r.1 - g r.1‖ ^ (2 : ℝ) * ‖x r.1‖ ^ (2 : ℝ) ≤
        (2 * C + 1) ^ (2 : ℝ) * ∑' r : ↥((Fx x hx : Set ℝ)ᶜ), ‖x r.1‖ ^ (2 : ℝ) := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun r => ?_)
        (hsum_full.subtype _) ((hsum_x.subtype _).mul_left _)
      gcongr
      have h1 : ‖f r.1 - g r.1‖ ≤ 2 * C := by
        calc ‖f r.1 - g r.1‖ ≤ ‖f r.1‖ + ‖g r.1‖ := norm_sub_le _ _
          _ ≤ C + C := add_le_add (hf_bdd r.1) (hC r.1)
          _ = 2 * C := by ring
      linarith
    have hlt_final : (2 * C + 1) ^ (2 : ℝ) * ∑' r : ↥((Fx x hx : Set ℝ)ᶜ), ‖x r.1‖ ^ (2 : ℝ) <
        ε ^ (2 : ℝ) := by
      have hpos : (0 : ℝ) < (2 * C + 1) ^ (2 : ℝ) := by positivity
      calc (2 * C + 1) ^ (2 : ℝ) * ∑' r : ↥((Fx x hx : Set ℝ)ᶜ), ‖x r.1‖ ^ (2 : ℝ)
          < (2 * C + 1) ^ (2 : ℝ) * δ := mul_lt_mul_of_pos_left (hFx x hx) hpos
        _ = ε ^ (2 : ℝ) := by
          simp only [δ, Real.rpow_two]
          field_simp
    exact lt_of_le_of_lt hle_compl hlt_final
  by_contra hge
  push Not at hge
  have : ε ^ (2 : ℝ) ≤ ‖(B - A) x‖ ^ (2 : ℝ) :=
    Real.rpow_le_rpow hε.le hge (by norm_num)
  linarith

end OMA_mo_328517

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328517.main) := by
  intro h
  exact OMA_mo_328517.not_hasSeparating_M
    (h OMA_mo_328517.H OMA_mo_328517.M OMA_mo_328517.U
      OMA_mo_328517.M_isVonNeumann
      OMA_mo_328517.U_le_M
      OMA_mo_328517.U_isSOTDense
      OMA_mo_328517.hasSeparating_U)
