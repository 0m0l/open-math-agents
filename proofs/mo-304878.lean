import OMAStatements.S_mo_304878
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Set Filter

namespace OMA.X304878

abbrev Space (n : ℕ) := Fin n → ℝ

def cube (n : ℕ) (R : ℝ) : Set (Space n) :=
  Icc (fun _ => -R) (fun _ => R)

def dirichlet {n : ℕ} (R : ℝ) (u : Space n → ℝ) : Prop :=
  ∀ x ∈ cube n R, (∃ i, x i = -R ∨ x i = R) → u x = 0

def periodic {n : ℕ} (R : ℝ) (u : Space n → ℝ) : Prop :=
  ∀ x ∈ cube n R, ∀ i, x i = -R → u (Function.update x i R) = u x

noncomputable def energy {n : ℕ} (R : ℝ) (V : Space n → ℝ)
    (boundary : (Space n → ℝ) → Prop) : ℝ :=
  sInf {e : ℝ | ∃ u : Space n → ℝ,
    ContDiff ℝ 1 u ∧ boundary u ∧ (0 < ∫ x in cube n R, u x ^ 2) ∧
      e = (∫ x in cube n R,
        (∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2) + V x * u x ^ 2) /
        (∫ x in cube n R, u x ^ 2)}

variable {n : ℕ}

noncomputable abbrev En (R : ℝ) (V : Space n → ℝ) (u : Space n → ℝ) : ℝ :=
  ∫ x in cube n R, (∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2) + V x * u x ^ 2

noncomputable abbrev Ms (R : ℝ) (u : Space n → ℝ) : ℝ := ∫ x in cube n R, u x ^ 2

lemma cube_compact (R : ℝ) : IsCompact (cube n R) := isCompact_Icc

lemma intOn {f : Space n → ℝ} (hf : Continuous f) (R : ℝ) : IntegrableOn f (cube n R) :=
  hf.continuousOn.integrableOn_compact (cube_compact R)

lemma cont_pdv {u : Space n → ℝ} (hu : ContDiff ℝ 1 u) (v : Space n) :
    Continuous (fun x => fderiv ℝ u x v) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma cont_gsq {u : Space n → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (fun x => ∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2) :=
  continuous_finsetSum _ fun i _ => (cont_pdv hu _).pow 2

lemma En_split (R : ℝ) {V : Space n → ℝ} (hV : Continuous V) {u : Space n → ℝ}
    (hu : ContDiff ℝ 1 u) :
    En R V u = (∫ x in cube n R, ∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2)
      + ∫ x in cube n R, V x * u x ^ 2 :=
  integral_add (intOn (cont_gsq hu) R) (intOn (hV.mul (hu.continuous.pow 2)) R)

lemma gsq_int_nonneg (R : ℝ) (u : Space n → ℝ) :
    0 ≤ ∫ x in cube n R, ∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2 :=
  setIntegral_nonneg measurableSet_Icc fun x _ => Finset.sum_nonneg fun i _ => sq_nonneg _

lemma Ms_nonneg (R : ℝ) (u : Space n → ℝ) : 0 ≤ Ms R u :=
  setIntegral_nonneg measurableSet_Icc fun x _ => sq_nonneg _

lemma Vint_ge (R c : ℝ) {V : Space n → ℝ} (hV : Continuous V) {u : Space n → ℝ}
    (hu : Continuous u) (h : ∀ x ∈ cube n R, c ≤ V x) :
    c * Ms R u ≤ ∫ x in cube n R, V x * u x ^ 2 := by
  rw [Ms, ← integral_const_mul]
  exact setIntegral_mono_on (intOn (continuous_const.mul (hu.pow 2)) R)
    (intOn (hV.mul (hu.pow 2)) R) measurableSet_Icc
    fun x hx => mul_le_mul_of_nonneg_right (h x hx) (sq_nonneg _)

lemma Vint_le (R c : ℝ) {V : Space n → ℝ} (hV : Continuous V) {u : Space n → ℝ}
    (hu : Continuous u) (h : ∀ x ∈ cube n R, V x ≤ c) :
    ∫ x in cube n R, V x * u x ^ 2 ≤ c * Ms R u := by
  rw [Ms, ← integral_const_mul]
  exact setIntegral_mono_on (intOn (hV.mul (hu.pow 2)) R)
    (intOn (continuous_const.mul (hu.pow 2)) R) measurableSet_Icc
    fun x hx => mul_le_mul_of_nonneg_right (h x hx) (sq_nonneg _)

lemma En_ge (R c : ℝ) {V : Space n → ℝ} (hV : Continuous V) {u : Space n → ℝ}
    (hu : ContDiff ℝ 1 u) (h : ∀ x ∈ cube n R, c ≤ V x) : c * Ms R u ≤ En R V u := by
  rw [En_split R hV hu]
  linarith [gsq_int_nonneg R u, Vint_ge R c hV hu.continuous h]

lemma V_lower (R : ℝ) {V : Space n → ℝ} (hV : Continuous V) : ∃ c, ∀ x ∈ cube n R, c ≤ V x := by
  obtain ⟨C, hC⟩ := (cube_compact (n := n) R).exists_bound_of_continuousOn hV.continuousOn
  exact ⟨-C, fun x hx => by have := hC x hx; rw [Real.norm_eq_abs] at this; linarith [neg_abs_le (V x)]⟩

lemma V_upper (R : ℝ) {V : Space n → ℝ} (hV : Continuous V) : ∃ c, ∀ x ∈ cube n R, V x ≤ c := by
  obtain ⟨C, hC⟩ := (cube_compact (n := n) R).exists_bound_of_continuousOn hV.continuousOn
  exact ⟨C, fun x hx => by have := hC x hx; rw [Real.norm_eq_abs] at this; linarith [le_abs_self (V x)]⟩

abbrev ESet (R : ℝ) (V : Space n → ℝ) (boundary : (Space n → ℝ) → Prop) : Set ℝ :=
  {e : ℝ | ∃ u : Space n → ℝ,
    ContDiff ℝ 1 u ∧ boundary u ∧ (0 < ∫ x in cube n R, u x ^ 2) ∧
      e = (∫ x in cube n R,
        (∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2) + V x * u x ^ 2) /
        (∫ x in cube n R, u x ^ 2)}

lemma energy_eq (R : ℝ) (V : Space n → ℝ) (b : (Space n → ℝ) → Prop) :
    energy R V b = sInf (ESet R V b) := rfl

lemma ESet_bdd (R : ℝ) {V : Space n → ℝ} (hV : Continuous V) (b : (Space n → ℝ) → Prop) :
    BddBelow (ESet R V b) := by
  obtain ⟨c, hc⟩ := V_lower R hV
  refine ⟨c, ?_⟩
  rintro e ⟨u, hu, -, hpos, rfl⟩
  rw [le_div_iff₀ hpos]
  exact En_ge R c hV hu hc

lemma energy_le (R : ℝ) {V : Space n → ℝ} (hV : Continuous V) {b : (Space n → ℝ) → Prop}
    {u : Space n → ℝ} (hu : ContDiff ℝ 1 u) (hb : b u) (hpos : 0 < Ms R u) :
    energy R V b ≤ En R V u / Ms R u :=
  csInf_le (ESet_bdd R hV b) ⟨u, hu, hb, hpos, rfl⟩

lemma le_energy (R c : ℝ) {V : Space n → ℝ} {b : (Space n → ℝ) → Prop}
    (hne : (ESet R V b).Nonempty)
    (h : ∀ u : Space n → ℝ, ContDiff ℝ 1 u → b u → 0 < Ms R u → c * Ms R u ≤ En R V u) :
    c ≤ energy R V b := by
  refine le_csInf hne ?_
  rintro e ⟨u, hu, hb, hpos, rfl⟩
  rw [le_div_iff₀ hpos]
  exact h u hu hb hpos

lemma cube_eq_pi (R : ℝ) : cube n R = Set.univ.pi (fun _ : Fin n => Icc (-R) R) :=
  (Set.pi_univ_Icc _ _).symm

lemma int_prod (R : ℝ) (f : Fin n → ℝ → ℝ) :
    ∫ x in cube n R, ∏ i, f i (x i) = ∏ i, ∫ t in Icc (-R) R, f i t := by
  rw [cube_eq_pi, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

lemma Ms_one (R : ℝ) (hR : 0 < R) : Ms R (fun _ : Space n => (1:ℝ)) = (2 * R) ^ n := by
  have := int_prod (n := n) R (fun _ _ => (1:ℝ))
  simp only [Finset.prod_const_one] at this
  simp only [Ms, one_pow]
  rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Icc]
  rw [ENNReal.toReal_ofReal (by linarith)]; ring

lemma one_mem (R : ℝ) (hR : 0 < R) {V : Space n → ℝ} {b : (Space n → ℝ) → Prop}
    (hb : b (fun _ => 1)) : (ESet R V b).Nonempty :=
  ⟨_, fun _ => 1, contDiff_const, hb, by show 0 < Ms R _; rw [Ms_one R hR]; positivity, rfl⟩

lemma hasFDeriv_prod (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t) (x : Space n) :
    HasFDerivAt (fun y : Space n => ∏ j, g (y j))
      (∑ j, (∏ l ∈ Finset.univ.erase j, g (x l)) •
        (g' (x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)) x :=
  HasFDerivAt.finsetProd (u := Finset.univ) (g := fun j (y : Space n) => g (y j))
    (g' := fun j => g' (x j) • ContinuousLinearMap.proj j) (x := x)
    (fun j _ => (hg (x j)).comp_hasFDerivAt x (hasFDerivAt_apply j x))

lemma pd_prod (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t) (x : Space n) (i : Fin n) :
    fderiv ℝ (fun y : Space n => ∏ j, g (y j)) x (Pi.single i 1) =
      g' (x i) * ∏ l ∈ Finset.univ.erase i, g (x l) := by
  rw [(hasFDeriv_prod g g' hg x).fderiv]
  rw [ContinuousLinearMap.sum_apply, Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hj
    simp [Pi.single_apply, Ne.symm hj, hj]
  · simp

lemma int_cos_sq (R : ℝ) (hR : 0 < R) :
    ∫ t in Icc (-R) R, Real.cos (Real.pi / (2 * R) * t) ^ 2 = R := by
  have hk : Real.pi / (2 * R) ≠ 0 := by positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_mul_left (fun t => Real.cos t ^ 2) hk, integral_cos_sq]
  have h1 : Real.pi / (2 * R) * R = Real.pi / 2 := by field_simp
  have h2 : Real.pi / (2 * R) * -R = -(Real.pi / 2) := by rw [mul_neg, h1]
  rw [h1, h2]
  simp only [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, smul_eq_mul]
  field_simp
  ring

lemma int_sin_sq (R : ℝ) (hR : 0 < R) :
    ∫ t in Icc (-R) R, Real.sin (Real.pi / (2 * R) * t) ^ 2 = R := by
  have hk : Real.pi / (2 * R) ≠ 0 := by positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_mul_left (fun t => Real.sin t ^ 2) hk, integral_sin_sq]
  have h1 : Real.pi / (2 * R) * R = Real.pi / 2 := by field_simp
  have h2 : Real.pi / (2 * R) * -R = -(Real.pi / 2) := by rw [mul_neg, h1]
  rw [h1, h2]
  simp only [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, smul_eq_mul]
  field_simp
  ring

noncomputable abbrev ucos (R : ℝ) : Space n → ℝ :=
  fun y => ∏ j, Real.cos (Real.pi / (2 * R) * y j)

lemma cos_hd (k t : ℝ) : HasDerivAt (fun t => Real.cos (k * t)) (-Real.sin (k * t) * k) t := by
  exact (((hasDerivAt_id' t).const_mul k).cos).congr_deriv (by ring)

lemma ucos_smooth (R : ℝ) : ContDiff ℝ 1 (ucos (n := n) R) :=
  contDiff_prod fun j _ => Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ ℝ j))

lemma ucos_dir (R : ℝ) (hR : 0 < R) : dirichlet R (ucos (n := n) R) := by
  intro x _ ⟨i, hi⟩
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have h1 : Real.pi / (2 * R) * R = Real.pi / 2 := by field_simp
  rcases hi with h | h <;> rw [h]
  · rw [mul_neg, h1, Real.cos_neg, Real.cos_pi_div_two]
  · rw [h1, Real.cos_pi_div_two]

lemma ucos_Ms (R : ℝ) (hR : 0 < R) : Ms R (ucos (n := n) R) = R ^ n := by
  simp only [Ms, ucos, ← Finset.prod_pow]
  rw [int_prod R (fun _ t => Real.cos (Real.pi / (2 * R) * t) ^ 2)]
  simp [int_cos_sq R hR]

lemma ucos_grad (R : ℝ) (hR : 0 < R) :
    ∫ x in cube n R, ∑ i : Fin n, (fderiv ℝ (ucos (n := n) R) x (Pi.single i 1)) ^ 2
      = n * (Real.pi / (2 * R)) ^ 2 * R ^ n := by
  set k := Real.pi / (2 * R) with hk
  have key : ∀ x : Space n, ∀ i : Fin n, (fderiv ℝ (ucos (n := n) R) x (Pi.single i 1)) ^ 2 =
      ∏ j, (fun t => if j = i then k ^ 2 * Real.sin (k * t) ^ 2 else Real.cos (k * t) ^ 2) (x j) := by
    intro x i
    rw [pd_prod _ _ (cos_hd k) x i, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [Finset.prod_congr rfl (g := fun j => Real.cos (k * x j) ^ 2)
      (fun j hj => if_neg (Finset.ne_of_mem_erase hj)), mul_pow, Finset.prod_pow]
    simp only [if_true]
    ring
  have e : ∀ i j : Fin n, (∫ t in Icc (-R) R,
      (if j = i then k ^ 2 * Real.sin (k * t) ^ 2 else Real.cos (k * t) ^ 2)) =
      (if j = i then k ^ 2 else 1) * R := by
    intro i j
    split_ifs
    · rw [integral_const_mul, hk, int_sin_sq R hR]
    · rw [one_mul, hk, int_cos_sq R hR]
  have step : ∀ i : Fin n, ∫ x in cube n R, (fderiv ℝ (ucos (n := n) R) x (Pi.single i 1)) ^ 2
      = k ^ 2 * R ^ n := by
    intro i
    simp_rw [key _ i]
    refine (int_prod R (fun j t => if j = i then k ^ 2 * Real.sin (k * t) ^ 2
      else Real.cos (k * t) ^ 2)).trans ?_
    simp only [e, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [integral_finset_sum _ (fun i _ => intOn (f := fun x => (fderiv ℝ (ucos (n := n) R) x (Pi.single i 1)) ^ 2)
    ((cont_pdv (ucos_smooth R) _).pow 2) R)]
  simp only [step, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma dir_nonempty (R : ℝ) (hR : 0 < R) (V : Space n → ℝ) : (ESet R V (dirichlet R)).Nonempty :=
  ⟨_, ucos R, ucos_smooth R, ucos_dir R hR, by show 0 < Ms R _; rw [ucos_Ms R hR]; positivity, rfl⟩

lemma dir_per (R : ℝ) (u : Space n → ℝ) (h : dirichlet R u) : periodic R u := by
  intro x hx i hi
  have hRR : -R ≤ R := by have := (hx.1 i); have := (hx.2 i); linarith
  rw [h x hx ⟨i, Or.inl hi⟩]
  apply h
  · constructor
    · intro j; by_cases hj : j = i
      · subst hj; simp [hRR]
      · simp [Function.update_of_ne hj, hx.1 j]
    · intro j; by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, hx.2 j]
  · exact ⟨i, Or.inr (by simp)⟩

lemma part1 (R : ℝ) (hR : 0 < R) {V : Space n → ℝ} (hV : Continuous V) :
    energy R V (fun _ => True) ≤ energy R V (periodic R) ∧
      energy R V (periodic R) ≤ energy R V (dirichlet R) := by
  constructor
  · exact csInf_le_csInf (ESet_bdd R hV _) (one_mem R hR (fun _ _ _ _ => rfl))
      (by rintro e ⟨u, hu, -, hp, he⟩; exact ⟨u, hu, trivial, hp, he⟩)
  · exact csInf_le_csInf (ESet_bdd R hV _) (dir_nonempty R hR V)
      (by rintro e ⟨u, hu, hd, hp, he⟩; exact ⟨u, hu, dir_per R u hd, hp, he⟩)

lemma part2 (R a b : ℝ) (hR : 0 < R) {V : Space n → ℝ} (hV : Continuous V)
    (h : ∀ x ∈ cube n R, a ≤ V x ∧ V x ≤ b) :
    energy R V (periodic R) - energy R V (fun _ => True) ≤ b - a ∧
      energy R V (dirichlet R) - energy R V (fun _ => True) ≤
        (n : ℝ) * (Real.pi / (2 * R)) ^ 2 + (b - a) := by
  have hN : a ≤ energy R V (fun _ => True) :=
    le_energy R a (one_mem R hR trivial) (fun u hu _ _ => En_ge R a hV hu (fun x hx => (h x hx).1))
  have hP : energy R V (periodic R) ≤ b := by
    have hpos : 0 < Ms R (fun _ : Space n => (1:ℝ)) := by rw [Ms_one R hR]; positivity
    refine (energy_le R hV (u := fun _ => 1) contDiff_const (fun _ _ _ _ => rfl) hpos).trans ?_
    rw [div_le_iff₀ hpos, En_split R hV contDiff_const]
    have := Vint_le R b hV (u := fun _ => (1:ℝ)) continuous_const (fun x hx => (h x hx).2)
    have h0 : ∀ (x : Space n) (i : Fin n),
        fderiv ℝ (fun _ : Space n => (1:ℝ)) x (Pi.single i 1) = 0 := by intro x i; simp
    simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      integral_zero, zero_add]
    linarith
  have hD : energy R V (dirichlet R) ≤ (n : ℝ) * (Real.pi / (2 * R)) ^ 2 + b := by
    have hpos : 0 < Ms R (ucos (n := n) R) := by rw [ucos_Ms R hR]; positivity
    refine (energy_le R hV (ucos_smooth R) (ucos_dir R hR) hpos).trans ?_
    rw [div_le_iff₀ hpos, En_split R hV (ucos_smooth R), ucos_grad R hR]
    have := Vint_le R b hV (ucos_smooth (n := n) R).continuous (fun x hx => (h x hx).2)
    rw [ucos_Ms R hR] at this ⊢
    linarith
  constructor <;> linarith

noncomputable def ψ0 (t : ℝ) : ℝ := Real.smoothTransition (2 - 4 * t ^ 2)

lemma ψ0_smooth : ContDiff ℝ 1 ψ0 :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

lemma ψ0_nonneg (t : ℝ) : 0 ≤ ψ0 t := Real.smoothTransition.nonneg _
lemma ψ0_le_one (t : ℝ) : ψ0 t ≤ 1 := Real.smoothTransition.le_one _

lemma ψ0_one {t : ℝ} (h : |t| ≤ 1 / 4) : ψ0 t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have := abs_le.1 h
  nlinarith

lemma ψ0_zero {t : ℝ} (h : 1 / 2 ≤ t ^ 2) : ψ0 t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith

lemma dψ0_zero {t : ℝ} (h : 1 ≤ |t|) : deriv ψ0 t = 0 := by
  have h1 : 1 / 2 < t ^ 2 := by
    have : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    linarith
  have hev : ψ0 =ᶠ[nhds t] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_pow 2)).mem_nhds h1] with s hs
    exact ψ0_zero hs.le
  rw [hev.deriv_eq]
  simp

lemma dψ0_bound : ∃ M, ∀ t, |deriv ψ0 t| ≤ M := by
  have hc : Continuous (deriv ψ0) := ψ0_smooth.continuous_deriv le_rfl
  have hs : HasCompactSupport (deriv ψ0) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    intro t ht
    apply dψ0_zero
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨C, fun t => by simpa using hC t⟩

noncomputable def Ψ (c ρ t : ℝ) : ℝ := ψ0 ((t - c) / ρ)

lemma Ψ_hd (c ρ t : ℝ) : HasDerivAt (Ψ c ρ) (deriv ψ0 ((t - c) / ρ) * (1 / ρ)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t - c) / ρ) (1 / ρ) t :=
    ((hasDerivAt_id t).sub_const c).div_const ρ
  exact ((ψ0_smooth.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp t h1

lemma Ψ_nonneg (c ρ t : ℝ) : 0 ≤ Ψ c ρ t := ψ0_nonneg _
lemma Ψ_le_one (c ρ t : ℝ) : Ψ c ρ t ≤ 1 := ψ0_le_one _

noncomputable def B (c ρ : ℝ) (x : Space n) : ℝ := ∏ j, Ψ c ρ (x j)

lemma B_smooth (c ρ : ℝ) : ContDiff ℝ 1 (B (n := n) c ρ) :=
  contDiff_prod fun j _ => ψ0_smooth.comp (((contDiff_apply ℝ ℝ j).sub contDiff_const).div_const ρ)

lemma B_pd (c ρ : ℝ) (x : Space n) (i : Fin n) :
    fderiv ℝ (B c ρ) x (Pi.single i 1) =
      deriv ψ0 ((x i - c) / ρ) * (1 / ρ) * ∏ l ∈ Finset.univ.erase i, Ψ c ρ (x l) :=
  pd_prod (Ψ c ρ) (fun t => deriv ψ0 ((t - c) / ρ) * (1 / ρ)) (Ψ_hd c ρ) x i

lemma B_nonneg (c ρ : ℝ) (x : Space n) : 0 ≤ B c ρ x :=
  Finset.prod_nonneg fun j _ => ψ0_nonneg _

lemma B_le_one (c ρ : ℝ) (x : Space n) : B c ρ x ≤ 1 :=
  Finset.prod_le_one (fun j _ => ψ0_nonneg _) fun j _ => ψ0_le_one _

lemma prod_erase_le_one (c ρ : ℝ) (x : Space n) (i : Fin n) :
    |∏ l ∈ Finset.univ.erase i, Ψ c ρ (x l)| ≤ 1 := by
  rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => Ψ_nonneg c ρ (x j))]
  exact Finset.prod_le_one (fun j _ => Ψ_nonneg c ρ (x j)) fun j _ => Ψ_le_one c ρ (x j)

lemma B_pd_bound {M : ℝ} (hM : ∀ t, |deriv ψ0 t| ≤ M) (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Space n) (i : Fin n) : |fderiv ℝ (B c ρ) x (Pi.single i 1)| ≤ M / ρ := by
  rw [B_pd, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / ρ)]
  have h1 := hM ((x i - c) / ρ)
  have h2 := prod_erase_le_one c ρ x i
  have h3 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  calc |deriv ψ0 ((x i - c) / ρ)| * (1 / ρ) * |∏ l ∈ Finset.univ.erase i, Ψ c ρ (x l)|
      ≤ M * (1 / ρ) * 1 := by gcongr
    _ = M / ρ := by ring

lemma Ψ_zero {c ρ t : ℝ} (hρ : 0 < ρ) (h : ρ ≤ |t - c|) : Ψ c ρ t = 0 := by
  apply ψ0_zero
  have h2 : ρ ^ 2 ≤ (t - c) ^ 2 := by rw [← sq_abs (t - c)]; nlinarith [abs_nonneg (t - c)]
  rw [div_pow, le_div_iff₀ (by positivity)]
  nlinarith

lemma B_zero {c ρ : ℝ} (hρ : 0 < ρ) {x : Space n} (h : ∃ j, ρ ≤ |x j - c|) : B c ρ x = 0 := by
  obtain ⟨j, hj⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ j) (Ψ_zero hρ hj)

lemma B_pd_zero {c ρ : ℝ} (hρ : 0 < ρ) {x : Space n} (i : Fin n) (h : ∃ j, ρ ≤ |x j - c|) :
    fderiv ℝ (B c ρ) x (Pi.single i 1) = 0 := by
  obtain ⟨j, hj⟩ := h
  rw [B_pd]
  by_cases hji : j = i
  · subst hji
    rw [dψ0_zero]
    · ring
    · rw [abs_div, abs_of_pos hρ, le_div_iff₀ hρ]; linarith
  · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩) (Ψ_zero hρ hj)]
    ring

lemma B_one {c ρ : ℝ} (hρ : 0 < ρ) {x : Space n} (h : ∀ j, |x j - c| ≤ ρ / 4) : B c ρ x = 1 := by
  apply Finset.prod_eq_one
  intro j _
  apply ψ0_one
  rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
  linarith [h j]

lemma Vint_ge' (R c : ℝ) {V : Space n → ℝ} (hV : Continuous V) {u : Space n → ℝ}
    (hu : Continuous u) (h : ∀ x ∈ cube n R, c * u x ^ 2 ≤ V x * u x ^ 2) :
    c * Ms R u ≤ ∫ x in cube n R, V x * u x ^ 2 := by
  rw [Ms, ← integral_const_mul]
  exact setIntegral_mono_on (intOn (continuous_const.mul (hu.pow 2)) R)
    (intOn (hV.mul (hu.pow 2)) R) measurableSet_Icc h

lemma Vint_le' (R c : ℝ) {V : Space n → ℝ} (hV : Continuous V) {u : Space n → ℝ}
    (hu : Continuous u) (h : ∀ x ∈ cube n R, V x * u x ^ 2 ≤ c * u x ^ 2) :
    ∫ x in cube n R, V x * u x ^ 2 ≤ c * Ms R u := by
  rw [Ms, ← integral_const_mul]
  exact setIntegral_mono_on (intOn (hV.mul (hu.pow 2)) R)
    (intOn (continuous_const.mul (hu.pow 2)) R) measurableSet_Icc h

lemma En_ge' (R c : ℝ) {V : Space n → ℝ} (hV : Continuous V) {u : Space n → ℝ}
    (hu : ContDiff ℝ 1 u) (h : ∀ x ∈ cube n R, c * u x ^ 2 ≤ V x * u x ^ 2) :
    c * Ms R u ≤ En R V u := by
  rw [En_split R hV hu]
  linarith [gsq_int_nonneg R u, Vint_ge' R c hV hu.continuous h]

lemma pd_cos (θ u : Space n → ℝ) (hθ : ContDiff ℝ 1 θ) (hu : ContDiff ℝ 1 u) (x v : Space n) :
    fderiv ℝ (fun y => Real.cos (θ y) * u y) x v =
      Real.cos (θ x) * fderiv ℝ u x v + u x * (-Real.sin (θ x) * fderiv ℝ θ x v) := by
  have h1 : HasFDerivAt (fun y => Real.cos (θ y) * u y) _ x :=
    ((hθ.differentiable one_ne_zero x).hasFDerivAt.cos).mul
    (hu.differentiable one_ne_zero x).hasFDerivAt
  rw [h1.fderiv]
  simp [smul_eq_mul]

lemma pd_sin (θ u : Space n → ℝ) (hθ : ContDiff ℝ 1 θ) (hu : ContDiff ℝ 1 u) (x v : Space n) :
    fderiv ℝ (fun y => Real.sin (θ y) * u y) x v =
      Real.sin (θ x) * fderiv ℝ u x v + u x * (Real.cos (θ x) * fderiv ℝ θ x v) := by
  have h1 : HasFDerivAt (fun y => Real.sin (θ y) * u y) _ x :=
    ((hθ.differentiable one_ne_zero x).hasFDerivAt.sin).mul
    (hu.differentiable one_ne_zero x).hasFDerivAt
  rw [h1.fderiv]
  simp [smul_eq_mul]

lemma ims (R : ℝ) {V : Space n → ℝ} (hV : Continuous V) {θ u : Space n → ℝ}
    (hθ : ContDiff ℝ 1 θ) (hu : ContDiff ℝ 1 u) :
    En R V (fun x => Real.cos (θ x) * u x) + En R V (fun x => Real.sin (θ x) * u x) =
      En R V u + ∫ x in cube n R, (∑ i : Fin n, (fderiv ℝ θ x (Pi.single i 1)) ^ 2) * u x ^ 2 := by
  have h1 : ContDiff ℝ 1 (fun x => Real.cos (θ x) * u x) := (Real.contDiff_cos.comp hθ).mul hu
  have h2 : ContDiff ℝ 1 (fun x => Real.sin (θ x) * u x) := (Real.contDiff_sin.comp hθ).mul hu
  have i1 := intOn (f := fun x => (∑ i : Fin n, (fderiv ℝ (fun x => Real.cos (θ x) * u x) x
    (Pi.single i 1)) ^ 2) + V x * (Real.cos (θ x) * u x) ^ 2)
    ((cont_gsq h1).add (hV.mul (h1.continuous.pow 2))) R
  have i2 := intOn (f := fun x => (∑ i : Fin n, (fderiv ℝ (fun x => Real.sin (θ x) * u x) x
    (Pi.single i 1)) ^ 2) + V x * (Real.sin (θ x) * u x) ^ 2)
    ((cont_gsq h2).add (hV.mul (h2.continuous.pow 2))) R
  have i3 := intOn (f := fun x => (∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2)
    + V x * u x ^ 2) ((cont_gsq hu).add (hV.mul (hu.continuous.pow 2))) R
  have i4 := intOn (f := fun x => (∑ i : Fin n, (fderiv ℝ θ x (Pi.single i 1)) ^ 2) * u x ^ 2)
    ((cont_gsq hθ).mul (hu.continuous.pow 2)) R
  simp only [En]
  rw [← integral_add i1 i2, ← integral_add i3 i4]
  congr 1
  funext x
  simp only [pd_cos θ u hθ hu, pd_sin θ u hθ hu]
  have hs := Real.sin_sq_add_cos_sq (θ x)
  rw [Finset.sum_mul]
  have : ∀ i : Fin n,
      (Real.cos (θ x) * fderiv ℝ u x (Pi.single i 1) +
        u x * (-Real.sin (θ x) * fderiv ℝ θ x (Pi.single i 1))) ^ 2 +
      (Real.sin (θ x) * fderiv ℝ u x (Pi.single i 1) +
        u x * (Real.cos (θ x) * fderiv ℝ θ x (Pi.single i 1))) ^ 2 =
      (fderiv ℝ u x (Pi.single i 1)) ^ 2 + (fderiv ℝ θ x (Pi.single i 1)) ^ 2 * u x ^ 2 := by
    intro i
    linear_combination ((fderiv ℝ u x (Pi.single i 1)) ^ 2 +
      (fderiv ℝ θ x (Pi.single i 1)) ^ 2 * u x ^ 2) * hs
  have e2 := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => this i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at e2
  linear_combination e2 + V x * u x ^ 2 * hs

lemma Ms_split (R : ℝ) {θ u : Space n → ℝ} (hθ : Continuous θ) (hu : Continuous u) :
    Ms R (fun x => Real.cos (θ x) * u x) + Ms R (fun x => Real.sin (θ x) * u x) = Ms R u := by
  simp only [Ms]
  rw [← integral_add (intOn (f := fun x => (Real.cos (θ x) * u x) ^ 2)
    (((Real.continuous_cos.comp hθ).mul hu).pow 2) R)
    (intOn (f := fun x => (Real.sin (θ x) * u x) ^ 2)
    (((Real.continuous_sin.comp hθ).mul hu).pow 2) R)]
  congr 1
  funext x
  linear_combination u x ^ 2 * Real.cos_sq_add_sin_sq (θ x)

noncomputable def θR (R : ℝ) (x : Space n) : ℝ := Real.pi / 2 * (1 - B 0 R x)

lemma θR_smooth (R : ℝ) : ContDiff ℝ 1 (θR (n := n) R) :=
  contDiff_const.mul (contDiff_const.sub (B_smooth 0 R))

lemma θR_pd (R : ℝ) (x v : Space n) :
    fderiv ℝ (θR R) x v = -(Real.pi / 2) * fderiv ℝ (B 0 R) x v := by
  have h : HasFDerivAt (θR (n := n) R) _ x :=
    (((B_smooth 0 R).differentiable one_ne_zero x).hasFDerivAt.const_sub 1).const_mul (Real.pi / 2)
  rw [h.fderiv]
  simp

lemma θR_gsq {M : ℝ} (hM : ∀ t, |deriv ψ0 t| ≤ M) {R : ℝ} (hR : 0 < R) (x : Space n) :
    (∑ i : Fin n, (fderiv ℝ (θR R) x (Pi.single i 1)) ^ 2) ≤ n * (Real.pi / 2 * (M / R)) ^ 2 := by
  have : ∀ i : Fin n, (fderiv ℝ (θR R) x (Pi.single i 1)) ^ 2 ≤ (Real.pi / 2 * (M / R)) ^ 2 := by
    intro i
    rw [θR_pd, ← sq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < Real.pi / 2)]
    have h1 := B_pd_bound hM 0 hR x i
    have h2 := abs_nonneg (fderiv ℝ (B (n := n) 0 R) x (Pi.single i 1))
    gcongr
  calc (∑ i : Fin n, (fderiv ℝ (θR R) x (Pi.single i 1)) ^ 2)
      ≤ ∑ _i : Fin n, (Real.pi / 2 * (M / R)) ^ 2 := Finset.sum_le_sum fun i _ => this i
    _ = n * (Real.pi / 2 * (M / R)) ^ 2 := by simp

lemma neu_lower {R : ℝ} (hR : 0 < R) {V : Space n → ℝ} (hV : Continuous V) {M : ℝ}
    (hM : ∀ t, |deriv ψ0 t| ≤ M) (Lm : ℝ) (hfar : ∀ x ∈ cube n R, (∃ i, R / 4 < |x i|) → Lm ≤ V x) :
    min (energy R V (dirichlet R)) Lm - n * (Real.pi / 2 * (M / R)) ^ 2 ≤
      energy R V (fun _ => True) := by
  apply le_energy R _ (one_mem R hR trivial)
  intro u hu _ _
  set D := energy R V (dirichlet R)
  set K := (n : ℝ) * (Real.pi / 2 * (M / R)) ^ 2
  set c1 : Space n → ℝ := fun x => Real.cos (θR R x) * u x with hc1def
  set c2 : Space n → ℝ := fun x => Real.sin (θR R x) * u x with hc2def
  have hI := ims R hV (θR_smooth R) hu
  have hS := Ms_split R (θR_smooth (n := n) R).continuous hu.continuous
  have s1 : ContDiff ℝ 1 c1 := (Real.contDiff_cos.comp (θR_smooth R)).mul hu
  have hdir : dirichlet R c1 := by
    intro x _ ⟨i, hi⟩
    have hB : B 0 R x = 0 := B_zero hR ⟨i, by rcases hi with h | h <;> rw [h] <;> simp [abs_of_pos hR]⟩
    simp only [hc1def, θR, hB, sub_zero, mul_one, Real.cos_pi_div_two, zero_mul]
  have hE1 : D * Ms R c1 ≤ En R V c1 := by
    rcases (Ms_nonneg R c1).lt_or_eq with h | h
    · have := energy_le R hV s1 hdir h
      rwa [le_div_iff₀ h] at this
    · obtain ⟨c0, hc0⟩ := V_lower R hV
      have := En_ge R c0 hV s1 hc0
      rw [← h] at this ⊢
      linarith
  have hE2 : Lm * Ms R c2 ≤ En R V c2 := by
    apply En_ge' R Lm hV ((Real.contDiff_sin.comp (θR_smooth R)).mul hu)
    intro x hxc
    by_cases hx : ∃ i, R / 4 < |x i|
    · exact mul_le_mul_of_nonneg_right (hfar x hxc hx) (sq_nonneg _)
    · push Not at hx
      have hB : B 0 R x = 1 := B_one hR (fun j => by simpa using hx j)
      simp [θR, hB]
  have hK : ∫ x in cube n R, (∑ i : Fin n, (fderiv ℝ (θR R) x (Pi.single i 1)) ^ 2) * u x ^ 2
      ≤ K * Ms R u := by
    rw [Ms, ← integral_const_mul]
    exact setIntegral_mono_on (intOn ((cont_gsq (θR_smooth R)).mul (hu.continuous.pow 2)) R)
      (intOn (continuous_const.mul (hu.continuous.pow 2)) R) measurableSet_Icc
      fun x _ => mul_le_mul_of_nonneg_right (θR_gsq hM hR x) (sq_nonneg _)
  have m1 : min D Lm * Ms R c1 ≤ D * Ms R c1 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Ms_nonneg R c1)
  have m2 : min D Lm * Ms R c2 ≤ Lm * Ms R c2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (Ms_nonneg R c2)
  have : (min D Lm - K) * Ms R u = min D Lm * Ms R c1 + min D Lm * Ms R c2 - K * Ms R u := by
    rw [← hS]; ring
  rw [this]
  linarith

lemma vol_box (a b : ℝ) (h : a ≤ b) :
    volume.real (Icc (fun _ : Fin n => a) (fun _ => b)) = (b - a) ^ n := by
  rw [Measure.real, Real.volume_Icc_pi, ENNReal.toReal_prod]
  simp [ENNReal.toReal_ofReal (sub_nonneg.2 h)]

lemma dir_upper {M : ℝ} (hM : ∀ t, |deriv ψ0 t| ≤ M) (hM0 : 0 ≤ M) {R ρ c : ℝ} (hρ : 0 < ρ)
    (hc : 0 ≤ c) (hcR : c + ρ ≤ R) {V : Space n → ℝ} (hV : Continuous V) (Lp : ℝ)
    (hnear : ∀ x : Space n, (∀ i, |x i - c| < ρ) → V x ≤ Lp) :
    energy R V (dirichlet R) ≤ n * (M / ρ) ^ 2 * 4 ^ n + Lp := by
  set w : Space n → ℝ := B c ρ with hw
  have hws : ContDiff ℝ 1 w := B_smooth c ρ
  have hdir : dirichlet R w := by
    intro x _ ⟨i, hi⟩
    apply B_zero hρ ⟨i, ?_⟩
    rcases hi with h | h <;> rw [h]
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hin : Icc (fun _ : Fin n => c - ρ / 4) (fun _ => c + ρ / 4) ⊆ cube n R := by
    intro x hx
    exact ⟨fun i => by have := hx.1 i; simp only at this ⊢; linarith,
      fun i => by have := hx.2 i; simp only at this ⊢; linarith⟩
  have hout : Icc (fun _ : Fin n => c - ρ) (fun _ => c + ρ) ⊆ cube n R := by
    intro x hx
    exact ⟨fun i => by have := hx.1 i; simp only at this ⊢; linarith,
      fun i => by have := hx.2 i; simp only at this ⊢; linarith⟩
  have hMs : (ρ / 2) ^ n ≤ Ms R w := by
    have e1 : ∫ x in Icc (fun _ : Fin n => c - ρ / 4) (fun _ => c + ρ / 4), w x ^ 2 = (ρ / 2) ^ n := by
      rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (1:ℝ))]
      · rw [setIntegral_const, vol_box _ _ (by linarith), smul_eq_mul, mul_one]
        congr 1; ring
      · intro x hx
        simp only [hw]
        rw [B_one hρ]
        · ring
        · intro j
          have h1 := hx.1 j; have h2 := hx.2 j
          simp only at h1 h2
          rw [abs_le]; constructor <;> linarith
    rw [← e1]
    exact setIntegral_mono_set (intOn (hws.continuous.pow 2) R)
      (Filter.Eventually.of_forall fun x => sq_nonneg _) hin.eventuallyLE
  have hpos : 0 < Ms R w := lt_of_lt_of_le (by positivity) hMs
  set K : ℝ := n * (M / ρ) ^ 2
  have hK0 : 0 ≤ K := by positivity
  have hG : (∫ x in cube n R, ∑ i : Fin n, (fderiv ℝ w x (Pi.single i 1)) ^ 2) ≤ K * (2 * ρ) ^ n := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (show MeasurableSet (cube n R) from measurableSet_Icc) hout]
    · calc (∫ x in Icc (fun _ : Fin n => c - ρ) (fun _ => c + ρ),
            ∑ i : Fin n, (fderiv ℝ w x (Pi.single i 1)) ^ 2)
          ≤ ∫ x in Icc (fun _ : Fin n => c - ρ) (fun _ => c + ρ), K := by
            apply setIntegral_mono_on ((cont_gsq hws).continuousOn.integrableOn_compact isCompact_Icc)
              (continuous_const.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
            intro x _
            calc (∑ i : Fin n, (fderiv ℝ w x (Pi.single i 1)) ^ 2)
                ≤ ∑ _i : Fin n, (M / ρ) ^ 2 := by
                  apply Finset.sum_le_sum
                  intro i _
                  rw [← sq_abs]
                  have h1 := B_pd_bound hM c hρ x i
                  have h2 := abs_nonneg (fderiv ℝ (B (n := n) c ρ) x (Pi.single i 1))
                  gcongr
              _ = K := by simp [K]
        _ = K * (2 * ρ) ^ n := by
            rw [setIntegral_const, vol_box _ _ (by linarith), smul_eq_mul]
            ring
    · intro x hx
      have : ∃ j, ρ ≤ |x j - c| := by
        by_contra hcon
        push Not at hcon
        apply hx.2
        exact ⟨fun j => by have := (abs_lt.1 (hcon j)).1; simp only; linarith,
          fun j => by have := (abs_lt.1 (hcon j)).2; simp only; linarith⟩
      apply Finset.sum_eq_zero
      intro i _
      rw [hw, B_pd_zero hρ i this]
      ring
  have hVb : ∫ x in cube n R, V x * w x ^ 2 ≤ Lp * Ms R w := by
    apply Vint_le' R Lp hV hws.continuous
    intro x _
    by_cases hx : ∀ i, |x i - c| < ρ
    · exact mul_le_mul_of_nonneg_right (hnear x hx) (sq_nonneg _)
    · push Not at hx
      rw [hw, B_zero hρ hx]
      simp
  refine (energy_le R hV hws hdir hpos).trans ?_
  rw [div_le_iff₀ hpos, En_split R hV hws]
  have e4 : (2 * ρ) ^ n = 4 ^ n * (ρ / 2) ^ n := by rw [← mul_pow]; congr 1; ring
  have : K * (2 * ρ) ^ n ≤ K * 4 ^ n * Ms R w := by
    rw [e4, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hMs (by positivity)
  nlinarith

lemma part3 (hn : 0 < n) {V : Space n → ℝ} (hV : Continuous V) (L : ℝ)
    (hlim : Tendsto V (cocompact (Space n)) (nhds L)) :
    Tendsto (fun R : ℝ => energy R V (dirichlet R) - energy R V (fun _ => True)) atTop (nhds 0) := by
  obtain ⟨M, hM⟩ := dψ0_bound
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop] at hlim
  have hl := ((atTop_basis.comap norm).tendsto_iff Metric.nhds_basis_ball).1 hlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨ρ0, -, hρ0⟩ := hl δ hδ0
  have hVnear : ∀ x : Space n, ρ0 ≤ ‖x‖ → |V x - L| < δ := by
    intro x hx
    have := hρ0 x (show x ∈ norm ⁻¹' Ici ρ0 from hx)
    rwa [Metric.mem_ball, Real.dist_eq] at this
  set A : ℝ := n * M ^ 2 * 4 ^ n
  have hA : 0 ≤ A := by positivity
  set ρ : ℝ := A / δ + 1
  have hρ1 : 1 ≤ ρ := by have : 0 ≤ A / δ := by positivity
                         linarith
  have hρ : 0 < ρ := by linarith
  have hAρ : (n : ℝ) * (M / ρ) ^ 2 * 4 ^ n ≤ δ := by
    have e : (n : ℝ) * (M / ρ) ^ 2 * 4 ^ n = A / ρ ^ 2 := by simp only [A]; ring
    rw [e, div_le_iff₀ (by positivity)]
    have h1 : A ≤ δ * ρ := by
      have : δ * ρ = A + δ := by simp only [ρ]; field_simp
      linarith
    nlinarith
  set c : ℝ := |ρ0| + ρ
  set Q : ℝ := n * Real.pi ^ 2 * M ^ 2 / (4 * δ) + 1
  refine ⟨max (c + ρ) (max (4 * |ρ0| + 1) Q), fun R hR => ?_⟩
  have hR1 : c + ρ ≤ R := le_of_max_le_left hR
  have hR2 : 4 * |ρ0| + 1 ≤ R := (le_max_left _ _).trans (le_of_max_le_right hR)
  have hR3 : Q ≤ R := (le_max_right _ _).trans (le_of_max_le_right hR)
  have hR0 : 0 < R := by have := abs_nonneg ρ0; linarith
  have hup := dir_upper hM hM0 hρ (by positivity) hR1 hV (L + δ) (by
    intro x hx
    have h0 := hx ⟨0, hn⟩
    have h1 : ρ0 ≤ ‖x‖ := by
      have h2 := norm_le_pi_norm x ⟨0, hn⟩
      rw [Real.norm_eq_abs] at h2
      have := (abs_lt.1 h0).1
      have := le_abs_self (x ⟨0, hn⟩)
      have := le_abs_self ρ0
      simp only [c] at *
      linarith
    have := hVnear x h1
    linarith [(abs_lt.1 this).2])
  have hlow := neu_lower hR0 hV hM (L - δ) (by
    intro x _ ⟨i, hi⟩
    have h1 : ρ0 ≤ ‖x‖ := by
      have h2 := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at h2
      have := le_abs_self ρ0
      have := abs_nonneg ρ0
      linarith
    have := hVnear x h1
    linarith [(abs_lt.1 this).1])
  have hK : (n : ℝ) * (Real.pi / 2 * (M / R)) ^ 2 ≤ δ := by
    have e : (n : ℝ) * (Real.pi / 2 * (M / R)) ^ 2 = (n * Real.pi ^ 2 * M ^ 2 / 4) / R ^ 2 := by
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity)]
    have hQ : n * Real.pi ^ 2 * M ^ 2 / 4 ≤ δ * Q := by
      have : δ * Q = n * Real.pi ^ 2 * M ^ 2 / 4 + δ := by simp only [Q]; field_simp
      linarith
    have hQ1 : 1 ≤ Q := by
      have : 0 ≤ n * Real.pi ^ 2 * M ^ 2 / (4 * δ) := by positivity
      simp only [Q]; linarith
    have : Q ≤ R ^ 2 := by nlinarith
    nlinarith
  have h1 := part1 R hR0 hV
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · linarith [h1.1, h1.2]
  · rcases min_choice (energy R V (dirichlet R)) (L - δ) with h | h <;> rw [h] at hlow <;> linarith

lemma part5 (hV : Continuous V) (hlim : Tendsto V (cocompact (Space n)) atTop) {M : ℝ}
    (hM : ∀ t, |deriv ψ0 t| ≤ M) (hM0 : 0 ≤ M) :
    ∀ᶠ R in atTop, energy R V (dirichlet R) - energy R V (fun _ => True) ≤
      n * (Real.pi / 2 * (M / R)) ^ 2 := by
  obtain ⟨Lp, hLp⟩ := V_upper (n := n) 1 hV
  have h := hlim.eventually (eventually_ge_atTop ((n : ℝ) * (M / 1) ^ 2 * 4 ^ n + Lp))
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap,
    eventually_atTop] at h
  obtain ⟨r0, hr0⟩ := h
  filter_upwards [eventually_ge_atTop (max 1 (4 * |r0| + 1))] with R hR
  have hR1 : 1 ≤ R := le_of_max_le_left hR
  have hR2 : 4 * |r0| + 1 ≤ R := le_of_max_le_right hR
  have hR0 : 0 < R := by linarith
  have hup := dir_upper hM hM0 one_pos le_rfl (by linarith : (0:ℝ) + 1 ≤ R) hV Lp
    (fun x hx => hLp x ⟨fun i => by
        have := abs_lt.1 (hx i); simp only [sub_zero] at this; simp only; linarith [this.1],
      fun i => by
        have := abs_lt.1 (hx i); simp only [sub_zero] at this; simp only; linarith [this.2]⟩)
  have hlow := neu_lower hR0 hV hM ((n : ℝ) * (M / 1) ^ 2 * 4 ^ n + Lp) (by
    intro x _ ⟨i, hi⟩
    apply hr0 ‖x‖ _ x rfl
    have h2 := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at h2
    have := le_abs_self r0
    linarith)
  rw [min_eq_left hup] at hlow
  linarith

lemma K_le {M R : ℝ} (hR : 0 < R) :
    (n : ℝ) * (Real.pi / 2 * (M / R)) ^ 2 ≤ ((Real.pi / 2 * M) ^ 2 + 1) * n / R ^ 2 := by
  have e : (n : ℝ) * (Real.pi / 2 * (M / R)) ^ 2 = (Real.pi / 2 * M) ^ 2 * n / R ^ 2 := by
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

lemma ge_bridge (R : ℝ) (V : Space n → ℝ) (bc : (Space n → ℝ) → Prop) :
    OMA.S_mo_304878.groundEnergy R V bc = energy R V bc := by
  unfold OMA.S_mo_304878.groundEnergy energy
  congr 1
  ext e
  constructor
  · rintro ⟨u, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨u, h1, h2, h3, rfl⟩
  · rintro ⟨u, h1, h2, h3, rfl⟩
    exact ⟨u, ⟨h1, h2, h3⟩, rfl⟩

end OMA.X304878

theorem OMA.solution : type_of% @OMA.S_mo_304878.main := by
  obtain ⟨M, hM⟩ := OMA.X304878.dψ0_bound
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ⟨(Real.pi / 2 * M) ^ 2 + 1, by positivity, fun n hn V hV => ?_⟩
  have eN : ∀ R, OMA.S_mo_304878.lamN V R = OMA.X304878.energy R V (fun _ => True) :=
    fun R => OMA.X304878.ge_bridge R V _
  have eP : ∀ R, OMA.S_mo_304878.lamP V R =
      OMA.X304878.energy R V (OMA.X304878.periodic R) :=
    fun R => OMA.X304878.ge_bridge R V _
  have eD : ∀ R, OMA.S_mo_304878.lamD V R =
      OMA.X304878.energy R V (OMA.X304878.dirichlet R) :=
    fun R => OMA.X304878.ge_bridge R V _
  simp only [eN, eP, eD]
  refine ⟨fun R hR => OMA.X304878.part1 R hR hV,
    fun R a b hR h => OMA.X304878.part2 R a b hR hV h,
    fun R m hR h => ?_,
    fun L hL => OMA.X304878.part3 hn hV L hL,
    fun hL => ?_⟩
  · have := OMA.X304878.neu_lower hR hV hM m h
    linarith [OMA.X304878.K_le (n := n) (M := M) hR]
  · filter_upwards [OMA.X304878.part5 hV hL hM hM0, Filter.eventually_gt_atTop 0] with R h1 h2
    linarith [OMA.X304878.K_le (n := n) (M := M) h2]
