import OMAStatements.S_mo_409012

namespace ModeSeries

open Set MeasureTheory OMA.S_mo_409012
open scoped Interval

variable {A : ℝ → Operator} {c : ℝ} {z : State}

private theorem contTerm (hA : Continuous A) (n : ℕ) : Continuous (term A c z n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have h : Continuous (fun t ↦ A t (term A c z n t)) := hA.clm_apply ih
    exact continuous_iff_continuousAt.mpr fun t ↦ (h.integral_hasStrictDerivAt c t).hasDerivAt.continuousAt

private theorem nextDeriv (hA : Continuous A) (n : ℕ) (t : ℝ) :
    HasDerivAt (term A c z (n+1)) (A t (term A c z n t)) t :=
  ((hA.clm_apply (contTerm hA n)).integral_hasStrictDerivAt c t).hasDerivAt

private theorem majorant {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t, ‖A t‖ ≤ K)
    (n : ℕ) (t : ℝ) :
    ‖term A c z n t‖ ≤ (K * |t-c|)^n / (n.factorial : ℝ) * ‖z‖ := by
  induction n generalizing t with
  | zero => simp [term]
  | succ n ih =>
    change ‖∫ s in c..t, A s (term A c z n s)‖ ≤ _
    rw [intervalIntegral.norm_intervalIntegral_eq]
    let B : ℝ := K^(n+1) / n.factorial * ‖z‖
    calc
      _ ≤ ∫ s in Ι c t, B * |s-c|^n := by
        apply MeasureTheory.norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop))
        exact Filter.Eventually.of_forall fun s ↦ calc
          ‖A s (term A c z n s)‖ ≤ ‖A s‖ * ‖term A c z n s‖ := (A s).le_opNorm _
          _ ≤ K * ((K * |s-c|)^n / n.factorial * ‖z‖) :=
            mul_le_mul (hbound s) (ih s) (norm_nonneg _) hK
          _ = B * |s-c|^n := by dsimp [B]; rw [mul_pow,pow_succ]; ring
      _ = _ := by
        rw [MeasureTheory.integral_const_mul,integral_pow_abs_sub_uIoc]
        dsimp [B]
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_pow]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring

private theorem summableTerm {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t, ‖A t‖ ≤ K) (t : ℝ) :
    Summable (fun n ↦ term A c z n t) :=
  .of_norm_bounded ((Real.summable_pow_div_factorial _).mul_right ‖z‖)
    (fun n ↦ majorant hK hbound n t)

private theorem seriesAt : (∑' n, term A c z n c) = z := by
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    cases n with
    | zero => contradiction
    | succ n => simp [term]

private theorem seriesDeriv (hA : Continuous A) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t, ‖A t‖ ≤ K) (t : ℝ) :
    HasDerivAt (fun x ↦ ∑' n, term A c z n x) (A t (∑' n, term A c z n t)) t := by
  let R := |t-c|+1
  let J := Ioo (c-R) (c+R)
  have ht : t ∈ J := by
    change c - (|t-c|+1) < t ∧ t < c + (|t-c|+1)
    constructor <;> linarith [le_abs_self (t-c),neg_abs_le (t-c)]
  have hs (x : ℝ) := summableTerm (c := c) (z := z) hK hbound x
  have hd : HasDerivAt (fun x ↦ ∑' n, term A c z (n+1) x)
      (∑' n, A t (term A c z n t)) t := by
    apply hasDerivAt_tsum_of_isPreconnected
      (u := fun n : ℕ ↦ K * ((K*R)^n / (n.factorial : ℝ) * ‖z‖))
      (t := J) (y₀ := t) (y := t)
      (g := fun n x ↦ term A c z (n+1) x) (g' := fun n x ↦ A x (term A c z n x))
    · exact ((Real.summable_pow_div_factorial _).mul_right ‖z‖).mul_left K
    · exact isOpen_Ioo
    · exact isPreconnected_Ioo
    · exact fun n y _ ↦ nextDeriv hA n y
    · intro n y hy
      have hyR : |y-c| ≤ R := by
        obtain ⟨hl,hu⟩ := hy
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc
        ‖A y (term A c z n y)‖ ≤ ‖A y‖ * ‖term A c z n y‖ := (A y).le_opNorm _
        _ ≤ K * ((K * |y-c|)^n / (n.factorial : ℝ) * ‖z‖) :=
          mul_le_mul (hbound y) (majorant hK hbound n y) (norm_nonneg _) hK
        _ ≤ _ := by gcongr
    · exact ht
    · exact (summable_nat_add_iff 1).2 (hs t)
    · exact ht
  have he (x : ℝ) : (∑' n, term A c z n x) = z + ∑' n, term A c z (n+1) x := (hs x).tsum_eq_zero_add
  simp_rw [he]
  rw [← he, (A t).map_tsum (hs t)]
  exact hd.const_add z

end ModeSeries
open OMA.S_mo_409012 Set

private theorem applySystem (p q : ℝ) (s : State) :
    system p q s = (s.2, -(q : ℂ) * s.1 - (p : ℂ) * s.2) := by
  ext <;> simp [system,sub_eq_add_neg,smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_409012.main := by
  intro h ω kx ky m a b c hc reg z
  let clip (t : ℝ) := max a (min b t)
  let raw (t : ℝ) := system (damping h ω t) (potential h ω kx ky m t)
  let A (t : ℝ) := raw (clip t)
  let S (t : ℝ) := ∑' n, term A c z n t
  let φ (t : ℝ) := (S t).1
  change (∀ t ∈ Icc a b, Summable _) ∧ S c = z ∧
    (∀ t ∈ Ioo a b, HasDerivAt φ (S t).2 t ∧ _) ∧ _
  have hab : a ≤ b := (hc.1.trans hc.2).le
  have cmem (t : ℝ) : clip t ∈ Icc a b := ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
  have clipEq {t : ℝ} (ht : t ∈ Ioo a b) : clip t = t := by
    simp [clip,min_eq_right ht.2.le,max_eq_right ht.1.le]
  have factors (t : ℝ) (ht : t ∈ Icc a b) :
      (1+h*Real.cos (ω*t)) * (1-h*Real.cos (ω*t)) ≠ 0 := by
    convert reg t ht using 1 <;> ring
  have hp : ContinuousOn (damping h ω) (Icc a b) := by
    unfold damping
    exact ContinuousOn.div (by fun_prop) (by fun_prop) reg
  have hq : ContinuousOn (potential h ω kx ky m) (Icc a b) := by
    unfold potential
    apply ContinuousOn.add _ (by fun_prop)
    apply ContinuousOn.add
    · exact ContinuousOn.div (by fun_prop) (by fun_prop)
        (fun t ht ↦ mul_ne_zero (by norm_num) (mul_ne_zero_iff.mp (factors t ht)).1)
    · exact ContinuousOn.div (by fun_prop) (by fun_prop)
        (fun t ht ↦ mul_ne_zero (by norm_num) (mul_ne_zero_iff.mp (factors t ht)).2)
  have hcraw : ContinuousOn raw (Icc a b) := by
    dsimp [raw,system]
    fun_prop
  have hA : Continuous A := hcraw.comp_continuous (by dsimp [clip]; fun_prop) cmem
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcraw
  have hB (t : ℝ) : ‖A t‖ ≤ K := hK _ (cmem t)
  have hpos : 0 ≤ K := (norm_nonneg _).trans (hB c)
  have hinit : S c = z := ModeSeries.seriesAt
  have ds (t : ℝ) : HasDerivAt S (A t (S t)) t := ModeSeries.seriesDeriv hA hpos hB t
  have pair (t : ℝ) : A t (S t) =
      ((S t).2, -(potential h ω kx ky m (clip t) : ℂ) * (S t).1 -
        (damping h ω (clip t) : ℂ) * (S t).2) := applySystem _ _ _
  have dφ (t : ℝ) : HasDerivAt φ (S t).2 t := by
    have d := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (ds t)
    change HasDerivAt φ (A t (S t)).1 t at d
    simpa only [pair] using d
  have φ' : deriv φ = fun t ↦ (S t).2 := funext fun t ↦ (dφ t).deriv
  refine ⟨fun t _ ↦ ModeSeries.summableTerm hpos hB t,hinit,?_,?_⟩
  · intro t ht
    refine ⟨dφ t,?_⟩
    change deriv (deriv φ) t + _ * deriv φ t + _ * φ t = 0
    have d := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (ds t)
    change HasDerivAt (fun s ↦ (S s).2) (A t (S t)).2 t at d
    rw [φ',d.deriv,pair,clipEq ht]
    dsimp only [φ]
    ring
  · intro ψ hv hd hψ
    let V (t : ℝ) := (ψ t,deriv ψ t)
    have dV (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt V (A t (V t)) t := by
      obtain ⟨d1,d2,eq⟩ := hψ t ht
      have hvv := d1.hasDerivAt.prodMk d2.hasDerivAt
      apply hvv.congr_deriv
      rw [show A t = raw t by dsimp [A]; rw [clipEq ht]]
      dsimp only [raw]
      rw [applySystem]
      apply Prod.ext
      · rfl
      dsimp only [V]
      linear_combination eq
    have lip (t : ℝ) : LipschitzOnWith K.toNNReal (fun x ↦ A t x) univ :=
      ((A t).lipschitz.weaken (by exact_mod_cast (show ‖A t‖ ≤ K.toNNReal by simpa [Real.coe_toNNReal _ hpos] using hB t))).lipschitzOnWith
    have same := ODE_solution_unique_of_mem_Ioo (v := fun t x ↦ A t x) (s := fun _ ↦ univ)
      (fun t _ ↦ lip t) hc (fun t ht ↦ ⟨dV t ht,mem_univ _⟩) (fun t _ ↦ ⟨ds t,mem_univ _⟩)
      (show V c = S c by rw [hinit]; exact Prod.ext hv hd)
    exact fun t ht ↦ congrArg Prod.fst (same ht)
