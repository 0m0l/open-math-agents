import OMAStatements.S_mo_100494

/-!
The order dual has a uniform estimate on finite disjoint positive sums, obtained by transporting
band projections to ℓ₁ and averaging signed sums. The estimate yields uniformly norming lattice
homomorphisms via extreme points. Normalizing at a positive element with dense principal ideal
organizes these homomorphisms into countable weak-star compact slices. Successive differences
of the slice evaluations give a space of continuous functions vanishing on a closed set.
-/

namespace OMA.Mo100494

noncomputable section

open Filter Set
open scoped BigOperators Topology Pointwise

universe u

private def sign (b : Bool) : ℝ := if b then 1 else -1

private def signedSum {n : ℕ} (a : Fin n → ℝ) (ε : Fin n → Bool) : ℝ :=
  ∑ i, sign (ε i) * a i

private def signAverage {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ ε, f ε

private lemma signAverage_mono {n : ℕ} {f g : (Fin n → Bool) → ℝ} (h : ∀ ε, f ε ≤ g ε) :
    signAverage f ≤ signAverage g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ => h ε) (by positivity)

private lemma signAverage_add {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    signAverage (fun ε => f ε + g ε) = signAverage f + signAverage g := by
  simp only [signAverage, Finset.sum_add_distrib, mul_add]

private lemma signAverage_sub {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    signAverage (fun ε => f ε - g ε) = signAverage f - signAverage g := by
  simp only [signAverage, Finset.sum_sub_distrib, mul_sub]

private lemma signAverage_mul {n : ℕ} (r : ℝ) (f : (Fin n → Bool) → ℝ) :
    signAverage (fun ε => r * f ε) = r * signAverage f := by
  simp only [signAverage, ← Finset.mul_sum]
  ring

private lemma signAverage_const {n : ℕ} (r : ℝ) : signAverage (fun _ : Fin n → Bool => r) = r := by
  simp [signAverage, Fintype.card_fin]

private lemma signAverage_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    signAverage f = signAverage (fun ε => (f (Fin.cons true ε) + f (Fin.cons false ε)) / 2) := by
  unfold signAverage
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp f, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  change ((2 : ℝ) ^ (n + 1))⁻¹ * (∑ ε, (f (Fin.cons true ε) + f (Fin.cons false ε))) = _
  simp only [div_eq_mul_inv, ← Finset.sum_mul, pow_succ, mul_inv]
  ring

private lemma signedSum_cons {n : ℕ} (a : Fin (n + 1) → ℝ) (b : Bool) (ε : Fin n → Bool) :
    signedSum a (Fin.cons b ε) = sign b * a 0 + signedSum (fun i => a i.succ) ε := by
  simp only [signedSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private lemma signAverage_sq {n : ℕ} (a : Fin n → ℝ) :
    signAverage (fun ε => signedSum a ε ^ 2) = ∑ i, a i ^ 2 := by
  induction n with
  | zero => simp [signedSum, signAverage]
  | succ n ih =>
    rw [signAverage_succ, Fin.sum_univ_succ]
    simp only [signedSum_cons, sign, if_true, Bool.false_eq_true, if_false, one_mul, neg_mul]
    have he (ε : Fin n → Bool) : ((a 0 + signedSum (fun i => a i.succ) ε) ^ 2 +
        (-a 0 + signedSum (fun i => a i.succ) ε) ^ 2) / 2 =
        a 0 ^ 2 + signedSum (fun i => a i.succ) ε ^ 2 := by ring
    simp only [he, signAverage_add, signAverage_const, ih]

private lemma signAverage_fourth {n : ℕ} (a : Fin n → ℝ) :
    signAverage (fun ε => signedSum a ε ^ 4) ≤ 3 * (∑ i, a i ^ 2) ^ 2 := by
  induction n with
  | zero => simp [signedSum, signAverage]
  | succ n ih =>
    rw [signAverage_succ, Fin.sum_univ_succ]
    simp only [signedSum_cons, sign, if_true, Bool.false_eq_true, if_false, one_mul, neg_mul]
    have he (ε : Fin n → Bool) : ((a 0 + signedSum (fun i => a i.succ) ε) ^ 4 +
        (-a 0 + signedSum (fun i => a i.succ) ε) ^ 4) / 2 =
        a 0 ^ 4 + (6 * a 0 ^ 2 * signedSum (fun i => a i.succ) ε ^ 2 +
          signedSum (fun i => a i.succ) ε ^ 4) := by ring
    simp only [he, signAverage_add, signAverage_const, signAverage_mul, signAverage_sq]
    linarith [ih (fun i => a i.succ), show 0 ≤ a 0 ^ 4 by positivity]

private lemma signAverage_abs {n : ℕ} (a : Fin n → ℝ) :
    Real.sqrt (∑ i, a i ^ 2) ≤ 2 * signAverage (fun ε => |signedSum a ε|) := by
  let s := Real.sqrt (∑ i, a i ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s ^ 2 = ∑ i, a i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hna : 0 ≤ signAverage (fun ε => |signedSum a ε|) := by
    rw [← signAverage_const (n := n) 0]
    exact signAverage_mono fun _ => abs_nonneg _
  by_cases hz : s = 0
  · change s ≤ _
    rw [hz]
    positivity
  have hpt (t : ℝ) : 12 * s ^ 2 * t ^ 2 - t ^ 4 ≤ 16 * s ^ 3 * |t| := by
    have H : 0 ≤ (|t| - 2 * s) ^ 2 * |t| * (|t| + 4 * s) := by positivity
    have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
    have h4 : |t| ^ 4 = t ^ 4 := by
      calc
        _ = (|t| ^ 2) ^ 2 := by ring
        _ = _ := by rw [h2]; ring
    calc
      _ = 12 * s ^ 2 * |t| ^ 2 - |t| ^ 4 := by rw [h2, h4]
      _ ≤ _ := by linarith only [H]
  have h := signAverage_mono (fun ε => hpt (signedSum a ε))
  simp only [signAverage_sub, signAverage_mul, signAverage_sq, ← hs₂] at h
  have h4 := signAverage_fourth a
  rw [← hs₂] at h4
  let t := signAverage (fun ε => |signedSum a ε|)
  have hq : 9 * s ^ 4 ≤ 16 * s ^ 3 * t := by linarith only [h, h4]
  have hpos : 0 < s ^ 3 := pow_pos (lt_of_le_of_ne hs (Ne.symm hz)) _
  have hmul : (9 * s) * s ^ 3 ≤ (16 * t) * s ^ 3 := by
    calc
      _ = 9 * s ^ 4 := by ring
      _ ≤ _ := hq
      _ = _ := by ring
  have hfinal := (mul_le_mul_iff_left₀ hpos).mp hmul
  change s ≤ 2 * t
  linarith

private abbrev L1 := lp (fun _ : ℕ => ℝ) 1

private lemma l1_hasSum_norm (v : L1) : HasSum (fun i => ‖v i‖) ‖v‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one] using lp.hasSum_norm (by simp) v

private def l1Trunc (v : L1) (s : Finset ℕ) : L1 :=
  ∑ i ∈ s, lp.single 1 i (v i)

private lemma l1Trunc_norm (v : L1) (s : Finset ℕ) :
    ‖l1Trunc v s‖ = ∑ i ∈ s, ‖v i‖ := by
  simpa only [l1Trunc, ENNReal.toReal_one, Real.rpow_one] using lp.norm_sum_single
    (p := 1) (by simp) (fun i => v i) s

private lemma l1Trunc_tendsto (v : L1) :
    Tendsto (fun n => l1Trunc v (Finset.range n)) atTop (𝓝 v) :=
  (lp.hasSum_single (by simp) v).tendsto_sum_nat

private lemma l1Trunc_consecutive (v : L1) {p q : ℕ} (h : p ≤ q) :
    l1Trunc v (Finset.range p) + l1Trunc v (Finset.Ico p q) = l1Trunc v (Finset.range q) := by
  have he : Finset.range p ∪ Finset.Ico p q = Finset.range q := by
    ext i
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hd : Disjoint (Finset.range p) (Finset.Ico p q) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega
  simp only [l1Trunc, ← Finset.sum_union hd, he]

private def l1Functional (a : ℕ → ℝ) (ha : ∀ i, ‖a i‖ ≤ 1) : StrongDual ℝ L1 := by
  have hb (v : L1) (i : ℕ) : ‖a i * v i‖ ≤ ‖v i‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha i)
  have hs (v : L1) : Summable (fun i => a i * v i) :=
    (l1_hasSum_norm v).summable.of_norm_bounded (hb v)
  exact ({
    toFun v := ∑' i, a i * v i
    map_add' v w := by
      simp only [lp.coeFn_add, Pi.add_apply, mul_add, (hs v).tsum_add (hs w)]
    map_smul' r v := by
      simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
      congr 1
      ext i
      ring
  } : L1 →ₗ[ℝ] ℝ).mkContinuous 1 fun v => by
    change ‖∑' i, a i * v i‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using tsum_of_norm_bounded (l1_hasSum_norm v) (hb v)

private lemma l1Functional_bound (a : ℕ → ℝ) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ‖l1Functional a ha‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖∑' i, a i * v i‖ ≤ _
  rw [one_mul]
  exact tsum_of_norm_bounded (l1_hasSum_norm v) fun i => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha i)

private lemma l1Functional_single (a : ℕ → ℝ) (ha : ∀ i, ‖a i‖ ≤ 1) (i : ℕ) (r : ℝ) :
    l1Functional a ha (lp.single 1 i r) = a i * r := by
  change (∑' j, a j * (lp.single 1 i r : L1) j) = _
  rw [tsum_eq_single i, lp.single_apply_self]
  intro j hj
  have hz : (lp.single 1 i r : L1) j = 0 :=
    lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 i r hj
  exact mul_eq_zero_of_right _ hz

/-- Gliding humps in the real sequence space give the Schur property. -/
private lemma schur (v : ℕ → L1)
    (hv : ∀ f : StrongDual ℝ L1, Tendsto (fun n => f (v n)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  classical
  by_contra ht
  simp only [Metric.tendsto_atTop, dist_zero_right, not_forall, not_exists,
    not_lt] at ht
  obtain ⟨ε, hε, hbad⟩ := ht
  have hh (p : ℕ) : Tendsto (fun n => ‖l1Trunc (v n) (Finset.range p)‖) atTop (𝓝 0) := by
    simp only [l1Trunc_norm]
    have hcoord (i : ℕ) : Tendsto (fun n => ‖v n i‖) atTop (𝓝 0) := by
      have h := (hv (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i)).norm
      rw [norm_zero] at h
      exact h
    simpa using tendsto_finsetSum (Finset.range p) (fun i _ => hcoord i)
  have hchoose (p i : ℕ) : ∃ n ≥ i, ε ≤ ‖v n‖ ∧ ‖l1Trunc (v n) (Finset.range p)‖ < ε / 8 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hh p) (ε / 8) (by positivity)
    obtain ⟨n, hn, hn'⟩ := hbad (max N i)
    refine ⟨n, (le_max_right _ _).trans hn, hn', ?_⟩
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using
      hN n ((le_max_left _ _).trans hn)
  choose m hm₁ hm₂ hm₃ using hchoose
  have hcut (p i : ℕ) : ∃ q > p, ‖v (m p i) - l1Trunc (v (m p i)) (Finset.range q)‖ < ε / 8 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (l1Trunc_tendsto (v (m p i))) (ε / 8)
      (by positivity)
    refine ⟨max N (p + 1), by omega, ?_⟩
    rw [← dist_eq_norm, dist_comm]
    exact hN _ (le_max_left _ _)
  choose q hq₁ hq₂ using hcut
  let c : ℕ → ℕ := Nat.rec 0 (fun i p => q p i)
  have hc : StrictMono c := strictMono_nat_of_lt_succ fun i => hq₁ (c i) i
  let k (i : ℕ) := m (c i) i
  let s (i : ℕ) := Finset.Ico (c i) (c (i + 1))
  have hs {i j r : ℕ} (hi : r ∈ s i) (hj : r ∈ s j) : i = j := by
    simp only [s, Finset.mem_Ico] at hi hj
    rcases lt_trichotomy i j with hij | hij | hij
    · have h := hc.monotone (show i + 1 ≤ j by omega)
      omega
    · exact hij
    · have h := hc.monotone (show j + 1 ≤ i by omega)
      omega
  let a (r : ℕ) : ℝ :=
    if h : ∃ i, r ∈ s i then if 0 ≤ v (k h.choose) r then 1 else -1 else 0
  have ha (r : ℕ) : ‖a r‖ ≤ 1 := by
    dsimp [a]
    split_ifs <;> simp
  let f := l1Functional a ha
  have hf (i : ℕ) : f (l1Trunc (v (k i)) (s i)) = ‖l1Trunc (v (k i)) (s i)‖ := by
    rw [l1Trunc_norm, l1Trunc, map_sum]
    apply Finset.sum_congr rfl
    intro r hr
    change l1Functional a ha _ = _
    rw [l1Functional_single, Real.norm_eq_abs]
    have he : ∃ j, r ∈ s j := ⟨i, hr⟩
    have hj : he.choose = i := hs he.choose_spec hr
    simp only [a, dif_pos he, hj]
    by_cases h : 0 ≤ v (k i) r
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (lt_of_not_ge h)]
  have he (i : ℕ) : ‖v (k i) - l1Trunc (v (k i)) (s i)‖ < ε / 4 := by
    let w := v (k i)
    have hsum := l1Trunc_consecutive w (hc.monotone (Nat.le_succ i))
    have h₁ : ‖l1Trunc w (Finset.range (c i))‖ < ε / 8 := hm₃ (c i) i
    have h₂ : ‖w - l1Trunc w (Finset.range (c (i + 1)))‖ < ε / 8 := hq₂ (c i) i
    change ‖w - l1Trunc w (Finset.Ico (c i) (c (i + 1)))‖ < _
    rw [show w - l1Trunc w (Finset.Ico (c i) (c (i + 1))) =
      (w - l1Trunc w (Finset.range (c (i + 1)))) + l1Trunc w (Finset.range (c i)) by
        rw [← hsum]; abel]
    linarith [norm_add_le (w - l1Trunc w (Finset.range (c (i + 1)))) (l1Trunc w (Finset.range (c i)))]
  have hval (i : ℕ) : ε / 2 ≤ f (v (k i)) := by
    let z := l1Trunc (v (k i)) (s i)
    have hnorm := norm_add_le (v (k i) - z) z
    rw [sub_add_cancel] at hnorm
    have hdiff : f z - f (v (k i)) ≤ ‖v (k i) - z‖ := by
      have hh := f.le_opNorm (v (k i) - z)
      rw [map_sub] at hh
      have hh' := mul_le_of_le_one_left (norm_nonneg (v (k i) - z)) (l1Functional_bound a ha)
      rw [Real.norm_eq_abs] at hh
      linarith [neg_le_abs (f (v (k i)) - f z)]
    linarith [he i, hf i, hm₂ (c i) i]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hv f) (ε / 2) (by positivity)
  have hn := hN (k N) (hm₁ (c N) N)
  rw [Real.dist_eq, sub_zero] at hn
  linarith [hval N, le_abs_self (f (v (k N)))]

private lemma l1_separable : TopologicalSpace.SeparableSpace L1 := by
  let v (i : ℕ) : L1 := lp.single 1 i (1 : ℝ)
  let W := Submodule.span ℚ (range v)
  have hc : Countable W := inferInstanceAs (Countable (Submodule.span ℚ (range v)))
  apply TopologicalSpace.SeparableSpace.of_denseRange (fun w : W => (w : L1))
  have hs (i : ℕ) (r : ℝ) : (lp.single 1 i r : L1) ∈ W.topologicalClosure := by
    let T := lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 1 i
    have hc' : (r : ℝ) ∈ closure (range fun q : ℚ => (q : ℝ)) :=
      (Rat.denseRange_cast r)
    have h := image_closure_subset_closure_image T.continuous (mem_image_of_mem T hc')
    apply closure_mono _ h
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    have hv : v i ∈ W := Submodule.subset_span (mem_range_self i)
    have hq := W.smul_mem q hv
    have he : T (q : ℝ) = q • v i := by
      change lp.single 1 i (q : ℝ) = q • v i
      rw [← lp.single_smul (E := fun _ : ℕ => ℝ)]
      congr
      simp
    rwa [he]
  intro f
  change f ∈ closure (range (@Subtype.val L1 (· ∈ W)))
  rw [Subtype.range_coe]
  apply IsClosed.mem_of_tendsto W.isClosed_topologicalClosure (l1Trunc_tendsto f)
  exact Eventually.of_forall fun n => W.topologicalClosure.sum_mem fun i _ => hs i (f i)

private lemma summable_finite_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Summable (f i)) : Summable (fun j => ∑ i ∈ s, f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self _ _)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma l1_clm_bound (Q : L1 →L[ℝ] L1) (a : L1) :
    ‖Q a‖ ≤ ∑' j, ‖a j‖ * ‖Q (lp.single 1 j (1 : ℝ))‖ := by
  have he (j : ℕ) : (lp.single 1 j (a j) : L1) = a j • lp.single 1 j (1 : ℝ) := by
    ext k
    simp only [lp.single_apply, lp.coeFn_smul]
    by_cases h : k = j <;> simp [h]
  have hs := (lp.hasSum_single (p := 1) (by simp) a).map Q Q.continuous
  have hn : Summable (fun j => ‖Q (lp.single 1 j (a j))‖) := by
    apply ((l1_hasSum_norm a).summable.mul_left ‖Q‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    simpa only [lp.norm_single (by norm_num : (0 : ENNReal) < 1)] using Q.le_opNorm (lp.single 1 j (a j))
  simpa only [← hs.tsum_eq, Function.comp_apply, he, map_smul, norm_smul] using norm_tsum_le_tsum_norm hn

private lemma norm_row_sum {n : ℕ} (Q : Fin n → L1 →L[ℝ] L1) (K : ℝ)
    (hQ : ∀ (ε : Fin n → Bool) (a : L1), ‖∑ i, sign (ε i) • Q i a‖ ≤ K * ‖a‖)
    (a : L1) :
    let r (j : ℕ) := Real.sqrt (∑ i, (Q i a j) ^ 2)
    Summable r ∧ ∑' j, r j ≤ 2 * K * ‖a‖ := by
  dsimp only
  have h (s : Finset ℕ) : ∑ j ∈ s, Real.sqrt (∑ i, Q i a j ^ 2) ≤ 2 * K * ‖a‖ := by
    calc
      _ ≤ ∑ j ∈ s, 2 * signAverage (fun ε => |signedSum (fun i => Q i a j) ε|) :=
        Finset.sum_le_sum fun j _ => signAverage_abs (fun i => Q i a j)
      _ = 2 * signAverage (fun ε => ∑ j ∈ s, |signedSum (fun i => Q i a j) ε|) := by
        simp only [signAverage, ← Finset.mul_sum]
        congr 2
        exact Finset.sum_comm
      _ ≤ 2 * signAverage (fun _ : Fin n → Bool => K * ‖a‖) := by
        refine mul_le_mul_of_nonneg_left (signAverage_mono fun ε => ?_) (by norm_num)
        let v : L1 := ∑ i, sign (ε i) • Q i a
        have hv (j : ℕ) : signedSum (fun i => Q i a j) ε = v j := by
          let ev : L1 →ₗ[ℝ] ℝ := lp.evalₗ _ 1 j
          change _ = ev (∑ i, sign (ε i) • Q i a)
          rw [map_sum]
          simp only [signedSum, map_smul, smul_eq_mul, ev, lp.evalₗ_apply]
        simp only [hv, ← Real.norm_eq_abs]
        exact ((l1_hasSum_norm v).summable.sum_le_tsum s (fun j _ => norm_nonneg _)).trans
          ((l1_hasSum_norm v).tsum_eq.trans_le (hQ ε a))
      _ = _ := by rw [signAverage_const]; ring
  exact ⟨summable_of_sum_le (fun _ => Real.sqrt_nonneg _) h,
    Real.tsum_le_of_sum_le (fun _ => Real.sqrt_nonneg _) h⟩

private lemma abs_mul_row_le {n : ℕ} (a b : Fin n → ℝ) :
    ∑ i, ‖a i‖ * ‖b i‖ ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)
  simp only [Real.norm_eq_abs, sq_abs] at h
  have ha : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul ha]
  have ht := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))] at ht
  simpa only [Real.norm_eq_abs] using ht

/-- A uniformly bounded finite family of signed projections on ℓ₁ has a uniform sum estimate. -/
private lemma projection_sum_bound {n : ℕ} (Q : Fin n → L1 →L[ℝ] L1) (K : ℝ) (hK : 0 ≤ K)
    (hQ : ∀ (ε : Fin n → Bool) (a : L1), ‖∑ i, sign (ε i) • Q i a‖ ≤ K * ‖a‖)
    (hproj : ∀ i a, Q i (Q i a) = Q i a) (a : L1) :
    ∑ i, ‖Q i a‖ ≤ (2 * K)^2 * ‖a‖ := by
  let r (a : L1) (j : ℕ) := Real.sqrt (∑ i, (Q i a j)^2)
  have hr (a : L1) : Summable (r a) ∧ ∑' j, r a j ≤ 2 * K * ‖a‖ := norm_row_sum Q K hQ a
  let v (j : ℕ) : L1 := lp.single 1 j (1 : ℝ)
  have hv (j : ℕ) : ‖v j‖ = 1 := by simp [v, lp.norm_single (by norm_num : (0 : ENNReal) < 1)]
  have hcol (j : ℕ) : ∑ i, ‖Q i a j‖ * ‖Q i (v j)‖ ≤ r a j * (2 * K) := by
    calc
      _ = ∑' k, ∑ i, ‖Q i a j‖ * ‖Q i (v j) k‖ := by
        rw [Summable.tsum_finsetSum (fun i _ => (l1_hasSum_norm (Q i (v j))).summable.mul_left _)]
        apply Finset.sum_congr rfl
        intro i _
        rw [(l1_hasSum_norm (Q i (v j))).summable.tsum_mul_left, (l1_hasSum_norm (Q i (v j))).tsum_eq]
      _ ≤ ∑' k, r a j * r (v j) k := by
        exact ((summable_finite_sum _ fun i _ => (l1_hasSum_norm (Q i (v j))).summable.mul_left _)).tsum_le_tsum
          (fun k => abs_mul_row_le (fun i => Q i a j) (fun i => Q i (v j) k)) ((hr (v j)).1.mul_left _)
      _ ≤ _ := by
        rw [(hr (v j)).1.tsum_mul_left]
        refine mul_le_mul_of_nonneg_left ((hr (v j)).2.trans_eq ?_) (Real.sqrt_nonneg _)
        rw [hv, mul_one]
  have hs (i : Fin n) : Summable (fun j => ‖Q i a j‖ * ‖Q i (v j)‖) := by
    apply ((l1_hasSum_norm (Q i a)).summable.mul_right ‖Q i‖).of_nonneg_of_le (fun j => by positivity)
    intro j
    have hb := (Q i).le_opNorm (v j)
    rw [hv, mul_one] at hb
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  calc
    _ ≤ ∑ i, ∑' j, ‖Q i a j‖ * ‖Q i (v j)‖ := Finset.sum_le_sum fun i _ =>
      (congrArg norm (hproj i a)).symm.trans_le (l1_clm_bound (Q i) (Q i a))
    _ = ∑' j, ∑ i, ‖Q i a j‖ * ‖Q i (v j)‖ := (Summable.tsum_finsetSum (fun i _ => hs i)).symm
    _ ≤ ∑' j, r a j * (2 * K) :=
      (summable_finite_sum _ (fun i _ => hs i)).tsum_le_tsum hcol ((hr a).1.mul_right _)
    _ ≤ _ := by
      rw [(hr a).1.tsum_mul_right]
      calc
        _ ≤ (2 * K * ‖a‖) * (2 * K) := mul_le_mul_of_nonneg_right (hr a).2 (by positivity)
        _ = _ := by ring

private lemma countable_compact_embedding {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [Countable Y] : ∃ φ : C(Y, ℕ → Bool), Function.Injective φ := by
  classical
  have hSep (p : Y × Y) : ∃ U : Set Y, IsClopen U ∧ (p.1 ≠ p.2 → p.1 ∈ U ∧ p.2 ∉ U) := by
    by_cases h : p.1 = p.2
    · exact ⟨∅, isClopen_empty, fun hn => (hn h).elim⟩
    · obtain ⟨U, hU, hUp, hsub⟩ := compact_exists_isClopen_in_isOpen
        (isOpen_compl_singleton (x := p.2)) (by simpa using h)
      exact ⟨U, hU, fun _ => ⟨hUp, fun hp => (hsub hp) (mem_singleton _)⟩⟩
  choose U hU hUV using hSep
  let := Encodable.ofCountable (Y × Y)
  let V (n : ℕ) : Set Y := (Encodable.decode (α := Y × Y) n).elim ∅ U
  have hV (n : ℕ) : IsClopen (V n) := by
    unfold V
    cases Encodable.decode (α := Y × Y) n
    · exact isClopen_empty
    · exact hU _
  let φ (x : Y) (n : ℕ) := (V n).boolIndicator x
  have hφ : Continuous φ := continuous_pi fun n => (continuous_boolIndicator_iff_isClopen _).2 (hV n)
  have hi : Function.Injective φ := by
    intro x y he
    by_contra hne
    obtain ⟨hx, hy⟩ := hUV (x,y) hne
    have H := congrFun he (Encodable.encode (x, y))
    change (V (Encodable.encode (x, y))).boolIndicator x = _ at H
    change x ∈ U (x, y) at hx
    change y ∉ U (x, y) at hy
    simp [φ, V, Set.boolIndicator, hx, hy] at H
  exact ⟨⟨φ, hφ⟩, hi⟩

private lemma countable_compact_retraction {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [Countable Y] {s : Set Y} (hs : IsClosed s) (hne : s.Nonempty) :
    ∃ r : C(Y, s), ∀ p : s, r p = p := by
  obtain ⟨φ, hi⟩ := countable_compact_embedding (Y := Y)
  have hφ := φ.continuous
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs.isCompact
  let φs : s → (ℕ → Bool) := φ ∘ Subtype.val
  have hEmb : Topology.IsClosedEmbedding φs :=
    (hφ.comp (continuous_subtype_val (p := (· ∈ s)))).isClosedEmbedding (hi.comp Subtype.val_injective)
  let E : s ≃ₜ range φs := hEmb.isEmbedding.toHomeomorph
  obtain ⟨r, hr, _, hcr⟩ := PiNat.exists_retraction_subtype_of_isClosed hEmb.isClosed_range
    (range_nonempty_iff_nonempty.mpr hne.to_subtype)
  refine ⟨⟨E.symm ∘ r ∘ φ, E.symm.continuous.comp (hcr.comp hφ)⟩, fun p => ?_⟩
  change E.symm (r (φ p)) = p
  have hsφ : φ (p : Y) = (E p : ℕ → Bool) := rfl
  rw [hsφ, hr, E.symm_apply_apply]

private lemma extension_of_closed_inclusion {A B : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] [T2Space B] [Countable B]
    (j : C(A, B)) (hj : Function.Injective j) :
    ∃ E : C(A, ℝ) →L[ℝ] C(B, ℝ), (∀ f, ‖E f‖ ≤ ‖f‖) ∧ ∀ f a, E f (j a) = f a := by
  classical
  by_cases hA : Nonempty A
  · let h := j.continuous.isClosedEmbedding hj
    let e := h.isEmbedding.toHomeomorph
    obtain ⟨r, hr⟩ := countable_compact_retraction h.isClosed_range (range_nonempty_iff_nonempty.mpr hA)
    let rr : C(B,A) := ⟨e.symm ∘ r, e.symm.continuous.comp r.continuous⟩
    have hrr (a : A) : rr (j a) = a := by
      change e.symm (r (j a)) = a
      have he : j a = ((e a).1 : B) := rfl
      rw [he, hr, e.symm_apply_apply]
    exact ⟨ContinuousMap.compCLM ℝ ℝ rr,
      fun f => (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => f.norm_coe_le_norm _,
      fun f a => congrArg f (hrr a)⟩
  · exact ⟨0, by simp, fun f a => (hA ⟨a⟩).elim⟩

section CompactFamily

open scoped OnePoint

variable {A : ℕ → Type*} [∀ n, TopologicalSpace (A n)] [∀ n, CompactSpace (A n)]
  [∀ n, T2Space (A n)]

private abbrev FamilyCompact (A : ℕ → Type*) := OnePoint (Σ n, A n)

private def familyPoint (n : ℕ) (a : A n) : FamilyCompact A := ((⟨n, a⟩ : Σ n, A n) : OnePoint _)

omit [∀ (n : ℕ), CompactSpace (A n)] [∀ (n : ℕ), T2Space (A n)] in
private lemma continuous_familyPoint (n : ℕ) : Continuous (familyPoint (A := A) n) :=
  OnePoint.continuous_coe.comp continuous_sigmaMk

private def familyRestrict (f : C(FamilyCompact A, ℝ)) (n : ℕ) : C(A n, ℝ) :=
  f.comp ⟨familyPoint n, continuous_familyPoint n⟩

omit [∀ (n : ℕ), T2Space (A n)] in
private lemma sigma_compact_range (N : ℕ) : IsCompact {a : Σ n, A n | a.1 < N} := by
  have he : {a : Σ n, A n | a.1 < N} = ⋃ n ∈ Finset.range N, range (Sigma.mk (β := A) n) := by
    ext ⟨n,a⟩
    simp
  rw [he]
  exact (Finset.range N).finite_toSet.isCompact_biUnion fun n _ => isCompact_range continuous_sigmaMk

private def familyAssemble (f : ∀ n, C(A n, ℝ))
    (hf : Tendsto (fun n => ‖f n‖) atTop (𝓝 0)) : C(FamilyCompact A, ℝ) := by
  let g : C((Σ n, A n), ℝ) := ⟨fun a => f a.1 a.2, continuous_sigma_iff.mpr fun n => (f n).continuous⟩
  refine OnePoint.continuousMapMk g 0 ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf ε hε
  have hc := sigma_compact_range (A := A) N
  have hp : {a : Σ n, A n | a.1 < N}ᶜ ∈ coclosedCompact (Σ n, A n) :=
    compl_mem_coclosedCompact.mpr (by rw [hc.isClosed.closure_eq]; exact hc)
  filter_upwards [hp] with a ha
  have hn : N ≤ a.1 := Nat.le_of_not_gt ha
  rw [dist_zero_right]
  exact ((f a.1).norm_coe_le_norm a.2).trans_lt (by simpa using hN _ hn)

private lemma familyAssemble_infty (f : ∀ n, C(A n, ℝ)) (hf) :
    familyAssemble f hf (∞ : FamilyCompact A) = 0 := rfl

omit [∀ (n : ℕ), T2Space (A n)] in
private lemma familyRestrict_vanish (f : C(FamilyCompact A, ℝ)) (hf : f (∞ : FamilyCompact A) = 0) :
    Tendsto (fun n => ‖familyRestrict f n‖) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hh := OnePoint.continuousAt_infty.mp f.continuous.continuousAt (Metric.ball 0 (ε / 2))
    (by rw [hf]; exact Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨s, _, hs, hms⟩ := hh
  have hfst : Continuous (Sigma.fst : (Σ n, A n) → ℕ) := continuous_sigma_iff.mpr fun _ => continuous_const
  have hfin := (hs.image hfst).finite (isDiscrete_iff_discreteTopology.mpr inferInstance)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (show 0 ≤ ε / 2 by positivity)).mpr fun a => ?_) (by linarith)
  have hmem : (⟨n,a⟩ : Σ n, A n) ∈ sᶜ := by
    intro h
    have H := hN (mem_image_of_mem Sigma.fst h)
    exact (Nat.not_succ_le_self N) (hn.trans H)
  have hh' := hms hmem
  change dist (f (familyPoint n a)) 0 < ε / 2 at hh'
  rw [dist_zero_right] at hh'
  exact hh'.le

private def familyVanishing (Z : ∀ n, Set (A n)) : Submodule ℝ C(FamilyCompact A, ℝ) where
  carrier := {f | f (∞ : FamilyCompact A) = 0 ∧ ∀ n a, a ∈ Z n → f (familyPoint n a) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨by simp [hf, hg], fun n a ha => by simp [hf' n a ha, hg' n a ha]⟩
  smul_mem' := by
    rintro r f ⟨hf, hf'⟩
    exact ⟨by simp [hf], fun n a ha => by simp [hf' n a ha]⟩

omit [∀ (n : ℕ), CompactSpace (A n)] [∀ (n : ℕ), T2Space (A n)] in
private lemma familyVanishing_closed (Z : ∀ n, Set (A n)) :
    IsClosed (familyVanishing Z : Set C(FamilyCompact A, ℝ)) := by
  have he : (familyVanishing Z : Set C(FamilyCompact A, ℝ)) =
      {f | f (∞ : FamilyCompact A) = 0} ∩ ⋂ (n : ℕ) (a : A n) (_ : a ∈ Z n), {f | f (familyPoint n a) = 0} := by
    ext f
    simp [familyVanishing]
  rw [he]
  exact (isClosed_eq ((ContinuousMap.evalCLM (R := ℝ) _).continuous) continuous_const).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq ((ContinuousMap.evalCLM (R := ℝ) _).continuous) continuous_const)

end CompactFamily


section CompactFamilyRepresentation

variable {A : ℕ → Type u} [∀ n, TopologicalSpace (A n)] [∀ n, CompactSpace (A n)]
  [∀ n, T2Space (A n)] [∀ n, Countable (A n)]


open scoped OnePoint

private def continuousEquivOfBijective {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (T : E →L[ℝ] F) (hT : Function.Bijective T) : E ≃L[ℝ] F :=
  ContinuousLinearEquiv.ofBijective (σ := RingHom.id ℝ) (σ' := RingHom.id ℝ) T
    (LinearMap.ker_eq_bot_of_injective (f := T.toLinearMap) hT.1)
    (LinearMap.range_eq_top_of_surjective T.toLinearMap hT.2)

private def pointKernel {K : Type*} [TopologicalSpace K] (p : K) : Submodule ℝ C(K, ℝ) :=
  (ContinuousMap.evalCLM (R := ℝ) p).ker

private lemma pointKernel_closed {K : Type*} [TopologicalSpace K] (p : K) :
    IsClosed (pointKernel p : Set C(K, ℝ)) :=
  (ContinuousMap.evalCLM (R := ℝ) p).isClosed_ker

private lemma convergent_sequence_embedding {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Countable K] (p : K) (hp : ¬ IsOpen ({p} : Set K)) :
    ∃ j : C(OnePoint ℕ, K), j ∞ = p ∧ Function.Injective j := by
  obtain ⟨φ, hφ⟩ := countable_compact_embedding (Y := K)
  have : SecondCountableTopology K :=
    (φ.continuous.isClosedEmbedding hφ).isEmbedding.isInducing.secondCountableTopology
  have : NeBot (𝓝[({p} : Set K)ᶜ] p) := by
    by_contra hn
    exact hp ((isOpen_singleton_iff_punctured_nhds p).2 (not_neBot.mp hn))
  have hInf {U : Set K} (hU : U ∈ 𝓝 p) : (U \ {p}).Infinite :=
    (infinite_of_mem_nhds p hU).sdiff (finite_singleton p)
  have : Infinite ↥(({p} : Set K)ᶜ) := by
    have H := hInf (U := univ) univ_mem
    rw [← compl_eq_univ_sdiff] at H
    exact H.to_subtype
  let e : ℕ ≃ ↥(({p} : Set K)ᶜ) := Classical.choice inferInstance
  let u (n : ℕ) : K := (e n).1
  have hu : Function.Injective u := Subtype.val_injective.comp e.injective
  have hcl : MapClusterPt p atTop u := by
    apply mapClusterPt_iff_frequently.mpr
    intro U hU
    apply frequently_atTop.mpr
    intro n
    have hs : (u '' (↑(Finset.range n) : Set ℕ)).Finite := (Finset.range n).finite_toSet.image u
    obtain ⟨x, ⟨hx, hxp⟩, hxs⟩ := ((hInf hU).sdiff hs).nonempty
    obtain ⟨k, hk⟩ := e.surjective ⟨x, hxp⟩
    have he : u k = x := congrArg Subtype.val hk
    refine ⟨k, Nat.le_of_not_gt (fun h => hxs ⟨k, Finset.mem_range.mpr h, he⟩), he ▸ hx⟩
  obtain ⟨θ, hθ, ht⟩ := hcl.tendsto_subseq
  let j := OnePoint.continuousMapMkNat (u ∘ θ) p ht
  refine ⟨j, rfl, ?_⟩
  intro x y he
  cases x using OnePoint.rec <;> cases y using OnePoint.rec
  · rfl
  · exact ((e _).2 he.symm).elim
  · exact ((e _).2 he).elim
  · exact congrArg OnePoint.some ((hu.comp hθ.injective) he)

private def insertLimitFun (f : C(OnePoint ℕ, ℝ)) : C(OnePoint ℕ, ℝ) := by
  have hf := (OnePoint.continuous_iff_from_nat f).mp f.continuous
  refine OnePoint.continuousMapMkNat (fun
    | 0 => f ∞
    | n + 1 => f (n : OnePoint ℕ) - f ∞) 0 ?_
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [sub_self] using hf.sub_const (f ∞)

private def insertLimit : C(OnePoint ℕ, ℝ) →L[ℝ] C(OnePoint ℕ, ℝ) := by
  refine LinearMap.mkContinuous
    { toFun := insertLimitFun
      map_add' := ?_
      map_smul' := ?_ } 2 ?_
  · intro f g
    ext x
    cases x using OnePoint.rec with
    | infty => change (0 : ℝ) = 0 + 0; simp
    | coe n =>
      cases n with
      | zero => rfl
      | succ n =>
        change (f n + g n) - (f ∞ + g ∞) = (f n - f ∞) + (g n - g ∞)
        abel
  · intro r f
    ext x
    cases x using OnePoint.rec with
    | infty => change (0 : ℝ) = r * 0; simp
    | coe n =>
      cases n with
      | zero => rfl
      | succ n =>
        change r * f n - r * f ∞ = r * (f n - f ∞)
        exact (mul_sub _ _ _).symm
  · intro f
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    cases x using OnePoint.rec with
    | infty => change ‖(0 : ℝ)‖ ≤ 2 * ‖f‖; simp
    | coe n =>
      cases n with
      | zero =>
        change ‖f ∞‖ ≤ 2 * ‖f‖
        linarith [f.norm_coe_le_norm (∞ : OnePoint ℕ), norm_nonneg f]
      | succ n =>
        change ‖f n - f ∞‖ ≤ 2 * ‖f‖
        linarith [norm_sub_le (f n) (f ∞), f.norm_coe_le_norm n, f.norm_coe_le_norm (∞ : OnePoint ℕ)]

private def recoverLimit (f : C(OnePoint ℕ, ℝ)) : C(OnePoint ℕ, ℝ) := by
  have hf := (OnePoint.continuous_iff_from_nat f).mp f.continuous
  have hs := (tendsto_add_atTop_iff_nat 1).mpr hf
  refine OnePoint.continuousMapMkNat (fun n => f ((n + 1 : ℕ) : OnePoint ℕ) - f ∞ + f (0 : ℕ))
    (f (0 : ℕ)) ?_
  simpa only [sub_self, zero_add] using (hs.sub_const (f ∞)).add_const (f (0 : ℕ))

private lemma recoverLimit_insertLimit (f : C(OnePoint ℕ, ℝ)) : recoverLimit (insertLimit f) = f := by
  ext x
  cases x using OnePoint.rec with
  | infty => rfl
  | coe n => change f n - f ∞ - 0 + f ∞ = f n; ring

private lemma insertLimit_recoverLimit (f : C(OnePoint ℕ, ℝ)) (hf : f ∞ = 0) :
    insertLimit (recoverLimit f) = f := by
  ext x
  cases x using OnePoint.rec with
  | infty => exact hf.symm
  | coe n =>
    cases n with
    | zero => rfl
    | succ n => change f (n + 1 : ℕ) - f ∞ + f (0 : ℕ) - f (0 : ℕ) = f (n + 1 : ℕ)
                rw [hf, sub_zero, add_sub_cancel_right]

private lemma pointKernel_nonisolated (K : Type u) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Countable K] (p : K) (hp : ¬ IsOpen ({p} : Set K)) :
    Nonempty (pointKernel p ≃L[ℝ] C(K, ℝ)) := by
  obtain ⟨j, hjp, hj⟩ := convergent_sequence_embedding p hp
  obtain ⟨E, _, hE⟩ := extension_of_closed_inclusion j hj
  let R := ContinuousMap.compCLM ℝ ℝ j
  have hRE (f : C(OnePoint ℕ, ℝ)) : R (E f) = f := by ext x; exact hE f x
  let T₀ := ContinuousLinearMap.id ℝ C(K, ℝ) + E.comp (insertLimit.comp R - R)
  have hT (f : C(K, ℝ)) : T₀ f = f + E (insertLimit (R f) - R f) := rfl
  have hRT (f : C(K, ℝ)) : R (T₀ f) = insertLimit (R f) := by
    rw [hT, map_add, hRE]
    abel
  have hTp (f : C(K, ℝ)) : T₀ f ∈ pointKernel p := by
    change T₀ f p = 0
    rw [← hjp]
    exact congrArg (fun g : C(OnePoint ℕ, ℝ) => g ∞) (hRT f)
  let T := T₀.codRestrict (pointKernel p) hTp
  have hi : Function.Injective T := by
    intro f g h
    have he : T₀ f = T₀ g := congrArg Subtype.val h
    have hR : R f = R g := by
      simpa only [recoverLimit_insertLimit] using congrArg recoverLimit ((hRT f).symm.trans
        ((congrArg R he).trans (hRT g)))
    rw [hT, hT, hR] at he
    exact add_right_cancel he
  have hs : Function.Surjective T := by
    intro f
    let g := recoverLimit (R f.1)
    let x := f.1 + E (g - R f.1)
    have hx : R x = g := by
      rw [show x = f.1 + E (g - R f.1) from rfl, map_add, hRE]
      abel
    have hRf : R f.1 ∞ = 0 := by
      change f.1 (j ∞) = 0
      rw [hjp]
      exact f.2
    refine ⟨x, Subtype.ext ?_⟩
    change T₀ x = f.1
    rw [hT, hx, show insertLimit g = R f.1 from insertLimit_recoverLimit _ hRf]
    change f.1 + E (g - R f.1) + E (R f.1 - g) = f.1
    rw [add_assoc, ← map_add, sub_add_sub_cancel, sub_self, map_zero, add_zero]
  have : CompleteSpace (pointKernel p) := (pointKernel_closed p).completeSpace_coe
  let F := continuousEquivOfBijective (E := C(K, ℝ)) (F := ↥(pointKernel p)) T ⟨hi, hs⟩
  exact ⟨F.symm⟩

/-- At an isolated point one deletes the point. At a nonisolated point one retracts onto a
convergent sequence with that limit and shifts the null-sequence coordinates. -/
private lemma pointKernel_representation (K : Type u) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Countable K] (p : K) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S),
      Countable S ∧ Nonempty (pointKernel p ≃L[ℝ] C(S, ℝ)) := by
  classical
  by_cases hp : IsOpen ({p} : Set K)
  · let S := ({p} : Set K)ᶜ
    have hs : IsClopen S := ⟨hp.isClosed_compl, isClosed_singleton.isOpen_compl⟩
    let hc : CompactSpace S := isCompact_iff_compactSpace.mp hs.isClosed.isCompact
    let j : C(S,K) := ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨E, _, hE⟩ := extension_of_closed_inclusion j Subtype.val_injective
    let T := (ContinuousMap.compCLM ℝ ℝ j).comp (pointKernel p).subtypeL
    have hi : Function.Injective T := by
      intro f g h
      apply Subtype.ext
      ext x
      by_cases hx : x = p
      · subst x
        exact (show f.1 p = 0 from f.2).trans (show g.1 p = 0 from g.2).symm
      · exact congrArg (fun k : C(S,ℝ) => k ⟨x, hx⟩) h
    have hsurj : Function.Surjective T := by
      intro f
      let g : C(K,ℝ) := ⟨S.indicator (E f), hs.continuous_indicator (E f).continuous⟩
      have hg : g p = 0 := by
        change S.indicator (E f) p = 0
        exact indicator_of_notMem (by simp [S]) _
      refine ⟨⟨g, hg⟩, ?_⟩
      ext x
      change S.indicator (E f) x.1 = f x
      rw [indicator_of_mem x.2]
      exact hE f x
    have : CompleteSpace (pointKernel p) := (pointKernel_closed p).completeSpace_coe
    let F := continuousEquivOfBijective (E := ↥(pointKernel p)) (F := C(S, ℝ)) T ⟨hi, hsurj⟩
    exact ⟨S, inferInstance, hc, inferInstance, inferInstance, ⟨F⟩⟩
  · exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
      pointKernel_nonisolated K p hp⟩

private def collapse {Y : Type*} (Z : Set Y) [DecidablePred (· ∈ Z)] (y : Y) : OnePoint (↥Zᶜ) :=
  if h : y ∈ Z then ∞ else (⟨y,h⟩ : ↥Zᶜ)

private lemma collapse_continuous {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {Z : Set Y} [DecidablePred (· ∈ Z)] (hZ : IsClosed Z) : Continuous (collapse Z) := by
  let U := (↥Zᶜ)
  let q := collapse Z
  let hU : LocallyCompactSpace U := hZ.isOpen_compl.locallyCompactSpace
  have him {s : Set (OnePoint U)} (hs : (∞ : OnePoint U) ∉ s) :
      q ⁻¹' s = Subtype.val '' (((↑) : U → OnePoint U) ⁻¹' s) := by
    ext y
    by_cases h : y ∈ Z
    · simp [q, collapse, h, hs]
    · constructor
      · intro hy
        exact ⟨⟨y,h⟩, by simpa [q, collapse, h] using hy, rfl⟩
      · rintro ⟨⟨z,hz⟩, hz', rfl⟩
        have hz0 : z ∉ Z := hz
        simpa [q, collapse, hz0] using hz'
  apply continuous_def.mpr
  intro s hs
  by_cases h : (∞ : OnePoint U) ∈ s
  · rw [← isClosed_compl_iff, ← preimage_compl, him (show (∞ : OnePoint U) ∉ sᶜ from not_not.mpr h)]
    apply IsCompact.isClosed
    apply IsCompact.image _ continuous_subtype_val
    apply OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr
    rw [image_preimage_eq_of_subset]
    · exact hs.isClosed_compl.isCompact
    · intro p hp
      by_contra hp'
      exact (ne_of_mem_of_not_mem hp (show (∞ : OnePoint U) ∉ sᶜ from not_not.mpr h))
        (OnePoint.notMem_range_coe_iff.mp hp')
  · rw [him h]
    exact hZ.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _ (hs.preimage OnePoint.continuous_coe)

private lemma collapse_surjective {Y : Type*} {Z : Set Y} [DecidablePred (· ∈ Z)]
    (hZ : Z.Nonempty) : Function.Surjective (collapse Z) := by
  intro p
  cases p using OnePoint.rec with
  | infty => obtain ⟨z,hz⟩ := hZ; exact ⟨z, by simp [collapse,hz]⟩
  | coe p => exact ⟨p, by have hp : (p : Y) ∉ Z := p.2; simp [collapse,hp]⟩

private lemma familyVanishing_representation (Z : ∀ n, Set (A n)) (hZ : ∀ n, IsClosed (Z n)) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K),
      Countable K ∧ Nonempty (familyVanishing Z ≃L[ℝ] C(K, ℝ)) := by
  classical
  have : WeaklyLocallyCompactSpace (Σ n, A n) := ⟨fun ⟨n,a⟩ =>
    ⟨range (Sigma.mk n), isCompact_range continuous_sigmaMk,
      isOpenMap_sigmaMk.isOpen_range.mem_nhds (mem_range_self a)⟩⟩
  let B := FamilyCompact A
  have : Countable B := inferInstanceAs (Countable (Option (Σ n, A n)))
  have : T2Space B := inferInstanceAs (T2Space (OnePoint (Σ n, A n)))
  let Sold : Set (Σ n, A n) := {a | a.2 ∈ Z a.1}
  let S : Set B := insert ∞ (((↑) : (Σ n, A n) → B) '' Sold)
  have hs : IsClosed S := by
    rw [← isOpen_compl_iff]
    have he : Sᶜ = ((↑) : (Σ n, A n) → B) '' Soldᶜ := by
      ext p
      cases p using OnePoint.rec with
      | infty =>
        constructor
        · intro hp
          exact (hp (mem_insert _ _)).elim
        · rintro ⟨a, _, he⟩
          exact (OnePoint.coe_ne_infty a he).elim
      | coe p =>
        constructor
        · intro hp
          exact ⟨p, fun h => hp (mem_insert_of_mem _ ⟨p, h, rfl⟩), rfl⟩
        · rintro ⟨a, ha, he⟩ hp
          have h := OnePoint.coe_injective he
          subst a
          rcases hp with hp | ⟨b, hb, hb'⟩
          · exact OnePoint.coe_ne_infty p hp
          · exact ha ((OnePoint.coe_injective hb') ▸ hb)
    rw [he]
    exact OnePoint.isOpenMap_coe _ (isOpen_sigma_iff.mpr fun n => (hZ n).isOpen_compl)
  have hsne : S.Nonempty := ⟨∞, mem_insert _ _⟩
  let U := (↥Sᶜ)
  let I : LocallyCompactSpace U := hs.isOpen_compl.locallyCompactSpace
  let K := OnePoint U
  have : Countable K := inferInstanceAs (Countable (Option U))
  let q : C(B,K) := ⟨collapse S, collapse_continuous hs⟩
  have hq : Function.Surjective q := collapse_surjective hsne
  have hqt := Topology.IsQuotientMap.of_surjective_continuous hq q.continuous
  have hmem {f : C(B, ℝ)} : f ∈ familyVanishing Z ↔ ∀ b ∈ S, f b = 0 := by
    constructor
    · rintro ⟨hinf, h⟩ b hb
      rcases hb with (rfl | ⟨⟨n,a⟩, ha, rfl⟩)
      · exact hinf
      · exact h n a ha
    · intro H
      exact ⟨H _ (mem_insert _ _), fun n a ha => H _ (mem_insert_of_mem _ ⟨⟨n,a⟩,ha,rfl⟩)⟩
  let T : pointKernel (∞ : K) →L[ℝ] familyVanishing Z :=
    ((ContinuousMap.compCLM ℝ ℝ q).comp (pointKernel (∞ : K)).subtypeL).codRestrict _ (fun f =>
      hmem.mpr (fun b hb => by
        change f.1 (collapse S b) = 0
        rw [collapse, dif_pos hb]
        exact f.2))
  have hi : Function.Injective T := by
    intro f g h
    apply Subtype.ext
    ext p
    obtain ⟨y,rfl⟩ := hq p
    exact congrArg (fun F : familyVanishing Z => F.1 y) h
  have hts : Function.Surjective T := by
    intro f
    let g : K → ℝ := OnePoint.rec 0 (fun y : U => f.1 y)
    have hg : g ∘ q = f.1 := by
      funext y
      by_cases hy : y ∈ S
      · change g (collapse S y) = f.1 y
        rw [collapse, dif_pos hy]
        exact (hmem.mp f.2 y hy).symm
      · change g (collapse S y) = f.1 y
        rw [collapse, dif_neg hy]
        rfl
    refine ⟨⟨⟨g, hqt.continuous_iff.mpr (by rw [hg]; exact f.1.continuous)⟩, rfl⟩, ?_⟩
    apply Subtype.ext
    ext y
    exact congrFun hg y
  have : CompleteSpace (pointKernel (∞ : K)) := (pointKernel_closed (∞ : K)).completeSpace_coe
  have : CompleteSpace (familyVanishing Z) := (familyVanishing_closed Z).completeSpace_coe
  let F := continuousEquivOfBijective (E := ↥(pointKernel (∞ : K))) (F := ↥(familyVanishing Z))
    T ⟨hi, hts⟩
  obtain ⟨L, tL, cL, hL, nL, ⟨G⟩⟩ := pointKernel_representation K ∞
  exact ⟨L, tL, cL, hL, nL, ⟨F.symm.trans G⟩⟩

end CompactFamilyRepresentation

private lemma small_continuous_map (K : Type u) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Countable K] :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S),
      Countable S ∧ Nonempty (C(K, ℝ) ≃L[ℝ] C(S, ℝ)) := by
  obtain ⟨j, hj⟩ := Countable.exists_injective_nat K
  let E := Equiv.ofInjective j hj
  let S := range j
  let t : TopologicalSpace S := TopologicalSpace.induced E.symm inferInstance
  let e : S ≃ₜ K := E.symm.toHomeomorphOfIsInducing ⟨rfl⟩
  let hc : CompactSpace S := e.symm.compactSpace
  let ht : T2Space S := e.symm.t2Space
  let j' : C(S,K) := ⟨e, e.continuous⟩
  let G := ContinuousMap.compCLM ℝ ℝ j'
  have hG : Function.Bijective G := by
    constructor
    · intro a b h
      ext x
      have he := congrArg (fun c : C(S, ℝ) => c (e.symm x)) h
      change a (e (e.symm x)) = b (e (e.symm x)) at he
      simpa using he
    · intro f
      refine ⟨f.comp ⟨e.symm, e.symm.continuous⟩, ?_⟩
      ext x
      simp [G, j']
  exact ⟨S, t, hc, ht, inferInstance, ⟨continuousEquivOfBijective G hG⟩⟩

section DualOrder

variable {X : Type u} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [HasSolidNorm X] [NormedSpace ℝ X] [PosSMulMono ℝ X]

private abbrev Dual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := StrongDual ℝ X

omit [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma eq_on_positive {f g : Dual X} (h : ∀ x : X, 0 ≤ x → f x = g x) : f = g := by
  ext x
  rw [← posPart_sub_negPart x, map_sub, map_sub, h _ (posPart_nonneg x),
    h _ (negPart_nonneg x)]

local instance dualPartialOrder : PartialOrder (Dual X) where
  le f g := ∀ x : X, 0 ≤ x → f x ≤ g x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x hx := (h₁ x hx).trans (h₂ x hx)
  le_antisymm _ _ h₁ h₂ := eq_on_positive fun x hx => (h₁ x hx).antisymm (h₂ x hx)

local instance dualOrderedAdd : IsOrderedAddMonoid (Dual X) where
  add_le_add_left _ _ h _ x hx := by
    simpa only [add_apply] using add_le_add_left (h x hx) _

local instance dualPosSMul : PosSMulMono ℝ (Dual X) where
  smul_le_smul_of_nonneg_left a ha f g h x hx := by
    simpa only [smul_apply, smul_eq_mul] using
      mul_le_mul_of_nonneg_left (h x hx) ha

omit [HasSolidNorm X] [NormedSpace ℝ X] [PosSMulMono ℝ X] in
private lemma split_le_add {a b z : X} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hle : z ≤ a + b) :
    ∃ x ∈ Icc 0 a, ∃ y ∈ Icc 0 b, z = x + y := by
  refine ⟨z ⊓ a, ⟨le_inf hz ha, inf_le_right⟩, z - (z ⊓ a), ⟨?_, ?_⟩, ?_⟩
  · exact sub_nonneg.mpr inf_le_left
  · rw [sub_inf, sub_self]
    exact sup_le hb (sub_le_iff_le_add.mpr (by simpa [add_comm] using hle))
  · abel

private def posValues (f : Dual X) (x : X) : Set ℝ := f '' Icc 0 x

omit [IsOrderedAddMonoid X] [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma posValues_nonempty (f : Dual X) {x : X} (hx : 0 ≤ x) :
    (posValues f x).Nonempty :=
  ⟨f 0, ⟨0, ⟨le_rfl, hx⟩, rfl⟩⟩

omit [NormedSpace ℝ X] [PosSMulMono ℝ X] in
private lemma norm_le_norm_of_nonneg_le {a b : X} (ha : 0 ≤ a) (h : a ≤ b) :
    ‖a‖ ≤ ‖b‖ := by
  apply norm_le_norm_of_abs_le_abs
  simpa only [abs_of_nonneg ha, abs_of_nonneg (ha.trans h)] using h

omit [PosSMulMono ℝ X] in
private lemma posValues_bound (f : Dual X) (x : X) :
    ‖f‖ * ‖x‖ ∈ upperBounds (posValues f x) := by
  rintro _ ⟨y, ⟨hy, hyx⟩, rfl⟩
  calc
    f y ≤ ‖f y‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
    _ ≤ ‖f‖ * ‖x‖ := mul_le_mul_of_nonneg_left (norm_le_norm_of_nonneg_le hy hyx) (norm_nonneg _)

private noncomputable def posValue (f : Dual X) (x : X) : ℝ := sSup (posValues f x)

private lemma posValue_nonneg (f : Dual X) {x : X} (hx : 0 ≤ x) : 0 ≤ posValue f x := by
  apply le_csSup ⟨_, posValues_bound f x⟩
  exact ⟨0, ⟨le_rfl, hx⟩, map_zero _⟩

private lemma posValue_bound (f : Dual X) {x : X} (hx : 0 ≤ x) :
    posValue f x ≤ ‖f‖ * ‖x‖ :=
  csSup_le (posValues_nonempty f hx) (posValues_bound f x)

private lemma posValue_add (f : Dual X) {x y : X} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    posValue f (x + y) = posValue f x + posValue f y := by
  have he : posValues f (x + y) = posValues f x + posValues f y := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hwb⟩, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := split_le_add hx hy hw hwb
      exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, (map_add f a b).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨add_nonneg ha.1 hb.1, add_le_add ha.2 hb.2⟩, map_add f a b⟩
  unfold posValue
  rw [he, csSup_add (posValues_nonempty f hx) ⟨_, posValues_bound f x⟩
    (posValues_nonempty f hy) ⟨_, posValues_bound f y⟩]

private lemma posValue_smul (f : Dual X) {x : X} {r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    posValue f (r • x) = r * posValue f x := by
  obtain rfl | hr := hr.eq_or_lt
  · rw [zero_smul, zero_mul]
    exact (by simpa using posValue_bound f (le_refl (0 : X)) : posValue f 0 ≤ 0).antisymm
      (posValue_nonneg f le_rfl)
  have he : posValues f (r • x) = (fun t => r * t) '' posValues f x := by
    ext t
    constructor
    · rintro ⟨y, ⟨hy, hyx⟩, rfl⟩
      refine ⟨f (r⁻¹ • y), ⟨r⁻¹ • y, ⟨smul_nonneg (inv_nonneg.mpr hr.le) hy, ?_⟩, rfl⟩, ?_⟩
      · simpa [smul_smul, hr.ne'] using smul_le_smul_of_nonneg_left hyx (inv_nonneg.mpr hr.le)
      · change r * f (r⁻¹ • y) = f y
        rw [← smul_eq_mul, ← map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · rintro ⟨_, ⟨y, ⟨hy, hyx⟩, rfl⟩, rfl⟩
      exact ⟨r • y, ⟨smul_nonneg hr.le hy, smul_le_smul_of_nonneg_left hyx hr.le⟩,
        map_smul f r y⟩
  unfold posValue
  rw [he]
  apply IsLUB.unique (isLUB_csSup _ _)
  · change IsLUB ((OrderIso.mulLeft₀ r hr) '' posValues f x)
      ((OrderIso.mulLeft₀ r hr) (posValue f x))
    rw [OrderIso.isLUB_image, OrderIso.symm_apply_apply]
    exact isLUB_csSup (posValues_nonempty f hx) ⟨_, posValues_bound f x⟩
  · exact (posValues_nonempty f hx).image _
  · refine ⟨r * (‖f‖ * ‖x‖), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonneg_left (posValues_bound f x hy) hr.le

private noncomputable def posExtension (f : Dual X) (x : X) :=
  posValue f x⁺ - posValue f x⁻

private lemma posExtension_sub (f : Dual X) {a b : X} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    posExtension f (a - b) = posValue f a - posValue f b := by
  have he : (a - b)⁺ + b = (a - b)⁻ + a := by
    calc
      _ = ((a - b)⁺ - (a - b)⁻) + ((a - b)⁻ + b) := by abel
      _ = _ := by rw [posPart_sub_negPart]; abel
  have h := congrArg (posValue f) he
  rw [posValue_add f (posPart_nonneg _) hb, posValue_add f (negPart_nonneg _) ha] at h
  unfold posExtension
  linarith

private noncomputable def dualPos (f : Dual X) : Dual X :=
  ({
    toFun := posExtension f
    map_add' := by
      intro a b
      nth_rw 1 [← posPart_sub_negPart a, ← posPart_sub_negPart b]
      rw [show a⁺ - a⁻ + (b⁺ - b⁻) = (a⁺ + b⁺) - (a⁻ + b⁻) by abel,
        posExtension_sub f (add_nonneg (posPart_nonneg _) (posPart_nonneg _))
          (add_nonneg (negPart_nonneg _) (negPart_nonneg _)),
        posValue_add f (posPart_nonneg _) (posPart_nonneg _),
        posValue_add f (negPart_nonneg _) (negPart_nonneg _)]
      dsimp [posExtension]
      ring
    map_smul' := by
      intro r x
      change posExtension f (r • x) = r * posExtension f x
      nth_rw 1 [← posPart_sub_negPart x]
      rw [smul_sub]
      by_cases hr : 0 ≤ r
      · rw [posExtension_sub f (smul_nonneg hr (posPart_nonneg _))
          (smul_nonneg hr (negPart_nonneg _)),
          posValue_smul f (posPart_nonneg _) hr, posValue_smul f (negPart_nonneg _) hr]
        dsimp [posExtension]
        ring
      · have hn : 0 ≤ -r := neg_nonneg.mpr (le_of_not_ge hr)
        rw [show r • x⁺ - r • x⁻ = (-r) • x⁻ - (-r) • x⁺ by rw [neg_smul, neg_smul, neg_sub_neg],
          posExtension_sub f (smul_nonneg hn (negPart_nonneg _))
            (smul_nonneg hn (posPart_nonneg _)),
          posValue_smul f (negPart_nonneg _) hn, posValue_smul f (posPart_nonneg _) hn]
        dsimp [posExtension]
        ring
  } : X →ₗ[ℝ] ℝ).mkContinuous ‖f‖ fun x => by
    have hp : ‖x⁺‖ ≤ ‖x‖ := by
      rw [← norm_abs_eq_norm x]
      exact norm_le_norm_of_nonneg_le (posPart_nonneg _) (sup_le (le_abs_self _) (abs_nonneg _))
    have hn : ‖x⁻‖ ≤ ‖x‖ := by
      rw [← norm_abs_eq_norm x]
      exact norm_le_norm_of_nonneg_le (negPart_nonneg _) (sup_le (neg_le_abs _) (abs_nonneg _))
    change ‖posValue f x⁺ - posValue f x⁻‖ ≤ _
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h := (posValue_bound f (negPart_nonneg x)).trans
        (mul_le_mul_of_nonneg_left hn (norm_nonneg f))
      linarith [posValue_nonneg f (posPart_nonneg x)]
    · have h := (posValue_bound f (posPart_nonneg x)).trans
        (mul_le_mul_of_nonneg_left hp (norm_nonneg f))
      linarith [posValue_nonneg f (negPart_nonneg x)]

private lemma dualPos_apply (f : Dual X) {x : X} (hx : 0 ≤ x) :
    dualPos f x = posValue f x := by
  change posExtension f x = _
  have hz : posValue f 0 = 0 := by
    have := posValue_bound f (le_refl (0 : X))
    exact (by simpa using this : posValue f 0 ≤ 0).antisymm (posValue_nonneg f le_rfl)
  simp [posExtension, posPart_of_nonneg hx, negPart_eq_zero.mpr hx, hz]

private lemma dualPos_isLUB (f : Dual X) : IsLUB {f, 0} (dualPos f) := by
  constructor
  · intro g hg x hx
    rw [dualPos_apply f hx]
    rcases (mem_insert_iff.mp hg) with rfl | hg
    · exact le_csSup ⟨_, posValues_bound g x⟩ ⟨x, ⟨hx, le_rfl⟩, rfl⟩
    · rw [mem_singleton_iff.mp hg, zero_apply]
      exact posValue_nonneg f hx
  · intro g hg x hx
    rw [dualPos_apply f hx]
    have hfg : f ≤ g := hg (by simp)
    have hg₀ : (0 : Dual X) ≤ g := hg (by simp)
    apply csSup_le (posValues_nonempty f hx)
    rintro _ ⟨y, ⟨hy, hyx⟩, rfl⟩
    have hh := hg₀ (x - y) (sub_nonneg.mpr hyx)
    simp only [zero_apply, map_sub, sub_zero] at hh
    exact (hfg y hy).trans (sub_nonneg.mp hh)

private lemma dualSup_isLUB (f g : Dual X) : IsLUB {f, g} (dualPos (f - g) + g) := by
  have h : IsLUB {f - g, 0} (dualPos (f - g)) := dualPos_isLUB (f - g)
  have he : (fun a : Dual X => a + g) '' {f - g, 0} = {f, g} := by
    simp [image_insert_eq]
  rw [← he]
  change IsLUB ((OrderIso.addRight g) '' {f - g, 0}) ((OrderIso.addRight g) (dualPos (f - g)))
  rwa [OrderIso.isLUB_image, OrderIso.symm_apply_apply]

private lemma dualInf_isGLB (f g : Dual X) : IsGLB {f, g} (- (dualPos (-f - -g) + -g)) := by
  have h := dualSup_isLUB (-f) (-g)
  constructor
  · intro a ha
    have hm : -a ∈ ({-f, -g} : Set (Dual X)) := by
      rcases mem_insert_iff.mp ha with rfl | ha
      · exact mem_insert _ _
      · rw [mem_singleton_iff] at ha
        simp [ha]
    simpa only [neg_neg] using neg_le_neg (h.1 hm)
  · intro a ha
    suffices dualPos (-f - -g) + -g ≤ -a by
      simpa only [neg_neg] using neg_le_neg this
    apply h.2
    intro b hb
    rcases mem_insert_iff.mp hb with rfl | hb
    · exact neg_le_neg (ha (by simp))
    · rw [mem_singleton_iff.mp hb]
      exact neg_le_neg (ha (by simp))

local instance dualLattice : Lattice (Dual X) :=
  Lattice.ofIsLUBofIsGLB (fun f g => dualPos (f - g) + g)
    (fun f g => -(dualPos (-f - -g) + -g)) dualSup_isLUB dualInf_isGLB

private lemma dual_posPart (f : Dual X) : f⁺ = dualPos f := by
  exact isLUB_pair.unique (dualPos_isLUB f)

private lemma dual_abs_apply (f : Dual X) {x : X} (hx : 0 ≤ x) :
    |f| x = 2 * posValue f x - f x := by
  have he := congrArg (fun h : Dual X => h x) (posPart_sub_negPart f)
  rw [← posPart_add_negPart]
  simp only [add_apply, sub_apply, dual_posPart, dualPos_apply f hx] at he ⊢
  linarith

private lemma dual_abs_apply_le (f : Dual X) {x : X} (hx : 0 ≤ x) :
    |f| x ≤ ‖f‖ * ‖x‖ := by
  rw [dual_abs_apply f hx]
  have h : posValue f x ≤ (‖f‖ * ‖x‖ + f x) / 2 := by
    apply csSup_le (posValues_nonempty f hx)
    rintro _ ⟨y, ⟨hy, hyx⟩, rfl⟩
    have habs : |y + y - x| ≤ x := by
      apply abs_le'.mpr
      constructor
      · exact sub_le_iff_le_add.mpr (add_le_add hyx hyx)
      · rw [neg_sub]
        exact sub_le_self _ (add_nonneg hy hy)
    have hnorm : ‖y + y - x‖ ≤ ‖x‖ :=
      norm_le_norm_of_abs_le_abs (by simpa only [abs_of_nonneg hx] using habs)
    have hle : f (y + y - x) ≤ ‖f‖ * ‖x‖ :=
      (le_abs_self _).trans ((f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
    rw [map_sub, map_add] at hle
    linarith
  linarith

private lemma dual_abs_eval (f : Dual X) (x : X) : ‖f x‖ ≤ |f| |x| := by
  have le₁ : ∀ y : X, 0 ≤ y → f y ≤ |f| y := le_abs_self f
  have le₂ : ∀ y : X, 0 ≤ y → -f y ≤ |f| y := by
    intro y hy
    exact (neg_le_abs f : -f ≤ |f|) y hy
  rw [Real.norm_eq_abs, abs_le', ← posPart_add_negPart x, map_add]
  have he := congrArg (fun y : X => f y) (posPart_sub_negPart x)
  simp only [map_sub] at he
  constructor
  · linarith [le₁ x⁺ (posPart_nonneg x), le₂ x⁻ (negPart_nonneg x)]
  · linarith [le₂ x⁺ (posPart_nonneg x), le₁ x⁻ (negPart_nonneg x)]

local instance dualSolid : HasSolidNorm (Dual X) where
  solid f g h := by
    apply f.opNorm_le_bound (norm_nonneg _)
    intro x
    calc
      ‖f x‖ ≤ |f| |x| := dual_abs_eval f x
      _ ≤ |g| |x| := h (abs x) (abs_nonneg x)
      _ ≤ ‖g‖ * ‖x‖ := by
        simpa only [norm_abs_eq_norm] using dual_abs_apply_le g (abs_nonneg x)

omit [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma dualSchur (e : Dual X ≃L[ℝ] L1) (v : ℕ → Dual X)
    (hv : ∀ F : StrongDual ℝ (Dual X), Tendsto (fun n => F (v n)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  have ht := schur (e ∘ v) fun F => hv (F.comp e.toContinuousLinearMap)
  have hh : e.symm ∘ (e ∘ v) = v := by
    funext n
    exact e.symm_apply_apply (v n)
  have he := (e.symm.continuous.tendsto 0).comp ht
  rwa [hh, map_zero] at he

private lemma dual_monotone_converges (e : Dual X ≃L[ℝ] L1) {v : ℕ → Dual X}
    (hv : Monotone v) (hv0 : 0 ≤ v 0) (M : ℝ) (hvM : ∀ n, ‖v n‖ ≤ M) :
    ∃ f, Tendsto v atTop (𝓝 f) ∧ IsLUB (range v) f := by
  classical
  have hscalar (F : StrongDual ℝ (Dual X)) : ∃ t, Tendsto (fun n => F (v n)) atTop (𝓝 t) := by
    let d (n : ℕ) := v (n + 1) - v n
    have hd (n : ℕ) : 0 ≤ d n := sub_nonneg.mpr (hv (Nat.le_succ n))
    let w (n : ℕ) := if 0 ≤ F (d n) then d n else -d n
    have hw (n : ℕ) : |w n| = d n := by
      simp only [w]
      split_ifs <;> simp [abs_of_nonneg (hd n)]
    have hF (n : ℕ) : F (w n) = ‖F (d n)‖ := by
      by_cases h : 0 ≤ F (d n)
      · simp [w, h, Real.norm_eq_abs, abs_of_nonneg h]
      · simp [w, h, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge h)]
    have hs : Summable (fun n => ‖F (d n)‖) := by
      apply summable_of_sum_range_le (c := ‖F‖ * M) (fun _ => norm_nonneg _)
      intro n
      simp_rw [← hF, ← map_sum]
      have hsum : |∑ i ∈ Finset.range n, w i| ≤ v n := by
        calc
          _ ≤ ∑ i ∈ Finset.range n, |w i| := by
            refine abs_le'.mpr ⟨Finset.sum_le_sum (fun i _ => le_abs_self _), ?_⟩
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_le_sum fun i _ => neg_le_abs _
          _ = v n - v 0 := by simp_rw [hw]; exact Finset.sum_range_sub v n
          _ ≤ _ := sub_le_self _ hv0
      have hnorm : ‖∑ i ∈ Finset.range n, w i‖ ≤ M :=
        (norm_le_norm_of_abs_le_abs (hsum.trans (le_abs_self _))).trans (hvM n)
      exact (le_abs_self _).trans ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
    have hh := hs.of_norm.hasSum.tendsto_sum_nat
    simp only [d, map_sub] at hh
    simp_rw [Finset.sum_range_sub (fun n => F (v n))] at hh
    refine ⟨(∑' n, F (d n)) + F (v 0), ?_⟩
    simpa only [d, map_sub, sub_add_cancel] using hh.add_const (F (v 0))
  have hc : CauchySeq v := by
    by_contra h
    simp only [Metric.cauchySeq_iff, not_forall, not_exists, not_lt] at h
    obtain ⟨ε, hε, hb⟩ := h
    choose m hm n hn hdist using hb
    have ht : Tendsto (fun i => v (m i) - v (n i)) atTop (𝓝 0) := by
      apply dualSchur e
      intro F
      obtain ⟨t, ht⟩ := hscalar F
      have hm' := tendsto_atTop_mono hm tendsto_id
      have hn' := tendsto_atTop_mono hn tendsto_id
      simpa only [map_sub, sub_self, Function.comp_apply] using (ht.comp hm').sub (ht.comp hn')
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
    have := hN N le_rfl
    rw [dist_zero_right, ← dist_eq_norm] at this
    exact (not_lt_of_ge (hdist N)) this
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨f, hf, isLUB_of_tendsto_atTop hv hf⟩

private lemma dual_order_bounded_monotone (e : Dual X ≃L[ℝ] L1) {v : ℕ → Dual X}
    (hv : Monotone v) (h₀ : 0 ≤ v 0) {f : Dual X} (hf : ∀ n, v n ≤ f) :
    ∃ p, Tendsto v atTop (𝓝 p) ∧ IsLUB (range v) p :=
  dual_monotone_converges e hv h₀ ‖f‖ fun n =>
    norm_le_norm_of_nonneg_le (h₀.trans (hv (Nat.zero_le n))) (hf n)

/-- Riesz decomposition for positive elements of a vector lattice. -/
private lemma rieszSplit {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
    {a b z : Y} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (hle : z ≤ a + b) :
    ∃ x ∈ Icc 0 a, ∃ y ∈ Icc 0 b, z = x + y := by
  refine ⟨z ⊓ a, ⟨le_inf hz ha, inf_le_right⟩, z - (z ⊓ a), ⟨sub_nonneg.mpr inf_le_left, ?_⟩, ?_⟩
  · rw [sub_inf, sub_self]
    exact sup_le hb (sub_le_iff_le_add.mpr (by simpa only [add_comm] using hle))
  · abel

private lemma inf_add_le {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
    {a b c : Y} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b) ⊓ c ≤ a ⊓ c + b ⊓ c := by
  obtain ⟨x, hx, y, hy, he⟩ := rieszSplit ha hb
    (le_inf (add_nonneg ha hb) hc) (inf_le_left (a := a + b) (b := c))
  have hxy : x + y ≤ c := he ▸ inf_le_right
  rw [he]
  exact add_le_add (le_inf hx.2 ((le_add_of_nonneg_right hy.1).trans hxy))
    (le_inf hy.2 ((le_add_of_nonneg_left hx.1).trans hxy))

private lemma inf_nsmul_eq_zero {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
    {a b : Y} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ⊓ b = 0) (n : ℕ) :
    (n • a) ⊓ b = 0 := by
  induction n with
  | zero => simp [inf_eq_left.mpr hb]
  | succ n ih =>
    rw [succ_nsmul]
    exact ((inf_add_le (nsmul_nonneg ha _) ha hb).trans (by rw [ih, hab, add_zero])).antisymm
      (le_inf (add_nonneg (nsmul_nonneg ha _) ha) hb)

private lemma sum_inf_eq_zero {Y ι : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
    (s : Finset ι) (v : ι → Y) {b : Y} (hb : 0 ≤ b) (hn : ∀ i ∈ s, 0 ≤ v i)
    (hd : ∀ i ∈ s, v i ⊓ b = 0) : (∑ i ∈ s, v i) ⊓ b = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inf_eq_left.mpr hb]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hin {j} (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have hi' : i ∈ insert i s := Finset.mem_insert_self _ _
    have hn' j hj := hn j (hin hj)
    have hs := Finset.sum_nonneg hn'
    have hi₀ := hn i hi'
    exact ((inf_add_le hi₀ hs hb).trans
      (by rw [hd i hi', ih hn' (fun j hj => hd j (hin hj)), add_zero])).antisymm
      (le_inf (add_nonneg hi₀ hs) hb)

private lemma sum_le_of_pairwise_inf_eq_zero {Y ι : Type*} [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] (s : Finset ι) (v : ι → Y) {b : Y} (hb : 0 ≤ b)
    (hn : ∀ i ∈ s, 0 ≤ v i) (hle : ∀ i ∈ s, v i ≤ b)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ⊓ v j = 0) : ∑ i ∈ s, v i ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hin {j} (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have hi' : i ∈ insert i s := Finset.mem_insert_self _ _
    have hn' j hj := hn j (hin hj)
    have hh := sum_inf_eq_zero s v (hn i hi') hn' fun j hj =>
      hd j (hin hj) i hi' (ne_of_mem_of_not_mem hj hi)
    have hs := ih hn' (fun j hj => hle j (hin hj)) (fun j hj k hk => hd j (hin hj) k (hin hk))
    rw [← inf_add_sup, inf_comm (v i), hh, zero_add]
    exact sup_le (hle i hi') hs

private def bandPos (e : Dual X ≃L[ℝ] L1) (g : Dual X) (hg : 0 ≤ g) (f : Dual X) (hf : 0 ≤ f) : Dual X :=
  (dual_order_bounded_monotone e (v := fun n => f ⊓ (n • g))
    (fun m n h => inf_le_inf_left f (nsmul_le_nsmul_left hg h))
    (le_inf hf (by simp)) (fun _ => inf_le_left)).choose

private lemma bandPos_spec (e : Dual X ≃L[ℝ] L1) (g : Dual X) (hg : 0 ≤ g) (f : Dual X) (hf : 0 ≤ f) :
    Tendsto (fun n : ℕ => f ⊓ (n • g)) atTop (𝓝 (bandPos e g hg f hf)) ∧
      IsLUB (range (fun n : ℕ => f ⊓ (n • g))) (bandPos e g hg f hf) :=
  (dual_order_bounded_monotone e (v := fun n => f ⊓ (n • g))
    (fun m n h => inf_le_inf_left f (nsmul_le_nsmul_left hg h))
    (le_inf hf (by simp)) (fun _ => inf_le_left)).choose_spec

private lemma bandPos_le (e : Dual X ≃L[ℝ] L1) {g f : Dual X} (hg : 0 ≤ g) (hf : 0 ≤ f) :
    bandPos e g hg f hf ≤ f :=
  (bandPos_spec e g hg f hf).2.2 (by rintro _ ⟨n, rfl⟩; exact inf_le_left)

private lemma bandPos_nonneg (e : Dual X ≃L[ℝ] L1) {g f : Dual X} (hg : 0 ≤ g) (hf : 0 ≤ f) :
    0 ≤ bandPos e g hg f hf :=
  (show 0 ≤ f ⊓ 0 from le_inf hf le_rfl).trans
    (by simpa only [zero_nsmul] using (bandPos_spec e g hg f hf).2.1 (mem_range_self 0))

private lemma bandPos_add (e : Dual X ≃L[ℝ] L1) {g f h : Dual X} (hg : 0 ≤ g) (hf : 0 ≤ f) (hh : 0 ≤ h) :
    bandPos e g hg (f + h) (add_nonneg hf hh) = bandPos e g hg f hf + bandPos e g hg h hh := by
  apply le_antisymm
  · apply (bandPos_spec e g hg _ _).2.2
    rintro _ ⟨n, rfl⟩
    exact (inf_add_le hf hh (nsmul_nonneg hg n)).trans (add_le_add
      ((bandPos_spec e g hg f hf).2.1 (mem_range_self n))
      ((bandPos_spec e g hg h hh).2.1 (mem_range_self n)))
  · have H (n : ℕ) : (f ⊓ (n • g)) + (h ⊓ (n • g)) ≤ bandPos e g hg (f + h) (add_nonneg hf hh) := by
      refine le_trans ?_ ((bandPos_spec e g hg _ _).2.1 (mem_range_self (n + n)))
      rw [add_nsmul]
      exact le_inf (add_le_add inf_le_left inf_le_left) (add_le_add inf_le_right inf_le_right)
    exact le_of_tendsto' ((bandPos_spec e g hg f hf).1.add (bandPos_spec e g hg h hh).1) H

private def bandAdd (e : Dual X ≃L[ℝ] L1) (g : Dual X) (hg : 0 ≤ g) : Dual X →+ (Dual X) := by
  let P (f : Dual X) (hf : 0 ≤ f) := bandPos e g hg f hf
  have hz : P 0 le_rfl = 0 := (bandPos_le e hg le_rfl).antisymm (bandPos_nonneg e hg le_rfl)
  have sub_eq (a b c d : Dual X) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
      (h : a - b = c - d) : P a ha - P b hb = P c hc - P d hd := by
    have he : a + d = c + b := by
      calc
        _ = (a - b) + (b + d) := by abel
        _ = _ := by rw [h]; abel
    have hP : P (a + d) (add_nonneg ha hd) = P (c + b) (add_nonneg hc hb) := by
      revert ha hb hc hd
      simp only [P, he]
      intros
      trivial
    change bandPos e g hg _ _ = bandPos e g hg _ _ at hP
    rw [bandPos_add e hg ha hd, bandPos_add e hg hc hb] at hP
    change P a ha + P d hd = P c hc + P b hb at hP
    calc
      _ = (P a ha + P d hd) - (P b hb + P d hd) := by abel
      _ = _ := by rw [hP]; abel
  refine { toFun := fun f => P f⁺ (posPart_nonneg f) - P f⁻ (negPart_nonneg f)
           map_zero' := by simp [hz]
           map_add' := ?_ }
  intro f h
  have he : (f + h)⁺ - (f + h)⁻ = (f⁺ + h⁺) - (f⁻ + h⁻) := by
    rw [posPart_sub_negPart, add_sub_add_comm, posPart_sub_negPart, posPart_sub_negPart]
  rw [sub_eq _ _ _ _ (posPart_nonneg _) (negPart_nonneg _) (add_nonneg (posPart_nonneg _) (posPart_nonneg _))
    (add_nonneg (negPart_nonneg _) (negPart_nonneg _)) he]
  change bandPos e g hg _ _ - bandPos e g hg _ _ = _
  rw [bandPos_add, bandPos_add, add_sub_add_comm]

private lemma bandAdd_of_nonneg (e : Dual X ≃L[ℝ] L1) {g f : Dual X} (hg : 0 ≤ g) (hf : 0 ≤ f) :
    bandAdd e g hg f = bandPos e g hg f hf := by
  have hz : bandPos e g hg 0 le_rfl = 0 := (bandPos_le e hg le_rfl).antisymm (bandPos_nonneg e hg le_rfl)
  change bandPos e g hg f⁺ _ - bandPos e g hg f⁻ _ = _
  simp [posPart_of_nonneg hf, negPart_eq_zero.mpr hf, hz]

private lemma bandAdd_abs_le (e : Dual X ≃L[ℝ] L1) {g : Dual X} (hg : 0 ≤ g) (f : Dual X) :
    |bandAdd e g hg f| ≤ bandPos e g hg |f| (abs_nonneg f) := by
  let P := bandAdd e g hg
  have hp : Monotone P := by
    intro a b hab
    have h := bandPos_nonneg e hg (sub_nonneg.mpr hab)
    rw [← bandAdd_of_nonneg e hg (sub_nonneg.mpr hab), map_sub] at h
    exact sub_nonneg.mp h
  rw [← bandAdd_of_nonneg]
  exact abs_le'.mpr ⟨hp (le_abs_self f), by rw [← map_neg]; exact hp (neg_le_abs f)⟩

private lemma bandAdd_bound (e : Dual X ≃L[ℝ] L1) {g : Dual X} (hg : 0 ≤ g) (f : Dual X) :
    ‖bandAdd e g hg f‖ ≤ ‖f‖ :=
  norm_le_norm_of_abs_le_abs ((bandAdd_abs_le e hg f).trans (bandPos_le e hg (abs_nonneg f)))

private def band (e : Dual X ≃L[ℝ] L1) (g : Dual X) (hg : 0 ≤ g) : Dual X →L[ℝ] (Dual X) :=
  (bandAdd e g hg).toRealLinearMap (by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul] using bandAdd_bound e hg (a - b))

private lemma band_apply (e : Dual X ≃L[ℝ] L1) {g f : Dual X} (hg : 0 ≤ g) (hf : 0 ≤ f) :
    band e g hg f = bandPos e g hg f hf := bandAdd_of_nonneg e hg hf

private lemma band_fix_of_le (e : Dual X ≃L[ℝ] L1) {g f : Dual X} (hg : 0 ≤ g) (hf : 0 ≤ f)
    {n : ℕ} (h : f ≤ n • g) : band e g hg f = f := by
  rw [band_apply e hg hf]
  refine (bandPos_le e hg hf).antisymm ?_
  simpa only [inf_eq_left.mpr h] using (bandPos_spec e g hg f hf).2.1 (mem_range_self n)

private lemma band_idem (e : Dual X ≃L[ℝ] L1) {g : Dual X} (hg : 0 ≤ g) (f : Dual X) :
    band e g hg (band e g hg f) = band e g hg f := by
  have H (v : Dual X) (hv : 0 ≤ v) : band e g hg (band e g hg v) = band e g hg v := by
    have ht := (bandPos_spec e g hg v hv).1
    have ht' := (band e g hg).continuous.continuousAt.tendsto.comp ht
    have he (n : ℕ) : band e g hg (v ⊓ (n • g)) = v ⊓ (n • g) :=
      band_fix_of_le e hg (le_inf hv (nsmul_nonneg hg n)) inf_le_right
    change Tendsto (fun n : ℕ => band e g hg (v ⊓ (n • g))) atTop _ at ht'
    simp only [he] at ht'
    rw [band_apply e hg hv]
    exact tendsto_nhds_unique ht' ht
  rw [← posPart_sub_negPart f, map_sub, map_sub, H _ (posPart_nonneg f), H _ (negPart_nonneg f)]

private lemma bandPos_inf_eq_zero (e : Dual X ≃L[ℝ] L1) {g f h : Dual X} (hg : 0 ≤ g) (hf : 0 ≤ f)
    (hh : 0 ≤ h) (hd : g ⊓ h = 0) : bandPos e g hg f hf ⊓ h = 0 := by
  have ht := (bandPos_spec e g hg f hf).1
  have hc : Continuous (fun v : Dual X => v ⊓ h) := continuous_id.inf continuous_const
  have ht' := (hc.tendsto _).comp ht
  have hz (n : ℕ) : (f ⊓ (n • g)) ⊓ h = 0 := by
    rw [inf_assoc, inf_nsmul_eq_zero hg hh hd, inf_eq_right.mpr hf]
  change Tendsto (fun n : ℕ => (f ⊓ (n • g)) ⊓ h) atTop _ at ht'
  simp only [hz] at ht'
  exact tendsto_nhds_unique ht' (tendsto_const_nhds (x := (0 : Dual X)))


private lemma band_sum_bound {n : ℕ} (e : Dual X ≃L[ℝ] L1) (g : Fin n → Dual X) (hg : ∀ i, 0 ≤ g i)
    (hd : Pairwise fun i j => g i ⊓ g j = 0) (f : Dual X) (ε : Fin n → Bool) :
    ‖∑ i, sign (ε i) • band e (g i) (hg i) f‖ ≤ ‖f‖ := by
  let h (i : Fin n) := bandPos e (g i) (hg i) |f| (abs_nonneg f)
  have hn i : 0 ≤ h i := bandPos_nonneg e (hg i) (abs_nonneg f)
  have hh (i : Fin n) (j : Fin n) (hij : i ≠ j) : h i ⊓ h j = 0 := by
    have hb : h i ⊓ g j = 0 := bandPos_inf_eq_zero e (hg i) (abs_nonneg f) (hg j) (hd hij)
    rw [inf_comm]
    exact bandPos_inf_eq_zero e (hg j) (abs_nonneg f) (hn i) (by rwa [inf_comm])
  apply norm_le_norm_of_abs_le_abs
  calc
    _ ≤ ∑ i, |sign (ε i) • band e (g i) (hg i) f| := by
      refine abs_le'.mpr ⟨Finset.sum_le_sum (fun i _ => le_abs_self _), ?_⟩
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ => neg_le_abs _
    _ ≤ ∑ i, h i := by
      apply Finset.sum_le_sum
      intro i _
      have hp := bandAdd_abs_le e (hg i) f
      change |band e (g i) (hg i) f| ≤ h i at hp
      cases ha : ε i with
      | false =>
        have he : sign false • band e (g i) (hg i) f = -(band e (g i) (hg i) f) :=
          by simpa only [sign, Bool.false_eq_true, if_false] using
            (neg_one_smul ℝ (band e (g i) (hg i) f))
        simpa only [he, abs_neg] using hp
      | true =>
        have he : sign true = (1 : ℝ) := rfl
        rwa [he, one_smul]
    _ ≤ |f| := sum_le_of_pairwise_inf_eq_zero _ _ (abs_nonneg f) (fun i _ => hn i)
      (fun i _ => bandPos_le e (hg i) (abs_nonneg f)) (fun i _ j _ => hh i j)

private lemma disjoint_sum_bound_fin {n : ℕ} (e : Dual X ≃L[ℝ] L1) (g : Fin n → Dual X)
    (hg : ∀ i, 0 ≤ g i) (hd : Pairwise fun i j => g i ⊓ g j = 0) :
    ∑ i, ‖g i‖ ≤ (‖e.symm.toContinuousLinearMap‖ * (2 * (‖e.toContinuousLinearMap‖ *
      ‖e.symm.toContinuousLinearMap‖))^2 * ‖e.toContinuousLinearMap‖) * ‖∑ i, g i‖ := by
  let P (i : Fin n) := band e (g i) (hg i)
  let Q (i : Fin n) := e.toContinuousLinearMap.comp ((P i).comp e.symm.toContinuousLinearMap)
  let K := ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖
  let a := e (∑ i, g i)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hq (ε : Fin n → Bool) (x : L1) : ‖∑ i, sign (ε i) • Q i x‖ ≤ K * ‖x‖ := by
    have he : (∑ i, sign (ε i) • Q i x) = e (∑ i, sign (ε i) • P i (e.symm x)) := by
      simp [Q, map_sum, map_smul]
    rw [he]
    calc
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖∑ i, sign (ε i) • P i (e.symm x)‖ :=
        e.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm x‖ :=
        mul_le_mul_of_nonneg_left (band_sum_bound e g hg hd (e.symm x) ε) (norm_nonneg e.toContinuousLinearMap)
      _ ≤ _ := by
        dsimp only [K]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (e.symm.toContinuousLinearMap.le_opNorm x) (norm_nonneg e.toContinuousLinearMap)
  have hid (i : Fin n) (x : L1) : Q i (Q i x) = Q i x := by
    simpa [Q, P] using congrArg e (band_idem e (hg i) (e.symm x))
  have hfix (i : Fin n) : Q i a = e (g i) := by
    change e (P i (e.symm (e (∑ j, g j)))) = e (g i)
    rw [e.symm_apply_apply, map_sum, Finset.sum_eq_single i]
    · exact congrArg e (band_fix_of_le e (hg i) (hg i) (n := 1) (by simp))
    · intro j _ hj
      change band e (g i) (hg i) (g j) = 0
      rw [band_apply e (hg i) (hg j)]
      have hle : bandPos e (g i) (hg i) (g j) (hg j) ≤ (0 : Dual X) := by
        apply (bandPos_spec e _ _ _ _).2.2
        rintro _ ⟨k, rfl⟩
        change g j ⊓ (k • g i) ≤ (0 : Dual X)
        rw [inf_comm, inf_nsmul_eq_zero (hg i) (hg j) (hd hj.symm)]
      exact hle.antisymm (bandPos_nonneg e (hg i) (hg j))
    · simp
  calc
    _ ≤ ∑ i, ‖e.symm.toContinuousLinearMap‖ * ‖Q i a‖ := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [hfix, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
        e.symm.toContinuousLinearMap.le_opNorm (Q i a)
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ((2 * K)^2 * ‖a‖) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (projection_sum_bound Q K hK hq hid a) (norm_nonneg e.symm.toContinuousLinearMap)
    _ ≤ _ := by
      have he := e.toContinuousLinearMap.le_opNorm (∑ i, g i)
      change ‖a‖ ≤ _ at he
      calc
        _ ≤ ‖e.symm.toContinuousLinearMap‖ * ((2 * K)^2 *
            (‖e.toContinuousLinearMap‖ * ‖∑ i, g i‖)) := by gcongr
        _ = _ := by dsimp [K]; ring

private def jointConstant (e : Dual X ≃L[ℝ] L1) : ℝ :=
  ‖e.symm.toContinuousLinearMap‖ * (2 * (‖e.toContinuousLinearMap‖ *
    ‖e.symm.toContinuousLinearMap‖))^2 * ‖e.toContinuousLinearMap‖

omit [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma jointConstant_nonneg (e : Dual X ≃L[ℝ] L1) : 0 ≤ jointConstant e := by
  unfold jointConstant
  positivity

private lemma disjoint_sum_bound_list (e : Dual X ≃L[ℝ] L1) (l : List (Dual X))
    (hl : ∀ f ∈ l, 0 ≤ f) (hd : l.Pairwise fun f g => f ⊓ g = 0) :
    (l.map norm).sum ≤ jointConstant e * ‖l.sum‖ := by
  have hp (i j : Fin l.length) (h : i ≠ j) : l.get i ⊓ l.get j = 0 := by
    rcases lt_or_gt_of_ne h with h | h
    · exact (List.pairwise_iff_get.mp hd) i j h
    · rw [inf_comm]
      exact (List.pairwise_iff_get.mp hd) j i h
  have hh := disjoint_sum_bound_fin e (fun i : Fin l.length => l.get i)
    (fun i => hl _ (List.get_mem l i)) hp
  rw [← List.sum_ofFn, ← List.sum_ofFn] at hh
  have hmap : List.ofFn (fun i : Fin l.length => ‖l.get i‖) = l.map norm := by
    rw [show (fun i : Fin l.length => ‖l.get i‖) = norm ∘ l.get from rfl, ← List.map_ofFn, List.ofFn_get]
  simpa only [List.ofFn_get, hmap, jointConstant] using hh


omit [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma dual_mono {f : Dual X} (hf : 0 ≤ f) : Monotone f := by
  intro a b hab
  have h := hf (b - a) (sub_nonneg.mpr hab)
  simpa only [zero_apply, map_sub, sub_zero, sub_nonneg] using h

private lemma dual_positive_attains {x : X} (hx : 0 ≤ x) :
    ∃ f : Dual X, 0 ≤ f ∧ ‖f‖ ≤ 1 ∧ f x = ‖x‖ := by
  by_cases h : ‖x‖ = 0
  · exact ⟨0, le_rfl, by simp, by simp [h]⟩
  obtain ⟨f, hfn, hfx⟩ := exists_dual_vector ℝ x h
  have hb : ‖(|f| : Dual X)‖ ≤ ‖f‖ := by
    apply norm_le_norm_of_abs_le_abs
    rw [abs_abs]
  refine ⟨|f|, abs_nonneg _, hb.trans hfn.le, le_antisymm ?_ ?_⟩
  · simpa only [hfn, one_mul] using dual_abs_apply_le f hx
  · have hh : f x = ‖x‖ := by simpa using hfx
    exact hh ▸ (le_abs_self f : f ≤ |f|) x hx

omit [HasSolidNorm X] [NormedSpace ℝ X] [PosSMulMono ℝ X] in
private lemma positive_part_bound (x : X) : x⁺ ≤ |x| := sup_le (le_abs_self _) (abs_nonneg _)

/-- The order interval under a positive functional attains its support value on every vector. -/
private lemma dual_interval_attains (f : Dual X) (hf : 0 ≤ f) (z : X) :
    ∃ g : Dual X, 0 ≤ g ∧ g ≤ f ∧ g z = f z⁺ := by
  classical
  by_cases hz : z = 0
  · refine ⟨0, le_rfl, hf, ?_⟩
    simp [hz]
  let S := ℝ ∙ z
  let E := LinearEquiv.toSpanNonzeroSingleton ℝ X z hz
  let L : S →ₗ[ℝ] ℝ := (f z⁺) • E.symm.toLinearMap
  let p (x : X) := f x⁺
  have hp0 (x : X) : 0 ≤ p x := hf _ (posPart_nonneg x)
  have hph (c : ℝ) (hc : 0 < c) (x : X) : p (c • x) = c * p x := by
    have H := (OrderIso.smulRight (β := X) hc).map_sup x 0
    change c • (x ⊔ 0) = c • x ⊔ c • (0 : X) at H
    rw [smul_zero] at H
    change f (c • x ⊔ 0) = _
    rw [← H, map_smul]
    rfl
  have hpa (x y : X) : p (x + y) ≤ p x + p y := by
    rw [← map_add]
    apply dual_mono hf
    exact sup_le (add_le_add (le_sup_left : x ≤ x⁺) (le_sup_left : y ≤ y⁺))
      (add_nonneg (posPart_nonneg _) (posPart_nonneg _))
  obtain ⟨a, ha, hab⟩ := exists_extension_of_le_sublinear ⟨S, L⟩ p hph hpa (by
    intro x
    obtain ⟨r, rfl⟩ := E.surjective x
    change (f z⁺) * E.symm (E r) ≤ p ((E r : S) : X)
    rw [E.symm_apply_apply]
    change p z * r ≤ p (r • z)
    by_cases hr : 0 < r
    · rw [hph r hr, mul_comm]
    · exact (mul_nonpos_of_nonneg_of_nonpos (hp0 z) (le_of_not_gt hr)).trans (hp0 _))
  have hbound (x : X) : ‖a x‖ ≤ ‖f‖ * ‖x‖ := by
    rw [Real.norm_eq_abs]
    apply abs_le'.mpr
    have hp (y : X) : p y ≤ ‖f‖ * ‖y‖ :=
      (dual_mono hf (positive_part_bound y)).trans ((le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs, norm_abs_eq_norm] using f.le_opNorm |y|))
    exact ⟨(hab x).trans (hp x), by simpa only [map_neg, norm_neg] using (hab (-x)).trans (hp (-x))⟩
  let g : Dual X := a.mkContinuous ‖f‖ hbound
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx
    have h := hab (-x)
    change 0 ≤ a x
    change a (-x) ≤ f (-x)⁺ at h
    rw [map_neg, posPart_eq_zero.mpr (neg_nonpos.mpr hx), map_zero] at h
    linarith
  · intro x hx
    change a x ≤ f x
    simpa only [p, posPart_of_nonneg hx] using hab x
  · have H := ha (E 1)
    change a (↑(E 1) : X) = L (E 1) at H
    have hl : L (E 1) = f z⁺ := by simp [L]
    have he : (↑(E 1) : X) = z := by simp [E]
    rw [he, hl] at H
    exact H

local instance weakDualLocallyConvex : LocallyConvexSpace ℝ (WeakDual ℝ X) :=
  inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ X)))

private def weakInterval (f : Dual X) : Set (WeakDual ℝ X) :=
  {g | 0 ≤ WeakDual.toStrongDual g ∧ WeakDual.toStrongDual g ≤ f}

private lemma weakInterval_compact (f : Dual X) : IsCompact (weakInterval f) := by
  have hc : IsClosed (weakInterval f) := by
    have he : weakInterval f = ⋂ (x : X) (_ : 0 ≤ x), {g : WeakDual ℝ X | 0 ≤ g x ∧ g x ≤ f x} := by
      ext g
      simp [weakInterval, forall_and]
      rfl
    rw [he]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      (isClosed_le continuous_const (WeakDual.eval_continuous x)).inter
        (isClosed_le (WeakDual.eval_continuous x) continuous_const)
  have he : (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : Dual X) ‖f‖) ∩ weakInterval f = weakInterval f := by
    apply inter_eq_right.mpr
    intro g hg
    simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using
      norm_le_norm_of_nonneg_le hg.1 hg.2
  rw [← he]
  exact (WeakDual.isCompact_closedBall (0 : Dual X) ‖f‖).inter_right hc

private def weakEval (x : X) : WeakDual ℝ X →L[ℝ] ℝ where
  toFun g := g x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := WeakDual.eval_continuous x

private lemma split_dual_at_sup (f : Dual X) (hf : 0 ≤ f) (x y : X) :
    ∃ g h : Dual X, 0 ≤ g ∧ 0 ≤ h ∧ g + h = f ∧ g ⊓ h = 0 ∧ f (x ⊔ y) = g x + h y := by
  let z := x - y
  obtain ⟨a, ha, haf, haz⟩ := dual_interval_attains f hf z
  let C := weakInterval f
  let F : Set (WeakDual ℝ X) := {g ∈ C | ∀ q ∈ C, weakEval z q ≤ weakEval z g}
  have haC : StrongDual.toWeakDual a ∈ C := by simpa [C, weakInterval] using And.intro ha haf
  have hmax (q : WeakDual ℝ X) (hq : q ∈ C) : q z ≤ f z⁺ := by
    let l := WeakDual.toStrongDual q
    have hq₀ : (0 : Dual X) ≤ l := hq.1
    have hqf : l ≤ f := hq.2
    exact (dual_mono hq₀ (le_sup_left : z ≤ z⁺)).trans (hqf _ (posPart_nonneg z))
  have haF : StrongDual.toWeakDual a ∈ F := by
    refine ⟨haC, fun q hq => ?_⟩
    change q z ≤ a z
    rw [haz]
    exact hmax q hq
  have hF : IsExposed ℝ C F := fun _ => ⟨weakEval z, rfl⟩
  obtain ⟨b, hb⟩ := (hF.isCompact (weakInterval_compact f)).extremePoints_nonempty ⟨_, haF⟩
  have hbC := mem_extremePoints.mp (hF.isExtreme.extremePoints_subset_extremePoints hb)
  let g := WeakDual.toStrongDual b
  let h := f - g
  have hg : 0 ≤ g := hbC.1.1
  have hh : 0 ≤ h := sub_nonneg.mpr hbC.1.2
  have hs : g + h = f := by dsimp [h]; abel
  refine ⟨g, h, hg, hh, hs, ?_, ?_⟩
  · let d := g ⊓ h
    have hd : 0 ≤ d := le_inf hg hh
    have hdg : d ≤ g := inf_le_left
    have hdh : d ≤ h := inf_le_right
    have h₁ : StrongDual.toWeakDual (g + d) ∈ C := by
      change 0 ≤ g + d ∧ g + d ≤ f
      exact ⟨add_nonneg hg hd, by simpa only [hs] using add_le_add_right hdh g⟩
    have h₂ : StrongDual.toWeakDual (g - d) ∈ C := by
      change 0 ≤ g - d ∧ g - d ≤ f
      exact ⟨sub_nonneg.mpr hdg, (sub_le_self _ hd).trans hbC.1.2⟩
    have hm : midpoint ℝ (StrongDual.toWeakDual (g + d)) (StrongDual.toWeakDual (g - d)) = b := by
      apply WeakDual.toStrongDual.injective
      simp only [midpoint_eq_smul_add, map_smul, map_add, StrongDual.toWeakDual]
      change (⅟ (2 : ℝ)) • (g + d + (g - d)) = g
      rw [show g + d + (g - d) = (2 : ℝ) • g by rw [two_smul]; abel, smul_smul]
      norm_num
    have hend := (hbC.2 _ h₁ _ h₂ (hm ▸ midpoint_mem_openSegment (𝕜 := ℝ) _ _)).1
    have he := congrArg WeakDual.toStrongDual hend
    change g + d = g at he
    exact add_left_cancel (he.trans (add_zero g).symm)
  · have hbF := (mem_extremePoints.mp hb).1
    have ht := hbF.2 _ haC
    change a z ≤ g z at ht
    have hgz : g z = f z⁺ := (hmax _ hbC.1).antisymm (haz ▸ ht)
    have hxy : x ⊔ y = z⁺ + y := by
      change x ⊔ y = ((x - y) ⊔ 0) + y
      rw [sup_add, sub_add_cancel, zero_add]
    rw [hxy, map_add, ← hgz]
    simp only [z, h, map_sub, sub_apply]
    ring

omit [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma dual_separable (e : Dual X ≃L[ℝ] L1) : TopologicalSpace.SeparableSpace (Dual X) := by
  have := l1_separable
  apply TopologicalSpace.SeparableSpace.of_denseRange (e.symm ∘ TopologicalSpace.denseSeq L1)
  exact e.symm.surjective.denseRange.comp (TopologicalSpace.denseRange_denseSeq L1) e.symm.continuous

omit [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma half_norm_witness (f : Dual X) : ∃ x : X, ‖x‖ ≤ 1 ∧ ‖f‖ / 2 ≤ ‖f x‖ := by
  by_contra! h
  have hnorm : ‖f‖ ≤ ‖f‖ / 2 := by
    apply f.opNorm_le_bound (by positivity)
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hy : ‖‖x‖⁻¹ • x‖ ≤ 1 := by simp [norm_smul, hn.ne']
    have hh := (h _ hy).le
    rw [map_smul, norm_smul, Real.norm_eq_abs ‖x‖⁻¹, abs_of_nonneg (inv_nonneg.mpr hn.le)] at hh
    rwa [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hn] at hh
  have hn : ‖f‖ = 0 := by linarith [norm_nonneg f]
  exact (not_lt_of_ge (norm_nonneg (f 0))) (by simpa only [hn, zero_div] using h 0 (by simp))

omit [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma nonzero_of_not_dense_submodule (S : Submodule ℝ X)
    (h : ¬ Dense (S : Set X)) :
    ∃ f : Dual X, f ≠ 0 ∧ ∀ x ∈ S, f x = 0 := by
  let M := S.topologicalClosure
  obtain ⟨x, hx⟩ := not_forall.mp h
  have hx' : x ∉ (M : Set X) := hx
  obtain ⟨f, c, hc, hcx⟩ := geometric_hahn_banach_closed_point
    M.convex S.isClosed_topologicalClosure hx' 
  have hzero (y : X) (hy : y ∈ M) : f y = 0 := by
    by_contra hne
    let r := (|c| + 1) / f y
    have hh := hc (r • y) (M.smul_mem r hy)
    rw [map_smul, smul_eq_mul] at hh
    have hr : r * f y = |c| + 1 := div_mul_cancel₀ _ hne
    linarith [le_abs_self c]
  refine ⟨f, ?_, fun y hy => hzero y (S.le_topologicalClosure hy)⟩
  intro hf
  have hz := hc 0 M.zero_mem
  simp [hf] at hcx hz
  linarith

omit [HasSolidNorm X] in
private lemma lattice_abs_smul (r : ℝ) (x : X) : |r • x| = |r| • |x| := by
  have hp (s : ℝ) (hs : 0 < s) : |s • x| = s • |x| := by
    have h := (OrderIso.smulRight (β := X) hs).map_sup x (-x)
    change s • (x ⊔ -x) = s • x ⊔ s • (-x) at h
    simpa only [abs, smul_neg] using h.symm
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h := hp (-r) (neg_pos.mpr hr)
    simpa only [neg_smul, abs_neg, abs_of_neg hr] using h
  · simp
  · rw [abs_of_pos hr, hp r hr]

private def principalIdeal (e : X) : Submodule ℝ X where
  carrier := {x | ∃ r : ℝ, 0 ≤ r ∧ |x| ≤ r • e}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' := by
    rintro x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
    exact ⟨r + s, add_nonneg hr hs, (abs_add_le x y).trans
      (by rw [add_smul]; exact add_le_add hx hy)⟩
  smul_mem' := by
    rintro r x ⟨s, hs, hx⟩
    refine ⟨|r| * s, mul_nonneg (abs_nonneg _) hs, ?_⟩
    rw [lattice_abs_smul, mul_smul]
    exact smul_le_smul_of_nonneg_left hx (abs_nonneg _)

private lemma exists_dense_principal_ideal [CompleteSpace X] (e : Dual X ≃L[ℝ] L1) :
    ∃ w : X, 0 ≤ w ∧ Dense (principalIdeal w : Set X) := by
  have := dual_separable e
  let f := TopologicalSpace.denseSeq (Dual X)
  choose x hx hx' using fun n => half_norm_witness (f n)
  let v (n : ℕ) : X := ((1 / 2 : ℝ) ^ n) • |x n|
  have hv : Summable v := by
    apply (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).of_norm_bounded
    intro n
    simpa only [v, norm_smul, Real.norm_eq_abs ((1 / 2 : ℝ) ^ n),
      abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n), norm_abs_eq_norm, mul_one] using
      mul_le_mul_of_nonneg_left (hx n) (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n)
  have hv₀ (n : ℕ) : 0 ≤ v n := smul_nonneg (by positivity) (abs_nonneg _)
  let w := ∑' n, v n
  have hvw (n : ℕ) : v n ≤ w := by
    simpa only [Finset.sum_singleton] using hv.sum_le_tsum {n} (fun i _ => hv₀ i)
  refine ⟨w, (hv₀ 0).trans (hvw 0), ?_⟩
  have hxw (n : ℕ) : x n ∈ principalIdeal w := by
    refine ⟨((1 / 2 : ℝ) ^ n)⁻¹, by positivity, ?_⟩
    have hh := smul_le_smul_of_nonneg_left (hvw n)
      (by positivity : 0 ≤ ((1 / 2 : ℝ) ^ n)⁻¹)
    simpa only [v, smul_smul, inv_mul_cancel₀ (by positivity : (1 / 2 : ℝ) ^ n ≠ 0), one_smul]
      using hh
  by_contra h
  obtain ⟨g, hg, hg₀⟩ := nonzero_of_not_dense_submodule (principalIdeal w) h
  have hgpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp
    (TopologicalSpace.denseRange_denseSeq (Dual X) g) (‖g‖ / 4) (by positivity)
  have hle : ‖f n‖ / 2 ≤ ‖f n - g‖ := by
    have hh := (f n - g).le_opNorm (x n)
    rw [sub_apply, hg₀ _ (hxw n), sub_zero] at hh
    exact (hx' n).trans (hh.trans (mul_le_of_le_one_right (norm_nonneg _) (hx n)))
  have ht := norm_add_le (g - f n) (f n)
  rw [sub_add_cancel, norm_sub_rev] at ht
  change dist g (f n) < ‖g‖ / 4 at hn
  rw [dist_eq_norm, norm_sub_rev] at hn
  linarith

private def PreservesAbs (f : Dual X) : Prop := ∀ x : X, f |x| = |f x|

omit [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma hom_nonneg {f : Dual X} (hf : PreservesAbs f) : 0 ≤ f := by
  intro x hx
  have h := hf x
  rw [abs_of_nonneg hx] at h
  change 0 ≤ f x
  rw [h]
  exact abs_nonneg _

omit [IsOrderedAddMonoid X] [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma preservesAbs_smul {f : Dual X} (hf : PreservesAbs f) {r : ℝ} (hr : 0 ≤ r) :
    PreservesAbs (r • f) := by
  intro x
  simp only [smul_apply, smul_eq_mul, hf x, abs_mul, abs_of_nonneg hr]

omit [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma exists_ne_zero_apply {f : Dual X} (h : f ≠ 0) : ∃ x : X, f x ≠ 0 := by
  by_contra! h'
  apply h
  ext x
  simpa only [zero_apply] using h' x

private lemma dominated_hom_proportional {f g : Dual X} (hf : PreservesAbs f) (hf₀ : f ≠ 0)
    (hg : 0 ≤ g) (hgf : g ≤ f) : ∃ r : ℝ, 0 ≤ r ∧ g = r • f := by
  have hker (x : X) (hx : f x = 0) : g x = 0 := by
    have hh := hgf (abs x) (abs_nonneg x)
    rw [hf, hx, abs_zero] at hh
    have h := (dual_abs_eval g x).trans (by simpa only [abs_of_nonneg hg] using hh)
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  obtain ⟨x, hx⟩ := exists_ne_zero_apply hf₀
  let y : X := |x|
  have hy : 0 < f y := by simpa only [y, hf x] using abs_pos.mpr hx
  let r := g y / f y
  refine ⟨r, div_nonneg (hg _ (abs_nonneg x)) hy.le, ?_⟩
  ext z
  have hz : f (z - (f z / f y) • y) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hy.ne', sub_self]
  have he := hker _ hz
  simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he
  rw [he]
  change f z / f y * g y = (g y / f y) * f z
  ring

private abbrev UnitHom := {f : Dual X // PreservesAbs f ∧ ‖f‖ = 1}

private lemma unitHom_dist {f g : UnitHom (X := X)} (h : f ≠ g) : 1 ≤ dist f.1 g.1 := by
  obtain ⟨f, hf, hfn⟩ := f
  obtain ⟨g, hg, hgn⟩ := g
  change 1 ≤ dist f g
  have hf₀ : f ≠ 0 := by intro hfz; simp [hfz] at hfn
  have hg₀ : g ≠ 0 := by intro hgz; simp [hgz] at hgn
  have hfp := hom_nonneg hf
  have hgp := hom_nonneg hg
  have he : f ⊓ g = (0 : Dual X) := by
    by_contra hne
    have hn : (0 : Dual X) ≤ f ⊓ g := le_inf hfp hgp
    obtain ⟨r, hr, hrf⟩ := dominated_hom_proportional hf hf₀ hn inf_le_left
    obtain ⟨s, hs, hsg⟩ := dominated_hom_proportional hg hg₀ hn inf_le_right
    have hrs := congrArg (fun a : Dual X => ‖a‖) (hrf.symm.trans hsg)
    simp only [norm_smul, hfn, hgn, mul_one, Real.norm_eq_abs, abs_of_nonneg hr,
      abs_of_nonneg hs] at hrs
    subst s
    have hr₀ : r ≠ 0 := by
      intro hz
      exact hne (by simpa only [hz, zero_smul] using hrf)
    exact h (Subtype.ext ((smul_right_injective (Dual X) hr₀) (hrf.symm.trans hsg)))
  have hp : (f - g)⁺ = f := by
    have hh : f - (f ⊓ g) = (f - g)⁺ := by
      rw [sub_inf, sub_self, sup_comm]
      rfl
    simpa only [he, sub_zero] using hh.symm
  have hab : |f| ≤ |f - g| := calc
    |f| = f := abs_of_nonneg hfp
    _ = (f - g)⁺ := hp.symm
    _ ≤ |f - g| := sup_le (le_abs_self _) (abs_nonneg _)
  exact hfn.ge.trans ((norm_le_norm_of_abs_le_abs hab).trans_eq (dist_eq_norm f g).symm)

private lemma countable_unitHom (e : Dual X ≃L[ℝ] L1) : Countable (UnitHom (X := X)) := by
  have := dual_separable e
  apply Pairwise.countable_of_isOpen_disjoint (s := fun f : UnitHom (X := X) => Metric.ball f.1 (1 / 2))
  · intro f g h
    exact Metric.ball_disjoint_ball (by rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]; exact unitHom_dist h)
  · exact fun _ => Metric.isOpen_ball
  · exact fun _ => ⟨_, Metric.mem_ball_self (by norm_num)⟩

private lemma principal_ideal_eval_pos {w : X} (hw : 0 ≤ w)
    (hd : Dense (principalIdeal w : Set X)) {f : Dual X} (hf : 0 ≤ f) (hf₀ : f ≠ 0) :
    0 < f w := by
  refine lt_of_le_of_ne (hf w hw) ?_
  intro h
  have hz : ∀ x ∈ (principalIdeal w : Set X), f x = 0 := by
    rintro x ⟨r, _, hx⟩
    have hh : f |x| ≤ f (r • w) := by
      have h := hf _ (sub_nonneg.mpr hx)
      simpa only [zero_apply, map_sub, sub_zero, sub_nonneg] using h
    have he := (dual_abs_eval f x).trans (by simpa only [abs_of_nonneg hf] using hh)
    rw [map_smul, ← h, smul_zero] at he
    exact norm_eq_zero.mp (le_antisymm he (norm_nonneg _))
  apply hf₀
  ext x
  exact congrFun (f.continuous.ext_on hd continuous_const hz) x

private def slice (w : X) (R : ℝ) : Set (WeakDual ℝ X) :=
  {f | PreservesAbs (WeakDual.toStrongDual f) ∧ f w = 1 ∧ ‖WeakDual.toStrongDual f‖ ≤ R}

omit [IsOrderedAddMonoid X] [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma compact_slice (w : X) (R : ℝ) : IsCompact (slice w R) := by
  have hs : IsClosed {f : WeakDual ℝ X | PreservesAbs (WeakDual.toStrongDual f) ∧ f w = 1} := by
    have he : {f : WeakDual ℝ X | PreservesAbs (WeakDual.toStrongDual f) ∧ f w = 1} =
        (⋂ x : X, {f | f |x| = |f x|}) ∩ {f | f w = 1} := by ext f; simp [PreservesAbs]
    rw [he]
    exact (isClosed_iInter (fun x => isClosed_eq (WeakDual.eval_continuous |x|)
      (WeakDual.eval_continuous x).abs)).inter (isClosed_eq (WeakDual.eval_continuous w) continuous_const)
  convert (WeakDual.isCompact_closedBall (0 : Dual X) R).inter_right hs using 1
  ext f
  simp only [slice, mem_ofPred_eq, mem_inter_iff, mem_preimage, Metric.mem_closedBall, dist_zero_right]
  tauto

private lemma countable_slice (e : Dual X ≃L[ℝ] L1) (w : X) (R : ℝ) :
    Countable (slice w R) := by
  have := countable_unitHom e
  have hne (f : slice w R) : (WeakDual.toStrongDual f.1 : Dual X) ≠ 0 := by
    intro hz
    have hh := f.2.2.1
    change WeakDual.toStrongDual f.1 w = 1 at hh
    simp [hz] at hh
  let j (f : slice w R) : UnitHom (X := X) :=
    ⟨‖WeakDual.toStrongDual f.1‖⁻¹ • WeakDual.toStrongDual f.1,
     preservesAbs_smul f.2.1 (by positivity), by
       have h := norm_ne_zero_iff.mpr (hne f)
       simp [norm_smul, h]⟩
  apply Function.Injective.countable (f := j)
  intro f g h
  have he := congrArg Subtype.val h
  change ‖WeakDual.toStrongDual f.1‖⁻¹ • WeakDual.toStrongDual f.1 =
    ‖WeakDual.toStrongDual g.1‖⁻¹ • WeakDual.toStrongDual g.1 at he
  have hp := congrArg (fun h : Dual X => h w) he
  have hf : WeakDual.toStrongDual f.1 w = 1 := f.2.2.1
  have hg : WeakDual.toStrongDual g.1 w = 1 := g.2.2.1
  simp only [smul_apply, smul_eq_mul, hf, hg, mul_one] at hp
  rw [← hp] at he
  exact Subtype.ext (WeakDual.toStrongDual.injective
    ((smul_right_injective (Dual X) (inv_ne_zero (norm_ne_zero_iff.mpr (hne f)))) he))


private inductive JoinTree (X : Type*) where
  | leaf : X → JoinTree X
  | join : JoinTree X → JoinTree X → JoinTree X

private def JoinTree.value : JoinTree {x : X // 0 ≤ x ∧ ‖x‖ ≤ 1} → X
  | .leaf x => x
  | .join t s => t.value ⊔ s.value

omit [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma list_le_sum {l : List (Dual X)} (hl : ∀ a ∈ l, 0 ≤ a) {f : Dual X} (hf : f ∈ l) : f ≤ l.sum := by
  induction l with
  | nil => simp at hf
  | cons g l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hf with rfl | hf
    · exact le_add_of_nonneg_right (List.sum_nonneg fun a ha => hl a (List.mem_cons_of_mem _ ha))
    · exact (ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) hf).trans
        (le_add_of_nonneg_left (hl g List.mem_cons_self))

private lemma JoinTree.partition (t : JoinTree {x : X // 0 ≤ x ∧ ‖x‖ ≤ 1}) (f : Dual X)
    (hf : 0 ≤ f) : ∃ l : List (Dual X), l.sum = f ∧ (∀ g ∈ l, 0 ≤ g) ∧
      (l.Pairwise fun g h => g ⊓ h = 0) ∧ f t.value ≤ (l.map norm).sum := by
  induction t generalizing f with
  | leaf x =>
    refine ⟨[f], by simp, by simpa, by simp, ?_⟩
    have he := (le_abs_self (f x)).trans (f.le_opNorm x)
    simpa [JoinTree.value] using he.trans (mul_le_of_le_one_right (norm_nonneg f) x.2.2)
  | join t s ht hs =>
    obtain ⟨a, b, ha, hb, hab, hd, he⟩ := split_dual_at_sup f hf t.value s.value
    obtain ⟨l, hl, hln, hld, hle⟩ := ht a ha
    obtain ⟨m, hm, hmn, hmd, hme⟩ := hs b hb
    refine ⟨l ++ m, by rwa [List.sum_append, hl, hm], ?_, ?_, ?_⟩
    · simp only [List.mem_append]
      exact fun g h => h.elim (hln g) (hmn g)
    · refine List.pairwise_append.mpr ⟨hld, hmd, fun g hg h hh => ?_⟩
      have hgl := (list_le_sum hln hg).trans_eq hl
      have hhm := (list_le_sum hmn hh).trans_eq hm
      exact ((inf_le_inf hgl hhm).trans_eq hd).antisymm (le_inf (hln _ hg) (hmn _ hh))
    · simpa only [JoinTree.value, he, List.map_append, List.sum_append] using add_le_add hle hme

private lemma join_value_bound (e : Dual X ≃L[ℝ] L1) (f : Dual X) (hf : 0 ≤ f)
    (t : JoinTree {x : X // 0 ≤ x ∧ ‖x‖ ≤ 1}) : f t.value ≤ jointConstant e * ‖f‖ := by
  obtain ⟨l, hl, hn, hd, he⟩ := t.partition f hf
  exact he.trans ((disjoint_sum_bound_list e l hn hd).trans_eq (by rw [hl]))

private def gaugeValues (f : Dual X) : Set ℝ := range (fun t : JoinTree {x : X // 0 ≤ x ∧ ‖x‖ ≤ 1} => f t.value)

private def joinGauge (f : Dual X) : ℝ := sSup (gaugeValues f)

omit [IsOrderedAddMonoid X] [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma gauge_nonempty (f : Dual X) : (gaugeValues f).Nonempty :=
  range_nonempty_iff_nonempty.mpr ⟨.leaf ⟨0, le_rfl, by simp⟩⟩

private lemma gauge_bdd (e : Dual X ≃L[ℝ] L1) (f : Dual X) (hf : 0 ≤ f) : BddAbove (gaugeValues f) :=
  ⟨jointConstant e * ‖f‖, by rintro _ ⟨t, rfl⟩; exact join_value_bound e f hf t⟩

private lemma gauge_le_iff (e : Dual X ≃L[ℝ] L1) (f : Dual X) (hf : 0 ≤ f) (r : ℝ) :
    joinGauge f ≤ r ↔ ∀ t : JoinTree {x : X // 0 ≤ x ∧ ‖x‖ ≤ 1}, f t.value ≤ r := by
  constructor
  · intro h t
    exact (le_csSup (gauge_bdd e f hf) (mem_range_self t)).trans h
  · intro h
    exact csSup_le (gauge_nonempty f) (by rintro _ ⟨t, rfl⟩; exact h t)

private lemma gauge_add_le (e : Dual X ≃L[ℝ] L1) {f g : Dual X} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    joinGauge f + joinGauge g ≤ joinGauge (f + g) := by
  have h (t s : JoinTree {x : X // 0 ≤ x ∧ ‖x‖ ≤ 1}) :
      f t.value + g s.value ≤ joinGauge (f + g) := by
    have hb := le_csSup (gauge_bdd e (f + g) (add_nonneg hf hg)) (mem_range_self (JoinTree.join t s))
    exact (add_le_add (dual_mono hf le_sup_left : f t.value ≤ f (t.value ⊔ s.value))
      (dual_mono hg le_sup_right : g s.value ≤ g (t.value ⊔ s.value))).trans hb
  have ht (t : JoinTree {x : X // 0 ≤ x ∧ ‖x‖ ≤ 1}) : f t.value + joinGauge g ≤ joinGauge (f + g) := by
    apply le_sub_iff_add_le'.mp
    exact (gauge_le_iff e g hg _).mpr fun s => le_sub_iff_add_le'.mpr (h t s)
  exact le_sub_iff_add_le.mp ((gauge_le_iff e f hf _).mpr fun t => le_sub_iff_add_le.mpr (ht t))

private lemma norm_le_gauge (e : Dual X ≃L[ℝ] L1) {f : Dual X} (hf : 0 ≤ f) : ‖f‖ ≤ joinGauge f := by
  have h (t : JoinTree {x : X // 0 ≤ x ∧ ‖x‖ ≤ 1}) : f t.value ≤ joinGauge f :=
    (gauge_le_iff e f hf _).mp le_rfl t
  have h0 : 0 ≤ joinGauge f := by simpa [JoinTree.value] using h (.leaf ⟨0, le_rfl, by simp⟩)
  apply f.opNorm_le_bound h0
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • |x|
  have hy : 0 ≤ y := smul_nonneg (by positivity) (abs_nonneg x)
  have hyn : ‖y‖ ≤ 1 := by
    simp [y, norm_smul, norm_abs_eq_norm, hn.ne']
  have hb := h (.leaf ⟨y, hy, hyn⟩)
  change f y ≤ _ at hb
  have he : f |x| ≤ joinGauge f * ‖x‖ := by
    have ht := mul_le_mul_of_nonneg_right hb hn.le
    rw [show f y = ‖x‖⁻¹ * f |x| by simp [y]] at ht
    rwa [mul_right_comm, inv_mul_cancel₀ hn.ne', one_mul] at ht
  exact (by simpa only [abs_of_nonneg hf] using dual_abs_eval f x : ‖f x‖ ≤ f |x|).trans he

private def positiveCompactBall : Set (WeakDual ℝ X) :=
  {f | 0 ≤ WeakDual.toStrongDual f ∧
    ∀ t : JoinTree {x : X // 0 ≤ x ∧ ‖x‖ ≤ 1}, f t.value ≤ 1}

private lemma positiveCompactBall_compact (e : Dual X ≃L[ℝ] L1) : IsCompact (positiveCompactBall (X := X)) := by
  have hc : IsClosed (positiveCompactBall (X := X)) := by
    have he : positiveCompactBall (X := X) =
        (⋂ (x : X) (_ : 0 ≤ x), {f : WeakDual ℝ X | 0 ≤ f x}) ∩
          ⋂ t : JoinTree {x : X // 0 ≤ x ∧ ‖x‖ ≤ 1}, {f : WeakDual ℝ X | f t.value ≤ 1} := by
      ext f
      simp only [positiveCompactBall, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      rfl
    rw [he]
    exact (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le continuous_const (WeakDual.eval_continuous x)).inter
      (isClosed_iInter fun t => isClosed_le (WeakDual.eval_continuous t.value) continuous_const)
  have he : (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : Dual X) 1) ∩ positiveCompactBall =
      positiveCompactBall (X := X) := by
    refine inter_eq_right.mpr fun f hf => ?_
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_gauge e hf.1).trans ((gauge_le_iff e _ hf.1 _).mpr hf.2)
  rw [← he]
  exact (WeakDual.isCompact_closedBall (0 : Dual X) 1).inter_right hc

private lemma extreme_no_split (e : Dual X ≃L[ℝ] L1) {b : WeakDual ℝ X}
    (hb : b ∈ (positiveCompactBall (X := X)).extremePoints ℝ) {a c : Dual X}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : a + c = WeakDual.toStrongDual b) (hd : a ⊓ c = 0) :
    a = 0 ∨ c = 0 := by
  by_contra! hne
  have hm := mem_extremePoints.mp hb
  have hsum : joinGauge a + joinGauge c ≤ 1 := (gauge_add_le e ha hc).trans
    (hs ▸ (gauge_le_iff e _ hm.1.1 _).mpr hm.1.2)
  let r := joinGauge a
  have hr : 0 < r := (norm_pos_iff.mpr hne.1).trans_le (norm_le_gauge e ha)
  have hcpos : 0 < joinGauge c := (norm_pos_iff.mpr hne.2).trans_le (norm_le_gauge e hc)
  have hsr : 0 < 1 - r := by dsimp [r]; linarith
  let A := StrongDual.toWeakDual (r⁻¹ • a)
  let C := StrongDual.toWeakDual ((1 - r)⁻¹ • c)
  have hmem {g : Dual X} (hg : 0 ≤ g) {v : ℝ} (hv : 0 < v) (hle : joinGauge g ≤ v) :
      StrongDual.toWeakDual (v⁻¹ • g) ∈ positiveCompactBall (X := X) := by
    change 0 ≤ v⁻¹ • g ∧ _
    refine ⟨smul_nonneg (inv_nonneg.mpr hv.le) hg, fun t => ?_⟩
    change (v⁻¹ • g) t.value ≤ 1
    have H := (gauge_le_iff e g hg v).mp hle t
    simpa only [smul_apply, smul_eq_mul, inv_mul_cancel₀ hv.ne'] using
      mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hv.le)
  have hA : A ∈ positiveCompactBall := hmem ha hr le_rfl
  have hC : C ∈ positiveCompactBall := hmem hc hsr (by dsimp [r]; linarith)
  have hseg : b ∈ openSegment ℝ A C := by
    refine ⟨r, 1 - r, hr, hsr, by ring, ?_⟩
    apply WeakDual.toStrongDual.injective
    change r • (r⁻¹ • a) + (1 - r) • ((1 - r)⁻¹ • c) = _
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, smul_smul, mul_inv_cancel₀ hsr.ne', one_smul, hs]
  have hAeq := congrArg WeakDual.toStrongDual (hm.2 A hA C hC hseg).1
  change r⁻¹ • a = WeakDual.toStrongDual b at hAeq
  rw [← hs] at hAeq
  have he : a = r • (a + c) := by
    rw [← hAeq, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have h₁ : r • c ≤ a := by
    calc
      _ ≤ r • a + r • c := le_add_of_nonneg_left (smul_nonneg hr.le ha)
      _ = a := by rw [← smul_add, ← he]
  have h₂ : r • c ≤ c := by
    intro x hx
    change r * c x ≤ c x
    exact mul_le_of_le_one_left (hc x hx) (by linarith)
  have h₃ : r • c ≤ (0 : Dual X) := hd ▸ le_inf h₁ h₂
  exact hne.2 ((smul_eq_zero.mp (h₃.antisymm (smul_nonneg hr.le hc))).resolve_left hr.ne')

private lemma extreme_preservesAbs (e : Dual X ≃L[ℝ] L1) {b : WeakDual ℝ X}
    (hb : b ∈ (positiveCompactBall (X := X)).extremePoints ℝ) :
    PreservesAbs (WeakDual.toStrongDual b) := by
  let f := WeakDual.toStrongDual b
  have hf : 0 ≤ f := (mem_extremePoints.mp hb).1.1
  intro x
  obtain ⟨a, c, ha, hc, hs, hd, he⟩ := split_dual_at_sup f hf x⁺ x⁻
  have hs' : x⁺ ⊔ x⁻ = |x| := by
    have hh := inf_add_sup x⁺ x⁻
    rwa [posPart_inf_negPart_eq_zero, zero_add, posPart_add_negPart] at hh
  have h₁ := hf _ (posPart_nonneg x)
  have h₂ := hf _ (negPart_nonneg x)
  have h₃ : f x⁺ + f x⁻ = a x⁺ + c x⁻ := by rwa [hs', ← posPart_add_negPart, map_add] at he
  have h₄ : f x = f x⁺ - f x⁻ := by rw [← map_sub, posPart_sub_negPart]
  rw [← posPart_add_negPart, map_add, h₄]
  rcases extreme_no_split e hb ha hc hs hd with h | h
  · have hc' : c = f := by simpa [h] using hs
    simp only [h, zero_apply, hc', zero_add] at h₃
    rw [show f x⁺ = 0 by linarith, zero_sub, abs_neg, abs_of_nonneg h₂, zero_add]
  · have ha' : a = f := by simpa [h] using hs
    simp only [h, zero_apply, ha', add_zero] at h₃
    rw [show f x⁻ = 0 by linarith, sub_zero, abs_of_nonneg h₁, add_zero]

/-- The norm-one lattice homomorphisms are uniformly norming. -/
private lemma exists_norming_hom (e : Dual X ≃L[ℝ] L1) (x : X) (hx : x ≠ 0) :
    ∃ f : UnitHom (X := X), ‖x‖ ≤ (1 + jointConstant e) * ‖f.1 x‖ := by
  obtain ⟨g, hg, hgn, hgx⟩ := dual_positive_attains (abs_nonneg x)
  let B := 1 + jointConstant e
  have hB : 0 < B := by dsimp [B]; linarith [jointConstant_nonneg e]
  let a : WeakDual ℝ X := StrongDual.toWeakDual (B⁻¹ • g)
  have ha : a ∈ positiveCompactBall (X := X) := by
    change 0 ≤ B⁻¹ • g ∧ _
    refine ⟨smul_nonneg (inv_nonneg.mpr hB.le) hg, fun t => ?_⟩
    change (B⁻¹ • g) t.value ≤ 1
    have ht := (join_value_bound e g hg t).trans
      (mul_le_of_le_one_right (jointConstant_nonneg e) hgn)
    have ht' : g t.value ≤ B := by dsimp [B]; linarith
    simpa only [smul_apply, smul_eq_mul, inv_mul_cancel₀ hB.ne'] using
      mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ B⁻¹)
  let C := positiveCompactBall (X := X)
  let F : Set (WeakDual ℝ X) := {b ∈ C | ∀ q ∈ C, weakEval |x| q ≤ weakEval |x| b}
  obtain ⟨b₀, hb₀, hmax⟩ := (positiveCompactBall_compact e).exists_isMaxOn ⟨a, ha⟩
    (weakEval |x|).continuous.continuousOn
  have hF : IsExposed ℝ C F := fun _ => ⟨weakEval |x|, rfl⟩
  obtain ⟨b, hb⟩ := (hF.isCompact (positiveCompactBall_compact e)).extremePoints_nonempty ⟨b₀, hb₀, hmax⟩
  have hbE := hF.isExtreme.extremePoints_subset_extremePoints hb
  let f := WeakDual.toStrongDual b
  have hp : PreservesAbs f := extreme_preservesAbs e hbE
  have hfb : ‖f‖ ≤ 1 := by
    have hm := (mem_extremePoints.mp hbE).1
    exact (norm_le_gauge e hm.1).trans ((gauge_le_iff e _ hm.1 _).mpr hm.2)
  have he := (mem_extremePoints.mp hb).1.2 _ ha
  change (B⁻¹ • g) |x| ≤ f |x| at he
  rw [smul_apply, smul_eq_mul, hgx, norm_abs_eq_norm, hp] at he
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hfpos : 0 < ‖f x‖ := (mul_pos (inv_pos.mpr hB) hxnorm).trans_le he
  have hf₀ : ‖f‖ ≠ 0 := by
    intro h
    rw [norm_eq_zero.mp h, zero_apply, norm_zero] at hfpos
    exact (lt_irrefl _ hfpos)
  let k := ‖f‖⁻¹ • f
  have hk : PreservesAbs k := preservesAbs_smul hp (by positivity)
  have hkn : ‖k‖ = 1 := by simp [k, norm_smul, hf₀]
  refine ⟨⟨k, hk, hkn⟩, ?_⟩
  change ‖x‖ ≤ B * ‖k x‖
  have hfk : ‖f x‖ ≤ ‖k x‖ := by
    have H : f = ‖f‖ • k := by simp [k, smul_smul, hf₀]
    conv_lhs => rw [H]
    simpa [smul_apply, norm_smul] using mul_le_of_le_one_left (norm_nonneg (k x)) hfb
  have hb' := mul_le_mul_of_nonneg_left (he.trans hfk) hB.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul] using hb'


section SliceRepresentation

open scoped OnePoint

private def radius (n : ℕ) : ℝ := 2 ^ n

private lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private lemma radius_succ (n : ℕ) : radius (n + 1) = 2 * radius n := by simp [radius, pow_succ, mul_comm]

private lemma inv_radius_tendsto : Tendsto (fun n => (radius n)⁻¹) atTop (𝓝 0) := by
  change Tendsto (fun n => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0)
  simp_rw [← inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (by norm_num)

private abbrev Layer (w : X) (n : ℕ) : Type u := ↥(slice w (radius n))

local instance layerCompact (w : X) (n : ℕ) : CompactSpace (Layer w n) :=
  isCompact_iff_compactSpace.mp (compact_slice w (radius n))

private def layerInc (w : X) (n : ℕ) : C(Layer w n, Layer w (n + 1)) :=
  ⟨fun f => ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans (by
    rw [radius_succ]; linarith [radius_pos n])⟩, continuous_subtype_val.subtype_mk _⟩

omit [IsOrderedAddMonoid X] [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma layerInc_injective (w : X) (n : ℕ) : Function.Injective (layerInc w n) :=
  fun _ _ h => Subtype.ext (congrArg (fun c : Layer w (n + 1) => c.1) h)

private def layerOld (w : X) : ∀ n, Set (Layer w n)
  | 0 => ∅
  | n + 1 => range (layerInc w n)

omit [IsOrderedAddMonoid X] [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma layerOld_closed (w : X) (n : ℕ) : IsClosed (layerOld w n) := by
  cases n with
  | zero => exact isClosed_empty
  | succ n => exact (isCompact_range (layerInc w n).continuous).isClosed

private def layerExt (e : Dual X ≃L[ℝ] L1) (w : X) (n : ℕ) : C(Layer w n, ℝ) →L[ℝ] C(Layer w (n + 1), ℝ) :=
  have := countable_slice e w (radius (n + 1))
  (extension_of_closed_inclusion (layerInc w n) (layerInc_injective w n)).choose

private lemma layerExt_spec (e : Dual X ≃L[ℝ] L1) (w : X) (n : ℕ) :
    (∀ f, ‖layerExt e w n f‖ ≤ ‖f‖) ∧ ∀ f a, layerExt e w n f (layerInc w n a) = f a :=
  have := countable_slice e w (radius (n + 1))
  (extension_of_closed_inclusion (layerInc w n) (layerInc_injective w n)).choose_spec

private def layerEval (w : X) (n : ℕ) : X →L[ℝ] C(Layer w n, ℝ) := by
  let E : X →ₗ[ℝ] C(Layer w n, ℝ) :=
    { toFun := fun x => ⟨fun f => f.1 x, (WeakDual.eval_continuous x).comp continuous_subtype_val⟩
      map_add' := by intro x y; ext f; exact map_add f.1 x y
      map_smul' := by intro r x; ext f; exact map_smul f.1 r x }
  exact E.mkContinuous (radius n) fun x =>
    (ContinuousMap.norm_le _ (mul_nonneg (radius_pos n).le (norm_nonneg x))).mpr fun f =>
    (WeakDual.toStrongDual f.1).le_opNorm x |>.trans
      (mul_le_mul_of_nonneg_right f.2.2.2 (norm_nonneg x))

omit [IsOrderedAddMonoid X] [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma layerEval_apply (w : X) (n : ℕ) (x : X) (f : Layer w n) :
    layerEval w n x f = f.1 x := rfl

omit [IsOrderedAddMonoid X] [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma layerEval_bound (w : X) (n : ℕ) (x : X) : ‖layerEval w n x‖ ≤ radius n * ‖x‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg (radius_pos n).le (norm_nonneg x))).mpr fun f =>
    (WeakDual.toStrongDual f.1).le_opNorm x |>.trans
      (mul_le_mul_of_nonneg_right f.2.2.2 (norm_nonneg x))

private lemma layerEval_ideal (w : X) {x : X} {r : ℝ} (hr : 0 ≤ r) (hx : |x| ≤ r • w) (n : ℕ) :
    ‖layerEval w n x‖ ≤ r := by
  apply (ContinuousMap.norm_le _ hr).mpr
  intro f
  have h := dual_mono (hom_nonneg f.2.1) hx
  change ‖f.1 x‖ ≤ r
  change f.1 |x| ≤ f.1 (r • w) at h
  rw [map_smul, smul_eq_mul, f.2.2.1, mul_one] at h
  rw [Real.norm_eq_abs]
  change |(WeakDual.toStrongDual f.1) x| ≤ r
  rw [← f.2.1 x]
  exact h

private def layerDelta (e : Dual X ≃L[ℝ] L1) (w : X) : ∀ n, X →L[ℝ] C(Layer w n, ℝ)
  | 0 => layerEval w 0
  | n+1 => layerEval w (n+1) - (layerExt e w n).comp (layerEval w n)

private def layerScaled (e : Dual X ≃L[ℝ] L1) (w : X) (n : ℕ) : X →L[ℝ] C(Layer w n, ℝ) :=
  (radius n)⁻¹ • layerDelta e w n

private lemma layerDelta_bound (e : Dual X ≃L[ℝ] L1) (w : X) (x : X) (n : ℕ) :
    ‖layerDelta e w n x‖ ≤ 2 * radius n * ‖x‖ := by
  cases n with
  | zero =>
    exact (layerEval_bound w 0 x).trans (by nlinarith [radius_pos 0, norm_nonneg x])
  | succ n =>
    change ‖layerEval w (n + 1) x - layerExt e w n (layerEval w n x)‖ ≤ _
    have he := (layerExt_spec e w n).1 (layerEval w n x)
    have h₁ := layerEval_bound w (n + 1) x
    have h₂ := layerEval_bound w n x
    calc
      _ ≤ ‖layerEval w (n+1) x‖ + ‖layerExt e w n (layerEval w n x)‖ := norm_sub_le _ _
      _ ≤ radius (n+1) * ‖x‖ + radius n * ‖x‖ := add_le_add h₁ (he.trans h₂)
      _ ≤ _ := by rw [radius_succ]; nlinarith [radius_pos n, norm_nonneg x]

private lemma layerScaled_bound (e : Dual X ≃L[ℝ] L1) (w : X) (x : X) (n : ℕ) :
    ‖layerScaled e w n x‖ ≤ 2 * ‖x‖ := by
  change ‖(radius n)⁻¹ • layerDelta e w n x‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (radius_pos n).le)]
  calc
    _ ≤ (radius n)⁻¹ * (2 * radius n * ‖x‖) := mul_le_mul_of_nonneg_left
      (layerDelta_bound e w x n) (inv_nonneg.mpr (radius_pos n).le)
    _ = _ := by rw [← mul_assoc, mul_left_comm, inv_mul_cancel₀ (radius_pos n).ne', mul_one]

private lemma layerScaled_vanish (e : Dual X ≃L[ℝ] L1) (w : X) (hd : Dense (principalIdeal w : Set X)) (x : X) :
    Tendsto (fun n => ‖layerScaled e w n x‖) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨y, hy, hx⟩ := Metric.mem_closure_iff.mp (hd x) (ε / 4) (by positivity)
  obtain ⟨r, hr, hy⟩ := hy
  have hdist : ‖x - y‖ < ε / 4 := by simpa [dist_eq_norm, dist_comm x y] using hx
  have hyB (n : ℕ) : ‖layerDelta e w n y‖ ≤ 2 * r := by
    cases n with
    | zero => exact (layerEval_ideal w hr hy 0).trans (by linarith)
    | succ n =>
      change ‖layerEval w (n+1) y - layerExt e w n (layerEval w n y)‖ ≤ _
      exact (norm_sub_le _ _).trans (by linarith [layerEval_ideal w hr hy (n+1),
        ((layerExt_spec e w n).1 (layerEval w n y)).trans (layerEval_ideal w hr hy n)])
  have hyB' (n : ℕ) : ‖layerScaled e w n y‖ ≤ (radius n)⁻¹ * (2 * r) := by
    change ‖(radius n)⁻¹ • layerDelta e w n y‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (radius_pos n).le)]
    exact mul_le_mul_of_nonneg_left (hyB n) (inv_nonneg.mpr (radius_pos n).le)
  have hlim : Tendsto (fun n => (radius n)⁻¹ * (2 * r)) atTop (𝓝 0) := by
    simpa only [zero_mul] using inv_radius_tendsto.mul_const (2 * r)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have ht := norm_add_le (layerScaled e w n (x - y)) (layerScaled e w n y)
  rw [← map_add, sub_add_cancel] at ht
  have hn' := (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hN n hn)
  linarith [layerScaled_bound e w (x-y) n, (hyB' n).trans_lt hn']

private lemma layerScaled_old (e : Dual X ≃L[ℝ] L1) (w : X) (x : X) (n : ℕ) (a : Layer w n)
    (ha : a ∈ layerOld w n) : layerScaled e w n x a = 0 := by
  cases n with
  | zero => exact (notMem_empty a ha).elim
  | succ n =>
    obtain ⟨b, rfl⟩ := ha
    change (radius (n + 1))⁻¹ * (layerEval w (n + 1) x (layerInc w n b) -
      layerExt e w n (layerEval w n x) (layerInc w n b)) = 0
    rw [(layerExt_spec e w n).2]
    change (radius (n + 1))⁻¹ * (b.1 x - b.1 x) = 0
    rw [sub_self, mul_zero]

private def layerTransform (e : Dual X ≃L[ℝ] L1) (w : X) (hd : Dense (principalIdeal w : Set X)) :
    X →L[ℝ] familyVanishing (layerOld w) := by
  let T (x : X) : C(FamilyCompact (Layer w), ℝ) :=
    familyAssemble (fun n => layerScaled e w n x) (layerScaled_vanish e w hd x)
  let L : X →ₗ[ℝ] familyVanishing (layerOld w) :=
    { toFun := fun x => ⟨T x, rfl, layerScaled_old e w x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        ext p
        cases p using OnePoint.rec with
        | infty => simp [T, familyAssemble_infty]
        | coe p =>
          rcases p with ⟨n,a⟩
          change layerScaled e w n (x + y) a = layerScaled e w n x a + layerScaled e w n y a
          rw [map_add, ContinuousMap.add_apply]
      map_smul' := by
        intro r x
        apply Subtype.ext
        ext p
        cases p using OnePoint.rec with
        | infty => simp [T, familyAssemble_infty]
        | coe p =>
          rcases p with ⟨n,a⟩
          change layerScaled e w n (r • x) a = r • layerScaled e w n x a
          rw [map_smul, ContinuousMap.smul_apply] }
  exact L.mkContinuous 2 fun x => (ContinuousMap.norm_le _ (by positivity)).mpr fun p => by
    cases p using OnePoint.rec with
    | infty => change ‖(0 : ℝ)‖ ≤ _; simp
    | coe p =>
      rcases p with ⟨n,a⟩
      exact ((layerScaled e w n x).norm_coe_le_norm a).trans (layerScaled_bound e w x n)

private lemma layerEval_transform_bound (e : Dual X ≃L[ℝ] L1) (w : X) (hd : Dense (principalIdeal w : Set X))
    (x : X) (n : ℕ) : ‖layerEval w n x‖ ≤ 2 * radius n * ‖layerTransform e w hd x‖ := by
  let T := layerTransform e w hd x
  have hh (n : ℕ) : ‖layerDelta e w n x‖ ≤ radius n * ‖T‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (radius_pos n).le (norm_nonneg T))).mpr
    intro a
    have hv := T.1.norm_coe_le_norm (familyPoint n a)
    change ‖(radius n)⁻¹ • layerDelta e w n x a‖ ≤ ‖T‖ at hv
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (radius_pos n).le)] at hv
    exact (inv_mul_le_iff₀ (radius_pos n)).mp hv
  induction n with
  | zero => exact (hh 0).trans (by nlinarith [radius_pos 0, norm_nonneg T])
  | succ n ih =>
    have H := norm_add_le (layerDelta e w (n + 1) x) (layerExt e w n (layerEval w n x))
    change ‖layerEval w (n + 1) x - layerExt e w n (layerEval w n x) +
      layerExt e w n (layerEval w n x)‖ ≤ _ at H
    rw [sub_add_cancel] at H
    change ‖layerEval w n x‖ ≤ 2 * radius n * ‖T‖ at ih
    change ‖layerEval w (n+1) x‖ ≤ 2 * radius (n+1) * ‖T‖
    have h₁ := hh (n+1)
    have h₂ := ((layerExt_spec e w n).1 (layerEval w n x)).trans ih
    refine H.trans ((add_le_add h₁ h₂).trans ?_)
    rw [radius_succ]
    ring_nf
    rfl

private lemma layerTransform_lower (e : Dual X ≃L[ℝ] L1) (w : X) (hw : 0 ≤ w)
    (hd : Dense (principalIdeal w : Set X)) (x : X) :
    ‖x‖ ≤ ((1 + jointConstant e) * (4 + 2 * ‖w‖)) * ‖layerTransform e w hd x‖ := by
  have hC : 0 ≤ 1 + jointConstant e := by linarith [jointConstant_nonneg e]
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨f, hf⟩ := exists_norming_hom e x hx
  have hf₀ : (f.1 : Dual X) ≠ 0 := by intro h; simpa [h] using f.2.2
  let r := f.1 w
  have hr : 0 < r := principal_ideal_eval_pos hw hd (hom_nonneg f.2.1) hf₀
  let g : Dual X := r⁻¹ • f.1
  have hgp : PreservesAbs g := preservesAbs_smul f.2.1 (inv_nonneg.mpr hr.le)
  have hgw : g w = 1 := by
    change r⁻¹ * r = 1
    exact inv_mul_cancel₀ hr.ne'
  have hgn : ‖g‖ = r⁻¹ := by
    change ‖r⁻¹ • f.1‖ = _
    rw [norm_smul, f.2.2, mul_one, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
  have hrel : ‖f.1 x‖ = r * ‖g x‖ := by
    have H : f.1 = r • g := by simp [g, smul_smul, hr.ne']
    conv_lhs => rw [H]
    rw [smul_apply, norm_smul, Real.norm_eq_abs r, abs_of_pos hr]
  have hExists : ∃ n : ℕ, ‖g‖ ≤ radius n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖g‖ (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  let n := Nat.find hExists
  have hn : ‖g‖ ≤ radius n := Nat.find_spec hExists
  let a : Layer w n := ⟨StrongDual.toWeakDual g, hgp, hgw, hn⟩
  let M := ‖layerTransform e w hd x‖
  have hM : 0 ≤ M := norm_nonneg _
  have hnorm : ‖g x‖ ≤ 2 * radius n * M :=
    ((layerEval w n x).norm_coe_le_norm a).trans (layerEval_transform_bound e w hd x n)
  have hnorm' : ‖f.1 x‖ ≤ (4 + 2 * ‖w‖) * M := by
    rcases Nat.eq_zero_or_pos n with hz | hnpos
    · have hsmall : ‖g x‖ ≤ 2 * M := by
        have hrz : radius n = 1 := by rw [hz]; rfl
        simpa only [hrz, mul_one] using hnorm
      have hrw : r ≤ ‖w‖ := by
        have ht := f.1.le_opNorm w
        rw [f.2.2, one_mul] at ht
        exact (le_abs_self _).trans ht
      rw [hrel]
      exact (mul_le_mul hrw hsmall (by positivity) (norm_nonneg w)).trans (by nlinarith)
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
      have hlt : radius k < ‖g‖ := lt_of_not_ge (Nat.find_min hExists (by omega : k < n))
      have hrf : r * radius k ≤ 1 := by
        rw [hgn] at hlt
        simpa [hr.ne'] using mul_le_mul_of_nonneg_left hlt.le hr.le
      rw [hrel]
      have hle := mul_le_mul_of_nonneg_left hnorm hr.le
      rw [hk, radius_succ] at hle
      have hmul := mul_le_mul_of_nonneg_right hrf (show 0 ≤ 4 * M by positivity)
      nlinarith [mul_nonneg (norm_nonneg w) hM]
  exact hf.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnorm' hC)

omit [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma hom_apply_inf {f : Dual X} (h : PreservesAbs f) (x y : X) :
    f (x ⊓ y) = f x ⊓ f y := by
  rw [inf_eq_half_smul_add_sub_abs_sub' (𝕜 := ℝ) x y, inf_eq_half_smul_add_sub_abs_sub' (𝕜 := ℝ) (f x) (f y), map_smul,
      map_sub, map_add, h, map_sub]
omit [HasSolidNorm X] [PosSMulMono ℝ X] in
private lemma hom_apply_sup {f : Dual X} (h : PreservesAbs f) (x y : X) :
    f (x ⊔ y) = f x ⊔ f y := by
  have he := congrArg (fun z : X => f z) (inf_add_sup x y)
  rw [map_add, map_add, hom_apply_inf h] at he
  linarith [inf_add_sup (f x) (f y)]

private lemma layerEval_dense (w : X) (n : ℕ) : DenseRange (layerEval w n) := by
  let R : Set C(Layer w n, ℝ) := range (layerEval w n)
  have hclosure : closure R = ⊤ := by
    apply ContinuousMap.sublattice_closure_eq_top
    · exact ⟨_, mem_range_self 0⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      refine ⟨x ⊓ y, ?_⟩
      ext f
      exact hom_apply_inf f.2.1 x y
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      refine ⟨x ⊔ y, ?_⟩
      ext f
      exact hom_apply_sup f.2.1 x y
    · intro F a b
      by_cases hab : a = b
      · subst b
        refine ⟨layerEval w n (F a • w), mem_range_self _, ?_, ?_⟩ <;>
          change a.1 (F a • w) = F a <;>
          rw [map_smul, smul_eq_mul, a.2.2.1, mul_one]
      · have hne : ∃ z, a.1 z ≠ b.1 z := by
          by_contra! h
          apply hab
          apply Subtype.ext
          apply WeakDual.toStrongDual.injective
          ext x
          exact h x
        obtain ⟨z, hz⟩ := hne
        let c := (F a - F b) / (a.1 z - b.1 z)
        let d := F a - c * a.1 z
        have hcd : c * (a.1 z - b.1 z) = F a - F b := div_mul_cancel₀ _ (sub_ne_zero.mpr hz)
        refine ⟨layerEval w n (c • z + d • w), mem_range_self _, ?_, ?_⟩
        · change a.1 (c • z + d • w) = F a
          simp only [map_add, map_smul, smul_eq_mul, a.2.2.1, mul_one, d]
          ring
        · change b.1 (c • z + d • w) = F b
          simp only [map_add, map_smul, smul_eq_mul, b.2.2.1, mul_one, d]
          linarith [mul_sub c (a.1 z) (b.1 z)]
  exact dense_iff_closure_eq.mpr hclosure

private def reconstructLayers (e : Dual X ≃L[ℝ] L1) (w : X)
    (d : ∀ n, C(Layer w n, ℝ)) : ∀ n, C(Layer w n, ℝ)
  | 0 => d 0
  | n + 1 => layerExt e w n (reconstructLayers e w d n) + d (n + 1)

private lemma reconstructLayers_succ (e : Dual X ≃L[ℝ] L1) (w : X)
    (d : ∀ n, C(Layer w n, ℝ)) (n : ℕ) :
    reconstructLayers e w d (n + 1) = layerExt e w n (reconstructLayers e w d n) + d (n + 1) := rfl

private lemma reconstructLayers_bound (e : Dual X ≃L[ℝ] L1) (w : X)
    (d : ∀ n, C(Layer w n, ℝ)) (n : ℕ) :
    ‖reconstructLayers e w d n‖ ≤ ∑ j ∈ Finset.range (n + 1), ‖d j‖ := by
  induction n with
  | zero => simp [reconstructLayers]
  | succ n ih =>
    rw [reconstructLayers_succ, Finset.sum_range_succ]
    exact (norm_add_le _ _).trans (add_le_add (((layerExt_spec e w n).1 _).trans ih) le_rfl)

private lemma clip_error {a b B δ : ℝ} (hb : |b| ≤ B) (h : |a - b| < δ) :
    |min (max a (-B)) B - b| ≤ δ := by
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  obtain ⟨ha₁, ha₂⟩ := abs_lt.mp h
  have hd : 0 < δ := (abs_nonneg _).trans_lt h
  rw [abs_le]
  constructor
  · have h₁ : b - δ ≤ max a (-B) :=
      (show b - δ ≤ a by linarith only [ha₁]).trans (le_max_left _ _)
    have h₂ : b - δ ≤ B := by linarith only [hb₂, hd]
    linarith only [le_min h₁ h₂]
  · have H : max a (-B) ≤ b + δ :=
      max_le (by linarith only [ha₂]) (by linarith only [hb₁, hd])
    linarith only [(min_le_left (max a (-B)) B).trans H]

set_option maxHeartbeats 2000000 in
private lemma layerTransform_approx (e : Dual X ≃L[ℝ] L1) (w : X) (hw : 0 ≤ w)
    (hd : Dense (principalIdeal w : Set X)) (f : familyVanishing (layerOld w))
    {ε : ℝ} (hε : 0 < ε) : ∃ x, dist (layerTransform e w hd x) f < ε := by
  classical
  let F (n : ℕ) := familyRestrict f.1 n
  have hF : Tendsto (fun n => ‖F n‖) atTop (𝓝 0) := familyRestrict_vanish f.1 f.2.1
  let δ := ε / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hF δ hδ
  have htail (n : ℕ) (hn : N ≤ n) : ‖F n‖ ≤ δ := by simpa using (hN n hn).le
  let d (n : ℕ) : C(Layer w n, ℝ) := if n < N then radius n • F n else 0
  let v := reconstructLayers e w d
  have hvs (n : ℕ) : v (n + 1) = layerExt e w n (v n) + d (n + 1) :=
    reconstructLayers_succ e w d n
  have hv (n : ℕ) (a : Layer w n) : v (n + 1) (layerInc w n a) = v n a := by
    rw [hvs, ContinuousMap.add_apply, (layerExt_spec e w n).2]
    have he : F (n+1) (layerInc w n a) = 0 := f.2.2 _ _ ⟨a, rfl⟩
    by_cases hn : n + 1 < N <;> simp [d, hn, he]
  let B := ∑ j ∈ Finset.range N, ‖d j‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hvB (n : ℕ) : ‖v n‖ ≤ B := (reconstructLayers_bound e w d n).trans (by
    rcases le_total (n+1) N with h | h
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => norm_nonneg _
    · apply le_of_eq
      symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro j _ hj
      simp [d, show ¬ j < N from fun hn => hj (Finset.mem_range.mpr hn)])
  have hlim : Tendsto (fun n => (radius n)⁻¹ * (2 * B)) atTop (𝓝 0) := by
    simpa only [zero_mul] using inv_radius_tendsto.mul_const (2 * B)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  let M := max N M₀
  have hMtail (n : ℕ) (hn : M < n) : (radius n)⁻¹ * (2 * B) ≤ δ := by
    have H := hM₀ n ((le_max_right N M₀).trans (le_of_lt hn))
    exact (le_abs_self _).trans (by simpa only [Real.dist_eq, sub_zero] using H.le)
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := Metric.mem_closure_iff.mp (layerEval_dense w M (v M)) δ hδ
  let x := (x₀ ⊔ -(B • w)) ⊓ (B • w)
  have hwB : 0 ≤ B • w := smul_nonneg hB hw
  have hxlow : -(B • w) ≤ x := le_inf le_sup_right (neg_le_self hwB)
  have hxhigh : x ≤ B • w := inf_le_right
  have hx : |x| ≤ B • w := abs_le'.mpr ⟨hxhigh, by simpa using neg_le_neg hxlow⟩
  have he (m : ℕ) (a : Layer w m) : layerEval w m x a = min (max (a.1 x₀) (-B)) B := by
    change WeakDual.toStrongDual a.1 ((x₀ ⊔ -(B • w)) ⊓ (B • w)) = _
    have ha : WeakDual.toStrongDual a.1 w = 1 := a.2.2.1
    rw [hom_apply_inf a.2.1, hom_apply_sup a.2.1]
    simp only [map_neg, map_smul, smul_eq_mul, ha, mul_one]
    rfl
  have hcloseM : ‖layerEval w M x - v M‖ ≤ δ := by
    apply (ContinuousMap.norm_le _ hδ.le).mpr
    intro a
    have hb : |v M a| ≤ B := ((v M).norm_coe_le_norm a).trans (hvB M)
    have hc : dist (layerEval w M x₀ a) (v M a) < δ :=
      (ContinuousMap.dist_lt_iff hδ).mp (by rwa [dist_comm]) a
    rw [Real.dist_eq, layerEval_apply] at hc
    change |layerEval w M x a - v M a| ≤ δ
    rw [he]
    exact clip_error hb hc
  have hcarry (m : ℕ) : ‖layerEval w m x - v m‖ ≤ δ →
      ∀ n ≤ m, ‖layerEval w n x - v n‖ ≤ δ := by
    induction m with
    | zero =>
      intro H n hn
      obtain rfl := Nat.eq_zero_of_le_zero hn
      exact H
    | succ m ih =>
      intro H n hn
      rcases eq_or_lt_of_le hn with rfl | hn
      · exact H
      · refine ih ?_ n (Nat.le_of_lt_succ hn)
        apply (ContinuousMap.norm_le _ hδ.le).mpr
        intro a
        have H' := (ContinuousMap.norm_le _ hδ.le).mp H (layerInc w m a)
        change ‖a.1 x - v (m + 1) (layerInc w m a)‖ ≤ δ at H'
        simpa only [ContinuousMap.sub_apply, layerEval_apply, hv] using H'
  have hclose (n : ℕ) (hn : n ≤ M) := hcarry M hcloseM n hn
  have hdifference (n : ℕ) (hn : n ≤ M) : ‖layerDelta e w n x - d n‖ ≤ 2 * δ := by
    cases n with
    | zero => exact (hclose 0 hn).trans (by linarith only [hδ])
    | succ k =>
      have heq : layerDelta e w (k+1) x - d (k+1) =
          (layerEval w (k+1) x - v (k+1)) - layerExt e w k (layerEval w k x - v k) := by
        change layerEval w (k + 1) x - layerExt e w k (layerEval w k x) - d (k + 1) =
          (layerEval w (k + 1) x - v (k + 1)) - layerExt e w k (layerEval w k x - v k)
        rw [hvs, map_sub]
        abel
      rw [heq]
      exact (norm_sub_le _ _).trans (by
        have h₁ := hclose (k+1) hn
        have h₂ := ((layerExt_spec e w k).1 _).trans (hclose k ((Nat.le_succ k).trans hn))
        linarith only [h₁, h₂])
  have hlater (n : ℕ) : ‖layerDelta e w n x‖ ≤ 2 * B := by
    cases n with
    | zero => exact (layerEval_ideal w hB hx 0).trans (by linarith only [hB])
    | succ k =>
      change ‖layerEval w (k+1) x - layerExt e w k (layerEval w k x)‖ ≤ _
      exact (norm_sub_le _ _).trans (by linarith only [layerEval_ideal w hB hx (k+1),
        ((layerExt_spec e w k).1 _).trans (layerEval_ideal w hB hx k)])
  have hscale (n : ℕ) (vn : C(Layer w n, ℝ)) :
      ‖(radius n)⁻¹ • vn‖ = (radius n)⁻¹ * ‖vn‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (radius_pos n).le)]
  have hcomponents (n : ℕ) : ‖layerScaled e w n x - F n‖ ≤ 3 * δ := by
    by_cases hn : n ≤ M
    · have hr : (radius n)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (radius_pos n)]
        exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hh : ‖layerScaled e w n x - (radius n)⁻¹ • d n‖ ≤ 2 * δ := by
        change ‖(radius n)⁻¹ • layerDelta e w n x - (radius n)⁻¹ • d n‖ ≤ _
        rw [← smul_sub, hscale]
        exact mul_le_of_le_one_left (norm_nonneg _) hr |>.trans (hdifference n hn)
      have he : ‖(radius n)⁻¹ • d n - F n‖ ≤ δ := by
        by_cases hk : n < N
        · simp [d, hk, smul_smul, (radius_pos n).ne', hδ.le]
        · simpa [d, hk] using htail n (Nat.le_of_not_gt hk)
      have ht := norm_add_le (layerScaled e w n x - (radius n)⁻¹ • d n) ((radius n)⁻¹ • d n - F n)
      rw [sub_add_sub_cancel] at ht
      linarith only [ht, hh, he]
    · have hh : ‖layerScaled e w n x‖ ≤ δ := by
        change ‖(radius n)⁻¹ • layerDelta e w n x‖ ≤ _
        rw [hscale]
        exact (mul_le_mul_of_nonneg_left (hlater n) (inv_nonneg.mpr (radius_pos n).le)).trans
          (hMtail n (Nat.lt_of_not_ge hn))
      exact (norm_sub_le _ _).trans (by linarith only [hh, hδ, htail n ((le_max_left _ _).trans (le_of_lt (Nat.lt_of_not_ge hn)))])
  refine ⟨x, lt_of_le_of_lt ?_ (show 3 * δ < ε by dsimp [δ]; linarith only [hε])⟩
  change dist (layerTransform e w hd x).1 f.1 ≤ _
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro p
  cases p using OnePoint.rec with
  | infty => rw [show (layerTransform e w hd x).1 (∞ : FamilyCompact (Layer w)) = 0 from (layerTransform e w hd x).2.1,
      f.2.1, dist_self]; positivity
  | coe p =>
    rcases p with ⟨n,a⟩
    change dist (layerScaled e w n x a) (F n a) ≤ _
    rw [dist_eq_norm]
    exact ((layerScaled e w n x - F n).norm_coe_le_norm a).trans (hcomponents n)

private lemma layerTransform_equiv [CompleteSpace X] (e : Dual X ≃L[ℝ] L1) (w : X) (hw : 0 ≤ w)
    (hd : Dense (principalIdeal w : Set X)) : Nonempty (X ≃L[ℝ] familyVanishing (layerOld w)) := by
  let T := layerTransform e w hd
  let c : NNReal := ⟨(1 + jointConstant e) * (4 + 2 * ‖w‖), by
    exact mul_nonneg (by linarith [jointConstant_nonneg e]) (by positivity)⟩
  have hb : ∀ x, ‖x‖ ≤ (c : ℝ) * ‖T x‖ := layerTransform_lower e w hw hd
  have ha : AntilipschitzWith c T := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    have H := hb (x - y)
    rw [map_sub] at H
    change ‖x - y‖ ≤ (c : ℝ) * ‖(T x).1 - (T y).1‖ at H
    change dist x y ≤ (c : ℝ) * dist (T x).1 (T y).1
    rwa [dist_eq_norm, dist_eq_norm]
  have hc := ha.isClosed_range T.uniformContinuous
  have hdense : DenseRange T := by
    intro f
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨x, hx⟩ := layerTransform_approx e w hw hd f hε
    exact ⟨T x, mem_range_self x, by simpa [dist_comm] using hx⟩
  have hs : Function.Surjective T := by
    intro f
    simpa only [hc.closure_eq, mem_range] using hdense f
  let E := LinearEquiv.ofBijective T.toLinearMap ⟨ha.injective, hs⟩
  have h_inv : LipschitzWith c E.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have H := ha.le_mul_dist (E.symm a) (E.symm b)
    change dist (E.symm a) (E.symm b) ≤ (c : ℝ) * dist (E (E.symm a)) (E (E.symm b)) at H
    simpa only [E.apply_symm_apply] using H
  exact ⟨{ E with continuous_toFun := T.continuous, continuous_invFun := h_inv.continuous }⟩

end SliceRepresentation

private lemma representation [CompleteSpace X] (e : Dual X ≃L[ℝ] L1) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K),
      Countable K ∧ Nonempty (X ≃L[ℝ] C(K, ℝ)) := by
  obtain ⟨w, hw, hd⟩ := exists_dense_principal_ideal e
  obtain ⟨T⟩ := layerTransform_equiv e w hw hd
  have : ∀ n, Countable (Layer w n) := fun n => countable_slice e w (radius n)
  have : ∀ n, CompactSpace (Layer w n) := fun n => layerCompact w n
  obtain ⟨K, t, hc, ht, hct, ⟨G⟩⟩ := familyVanishing_representation (layerOld w) (layerOld_closed w)
  obtain ⟨S, tS, cS, hS, hSc, ⟨F⟩⟩ := small_continuous_map K
  exact ⟨S, tS, cS, hS, hSc, ⟨T.trans (G.trans F)⟩⟩

end DualOrder

end

end OMA.Mo100494


theorem OMA.solution : type_of% @OMA.S_mo_100494.main := by
  intro X _ _ _ _ _ _ _ h
  obtain ⟨e⟩ := h
  exact OMA.Mo100494.representation e
