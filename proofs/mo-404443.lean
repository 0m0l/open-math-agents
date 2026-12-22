import OMAStatements.S_mo_404443
import Mathlib

open OMA.S_mo_404443 Asymptotics Filter Topology MvPolynomial

namespace OMA.Aux404443

abbrev V := Fin 2 → ℂ

def IsJet (d : ℕ) (f : V → ℂ) (P : MvPolynomial (Fin 2) ℂ) : Prop :=
  (fun z => f z - eval z P) =O[𝓝 0] (fun z => ‖z‖ ^ (d + 1))

inductive Shape : Type
  | coord (i : Fin 2)
  | const
  | add (a b : Shape)
  | mul (a b : Shape)
  | comp (a : Shape)
  | integ (i : Fin 2) (a : Shape)

def Shape.enc : Shape → ℕ
  | .coord i => Nat.pair 0 i
  | .const => Nat.pair 1 0
  | .add a b => Nat.pair 2 (Nat.pair a.enc b.enc)
  | .mul a b => Nat.pair 3 (Nat.pair a.enc b.enc)
  | .comp a => Nat.pair 4 a.enc
  | .integ i a => Nat.pair 5 (Nat.pair i a.enc)

lemma Shape.enc_injective : Function.Injective Shape.enc := by
  intro a
  induction a with
  | coord i =>
    intro b h; cases b with
    | coord j => simp only [Shape.enc, Nat.pair_eq_pair] at h; exact congrArg _ (Fin.ext h.2)
    | _ => simp [Shape.enc] at h
  | const => intro b h; cases b <;> simp_all [Shape.enc]
  | add a1 a2 ih1 ih2 =>
    intro b h; cases b with
    | add b1 b2 => simp only [Shape.enc, Nat.pair_eq_pair] at h; rw [ih1 h.2.1, ih2 h.2.2]
    | _ => simp [Shape.enc] at h
  | mul a1 a2 ih1 ih2 =>
    intro b h; cases b with
    | mul b1 b2 => simp only [Shape.enc, Nat.pair_eq_pair] at h; rw [ih1 h.2.1, ih2 h.2.2]
    | _ => simp [Shape.enc] at h
  | comp a1 ih1 =>
    intro b h; cases b with
    | comp b1 => simp only [Shape.enc, Nat.pair_eq_pair] at h; rw [ih1 h.2]
    | _ => simp [Shape.enc] at h
  | integ i a1 ih1 =>
    intro b h; cases b with
    | integ j b1 =>
      simp only [Shape.enc, Nat.pair_eq_pair] at h; rw [ih1 h.2.2, Fin.ext h.2.1]
    | _ => simp [Shape.enc] at h

instance : Countable Shape := Shape.enc_injective.countable

lemma isJet_add {d : ℕ} {f g : V → ℂ} {P Q} (hf : IsJet d f P) (hg : IsJet d g Q) :
    IsJet d (fun z => f z + g z) (P + Q) := by
  unfold IsJet at *
  simpa [map_add, add_sub_add_comm] using hf.add hg

lemma isJet_mul {d : ℕ} {f g : V → ℂ} {P Q} (hf : IsJet d f P) (hg : IsJet d g Q)
    (hgc : ContinuousAt g 0) : IsJet d (fun z => f z * g z) (P * Q) := by
  unfold IsJet at *
  have h1 : (fun z => (f z - eval z P) * g z) =O[𝓝 0] (fun z => ‖z‖ ^ (d + 1) * 1) :=
    hf.mul (hgc.tendsto.isBigO_one ℝ)
  have hPc : ContinuousAt (fun z : V => eval z P) 0 := (MvPolynomial.continuous_eval (p := P)).continuousAt
  have h2 : (fun z => eval z P * (g z - eval z Q)) =O[𝓝 0] (fun z => 1 * ‖z‖ ^ (d + 1)) :=
    (hPc.tendsto.isBigO_one ℝ).mul hg
  simp only [mul_one, one_mul] at h1 h2
  have := h1.add h2
  refine this.congr_left ?_
  intro z; simp [map_mul]; ring

lemma isJet_X (d : ℕ) (i : Fin 2) : IsJet d (fun z => z i) (X i) := by
  unfold IsJet; simp only [eval_X, sub_self]; exact isBigO_zero _ _

lemma isJet_C (d : ℕ) (c : ℂ) : IsJet d (fun _ => c) (C c) := by
  unfold IsJet; simp only [eval_C, sub_self]; exact isBigO_zero _ _

lemma isJet_const_mul {d : ℕ} {f : V → ℂ} {P} (c : ℂ) (hf : IsJet d f P) :
    IsJet d (fun z => c * f z) (C c * P) := by
  unfold IsJet at *
  refine (hf.const_mul_left c).congr_left ?_
  intro z; simp [map_mul]; ring

lemma isJet_sub {d : ℕ} {f g : V → ℂ} {P Q} (hf : IsJet d f P) (hg : IsJet d g Q) :
    IsJet d (fun z => f z - g z) (P - Q) := by
  unfold IsJet at *
  refine (hf.sub hg).congr_left ?_
  intro z; simp [map_sub]; ring

lemma isJet_sum {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → V → ℂ} {P : ι → MvPolynomial (Fin 2) ℂ}
    (h : ∀ i ∈ s, IsJet d (f i) (P i)) :
    IsJet d (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, P i) := by
  unfold IsJet at *
  refine (IsBigO.sum h).congr_left ?_
  intro z; simp [map_sum, Finset.sum_sub_distrib]

lemma isJet_pow {d : ℕ} {f : V → ℂ} {P} (hf : IsJet d f P) (hfc : ContinuousAt f 0) (k : ℕ) :
    IsJet d (fun z => f z ^ k) (P ^ k) := by
  induction k with
  | zero => simpa using isJet_C d 1
  | succ k ih => simpa [pow_succ] using isJet_mul ih hf hfc

lemma isJet_eval_zero {d : ℕ} {f : V → ℂ} {P} (hf : IsJet d f P) : f 0 = constantCoeff P := by
  have h : (fun z => f z - eval z P) =O[𝓝 0] fun z => ‖z - 0‖ ^ (d + 1) := by
    simpa using (show (fun z => f z - eval z P) =O[𝓝 0] fun z => ‖z‖ ^ (d + 1) from hf)
  have := h.eq_zero_of_norm_pow (by omega)
  rw [← MvPolynomial.eval_zero]
  simpa [sub_eq_zero] using this

lemma eval_sub_const_isBigO (P : MvPolynomial (Fin 2) ℂ) :
    (fun z : V => eval z P - constantCoeff P) =O[𝓝 0] (fun z => ‖z‖) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C, constantCoeff_C, sub_self]; exact isBigO_zero _ _
  | add p q hp hq =>
    refine (hp.add hq).congr_left ?_
    intro z; simp; ring
  | mul_X p i hp =>
    have h1 : (fun z : V => eval z p) =O[𝓝 0] (fun _ => (1:ℝ)) :=
      (MvPolynomial.continuous_eval (p := p)).continuousAt.tendsto.isBigO_one ℝ
    have h2 : (fun z : V => z i) =O[𝓝 0] (fun z => ‖z‖) :=
      isBigO_of_le _ (fun z => by simpa using norm_le_pi_norm z i)
    refine (h1.mul h2).congr' ?_ ?_
    · exact Eventually.of_forall (fun z => by simp)
    · exact Eventually.of_forall (fun z => by simp)

lemma isJet_comp {d : ℕ} {f : V → ℂ} {P} (hf : IsJet d f P) (hfc : Continuous f)
    (g : ℂ → ℂ) (hg : Differentiable ℂ g) :
    ∃ b : Fin (d + 1) → ℂ, IsJet d (fun z => g (f z))
      (∑ k : Fin (d + 1), C (b k) * (P - C (constantCoeff P)) ^ (k : ℕ)) := by
  set w0 := constantCoeff P with hw0
  have hf0 : f 0 = w0 := isJet_eval_zero hf
  obtain ⟨p, hp⟩ := hg.analyticAt w0
  refine ⟨fun k => p.coeff k, ?_⟩
  have hT := hp.isBigO_sub_partialSum_pow (d + 1)
  have hu : Tendsto (fun z => f z - w0) (𝓝 0) (𝓝 0) := by
    have := ((hfc.sub (continuous_const (y := w0))).tendsto (0 : V))
    simp only [Pi.sub_apply, hf0, sub_self] at this
    exact this
  have h1 := hT.comp_tendsto hu
  -- ‖f z - w0‖ = O(‖z‖)
  have hlin : (fun z => f z - w0) =O[𝓝 0] (fun z => ‖z‖) := by
    have hA : (fun z => f z - eval z P) =O[𝓝 0] (fun z => ‖z‖) := by
      refine hf.trans ?_
      have : (fun z : V => ‖z‖ ^ (d + 1)) =O[𝓝 0] (fun z : V => ‖z‖ ^ 1) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [Metric.ball_mem_nhds (0 : V) zero_lt_one] with z hz
        simp only [Metric.mem_ball, dist_zero_right] at hz
        simp only [norm_pow, norm_norm, one_mul]
        exact pow_le_pow_of_le_one (norm_nonneg _) hz.le (by omega)
      simpa using this
    refine (hA.add (eval_sub_const_isBigO P)).congr_left ?_
    intro z; ring
  have h2 : (fun z => ‖f z - w0‖ ^ (d + 1)) =O[𝓝 0] (fun z => ‖z‖ ^ (d + 1)) := by
    have := hlin.norm_left.pow (d + 1)
    simpa using this
  have h3 := h1.trans h2
  -- jet of the partial sum
  have hJ : IsJet d (fun z => ∑ k : Fin (d + 1), p.coeff k * (f z - w0) ^ (k : ℕ))
      (∑ k : Fin (d + 1), C (p.coeff k) * (P - C w0) ^ (k : ℕ)) := by
    refine isJet_sum _ (fun k _ => isJet_const_mul _ (isJet_pow ?_ ?_ _))
    · exact isJet_sub hf (isJet_C d w0)
    · exact (hfc.sub continuous_const).continuousAt
  unfold IsJet at hJ ⊢
  refine (h3.add hJ).congr_left ?_
  intro z
  simp only [Function.comp_apply, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
  rw [← Fin.sum_univ_eq_sum_range (fun k => (f z - w0) ^ k * p.coeff k)]
  simp only [add_sub_cancel]
  rw [show ∑ k : Fin (d + 1), (f z - w0) ^ (k : ℕ) * p.coeff k =
    ∑ k : Fin (d + 1), p.coeff k * (f z - w0) ^ (k : ℕ) from
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)]
  ring

noncomputable def integOp (i : Fin 2) (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ P.support, monomial (m + Finsupp.single i 1) (P.coeff m / ((m i : ℂ) + 1))

lemma eval_monomial' (z : V) (m : Fin 2 →₀ ℕ) (a : ℂ) :
    eval z (monomial m a) = a * ∏ j, z j ^ m j := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]

lemma prod_update (z : V) (i : Fin 2) (t : ℂ) (m : Fin 2 →₀ ℕ) :
    ∏ j, (Function.update z i (t * z i) j) ^ m j = t ^ m i * ∏ j, z j ^ m j := by
  fin_cases i <;> simp [Fin.prod_univ_two, Function.update, mul_pow] <;> ring

lemma prod_add_single (z : V) (i : Fin 2) (m : Fin 2 →₀ ℕ) :
    ∏ j, z j ^ ((m + Finsupp.single i 1 : Fin 2 →₀ ℕ) j) = z i * ∏ j, z j ^ m j := by
  fin_cases i <;> simp [Fin.prod_univ_two, pow_succ] <;> ring

lemma integral_ofReal_pow (k : ℕ) : ∫ t in (0:ℝ)..1, ((t : ℂ)) ^ k = 1 / ((k : ℂ) + 1) := by
  have : ∫ t in (0:ℝ)..1, ((t : ℂ)) ^ k = ((∫ t in (0:ℝ)..1, t ^ k : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]; simp
  rw [this, integral_pow]; push_cast; simp

lemma eval_integOp (i : Fin 2) (P : MvPolynomial (Fin 2) ℂ) (z : V) :
    eval z (integOp i P) =
      z i * ∫ t in (0:ℝ)..1, eval (Function.update z i ((t : ℂ) * z i)) P := by
  have hP : ∀ w : V, eval w P = ∑ m ∈ P.support, P.coeff m * ∏ j, w j ^ m j := by
    intro w
    exact MvPolynomial.eval_eq' w P
  simp_rw [hP, prod_update]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [integOp, map_sum, eval_monomial', prod_add_single, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have : (fun t : ℝ => P.coeff m * ((t : ℂ) ^ m i * ∏ j, z j ^ m j)) =
        fun t : ℝ => (P.coeff m * ∏ j, z j ^ m j) * (t : ℂ) ^ m i := by
      funext t; ring
    rw [this, intervalIntegral.integral_const_mul, integral_ofReal_pow]
    field_simp
  · intro m _
    apply Continuous.intervalIntegrable
    fun_prop

lemma norm_update_le (z : V) (i : Fin 2) {t : ℝ} (ht : t ∈ Set.uIoc (0:ℝ) 1) :
    ‖Function.update z i ((t : ℂ) * z i)‖ ≤ ‖z‖ := by
  rw [Set.uIoc_of_le zero_le_one] at ht
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 (fun j => ?_)
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos ht.1]
    calc t * ‖z j‖ ≤ 1 * ‖z j‖ := by gcongr; exact ht.2
      _ ≤ ‖z‖ := by rw [one_mul]; exact norm_le_pi_norm z j
  · rw [Function.update_of_ne hj]; exact norm_le_pi_norm z j

lemma isJet_integ {d : ℕ} {f : V → ℂ} {P} (hf : IsJet d f P) (hfc : Continuous f) (i : Fin 2) :
    IsJet d (coordinatePrimitive i f) (integOp i P) := by
  unfold IsJet at *
  obtain ⟨c, hc, hcw⟩ := hf.exists_pos
  have hb := hcw.bound
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hb
  refine IsBigO.of_bound c ?_
  filter_upwards [Metric.ball_mem_nhds (0 : V) (lt_min hε zero_lt_one)] with z hz
  simp only [Metric.mem_ball, dist_zero_right, lt_min_iff] at hz
  have hcont : ∀ w : V, Continuous (fun t : ℝ => Function.update w i ((t : ℂ) * w i)) := by
    intro w; fun_prop
  rw [coordinatePrimitive, eval_integOp, ← mul_sub, ← intervalIntegral.integral_sub]
  rotate_left
  · exact (hfc.comp (hcont z)).intervalIntegrable _ _
  · exact ((MvPolynomial.continuous_eval (p := P)).comp (hcont z)).intervalIntegrable _ _
  rw [norm_mul]
  have hI : ‖∫ t in (0:ℝ)..1, (f (Function.update z i ((t : ℂ) * z i)) -
      eval (Function.update z i ((t : ℂ) * z i)) P)‖ ≤ c * ‖z‖ ^ (d + 1) * |1 - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have hn := norm_update_le z i ht
    have := hεb (y := Function.update z i ((t : ℂ) * z i))
      (by rw [dist_zero_right]; exact lt_of_le_of_lt hn hz.1)
    refine this.trans ?_
    simp only [norm_pow, norm_norm]
    gcongr
  simp only [sub_zero, abs_one, mul_one] at hI
  have hzi : ‖z i‖ ≤ 1 := (norm_le_pi_norm z i).trans hz.2.le
  simp only [norm_pow, norm_norm]
  calc ‖z i‖ * ‖_‖ ≤ 1 * (c * ‖z‖ ^ (d + 1)) := by
        gcongr
    _ = c * ‖z‖ ^ (d + 1) := one_mul _

lemma continuous_coordinatePrimitive {f : V → ℂ} (hf : Continuous f) (i : Fin 2) :
    Continuous (coordinatePrimitive i f) := by
  unfold coordinatePrimitive
  refine (continuous_apply i).mul ?_
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have : Continuous (fun p : V × ℝ => Function.update p.1 i ((p.2 : ℂ) * p.1 i)) := by
    fun_prop
  exact hf.comp this

lemma coeff_integOp (i : Fin 2) (P : MvPolynomial (Fin 2) ℂ) (n : Fin 2 →₀ ℕ) :
    coeff n (integOp i P) =
      if n i = 0 then 0 else coeff (n - Finsupp.single i 1) P / (n i : ℂ) := by
  classical
  simp only [integOp, coeff_sum, coeff_monomial]
  split_ifs with hn
  · refine Finset.sum_eq_zero (fun m _ => ?_)
    rw [if_neg]
    intro h; rw [← h] at hn; simp at hn
  · have hle : Finsupp.single i 1 ≤ n := by
      rw [Finsupp.single_le_iff]; omega
    have key : ∀ m : Fin 2 →₀ ℕ, m + Finsupp.single i 1 = n ↔ m = n - Finsupp.single i 1 := by
      intro m
      rw [eq_comm (a := m), tsub_eq_iff_eq_add_of_le hle, eq_comm]
    simp_rw [key]
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · congr 1
      have : ((n - Finsupp.single i 1 : Fin 2 →₀ ℕ) i) + 1 = n i := by
        rw [Finsupp.tsub_apply]; simp; omega
      rw [← this]; push_cast; ring
    · rw [MvPolynomial.notMem_support_iff.1 hmem]; simp

def np : Shape → ℕ → ℕ
  | .coord _, _ => 0
  | .const, _ => 1
  | .add a b, d => np a d + np b d
  | .mul a b, d => np a d + np b d
  | .comp a, d => np a d + (d + 1)
  | .integ _ a, d => np a d

noncomputable def Φ : (T : Shape) → (d : ℕ) → (Fin (np T d) → ℂ) → MvPolynomial (Fin 2) ℂ
  | .coord i, _, _ => X i
  | .const, _, x => C (x ⟨0, by simp [np]⟩)
  | .add a b, d, x => Φ a d (fun k => x (Fin.castAdd _ k)) + Φ b d (fun k => x (Fin.natAdd _ k))
  | .mul a b, d, x => Φ a d (fun k => x (Fin.castAdd _ k)) * Φ b d (fun k => x (Fin.natAdd _ k))
  | .comp a, d, x =>
      ∑ k : Fin (d + 1), C (x (Fin.natAdd _ k)) *
        (Φ a d (fun k => x (Fin.castAdd _ k)) -
          C (constantCoeff (Φ a d (fun k => x (Fin.castAdd _ k))))) ^ (k : ℕ)
  | .integ i a, d, x => integOp i (Φ a d x)

lemma reachable_realize {f : V → ℂ} (hf : Reachable 2 f) :
    Continuous f ∧ ∃ T : Shape, ∀ d, ∃ x, IsJet d f (Φ T d x) := by
  induction hf with
  | coordinate i =>
    exact ⟨continuous_apply i, .coord i, fun d => ⟨fun _ => 0, isJet_X d i⟩⟩
  | constant c =>
    exact ⟨continuous_const, .const, fun d => ⟨fun _ => c, isJet_C d c⟩⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨c1, T1, h1⟩ := ih1
    obtain ⟨c2, T2, h2⟩ := ih2
    refine ⟨c1.add c2, .add T1 T2, fun d => ?_⟩
    obtain ⟨x1, hx1⟩ := h1 d
    obtain ⟨x2, hx2⟩ := h2 d
    refine ⟨Fin.append x1 x2, ?_⟩
    simpa [Φ, Fin.append_left, Fin.append_right] using isJet_add hx1 hx2
  | mul _ _ ih1 ih2 =>
    obtain ⟨c1, T1, h1⟩ := ih1
    obtain ⟨c2, T2, h2⟩ := ih2
    refine ⟨c1.mul c2, .mul T1 T2, fun d => ?_⟩
    obtain ⟨x1, hx1⟩ := h1 d
    obtain ⟨x2, hx2⟩ := h2 d
    refine ⟨Fin.append x1 x2, ?_⟩
    simpa [Φ, Fin.append_left, Fin.append_right] using isJet_mul hx1 hx2 c2.continuousAt
  | compose g hg _ ih =>
    obtain ⟨c1, T1, h1⟩ := ih
    refine ⟨hg.continuous.comp c1, .comp T1, fun d => ?_⟩
    obtain ⟨x1, hx1⟩ := h1 d
    obtain ⟨b, hb⟩ := isJet_comp hx1 c1 g hg
    refine ⟨Fin.append x1 b, ?_⟩
    simpa [Φ, Fin.append_left, Fin.append_right] using hb
  | integrate i _ ih =>
    obtain ⟨c1, T1, h1⟩ := ih
    refine ⟨continuous_coordinatePrimitive c1 i, .integ i T1, fun d => ?_⟩
    obtain ⟨x1, hx1⟩ := h1 d
    exact ⟨x1, isJet_integ hx1 c1 i⟩

def Sm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E → MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ n, ContDiff ℂ 1 (fun x => coeff n (F x))

section Sm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma sm_const (P : MvPolynomial (Fin 2) ℂ) : Sm (fun _ : E => P) := fun _ => contDiff_const

lemma sm_C {L : E → ℂ} (hL : ContDiff ℂ 1 L) : Sm (fun x => C (L x)) := by
  intro n
  classical
  simp only [coeff_C]
  split_ifs
  · exact hL
  · exact contDiff_const

lemma sm_add {F G : E → MvPolynomial (Fin 2) ℂ} (hF : Sm F) (hG : Sm G) :
    Sm (fun x => F x + G x) := fun n => by simpa using (hF n).add (hG n)

lemma sm_sub {F G : E → MvPolynomial (Fin 2) ℂ} (hF : Sm F) (hG : Sm G) :
    Sm (fun x => F x - G x) := fun n => by simpa using (hF n).sub (hG n)

lemma sm_mul {F G : E → MvPolynomial (Fin 2) ℂ} (hF : Sm F) (hG : Sm G) :
    Sm (fun x => F x * G x) := by
  intro n
  classical
  simp only [coeff_mul]
  exact ContDiff.sum (fun p _ => (hF p.1).mul (hG p.2))

lemma sm_pow {F : E → MvPolynomial (Fin 2) ℂ} (hF : Sm F) (k : ℕ) :
    Sm (fun x => F x ^ k) := by
  induction k with
  | zero => simpa using sm_const (E := E) 1
  | succ k ih => simpa [pow_succ] using sm_mul ih hF

lemma sm_sum {ι : Type*} (s : Finset ι) {F : ι → E → MvPolynomial (Fin 2) ℂ}
    (h : ∀ i ∈ s, Sm (F i)) : Sm (fun x => ∑ i ∈ s, F i x) := by
  intro n
  simp only [coeff_sum]
  exact ContDiff.sum (fun i hi => h i hi n)

lemma sm_integ {F : E → MvPolynomial (Fin 2) ℂ} (hF : Sm F) (i : Fin 2) :
    Sm (fun x => integOp i (F x)) := by
  intro n
  simp only [coeff_integOp]
  split_ifs
  · exact contDiff_const
  · exact (hF _).div_const _

lemma sm_constantCoeff {F : E → MvPolynomial (Fin 2) ℂ} (hF : Sm F) :
    ContDiff ℂ 1 (fun x => constantCoeff (F x)) := by
  simpa [MvPolynomial.constantCoeff_eq] using hF 0

end Sm

lemma sm_comp_left {a b : ℕ} {F : (Fin a → ℂ) → MvPolynomial (Fin 2) ℂ} (hF : Sm F) :
    Sm (fun x : Fin (a + b) → ℂ => F (fun k => x (Fin.castAdd b k))) := by
  intro n
  have : ContDiff ℂ 1 (fun x : Fin (a + b) → ℂ => (fun k => x (Fin.castAdd b k))) :=
    contDiff_pi.2 (fun k => contDiff_apply ℂ ℂ _)
  exact (hF n).comp this

lemma sm_comp_right {a b : ℕ} {F : (Fin b → ℂ) → MvPolynomial (Fin 2) ℂ} (hF : Sm F) :
    Sm (fun x : Fin (a + b) → ℂ => F (fun k => x (Fin.natAdd a k))) := by
  intro n
  have : ContDiff ℂ 1 (fun x : Fin (a + b) → ℂ => (fun k => x (Fin.natAdd a k))) :=
    contDiff_pi.2 (fun k => contDiff_apply ℂ ℂ _)
  exact (hF n).comp this

lemma Φ_smooth (T : Shape) (d : ℕ) : Sm (Φ T d) := by
  induction T with
  | coord i => exact sm_const _
  | const => exact sm_C (contDiff_apply ℂ ℂ _)
  | add a b iha ihb => exact sm_add (sm_comp_left iha) (sm_comp_right ihb)
  | mul a b iha ihb => exact sm_mul (sm_comp_left iha) (sm_comp_right ihb)
  | comp a iha =>
    refine sm_sum _ (fun k _ => sm_mul (sm_C (contDiff_apply ℂ ℂ _)) (sm_pow ?_ _))
    exact sm_sub (sm_comp_left iha) (sm_C (sm_constantCoeff (sm_comp_left iha)))
  | integ i a iha => exact sm_integ iha i

lemma np_bound (T : Shape) : ∃ K : ℕ, ∀ d, np T d ≤ K * (d + 1) := by
  induction T with
  | coord i => exact ⟨0, fun d => by simp [np]⟩
  | const => exact ⟨1, fun d => by simp [np]⟩
  | add a b iha ihb =>
    obtain ⟨K1, h1⟩ := iha; obtain ⟨K2, h2⟩ := ihb
    exact ⟨K1 + K2, fun d => by simp only [np]; have := h1 d; have := h2 d; nlinarith⟩
  | mul a b iha ihb =>
    obtain ⟨K1, h1⟩ := iha; obtain ⟨K2, h2⟩ := ihb
    exact ⟨K1 + K2, fun d => by simp only [np]; have := h1 d; have := h2 d; nlinarith⟩
  | comp a iha =>
    obtain ⟨K1, h1⟩ := iha
    exact ⟨K1 + 1, fun d => by simp only [np]; have := h1 d; nlinarith⟩
  | integ i a iha =>
    obtain ⟨K1, h1⟩ := iha
    exact ⟨K1, fun d => by simp only [np]; exact h1 d⟩

lemma poly1d (d : ℕ) : ∀ p : Polynomial ℂ,
    (fun t => p.eval t) =O[𝓝[≠] (0:ℂ)] (fun t => t ^ (d + 1)) → ∀ n ≤ d, p.coeff n = 0 := by
  have step : ∀ (k : ℕ) (p : Polynomial ℂ), (fun t => p.eval t) =O[𝓝[≠] (0:ℂ)] (fun t => t ^ (k + 1)) →
      p.coeff 0 = 0 := by
    intro k p h
    have h1 : Tendsto (fun t : ℂ => t ^ (k + 1)) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℂ => t ^ (k + 1)) (𝓝 0) (𝓝 (0 ^ (k + 1))) :=
        (continuous_pow (k + 1)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have h2 := h.trans_tendsto h1
    have h3 : Tendsto (fun t => p.eval t) (𝓝[≠] (0:ℂ)) (𝓝 (p.eval 0)) :=
      (p.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact tendsto_nhds_unique h3 h2
  induction d with
  | zero =>
    intro p h n hn
    obtain rfl : n = 0 := by omega
    exact step 0 p h
  | succ d ih =>
    intro p h n hn
    obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.2 (step _ p h)
    rcases n with _ | n
    · simp
    rw [Polynomial.coeff_X_mul]
    refine ih q ?_ n (by omega)
    have h' : (fun t : ℂ => t⁻¹ * (Polynomial.X * q).eval t) =O[𝓝[≠] (0:ℂ)]
        (fun t => t⁻¹ * t ^ (d + 1 + 1)) := (isBigO_refl _ _).mul h
    refine h'.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      simp only [Polynomial.eval_mul, Polynomial.eval_X]
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      field_simp
      ring

lemma poly_small {d : ℕ} (R : MvPolynomial (Fin 2) ℂ)
    (h : (fun z => eval z R) =O[𝓝 0] (fun z : V => ‖z‖ ^ (d + 1)))
    (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 ≤ d) : coeff m R = 0 := by
  classical
  have hdeg : ∀ m : Fin 2 →₀ ℕ, m.degree = m 0 + m 1 := by
    intro m; rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  -- for each w, the restriction to the line t • w
  have hH : ∀ n ≤ d, ∀ w : V, eval w (homogeneousComponent n R) = 0 := by
    intro n hn w
    let pw : Polynomial ℂ := ∑ m ∈ R.support,
      Polynomial.monomial (m 0 + m 1) (coeff m R * (w 0 ^ m 0 * w 1 ^ m 1))
    have heval : ∀ t : ℂ, pw.eval t = eval (t • w) R := by
      intro t
      rw [MvPolynomial.eval_eq']
      simp only [pw, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Fin.prod_univ_two,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      ring
    have hcoeff : pw.coeff n = eval w (homogeneousComponent n R) := by
      rw [homogeneousComponent_apply]
      simp only [pw, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, map_sum,
        eval_monomial', Fin.prod_univ_two, Finset.sum_filter, hdeg]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      split_ifs <;> simp_all [eval_monomial', Fin.prod_univ_two]
    rw [← hcoeff]
    refine poly1d d pw ?_ n hn
    have hl : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) := by
      have : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 ((0:ℂ) • w)) :=
        (continuous_id.smul continuous_const).tendsto 0
      simpa using this
    have h1 := (h.comp_tendsto hl).mono (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
    have h2 : (fun t : ℂ => ‖t • w‖ ^ (d + 1)) =O[𝓝[≠] (0:ℂ)] (fun t => t ^ (d + 1)) := by
      refine IsBigO.of_bound (‖w‖ ^ (d + 1)) (Eventually.of_forall (fun t => ?_))
      simp [norm_smul, mul_pow, mul_comm]
    refine (h1.trans h2).congr_left ?_
    intro t; simp [heval]
  have h0 : homogeneousComponent (m 0 + m 1) R = 0 := by
    apply MvPolynomial.funext
    intro w; rw [hH _ hm w]; simp
  have := congrArg (coeff m) h0
  rw [coeff_homogeneousComponent, if_pos (hdeg m)] at this
  simpa using this

lemma jet_unique {d : ℕ} {f : V → ℂ} {P Q} (hP : IsJet d f P) (hQ : IsJet d f Q)
    (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 ≤ d) : coeff m P = coeff m Q := by
  have h := isJet_sub hQ hP
  unfold IsJet at h
  have h' : (fun z => eval z (P - Q)) =O[𝓝 0] (fun z : V => ‖z‖ ^ (d + 1)) := by
    refine h.congr_left ?_
    intro z; simp
  have := poly_small (P - Q) h' m hm
  rw [coeff_sub, sub_eq_zero] at this
  exact this

noncomputable def mon (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

lemma mon_apply0 (a b : ℕ) : mon a b 0 = a := by simp [mon]
lemma mon_apply1 (a b : ℕ) : mon a b 1 = b := by simp [mon]

lemma mon_inj {a b a' b' : ℕ} (h : mon a b = mon a' b') : a = a' ∧ b = b' := by
  constructor
  · have := congrArg (· 0) h; simpa [mon_apply0] using this
  · have := congrArg (· 1) h; simpa [mon_apply1] using this

lemma eval_mon (z : V) (a b : ℕ) (r : ℂ) : eval z (monomial (mon a b) r) = r * (z 0 ^ a * z 1 ^ b) := by
  rw [eval_monomial', Fin.prod_univ_two, mon_apply0, mon_apply1]

noncomputable def Mm (k a : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin k => V) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ)
      (if (j : ℕ) < a then 0 else 1))

lemma Mm_apply (k a : ℕ) (m : Fin k → V) :
    Mm k a m = ∏ j, m j (if (j : ℕ) < a then 0 else 1) := by
  simp [Mm, ContinuousMultilinearMap.mkPiAlgebra_apply]

lemma Mm_diag (k a : ℕ) (ha : a ≤ k) (z : V) :
    Mm k a (fun _ => z) = z 0 ^ a * z 1 ^ (k - a) := by
  rw [Mm_apply]
  rw [Fin.prod_univ_eq_prod_range (fun j => z (if j < a then 0 else 1)) k]
  rw [← Finset.prod_range_mul_prod_Ico _ ha]
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ => z 0)]
    · simp
    · intro j hj; simp at hj; simp [hj]
  · rw [Finset.prod_congr rfl (g := fun _ => z 1)]
    · simp
    · intro j hj; simp at hj; simp [show ¬ j < a by omega]

lemma Mm_norm (k a : ℕ) : ‖Mm k a‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one (fun m => ?_)
  rw [Mm_apply, one_mul, norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => norm_le_pi_norm (m j) _)

noncomputable def pser (c : ℕ → ℕ → ℂ) : FormalMultilinearSeries ℂ V ℂ :=
  fun k => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, c x.1 x.2 • Mm k x.1

lemma pser_diag (c : ℕ → ℕ → ℂ) (k : ℕ) (z : V) :
    pser c k (fun _ => z) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, c x.1 x.2 * (z 0 ^ x.1 * z 1 ^ x.2) := by
  simp only [pser, ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [Mm_diag _ _ (by omega)]
  congr 3; omega

lemma pser_norm (c : ℕ → ℕ → ℂ) (hc : ∀ a b, ‖c a b‖ ≤ 1 / ((a + b + 1).factorial : ℝ))
    (k : ℕ) : ‖pser c k‖ ≤ 1 / (k.factorial : ℝ) := by
  unfold pser
  calc ‖∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, c x.1 x.2 • Mm k x.1‖
      ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, ‖c x.1 x.2 • Mm k x.1‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, 1 / ((k + 1).factorial : ℝ) := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [norm_smul]
        calc ‖c x.1 x.2‖ * ‖Mm k x.1‖ ≤ ‖c x.1 x.2‖ * 1 := by
              gcongr; exact Mm_norm _ _
          _ ≤ _ := by rw [mul_one]; have := hc x.1 x.2; rwa [hx] at this
    _ = 1 / (k.factorial : ℝ) := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.factorial_succ]
        push_cast
        field_simp

lemma target_exists (c : ℕ → ℕ → ℂ) (hc : ∀ a b, ‖c a b‖ ≤ 1 / ((a + b + 1).factorial : ℝ)) :
    ∃ f : V → ℂ, Differentiable ℂ f ∧ ∀ D, ∃ P, IsJet D f P ∧
      ∀ a b, a + b ≤ D → coeff (mon a b) P = c a b := by
  classical
  set p := pser c
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le (fun r => p.le_radius_of_summable_norm ?_)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_pow_div_factorial r)
    calc ‖p n‖ * (r : ℝ) ^ n ≤ 1 / (n.factorial : ℝ) * (r : ℝ) ^ n := by
          gcongr; exact pser_norm c hc n
      _ = _ := by ring
  have hp : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    have := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
    rwa [hrad] at this
  refine ⟨p.sum, fun z => (hp.analyticAt_of_mem (by simp)).differentiableAt, fun D => ?_⟩
  refine ⟨∑ k ∈ Finset.range (D + 1), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
    monomial (mon x.1 x.2) (c x.1 x.2), ?_, ?_⟩
  · have := hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (D + 1)
    unfold IsJet
    refine this.congr_left (fun z => ?_)
    simp only [zero_add, FormalMultilinearSeries.partialSum, pser_diag, p, map_sum, eval_mon]
  · intro a b hab
    simp only [coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single (a + b)]
    · rw [Finset.sum_eq_single (a, b)]
      · simp
      · intro x _ hx
        rw [if_neg]
        intro h
        obtain ⟨h1, h2⟩ := mon_inj h
        exact hx (Prod.ext h1 h2)
      · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (rfl : (a, b).1 + (a, b).2 = a + b)) h
    · intro k _ hk
      refine Finset.sum_eq_zero (fun x hx => ?_)
      rw [if_neg]
      intro h
      obtain ⟨h1, h2⟩ := mon_inj h
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      exact hk (by omega)
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

def Sb (J : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ico (2 ^ J) (2 ^ (J + 1)) ×ˢ Finset.Ico (2 ^ J) (2 ^ (J + 1))

abbrev VB (J : ℕ) := {ab : ℕ × ℕ // ab ∈ Sb J} → ℂ

def DJ (J : ℕ) : ℕ := 2 ^ (J + 2)

noncomputable def Ψ (T : Shape) (J : ℕ) : (Fin (np T (DJ J)) → ℂ) → VB J :=
  fun x s => coeff (mon s.1.1 s.1.2) (Φ T (DJ J) x)

def Bad (J : ℕ) : Set (VB J) := ⋃ T : {T : Shape // np T (DJ J) < 4 ^ J}, Set.range (Ψ T.1 J)

def Good (J : ℕ) : Set (VB J) :=
  {x | ∀ s, ‖x s‖ < 1 / ((s.1.1 + s.1.2 + 1).factorial : ℝ)}

lemma card_Sb (J : ℕ) : Fintype.card {ab : ℕ × ℕ // ab ∈ Sb J} = 4 ^ J := by
  rw [Fintype.card_coe, Sb, Finset.card_product, Nat.card_Ico]
  rw [pow_succ, show (4:ℕ) ^ J = (2 ^ J) * (2 ^ J) by rw [← mul_pow]; norm_num]
  congr 1 <;> omega

lemma finrank_fun (ι : Type) [Fintype ι] :
    Module.finrank ℝ (ι → ℂ) = 2 * Fintype.card ι := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

lemma good_exists (J : ℕ) : ∃ x ∈ Good J, x ∉ Bad J := by
  by_contra hcon
  have hsub : Good J ⊆ Bad J := fun x hx => by
    by_contra hb; exact hcon ⟨x, hx, hb⟩
  have hG : Good J ∈ 𝓝 (0 : VB J) := by
    have hopen : IsOpen (Good J) := by
      unfold Good
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite (fun s => isOpen_lt (continuous_apply s).norm continuous_const)
    refine hopen.mem_nhds (fun s => ?_)
    simp only [Pi.zero_apply, norm_zero]
    positivity
  have h1 := Real.dimH_of_mem_nhds hG
  have h2 : dimH (Bad J) ≤ ((2 * (4 ^ J - 1) : ℕ) : ENNReal) := by
    unfold Bad
    rw [dimH_iUnion]
    refine iSup_le (fun T => ?_)
    have hcd : ContDiff ℝ 1 (Ψ T.1 J) := by
      refine contDiff_pi.2 (fun s => ?_)
      exact (Φ_smooth T.1 (DJ J) (mon s.1.1 s.1.2)).restrict_scalars ℝ
    refine hcd.dimH_range_le.trans ?_
    rw [finrank_fun, Fintype.card_fin]
    have := T.2
    exact_mod_cast (by omega : 2 * np T.1 (DJ J) ≤ 2 * (4 ^ J - 1))
  have h3 := dimH_mono hsub
  rw [h1, finrank_fun, card_Sb] at h3
  have h4 := h3.trans h2
  have h5 : 2 * 4 ^ J ≤ 2 * (4 ^ J - 1) := by exact_mod_cast h4
  have : 0 < 4 ^ J := by positivity
  omega

noncomputable def xsel (J : ℕ) : VB J := Classical.choose (good_exists J)

lemma xsel_good (J : ℕ) : xsel J ∈ Good J := (Classical.choose_spec (good_exists J)).1
lemma xsel_bad (J : ℕ) : xsel J ∉ Bad J := (Classical.choose_spec (good_exists J)).2

noncomputable def cc (a b : ℕ) : ℂ :=
  if h : (a, b) ∈ Sb (Nat.log 2 a) then xsel (Nat.log 2 a) ⟨(a, b), h⟩ else 0

lemma log_of_mem {J a b : ℕ} (h : (a, b) ∈ Sb J) : Nat.log 2 a = J := by
  simp only [Sb, Finset.mem_product, Finset.mem_Ico] at h
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by have := Nat.one_le_two_pow (n := J); omega⟩)]
  exact ⟨h.1.1, h.1.2⟩

lemma cc_of_mem {J a b : ℕ} (h : (a, b) ∈ Sb J) : cc a b = xsel J ⟨(a, b), h⟩ := by
  have hl := log_of_mem h
  unfold cc
  have key : ∀ J' (hJ : J' = J) (h' : (a, b) ∈ Sb J'),
      xsel J' ⟨(a, b), h'⟩ = xsel J ⟨(a, b), h⟩ := by
    intro J' hJ h'; subst hJ; rfl
  rw [dif_pos (hl ▸ h)]
  exact key _ hl _

lemma cc_bound (a b : ℕ) : ‖cc a b‖ ≤ 1 / ((a + b + 1).factorial : ℝ) := by
  unfold cc
  split_ifs with h
  · exact (xsel_good _ ⟨(a, b), h⟩).le
  · simp only [norm_zero]; positivity

theorem disproof_core : ¬ ∀ f : V → ℂ, Differentiable ℂ f → Reachable 2 f := by
  intro hall
  obtain ⟨f, hfd, hjet⟩ := target_exists cc cc_bound
  obtain ⟨-, T, hT⟩ := reachable_realize (hall f hfd)
  obtain ⟨K, hK⟩ := np_bound T
  set J := 5 * K + 1
  have hJ : 5 * K < 2 ^ J := by have := Nat.lt_two_pow_self (n := J); omega
  have hnp : np T (DJ J) < 4 ^ J := by
    have h1 := hK (DJ J)
    have h4 : (4:ℕ) ^ J = 2 ^ J * 2 ^ J := by rw [← mul_pow]; norm_num
    have hD : DJ J = 4 * 2 ^ J := by unfold DJ; rw [pow_add]; ring
    have hpos : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    rw [h4]
    calc np T (DJ J) ≤ K * (DJ J + 1) := h1
      _ = K * (4 * 2 ^ J + 1) := by rw [hD]
      _ ≤ K * (5 * 2 ^ J) := by gcongr; omega
      _ = (5 * K) * 2 ^ J := by ring
      _ < 2 ^ J * 2 ^ J := by gcongr
  obtain ⟨x, hx⟩ := hT (DJ J)
  obtain ⟨P, hP, hPc⟩ := hjet (DJ J)
  have heq : Ψ T J x = xsel J := by
    funext s
    obtain ⟨⟨a, b⟩, hs⟩ := s
    have hab : a + b ≤ DJ J := by
      simp only [Sb, Finset.mem_product, Finset.mem_Ico] at hs
      unfold DJ; rw [pow_succ 2 (J + 1)]; omega
    simp only [Ψ]
    rw [jet_unique hx hP (mon a b) (by rw [mon_apply0, mon_apply1]; exact hab),
      hPc a b hab, cc_of_mem hs]
  apply xsel_bad J
  rw [← heq]
  exact Set.mem_iUnion.2 ⟨⟨T, hnp⟩, Set.mem_range_self x⟩

end OMA.Aux404443

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_404443.main) := by
  intro h
  exact OMA.Aux404443.disproof_core (fun f hf => h 2 f hf)
