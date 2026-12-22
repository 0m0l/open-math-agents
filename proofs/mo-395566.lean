import OMAStatements.S_mo_395566

open MeasureTheory Filter Finset Set
open scoped BigOperators Topology InnerProductSpace ENNReal
open OMA.S_mo_395566

namespace OMA

noncomputable abbrev H := Lp ℝ 2 halfLineMeasure
noncomputable def pk (a : ℝ) (k : ℕ) (x : ℝ) : ℝ := (a*x)^k / (k.factorial : ℝ) * Real.exp (-a*x)
noncomputable def fm (t : ℝ) (x : ℝ) : ℝ := Real.exp (-t*x)
noncomputable def ratio (a : ℝ) := 1 - (1/(2*a))^2
lemma ae_half : ∀ᵐ x ∂halfLineMeasure, (0 : ℝ) ≤ x := self_mem_ae_restrict measurableSet_Ici

lemma half_eq : halfLineMeasure = volume.restrict (Ioi (0 : ℝ)) := by
  unfold halfLineMeasure
  apply Measure.restrict_congr_set
  have h : ∀ᵐ x : ℝ ∂volume, x ≠ (0 : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [h] with x hx
  show (0 ≤ x) = (0 < x)
  exact propext ((lt_iff_le_and_ne).trans (and_iff_left (Ne.symm hx))).symm

lemma gamma_int (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ x, x ^ n * Real.exp (-a * x) ∂halfLineMeasure) = (n.factorial : ℝ) / a ^ (n + 1) := by
  rw [half_eq]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := a) (by positivity) ha
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ, Real.rpow_natCast, one_div, inv_pow] at h
  simpa [div_eq_mul_inv, mul_comm, neg_mul] using h

lemma gamma_integrable (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => x ^ n * Real.exp (-a * x)) halfLineMeasure := by
  rw [half_eq]
  have h := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  rw [add_sub_cancel_right] at h
  simp_rw [Real.rpow_natCast] at h
  have hh := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => Real.exp (-x) * x^n) 0 ha).2 (by simpa using h)
  refine (hh.const_mul ((a^n)⁻¹)).congr (Eventually.of_forall fun x => ?_)
  dsimp
  rw [mul_pow, neg_mul]
  have hn : a ^ n ≠ 0 := pow_ne_zero n ha.ne'
  field_simp

lemma pk_hasSum (a x r : ℝ) : HasSum (fun k => r^k * pk a k x) (Real.exp (-(1-r)*a*x)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (r*a*x)
  rw [← Real.exp_eq_exp_ℝ] at h
  rw [show -(1-r)*a*x = r*a*x + -a*x by ring, Real.exp_add]
  apply (h.mul_right (Real.exp (-a*x))).congr_fun
  intro k
  unfold pk
  rw [show r*a*x = r*(a*x) by ring, mul_pow]
  ring

lemma pk_int {a : ℝ} (ha : 0 < a) (k : ℕ) : (∫ x, pk a k x ∂halfLineMeasure) = 1 / a := by
  simp only [pk, mul_pow, div_eq_mul_inv]
  simp_rw [show ∀ x d c e : ℝ, x*d*c*e = (x*c)*(d*e) by intros; ring, integral_const_mul, gamma_int k ha]
  rw [pow_succ]
  field_simp

lemma choose_bin (n i : ℕ) (hi : i ≤ n) (t : ℝ) :
    (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * j.choose i * t^j) =
      (n.choose i : ℝ) * t^i * (1+t)^(n-i) := by
  rw [show n+1 = i + (n-i+1) by omega, sum_range_add]
  have hz : (∑ j ∈ Finset.range i, (n.choose j : ℝ) * j.choose i * t^j) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
    simp
  rw [hz, zero_add, add_comm 1 t, add_pow, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [show (n.choose (i+j) : ℝ) * (i+j).choose i = (n.choose i : ℝ) * (n-i).choose j by
    exact_mod_cast (show n.choose (i+j) * (i+j).choose i = n.choose i * (n-i).choose j by
      rw [Nat.choose_mul (by omega : i ≤ i+j), Nat.add_sub_cancel_left])]
  simp [pow_add]
  ring

lemma choose_vand (k j n : ℕ) (hj : j ≤ n) :
    (k+j).choose j = ∑ i ∈ Finset.range (n+1), k.choose i * j.choose i := by
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => k.choose u * j.choose v),
    show n+1 = j+1+(n-j) by omega, sum_range_add]
  have hz : (∑ x ∈ Finset.range (n-j), k.choose (j+1+x) * j.choose (j+1+x)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (by omega : j < j+1+i), mul_zero]
  rw [hz, add_zero]
  exact sum_congr rfl fun i hi => by rw [Nat.choose_symm (by simpa [Finset.mem_range] using hi)]

lemma mixed_choose (n k : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (k+j).choose j * t^j) =
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * k.choose i * t^i * (1+t)^(n-i) := by
  calc
    _ = ∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n+1),
          (k.choose i : ℝ) * ((n.choose j : ℝ) * j.choose i * t^j) := by
      apply sum_congr rfl
      intro j hj
      rw [choose_vand k j n (by simpa [Finset.mem_range] using hj)]
      push_cast
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intros; ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [← mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [choose_bin n i (by simpa [Finset.mem_range] using hi)]
      ring

lemma pk_choose_hasSum (a x r : ℝ) (i : ℕ) :
    HasSum (fun k => r^k * pk a k x * (k.choose i : ℝ))
      ((r*a*x)^i / (i.factorial : ℝ) * Real.exp (-(1-r)*a*x)) := by
  have hz : (∑ j ∈ Finset.range i, r^j * pk a j x * (j.choose i : ℝ)) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
  apply (hasSum_nat_add_iff' i).mp
  rw [hz, sub_zero]
  apply ((pk_hasSum a x r).mul_left ((r*a*x)^i / (i.factorial : ℝ))).congr_fun
  intro k
  unfold pk
  rw [show r*a*x = r*(a*x) by ring, mul_pow]
  have h : ((k+i).choose i : ℝ) * (k.factorial : ℝ) * (i.factorial : ℝ) = ((k+i).factorial : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k i
  rw [← h]
  simp only [pow_add]
  have hh : ((k+i).choose i : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero (by omega : i ≤ k+i)
  field_simp
  ring

lemma pk_lag_int {a : ℝ} (ha : 0 < a) (k n : ℕ) :
    (∫ x, pk a k x * laguerreFunction n x ∂halfLineMeasure) =
      (a / (a+1/2))^k / (a+1/2) *
        ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * k.choose i * (-1/(a+1/2))^i * (1+(-1/(a+1/2)))^(n-i) := by
  let b : ℝ := a+1/2
  have hb : 0 < b := by dsimp [b]; positivity
  change _ = (a/b)^k / b * _
  rw [← mixed_choose]
  have hp : (fun x => pk a k x * laguerreFunction n x) = fun x =>
      ∑ j ∈ Finset.range (n+1), ((a^k / (k.factorial : ℝ)) * ((n.choose j : ℝ) / (j.factorial : ℝ)) * (-1)^j) *
        (x^(k+j) * Real.exp (-b*x)) := by
    ext x
    simp only [pk, laguerreFunction, mul_assoc, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [show (-x) = (-1)*x by ring, mul_pow, pow_add, mul_pow, show -b*x = -a*x+(-x / 2) by dsimp [b]; ring, Real.exp_add]
    ring
  rw [hp, integral_finsetSum _ (fun j hj => (gamma_integrable (k+j) hb).const_mul _), mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [integral_const_mul, gamma_int _ hb, div_pow, div_pow, pow_succ, pow_add]
  have h := congrArg (fun z : ℕ => (z : ℝ)) (Nat.add_choose_mul_factorial_mul_factorial k j)
  push_cast at h
  rw [← h]
  have hbk : b^k ≠ 0 := pow_ne_zero _ hb.ne'
  have hbj : b^j ≠ 0 := pow_ne_zero _ hb.ne'
  field_simp
  ring

lemma pk_eigen {a : ℝ} (ha : 1/2 < a) (x : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ => (a * ratio a ^ k * (∫ y, pk a k y * laguerreFunction n y ∂halfLineMeasure)) * pk a k x)
      ((a/(a+1/2)) * (1+(-1/(a+1/2)))^n * laguerreFunction n x) := by
  let b : ℝ := a+1/2
  let d : ℝ := (a-1/2)/a
  let q : ℝ := 1+(-1/b)
  have ha' : 0 < a := by linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hd : ratio a * (a/b) = d := by
    dsimp [ratio, b, d]
    field_simp
    ring
  have hd' : -(1-d)*a*x = -x/2 := by dsimp [d]; field_simp; ring
  have hdq : (d * a * x) * (-1 / b) = q * (-x) := by dsimp [d,q,b]; field_simp; ring
  let C : ℕ → ℝ := fun i => (a/b) * (n.choose i : ℝ) * (-1/b)^i * q^(n-i)
  have J (i : ℕ) : HasSum (fun k => C i * (d^k * pk a k x * (k.choose i : ℝ)))
      (C i * ((d*a*x)^i / (i.factorial : ℝ) * Real.exp (-(1-d)*a*x))) :=
    (pk_choose_hasSum a x d i).mul_left (C i)
  have hh := hasSum_sum (s := Finset.range (n+1)) (fun i _ => J i)
  have hval : (∑ i ∈ Finset.range (n+1), C i * ((d*a*x)^i / (i.factorial : ℝ) * Real.exp (-(1-d)*a*x))) =
       (a/b) * q^n * laguerreFunction n x := by
    simp only [hd', laguerreFunction, mul_assoc, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hq : q^i * q^(n-i) = q^n := by rw [← pow_add, Nat.add_sub_of_le (by simpa using hi)]
    have hhq : (d*a*x)^i * (-1/b)^i = q^i * (-x)^i := by rw [← mul_pow, hdq, mul_pow]
    dsimp [C]
    calc
      _ = (a/b) * (n.choose i : ℝ) * q^(n-i) * ((d*a*x)^i * (-1/b)^i) / (i.factorial : ℝ) * Real.exp (-x/2) := by ring
      _ = _ := by rw [hhq, show q^i * (-x)^i = (-x)^i * q^i by ring]; linear_combination ((a/b) * (n.choose i : ℝ) * (-x)^i / (i.factorial : ℝ) * Real.exp (-x/2)) * hq
  rw [hval] at hh
  apply hh.congr_fun
  intro k
  rw [pk_lag_int ha' k n]
  change a * ratio a ^ k * ((a/b)^k / b * (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * k.choose i * (-1/b)^i * q^(n-i))) * pk a k x = _
  have hh' : ∀ z : ℝ, a * ratio a ^ k * ((a/b)^k / b * z) * pk a k x = (a/b*d^k*pk a k x)*z := by
    intro z; rw [← hd, mul_pow]; ring
  rw [hh', mul_sum]
  apply sum_congr rfl
  intro i hi
  dsimp [C]
  ring

lemma expLp_facts (n : ℕ) {a : ℝ} (ha : 0 < a) : MemLp (fun x => x^n * fm a x) 2 halfLineMeasure := by
  apply (memLp_two_iff_integrable_sq (by exact (by unfold fm; fun_prop : Continuous (fun x => x^n * fm a x)).aestronglyMeasurable)).mpr
  refine (gamma_integrable (n*2) (show 0 < 2*a by positivity)).congr (Eventually.of_forall fun x => ?_)
  simp only [fm, mul_pow, pow_mul, ← Real.exp_nat_mul, Nat.cast_ofNat]
  congr 2
  ring

lemma pk_laplace {a t : ℝ} (h : 0 < a+t) (k : ℕ) :
    (∫ x, pk a k x * fm t x ∂halfLineMeasure) = (a/(a+t))^k / (a+t) := by
  have heq : (fun x => pk a k x * fm t x) = fun x => (a^k/(k.factorial : ℝ)) * (x^k * Real.exp (-(a+t)*x)) := by
    funext x
    unfold pk fm
    rw [mul_pow, show -(a+t)*x = -a*x + -t*x by ring, Real.exp_add]
    ring
  rw [heq, integral_const_mul, gamma_int k h, div_pow, pow_succ]
  field_simp

lemma lag_mem (n : ℕ) : MemLp (laguerreFunction n) 2 halfLineMeasure := by
  have heq : laguerreFunction n = fun x => ∑ k ∈ Finset.range (n+1), (((n.choose k : ℝ) / k.factorial) * (-1)^k) * (x^k * fm (1/2) x) := by
    funext x
    unfold laguerreFunction
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [show -x = (-1)*x by ring, mul_pow]
    unfold fm
    rw [show -(1/2:ℝ)*x = -x/2 by ring]
    ring
  rw [heq]
  exact memLp_finsetSum _ fun k hk => (expLp_facts k (by norm_num : 0 < (1/2:ℝ))).const_mul _

lemma ratio_mem {a : ℝ} (ha : 1/2 < a) : 0 ≤ ratio a ∧ ratio a < 1 := by
  have h : 0 < 1/(2*a) := by positivity
  have h' : 1/(2*a) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
  unfold ratio
  constructor <;> nlinarith [mul_pos h (sub_pos.mpr h'), mul_pos h h]

lemma pk_laplace_hasSum {a t : ℝ} (ha : 1/2 < a) (ht : 0 < t) (x : ℝ) :
    HasSum (fun k => (a*ratio a^k*(∫ y, pk a k y * fm t y ∂halfLineMeasure))*pk a k x)
      (a/(a+t)*fm ((a*t+1/4)/(a+t)) x) := by
  have ha' : 0 < a := by linarith
  have hat : 0 < a+t := by positivity
  have hq : (1 - ratio a * (a/(a+t))) * a = (a*t+1/4)/(a+t) := by
    unfold ratio
    field_simp
    ring
  have h := (pk_hasSum a x (ratio a * (a/(a+t)))).mul_left (a/(a+t))
  rw [show -(1 - ratio a * (a/(a+t))) * a * x = -((1 - ratio a * (a/(a+t))) * a) * x by ring, hq] at h
  apply h.congr_fun
  intro k
  rw [pk_laplace hat k, mul_pow]
  ring

lemma pk_nonneg {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (k : ℕ) : 0 ≤ pk a k x := by unfold pk; positivity

lemma pk_sums_le {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (s : Finset ℕ) : ∑ k ∈ s, pk a k x ≤ 1 := by
  have hs : HasSum (fun k => pk a k x) 1 := by simpa using pk_hasSum a x 1
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum s fun k hk => pk_nonneg ha hx k

lemma pk_integrable {a : ℝ} (ha : 0 < a) (k : ℕ) : Integrable (pk a k) halfLineMeasure := by
  apply ((gamma_integrable k ha).const_mul (a^k / (k.factorial : ℝ))).congr
  exact Eventually.of_forall fun x => by simp [pk, mul_pow]; ring

lemma int_prod (f g : H) : (∫ x, f x * g x ∂halfLineMeasure) = ⟪f, g⟫_ℝ := by
  rw [L2.inner_def]
  simp [RCLike.inner_apply, mul_comm]

lemma int_sq (f : H) : (∫ x, (f x)^2 ∂halfLineMeasure) = ‖f‖^2 := by
  simpa only [pow_two, real_inner_self_eq_norm_sq] using int_prod f f

lemma inner_congr {f g : H} {F G : ℝ → ℝ}
    (hf : (f : ℝ → ℝ) =ᵐ[halfLineMeasure] F) (hg : (g : ℝ → ℝ) =ᵐ[halfLineMeasure] G) :
    ⟪f,g⟫_ℝ = ∫ x, F x * G x ∂halfLineMeasure := by
  rw [← int_prod]
  apply integral_congr_ae
  filter_upwards [hf, hg] with x hx hy
  simp [hx, hy]

lemma int_prod_mem {f g : ℝ → ℝ} (hf : MemLp f 2 halfLineMeasure) (hg : MemLp g 2 halfLineMeasure) :
    Integrable (fun x => f x * g x) halfLineMeasure := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [RCLike.inner_apply, hx, hy, mul_comm]

lemma ae_smul {f : H} {F : ℝ → ℝ} (h : (f : ℝ → ℝ) =ᵐ[halfLineMeasure] F) (c : ℝ) :
    ((c • f : H) : ℝ → ℝ) =ᵐ[halfLineMeasure] fun x => c * F x := by
  filter_upwards [Lp.coeFn_smul c f, h] with x hx hx'
  simpa [Pi.smul_apply, hx'] using hx

lemma pk_norm_fact {p : ℝ → ℝ} (hpi : Integrable p halfLineMeasure)
    (hn : ∀ᵐ x ∂halfLineMeasure, 0 ≤ p x ∧ p x ≤ 1) :
    ∃ hp : MemLp p 2 halfLineMeasure, ‖hp.toLp p‖^2 ≤ ∫ x, p x ∂halfLineMeasure := by
  have hsq (x : ℝ) (hx : 0 ≤ p x ∧ p x ≤ 1) : (p x)^2 ≤ p x := by
    rw [pow_two]; exact mul_le_of_le_one_right hx.1 hx.2
  have hs := hpi.mono' (g := p) (f := fun x => p x ^ 2) (hpi.aestronglyMeasurable.pow 2) (by
    filter_upwards [hn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (p x))]
    exact hsq x hx)
  have hp := (memLp_two_iff_integrable_sq hpi.aestronglyMeasurable).mpr hs
  refine ⟨hp, ?_⟩
  rw [← real_inner_self_eq_norm_sq, inner_congr hp.coeFn_toLp hp.coeFn_toLp]
  simpa only [← pow_two] using integral_mono_ae hs hpi (by filter_upwards [hn] with x hx using hsq x hx)

lemma pk_facts {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ hp : MemLp (pk a k) 2 halfLineMeasure, ‖hp.toLp (pk a k)‖^2 ≤ 1/a := by
  rw [← pk_int ha k]
  apply pk_norm_fact (pk_integrable ha k)
  filter_upwards [ae_half] with x hx
  exact ⟨pk_nonneg ha.le hx k, by simpa using pk_sums_le ha.le hx {k}⟩

lemma pk_mem {a : ℝ} (ha : 0 < a) (k : ℕ) : MemLp (pk a k) 2 halfLineMeasure := (pk_facts ha k).choose
noncomputable def vp (a : ℝ) (ha : 0 < a) (k : ℕ) : H := (pk_mem ha k).toLp (pk a k)
lemma vp_norm {a : ℝ} (ha : 0 < a) (k : ℕ) : ‖vp a ha k‖^2 ≤ 1/a := (pk_facts ha k).choose_spec

lemma weighted_sq {p : ℝ → ℝ} (f : H) (hp : AEStronglyMeasurable p halfLineMeasure)
    (hpn : ∀ᵐ x ∂halfLineMeasure, 0 ≤ p x ∧ p x ≤ 1) :
    Integrable (fun x => p x * (f x)^2) halfLineMeasure := by
  apply (Lp.memLp f).integrable_sq.mono'
  · exact hp.mul ((Lp.aestronglyMeasurable f).pow 2)
  · filter_upwards [hpn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) hx.2

lemma pk_cs {p : ℝ → ℝ} (f : H) {a : ℝ} (ha : 0 < a)
    (hp : MemLp p 2 halfLineMeasure) (hp' : Integrable p halfLineMeasure)
    (hpn : ∀ᵐ x ∂halfLineMeasure, 0 ≤ p x ∧ p x ≤ 1)
    (hpi : (∫ x, p x ∂halfLineMeasure) = 1/a) :
    a * (⟪f, hp.toLp p⟫_ℝ)^2 ≤ ∫ x, p x * (f x)^2 ∂halfLineMeasure := by
  let c := ∫ x, p x * f x ∂halfLineMeasure
  have hF := weighted_sq f hp.aestronglyMeasurable hpn
  have hG := (int_prod_mem hp (Lp.memLp f)).const_mul (2*a*c)
  have hP := hp'.const_mul ((a*c)^2)
  have hZ : 0 ≤ ∫ x, p x * (f x - a*c)^2 ∂halfLineMeasure := by
    apply integral_nonneg_of_ae
    filter_upwards [hpn] with x hx using mul_nonneg hx.1 (sq_nonneg _)
  simp_rw [show ∀ P F : ℝ, P*(F-a*c)^2 = P*F^2 - (2*a*c)*(P*F) + (a*c)^2*P by intros; ring] at hZ
  change 0 ≤ ∫ x, ((fun x => p x * f x ^ 2) - (fun x => (2*a*c)*(p x * f x))) x + (a*c)^2*p x ∂halfLineMeasure at hZ
  rw [integral_add (hF.sub hG) hP] at hZ
  simp only [Pi.sub_apply] at hZ
  rw [integral_sub hF hG, integral_const_mul, integral_const_mul, hpi] at hZ
  have he : ⟪f, hp.toLp p⟫_ℝ = c := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with x hx
    simp [RCLike.inner_apply, hx]
  rw [he]
  change 0 ≤ (∫ x, p x * f x ^ 2 ∂halfLineMeasure) - 2*a*c*c + (a*c)^2*(1/a) at hZ
  have heq : (a*c)^2*(1/a) = a * c^2 := by field_simp
  rw [heq] at hZ
  linarith [show 2*a*c*c = 2*(a*c^2) by ring]

lemma pk_bessel {a : ℝ} (ha : 0 < a) (f : H) (s : Finset ℕ) :
    ∑ k ∈ s, a * (⟪f, vp a ha k⟫_ℝ)^2 ≤ ‖f‖^2 := by
  have hpn (k) : ∀ᵐ x ∂halfLineMeasure, 0 ≤ pk a k x ∧ pk a k x ≤ 1 := by
    filter_upwards [ae_half] with x hx
    exact ⟨pk_nonneg ha.le hx k, by simpa using pk_sums_le ha.le hx {k}⟩
  have hF (k) := weighted_sq f (pk_mem ha k).aestronglyMeasurable (hpn k)
  calc
    _ ≤ ∑ k ∈ s, (∫ x, pk a k x * (f x)^2 ∂halfLineMeasure) :=
      sum_le_sum fun k _ => pk_cs f ha (pk_mem ha k) (pk_integrable ha k) (hpn k) (pk_int ha k)
    _ = _ := (integral_finsetSum _ (fun k _ => hF k)).symm
    _ ≤ _ := by
      rw [← int_sq]
      apply integral_mono_ae (integrable_finsetSum _ (fun k _ => hF k)) (Lp.memLp f).integrable_sq
      filter_upwards [ae_half] with x hx
      rw [← sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (pk_sums_le ha.le hx s)

lemma pk_contract {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {v : ℕ → H} (hB : ∀ (f : H) (s : Finset ℕ), ∑ k ∈ s, a * (⟪f, v k⟫_ℝ)^2 ≤ ‖f‖^2)
    (f : H) (s : Finset ℕ) : ‖∑ k ∈ s, (a * r^k * ⟪f, v k⟫_ℝ) • v k‖ ≤ ‖f‖ := by
  let g : H := ∑ k ∈ s, (a * r^k * ⟪f, v k⟫_ℝ) • v k
  change ‖g‖ ≤ ‖f‖
  apply le_of_not_gt
  intro h
  have hg : 0 < ‖g‖ := lt_of_le_of_lt (norm_nonneg f) h
  have hh : ‖g‖^2 = ∑ k ∈ s, (a * r^k * ⟪f, v k⟫_ℝ) * ⟪g, v k⟫_ℝ := by
    calc
      _ = ⟪g, (∑ k ∈ s, (a * r^k * ⟪f, v k⟫_ℝ) • v k : H)⟫_ℝ := (real_inner_self_eq_norm_sq g).symm
      _ = _ := by simp [inner_sum, real_inner_smul_right]
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul (r := fun k => (a * r^k * ⟪f, v k⟫_ℝ) * ⟪g, v k⟫_ℝ)
    (f := fun k => a * (⟪f, v k⟫_ℝ)^2) (g := fun k => a * (⟪g, v k⟫_ℝ)^2)
    s (fun _ _ => by positivity) (fun _ _ => by positivity) (fun k _ => by
      have hk : (r^k)^2 ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ hr hr')
      calc
        _ = (r^k)^2 * ((a * (⟪f, v k⟫_ℝ)^2) * (a * (⟪g, v k⟫_ℝ)^2)) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hk)
  rw [← hh] at cs
  have hp := mul_le_mul (hB f s) (hB g s) (sum_nonneg fun i hi => by positivity) (sq_nonneg _)
  have hsq : ‖g‖^2 ≤ ‖f‖^2 := (le_of_mul_le_mul_right (a := ‖g‖^2) (by simpa [pow_two] using cs.trans hp) (by positivity))
  exact (not_lt_of_ge (sq_le_sq₀ (norm_nonneg g) (norm_nonneg f) |>.mp hsq)) h

noncomputable def rankTerm (a r : ℝ) (v : ℕ → H) (k : ℕ) : H →L[ℝ] H :=
  (a*r^k) • (((innerSL ℝ (v k)).smulRight (v k)))

lemma rank_apply (a r : ℝ) (v : ℕ → H) (k : ℕ) (f : H) :
    rankTerm a r v k f = (a*r^k*⟪f,v k⟫_ℝ) • v k := by
  simp [rankTerm, innerSL_apply_apply, real_inner_comm, mul_smul]

lemma norm_rankTerm (a r : ℝ) (v : ℕ → H) (k : ℕ) :
    ‖rankTerm a r v k‖ ≤ ‖a‖ * ‖r‖^k * ‖v k‖^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [rank_apply, norm_smul, norm_mul, norm_mul, norm_pow, pow_two]
  calc
    _ ≤ ‖a‖ * ‖r‖^k * (‖f‖ * ‖v k‖) * ‖v k‖ := by gcongr; exact norm_inner_le_norm _ _
    _ = _ := by ring

lemma rankSummable {a r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (v : ℕ → H)
    {B : ℝ} (hB : ∀ k, ‖v k‖^2 ≤ B) : Summable (fun k => ‖rankTerm a r v k‖) := by
  refine ((summable_geometric_of_lt_one hr hr').mul_left (‖a‖ * B)).of_nonneg_of_le (fun k => norm_nonneg _) fun k => ?_
  refine (norm_rankTerm a r v k).trans ?_
  rw [Real.norm_eq_abs r, abs_of_nonneg hr]
  calc
    _ ≤ ‖a‖ * r^k * B := by gcongr; exact hB k
    _ = _ := by ring

noncomputable def top (a r : ℝ) (v : ℕ → H) : H →L[ℝ] H := ∑' k, rankTerm a r v k

lemma top_apply {a r : ℝ} {v : ℕ → H} (hS : Summable (fun k => ‖rankTerm a r v k‖)) (f : H) :
    HasSum (fun k => (a*r^k*⟪f,v k⟫_ℝ) • v k) (top a r v f) := by
  have h := (ContinuousLinearMap.apply ℝ H f).hasSum (Summable.of_norm hS).hasSum
  exact h.congr_fun fun k => (rank_apply a r v k f).symm

lemma top_ae {a r : ℝ} {v : ℕ → H} (hS : Summable (fun k => ‖rankTerm a r v k‖)) (f : H)
    {p : ℕ → ℝ → ℝ} (hp : ∀ k, ((v k : H) : ℝ → ℝ) =ᵐ[halfLineMeasure] p k) :
    ∀ᵐ x ∂halfLineMeasure, HasSum (fun k => (a*r^k*⟪f,v k⟫_ℝ)*p k x) (top a r v f x) := by
  let u : ℕ → H := fun k => (a*r^k*⟪f,v k⟫_ℝ) • v k
  have hs : Summable (fun k => ‖u k‖) := by
    refine (hS.mul_right ‖f‖).of_nonneg_of_le (fun k => norm_nonneg _) fun k => ?_
    dsimp [u]
    rw [← rank_apply a r v k f]
    exact (rankTerm a r v k).le_opNorm f
  have hh := Lp.hasSum_coeFn_tsum (f := u) (tsum_enorm_ne_top_iff_summable_norm.mpr hs)
  have hsm : ∀ᵐ x ∂halfLineMeasure, ∀ k, u k x = (a*r^k*⟪f,v k⟫_ℝ)*p k x := ae_all_iff.mpr fun k => ae_smul (hp k) _
  have hv : (∑' k, u k) = top a r v f := (top_apply hS f).tsum_eq
  rw [hv] at hh
  filter_upwards [hh, hsm] with x hx hsm'
  exact hx.congr_fun fun k => (hsm' k).symm

lemma top_symm {a r : ℝ} {v : ℕ → H} (hS : Summable (fun k => ‖rankTerm a r v k‖)) (f g : H) :
    ⟪top a r v f,g⟫_ℝ = ⟪f,top a r v g⟫_ℝ := by
  rw [← real_inner_comm (top a r v f) g]
  have h := (innerSL ℝ g).hasSum (top_apply hS f)
  have h' := (innerSL ℝ f).hasSum (top_apply hS g)
  apply h.unique
  refine h'.congr_fun fun k => ?_
  simp only [innerSL_apply_apply, real_inner_smul_right]
  ring

lemma rank_weight_bound {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (v : ℕ → H)
    (hB : ∀ k, ‖v k‖^2 ≤ 1/a) (f : H) : ∀ k, ‖a*r^k*⟪f,v k⟫_ℝ‖ ≤ (a*‖f‖*(1+1/a))*r^k := by
  intro k
  have h0 : ‖v k‖ ≤ 1+1/a := by nlinarith [hB k, sq_nonneg (‖v k‖ - 1/2)]
  rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs a, abs_of_pos ha, Real.norm_eq_abs r, abs_of_nonneg hr]
  calc
    _ ≤ a*r^k*(‖f‖*‖v k‖) := by gcongr; exact norm_inner_le_norm _ _
    _ ≤ a*r^k*(‖f‖*(1+1/a)) := by gcongr
    _ = _ := by ring

noncomputable def baseT (a : ℝ) (ha : 1/2 < a) : H →L[ℝ] H := top a (ratio a) (vp a (by linarith))
lemma baseS (a : ℝ) (ha : 1/2 < a) (ha' : 0 < a) :
    Summable (fun k => ‖rankTerm a (ratio a) (vp a ha') k‖) :=
  rankSummable (ratio_mem ha).1 (ratio_mem ha).2 _ (vp_norm ha')
lemma base_ae (a : ℝ) (ha : 1/2 < a) (ha' : 0 < a) (f : H) :
    ∀ᵐ x ∂halfLineMeasure, HasSum (fun k => (a*(ratio a)^k*⟪f,vp a ha' k⟫_ℝ)*pk a k x) (baseT a ha f x) :=
  top_ae (baseS a ha ha') f (fun k => (pk_mem ha' k).coeFn_toLp)
lemma base_contract (a : ℝ) (ha : 1/2 < a) (f : H) : ‖baseT a ha f‖ ≤ ‖f‖ := by
  have ha' : 0 < a := by linarith
  apply le_of_tendsto (top_apply (baseS a ha ha') f).tendsto_sum_nat.norm
  exact Eventually.of_forall fun n => pk_contract ha' (ratio_mem ha).1 (ratio_mem ha).2.le (pk_bessel ha') f (Finset.range n)

lemma e_mem {t : ℝ} (ht : 0 < t) : MemLp (fm t) 2 halfLineMeasure := by simpa using expLp_facts 0 ht
noncomputable def e (t : ℝ) (ht : 0 < t) : H := (e_mem ht).toLp (fm t)
lemma he (t : ℝ) (ht : 0 < t) : ((e t ht : H) : ℝ → ℝ) =ᵐ[halfLineMeasure] fm t := (e_mem ht).coeFn_toLp
lemma fm_inner (s t : ℝ) (hs : 0 < s) (ht : 0 < t) : ⟪e s hs, e t ht⟫_ℝ = (s+t)⁻¹ := by
  rw [inner_congr (he s hs) (he t ht)]
  simp_rw [fm, ← Real.exp_add, show ∀ x : ℝ, -s*x + -t*x = -(s+t)*x by intro x; ring]
  simpa [one_div] using gamma_int 0 (by positivity : 0 < s+t)

lemma base_exp (a : ℝ) (ha : 1/2 < a) (t : ℝ) (ht : 0 < t) (ht' : 0 < (a*t+1/4)/(a+t)) :
    baseT a ha (e t ht) = (a/(a+t)) • e ((a*t+1/4)/(a+t)) ht' := by
  have ha' : 0 < a := by linarith
  apply Lp.ext
  filter_upwards [base_ae a ha ha' (e t ht), ae_smul (he _ ht') (a/(a+t))] with x hx hy
  have hs := pk_laplace_hasSum ha ht x
  have hval (k : ℕ) : ⟪e t ht, vp a ha' k⟫_ℝ = ∫ y, pk a k y * fm t y ∂halfLineMeasure := by
    rw [real_inner_comm (vp a ha' k) (e t ht)]
    exact inner_congr (pk_mem ha' k).coeFn_toLp (he t ht)
  simp_rw [hval] at hx
  exact (hx.unique hs).trans hy.symm

lemma base_lag (a : ℝ) (ha : 1/2 < a) (n : ℕ) :
    baseT a ha ((lag_mem n).toLp (laguerreFunction n)) =
      ((a/(a+1/2)) * (1+(-1/(a+1/2)))^n) • (lag_mem n).toLp (laguerreFunction n) := by
  let u := (lag_mem n).toLp (laguerreFunction n)
  have ha' : 0 < a := by linarith
  apply Lp.ext
  filter_upwards [base_ae a ha ha' u, ae_smul (lag_mem n).coeFn_toLp ((a/(a+1/2)) * (1+(-1/(a+1/2)))^n)] with x hx hy
  have hval (k : ℕ) : ⟪u, vp a ha' k⟫_ℝ = ∫ y, pk a k y * laguerreFunction n y ∂halfLineMeasure := by
    rw [real_inner_comm (vp a ha' k) u]
    exact inner_congr (pk_mem ha' k).coeFn_toLp (lag_mem n).coeFn_toLp
  simp_rw [hval] at hx
  exact (hx.unique (pk_eigen ha x n)).trans hy.symm

lemma fm_tendsto {t : ℝ} (ht : 0 < t) (u : ℕ → ℝ) (hu : ∀ n, 0 < u n)
    (hlim : Tendsto u atTop (𝓝 t)) : Tendsto (fun n => e (u n) (hu n)) atTop (𝓝 (e t ht)) := by
  have J (n : ℕ) : ‖e (u n) (hu n) - e t ht‖^2 = (u n + u n)⁻¹ + (t+t)⁻¹ - 2*(u n + t)⁻¹ := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, fm_inner, fm_inner, fm_inner]
    ring
  have hh : Tendsto (fun n => ‖e (u n) (hu n) - e t ht‖^2) atTop (𝓝 0) := by
    simp_rw [J]
    have h1 := (hlim.add hlim).inv₀ (show t+t ≠ 0 by positivity)
    have h2 := (hlim.add_const t).inv₀ (show t+t ≠ 0 by positivity)
    convert (h1.add_const (t+t)⁻¹).sub (h2.const_mul 2) using 1
    ring
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hh) (ε^2) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hn
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hn

noncomputable def aa (n : ℕ) : ℝ := n+1
noncomputable def uu (t : ℝ) (n : ℕ) : ℝ := (aa n*t+1/4)/(aa n+t)
lemma aa_pos (n : ℕ) : 1/2 < aa n := by unfold aa; linarith [Nat.cast_nonneg (α := ℝ) n]
lemma uu_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < uu t n := by unfold uu aa; positivity

lemma rates_tendsto {t : ℝ} (ht : 0 < t) : Tendsto (uu t) atTop (𝓝 t) ∧
    Tendsto (fun n => aa n/(aa n+t)) atTop (𝓝 1) := by
  have hA : Tendsto aa atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n => (aa n+t)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ t hA)
  constructor
  · have eq : uu t = fun n => t + (1/4-t^2)*(aa n+t)⁻¹ := by
      funext n
      unfold uu
      have hpos : 0 < aa n+t := by unfold aa; positivity
      field_simp
      ring
    rw [eq]
    simpa using (hh.const_mul (1/4-t^2)).const_add t
  · have eq : ∀ n, aa n/(aa n+t) = 1 - t*(aa n+t)⁻¹ := by
      intro n
      have hpos : 0 < aa n+t := by unfold aa; positivity
      field_simp
      ring
    simp_rw [eq]
    simpa using tendsto_const_nhds.sub (hh.const_mul t)

lemma dense_fm : Dense (Submodule.span ℝ (Set.range fun n : ℕ => e (n+1) (by positivity)) : Set H) := by
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range fun n : ℕ => e (n+1) (by positivity))
  change Dense (S : Set H)
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let hR : halfLineMeasure.Regular := by unfold halfLineMeasure; infer_instance
  obtain ⟨g, hg, hgdist, hgc, hgm⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ENNReal) ≠ ⊤) (ε := ENNReal.ofReal (ε/2)) (by simp [hε])
  let G := hgm.toLp g
  have hd : ‖f-G‖ ≤ ε/2 := by
    rw [Lp.norm_def]
    have hfg : ((f-G : H) : ℝ → ℝ) =ᵐ[halfLineMeasure] fun x => f x - g x := by
      filter_upwards [Lp.coeFn_sub f G, hgm.coeFn_toLp] with x hx hy
      simpa [Pi.sub_apply, G, hy] using hx
    rw [eLpNorm_congr_ae hfg]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hgdist
  obtain ⟨M, hM⟩ := hg.isBounded.bddAbove
  have hg0 (x : ℝ) (hx : M < x) : g x = 0 := by
    by_contra hn
    exact (not_le_of_gt hx) (hM (subset_tsupport g hn))
  let F : ℝ → ℝ := fun y => if y ≤ 0 then 0 else g (-Real.log y) / y
  have hF : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : 0 < y
    · have heq : F =ᶠ[𝓝 y] (fun z : ℝ => g (-Real.log z) / z) := by
        filter_upwards [Ioi_mem_nhds hy] with z hz
        exact if_neg (not_le_of_gt hz)
      exact ((hgc.continuousAt.comp ((Real.continuousAt_log hy.ne').neg)).div continuousAt_id hy.ne').congr heq.symm
    · have heq : F =ᶠ[𝓝 y] (fun _ => 0) := by
        filter_upwards [Iio_mem_nhds (lt_of_le_of_lt (not_lt.mp hy) (Real.exp_pos (-M)))] with z hz
        change z < Real.exp (-M) at hz
        by_cases h : z ≤ 0
        · exact if_pos h
        · have hz' : Real.log z < -M := (Real.log_lt_iff_lt_exp (lt_of_not_ge h)).mpr hz
          simp [F, h, hg0 _ (by linarith : M < -Real.log z)]
      exact continuousAt_const.congr heq.symm
  let δ := ε / (4 * (1 + ‖e 1 (by norm_num)‖))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 F hF.continuousOn δ hδ
  let v : H := ∑ k ∈ p.support, p.coeff k • e (k+1) (by positivity)
  refine ⟨v, Submodule.sum_mem _ (fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)), ?_⟩
  have hveq : ((v : H) : ℝ → ℝ) =ᵐ[halfLineMeasure] fun x => fm 1 x * p.eval (fm 1 x) := by
    have Hk (k : ℕ) : (((p.coeff k • e (k+1) (by positivity) : H)) : ℝ → ℝ) =ᵐ[halfLineMeasure]
        fun x => p.coeff k * fm (k+1) x := ae_smul (he _ _) _
    filter_upwards [Lp.coeFn_fun_finsetSum p.support (fun k => p.coeff k • e (k+1) (by positivity)), ae_all_iff.mpr Hk] with x hx hk
    rw [hx, Polynomial.eval_eq_sum, Polynomial.sum, mul_sum]
    apply sum_congr rfl
    intro k hks
    rw [hk k]
    have hh : fm (k+1) x = fm 1 x * fm 1 x ^ k := by
      unfold fm
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hh]
    ring
  have hdist : ‖G-v‖ ≤ δ * ‖e 1 (by norm_num)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub G v, hgm.coeFn_toLp, hveq, he 1 (by norm_num), ae_half] with x hsub hx hv he' hpos
    have h1 : 0 < fm 1 x := Real.exp_pos _
    have h2 : fm 1 x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hflog : -Real.log (fm 1 x) = x := by simp [fm]
    have hfF : fm 1 x * F (fm 1 x) = g x := by dsimp [F]; rw [if_neg (not_le_of_gt h1), hflog]; field_simp
    rw [hsub, Pi.sub_apply, show G x = g x from hx, hv, he', ← hfF, ← mul_sub, norm_mul,
      Real.norm_eq_abs (fm 1 x), abs_of_pos h1]
    have h := hp (fm 1 x) ⟨h1.le,h2⟩
    calc
      _ ≤ fm 1 x * δ := mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs, abs_sub_comm] using h.le) h1.le
      _ = _ := mul_comm ..
  rw [dist_eq_norm]
  have hδ' : δ * ‖e 1 (by norm_num)‖ ≤ ε/4 := by
    dsimp [δ]
    have hd0 : 0 < 4 * (1 + ‖e 1 (by norm_num)‖) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hd0]
    nlinarith
  calc
    ‖f-v‖ ≤ ‖f-G‖ + ‖G-v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by linarith

lemma uniform_limit_span (T : ℕ → H →L[ℝ] H) (hT : ∀ n f, ‖T n f‖ ≤ ‖f‖)
    (v : ℕ → H) (hd : Dense (Submodule.span ℝ (Set.range v) : Set H))
    (hv : ∀ k, Tendsto (fun n => T n (v k)) atTop (𝓝 (v k))) (f : H) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, ‖f-T n f‖ < ε := by
  have hcore : ∀ g ∈ Submodule.span ℝ (Set.range v), Tendsto (fun n => T n g) atTop (𝓝 g) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hv k
    | zero => simp
    | add x y hx hy ihx ihy => simpa using ihx.add ihy
    | smul c x hx ih => simpa using ih.const_smul c
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp (hd f) _ (show 0 < ε/4 by positivity)
  have ht : ∀ᶠ n in atTop, dist (T n g) g < ε/4 := (Metric.tendsto_nhds.mp (hcore g hg)) _ (by positivity)
  obtain ⟨n, hn⟩ := ht.exists
  refine ⟨n, ?_⟩
  rw [dist_eq_norm] at hn hfg
  have hh : ‖g - T n g‖ = ‖T n g - g‖ := norm_sub_rev _ _
  have hz : ‖T n g - T n f‖ ≤ ‖f - g‖ := by rw [← map_sub, norm_sub_rev f g]; exact hT _ _
  have htri := norm_sub_le_norm_sub_add_norm_sub f g (T n f)
  have htri' := norm_sub_le_norm_sub_add_norm_sub g (T n g) (T n f)
  linarith

lemma base_close (f : H) (ε : ℝ) (hε : 0 < ε) : ∃ n, ‖f-baseT (aa n) (aa_pos n) f‖ < ε := by
  apply uniform_limit_span (fun n => baseT (aa n) (aa_pos n)) (fun n => base_contract _ _) _ dense_fm _ f ε hε
  intro k
  let t : ℝ := k+1
  have ht : 0 < t := by dsimp [t]; positivity
  change Tendsto (fun n : ℕ => baseT (aa n) (aa_pos n) (e t ht)) atTop (𝓝 (e t ht))
  have hs := rates_tendsto ht
  have h := hs.2.smul (fm_tendsto ht (uu t) (uu_pos ht) hs.1)
  simpa only [one_smul, base_exp _ _ t ht (uu_pos ht _), uu] using h

lemma pk_deriv_zero (a : ℝ) : deriv (pk a 0) = fun x => -a * pk a 0 x := by
  rw [show pk a 0 = fun x => Real.exp (-a*x) by funext x; simp [pk]]
  simpa [iteratedDeriv_one] using iteratedDeriv_exp_const_mul 1 (-a)

lemma pk_deriv_succ (a : ℝ) (k : ℕ) : deriv (pk a (k+1)) = fun x => a * pk a k x - a * pk a (k+1) x := by
  ext x
  have hf : HasDerivAt (fun y : ℝ => a*y) a x := by simpa using (hasDerivAt_id x).const_mul a
  have hh := ((hf.pow (k+1)).div_const (((k+1).factorial : ℕ) : ℝ)).mul (hf.neg.exp)
  have heq : ((fun x => ((fun y : ℝ => a*y) ^ (k+1)) x / ((k+1).factorial : ℝ)) * (fun x => Real.exp ((-(fun y : ℝ => a*y)) x))) = pk a (k+1) := by funext x; simp [pk]
  rw [heq] at hh
  rw [hh.deriv]
  simp [pk, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
  field_simp
  ring

lemma pk_diff (a : ℝ) (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (pk a k) := by unfold pk; fun_prop

lemma pk_bound {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hr' : r < 1) {x : ℝ} (hx : -(1:ℝ) ≤ x) (k n : ℕ) :
    ‖iteratedDeriv n (pk a k) x‖ ≤ (2*a)^n * Real.exp (2*a) * (r^k)⁻¹ * Real.exp (-(1-r)*a*|x|) := by
  induction n generalizing k with
  | zero =>
    rw [iteratedDeriv_zero, pow_zero, one_mul, pk, norm_mul, norm_div, norm_pow, norm_mul,
      Real.norm_eq_abs a, abs_of_pos ha, Real.norm_eq_abs x, Real.norm_eq_abs (Real.exp _), Real.abs_exp,
      Real.norm_eq_abs (k.factorial : ℝ), abs_of_pos (by positivity : 0 < (k.factorial : ℝ))]
    have hh := Real.pow_div_factorial_le_exp (r*(a*|x|)) (by positivity) k
    rw [mul_pow, mul_div_assoc] at hh
    have h1 : (a*|x|)^k / (k.factorial : ℝ) ≤ Real.exp (r*(a*|x|)) * (r^k)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm _ (r^k)]
      exact hh
    have h2 : r*(a*|x|)+(-a*x) ≤ 2*a + (-(1-r)*a*|x|) := by
      have hax : |x| - x ≤ 2 := by rcases le_total 0 x with hx' | hx' <;> simp [abs_of_nonneg, abs_of_nonpos, hx'] <;> linarith
      nlinarith [mul_le_mul_of_nonneg_left hax ha.le]
    calc
      _ ≤ Real.exp (r*(a*|x|)) * (r^k)⁻¹ * Real.exp (-a*x) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Real.exp (r*(a*|x|)+(-a*x)) * (r^k)⁻¹ := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (2*a + (-(1-r)*a*|x|)) * (r^k)⁻¹ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2) (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  | succ n ih =>
    have hD (j : ℕ) : ContDiffAt ℝ (n : WithTop ℕ∞) (pk a j) x := (pk_diff a j).contDiffAt.of_le (by exact_mod_cast le_top)
    rw [iteratedDeriv_succ']
    cases k with
    | zero =>
      rw [pk_deriv_zero, iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs (-a), abs_neg,
        abs_of_pos ha, pow_succ]
      calc
        _ ≤ a * ((2*a)^n * Real.exp (2*a) * (r^0)⁻¹ * Real.exp (-(1-r)*a*|x|)) := by gcongr; exact ih 0
        _ ≤ _ := by nlinarith only [mul_nonneg ha.le (by positivity : 0 ≤ (2*a)^n * Real.exp (2*a) * (r^0)⁻¹ * Real.exp (-(1-r)*a*|x|))]
    | succ k =>
      rw [pk_deriv_succ]
      change ‖iteratedDeriv n ((fun y => a * pk a k y) - (fun y => a * pk a (k+1) y)) x‖ ≤ _
      rw [iteratedDeriv_sub (contDiffAt_const.mul (hD k)) (contDiffAt_const.mul (hD (k+1))),
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      have hkr : (r^k)⁻¹ ≤ (r^(k+1))⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity), pow_succ]
        exact mul_le_of_le_one_right (by positivity) hr'.le
      have hk : ‖iteratedDeriv n (pk a k) x‖ ≤ (2*a)^n * Real.exp (2*a) * (r^(k+1))⁻¹ * Real.exp (-(1-r)*a*|x|) := (ih k).trans (by gcongr)
      calc
        _ ≤ ‖a * iteratedDeriv n (pk a k) x‖ + ‖a * iteratedDeriv n (pk a (k+1)) x‖ := norm_sub_le _ _
        _ ≤ a * ((2*a)^n * Real.exp (2*a) * (r^(k+1))⁻¹ * Real.exp (-(1-r)*a*|x|)) +
            a * ((2*a)^n * Real.exp (2*a) * (r^(k+1))⁻¹ * Real.exp (-(1-r)*a*|x|)) := by
          simp only [norm_mul, Real.norm_eq_abs a, abs_of_pos ha]
          exact add_le_add (mul_le_mul_of_nonneg_left hk ha.le) (mul_le_mul_of_nonneg_left (ih (k+1)) ha.le)
        _ = _ := by rw [pow_succ (2*a)]; ring

noncomputable def cut (x : ℝ) := Real.smoothTransition (x+1)
lemma cut_diff : ContDiff ℝ (⊤ : ℕ∞) cut := Real.smoothTransition.contDiff.comp (contDiff_id.add (contDiff_const (c := (1:ℝ))))

lemma cut_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedDeriv n cut x‖ ≤ C := by
  have hc : Continuous (fun x => ‖iteratedDeriv n cut x‖) := (cut_diff.continuous_iteratedDeriv n (by exact_mod_cast le_top)).norm
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).bddAbove_image hc.continuousOn
  use max 1 B, by positivity
  intro x
  by_cases hx : x ∈ Icc (-1 : ℝ) 0
  · exact (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  · have hle : ‖iteratedDeriv n cut x‖ ≤ 1 := by
      have hh : x < -1 ∨ 0 < x := by
        by_cases h : x < -1
        · exact Or.inl h
        · exact Or.inr (lt_of_not_ge fun hx' => hx ⟨le_of_not_gt h, hx'⟩)
      rcases hh with h | h
      · have hz : cut =ᶠ[𝓝 x] (fun _ => 0) := by
          filter_upwards [Iio_mem_nhds h] with y hy
          exact Real.smoothTransition.zero_of_nonpos (by have hy' : y < -1 := hy; linarith)
        rw [hz.iteratedDeriv_eq n]
        cases n <;> simp
      · have hz : cut =ᶠ[𝓝 x] (fun _ => 1) := by
          filter_upwards [Ioi_mem_nhds h] with y hy
          exact Real.smoothTransition.one_of_one_le (by have hy' : 0 < y := hy; linarith)
        rw [hz.iteratedDeriv_eq n]
        cases n <;> simp [iteratedDeriv_const]
    exact hle.trans (le_max_left _ _)

lemma cutpk_bound {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hr' : r < 1)
    (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k x, ‖iteratedDeriv n (fun x => cut x * pk a k x) x‖ ≤ C * (r^k)⁻¹ * Real.exp (-(1-r)*a*|x|) := by
  choose B hB₀ hB' using cut_bound
  let C := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * B i * ((2*a)^(n-i) * Real.exp (2*a))
  have hC : 0 ≤ C := sum_nonneg (fun i hi => mul_nonneg (mul_nonneg (by positivity) (hB₀ i)) (by positivity))
  use C, hC
  intro k x
  by_cases hx : -1 ≤ x
  · rw [iteratedDeriv_fun_mul (cut_diff.contDiffAt.of_le (by exact_mod_cast le_top)) ((pk_diff a k).contDiffAt.of_le (by exact_mod_cast le_top))]
    dsimp [C]
    rw [sum_mul, sum_mul]
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), ‖(n.choose i : ℝ) * iteratedDeriv i cut x * iteratedDeriv (n-i) (pk a k) x‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        simp only [norm_mul, Real.norm_natCast]
        calc
          _ ≤ (n.choose i : ℝ) * B i * ((2*a)^(n-i) * Real.exp (2*a) * (r^k)⁻¹ * Real.exp (-(1-r)*a*|x|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hB' i x) (by positivity)) (pk_bound ha hr hr' hx k (n-i)) (norm_nonneg _) (mul_nonneg (by positivity) (hB₀ i))
          _ = _ := by ring
  · have hz : (fun y => cut y * pk a k y) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds (lt_of_not_ge hx)] with y hy
      have hy' : y < -1 := hy
      simp [cut, Real.smoothTransition.zero_of_nonpos (by linarith : y+1 ≤ 0)]
    rw [hz.iteratedDeriv_eq n]
    cases n <;> simp <;> positivity

lemma schwartz_series (G : ℕ → ℝ → ℝ) (hG : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (G k))
    {s d : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (hd : 0 < d)
    (hB : ∀ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ k x, ‖iteratedDeriv n (G k) x‖ ≤ C * s^k * Real.exp (-d*|x|)) :
    ∃ φ : SchwartzMap ℝ ℝ, ∀ x, φ x = ∑' k, G k x := by
  choose C hC hC' using hB
  have hS (n : ℕ) : Summable (fun k : ℕ => C n * s^k) := (summable_geometric_of_lt_one hs hs').mul_left _
  have hc (n k : ℕ) : 0 ≤ C n * s^k := mul_nonneg (hC n) (pow_nonneg hs k)
  have hU (n k : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ n (G k) x‖ ≤ C n * s^k := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hC' n k x).trans (mul_le_of_le_one_right (hc n k) (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hd.le (abs_nonneg x)])))
  refine ⟨⟨fun x => ∑' k, G k x, contDiff_tsum (N := ⊤) hG (fun n _ => hS n) (fun n k x _ => hU n k x), ?_⟩, fun x => rfl⟩
  intro l n
  let D := (∑' k : ℕ, C n * s^k)
  have hD : 0 ≤ D := tsum_nonneg (hc n)
  refine ⟨D * ((l.factorial : ℝ) / d^l), fun x => ?_⟩
  have hN : ‖iteratedFDeriv ℝ n (fun x => ∑' k, G k x) x‖ ≤ D * Real.exp (-d*|x|) := by
    rw [iteratedFDeriv_tsum_apply (N := ⊤) hG (fun n _ => hS n) (fun n k x _ => hU n k x) (by simp)]
    have hw : Summable (fun k => ‖iteratedFDeriv ℝ n (G k) x‖) := (hS n).of_nonneg_of_le (fun k => norm_nonneg _) (fun k => hU n k x)
    refine (norm_tsum_le_tsum_norm hw).trans ?_
    dsimp [D]
    rw [← tsum_mul_right]
    apply hw.tsum_le_tsum _ ((hS n).mul_right _)
    intro k
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC' n k x
  have hp : |x|^l * Real.exp (-d*|x|) ≤ (l.factorial : ℝ) / d^l := by
    have hh := Real.pow_div_factorial_le_exp (d*|x|) (by positivity) l
    rw [mul_pow, div_le_iff₀ (by positivity : 0 < (l.factorial : ℝ))] at hh
    rw [le_div_iff₀ (by positivity : 0 < d^l)]
    have hE : Real.exp (d*|x|) * Real.exp (-d*|x|) = 1 := by rw [← Real.exp_add]; simp
    calc
      _ = (d^l * |x|^l) * Real.exp (-d*|x|) := by ring
      _ ≤ (Real.exp (d*|x|) * (l.factorial : ℝ)) * Real.exp (-d*|x|) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by rw [show ∀ a b c : ℝ, (a*b)*c = b*(a*c) by intros; ring, hE, mul_one]
  rw [Real.norm_eq_abs]
  calc
    _ ≤ |x|^l * (D * Real.exp (-d*|x|)) := mul_le_mul_of_nonneg_left hN (by positivity)
    _ = D * (|x|^l * Real.exp (-d*|x|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hD

lemma weighted_smooth {a r M : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hr' : r < 1)
    (w : ℕ → ℝ) (hw : ∀ k, ‖w k‖ ≤ M * r^k) :
    ∃ φ : SchwartzMap ℝ ℝ, ∀ x ≥ 0, φ x = ∑' k, w k * pk a k x := by
  obtain ⟨R, hrR, hR⟩ := exists_between hr'
  have hr0 : 0 < R := hr.trans_lt hrR
  have hM : 0 ≤ M := by simpa using (norm_nonneg (w 0)).trans (hw 0)
  obtain ⟨φ, hφ⟩ := schwartz_series (fun k x => w k * (cut x * pk a k x)) (fun k => contDiff_const.mul (cut_diff.mul (pk_diff a k)))
    (s := r/R) (d := (1-R)*a) (by positivity) ((div_lt_one hr0).mpr hrR) (by positivity : 0 < (1-R)*a) (by
      intro n
      obtain ⟨C, hC, hB'⟩ := cutpk_bound ha hr0 hR n
      refine ⟨M*C, by positivity, ?_⟩
      intro k x
      rw [iteratedDeriv_const_mul_field, norm_mul]
      calc
        _ ≤ (M*r^k)*(C*(R^k)⁻¹*Real.exp (-(1-R)*a*|x|)) := mul_le_mul (hw k) (hB' k x) (norm_nonneg _) (by positivity)
        _ = _ := by rw [div_pow, div_eq_mul_inv (r^k)]; ring)
  use φ
  intro x hx
  rw [hφ]
  simp [cut, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x+1)]

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_395566.main := by
  intro f hf hc ε hε
  obtain ⟨n, hn⟩ := base_close f ε hε
  let a := aa n
  have ha : 1/2 < a := aa_pos n
  have ha' : 0 < a := by linarith
  let w : ℕ → ℝ := fun k => a*(ratio a)^k*⟪f, vp a ha' k⟫_ℝ
  obtain ⟨φ, hφ⟩ := weighted_smooth ha' (ratio_mem ha).1 (ratio_mem ha).2 w
    (rank_weight_bound ha' (ratio_mem ha).1 _ (vp_norm ha') f)
  refine ⟨φ, baseT a ha f, ?_, ?_, ?_, hn⟩
  · intro x hx
    rw [hφ x hx]
    apply tsum_nonneg
    intro k
    have hI : 0 ≤ ⟪f, vp a ha' k⟫_ℝ := by
      change 0 ≤ ⟪f, (pk_mem ha' k).toLp (pk a k)⟫_ℝ
      rw [inner_congr Filter.EventuallyEq.rfl (pk_mem ha' k).coeFn_toLp]
      apply integral_nonneg_of_ae
      filter_upwards [ae_half, hf] with y hy hfy using mul_nonneg hfy (pk_nonneg ha'.le hy k)
    exact mul_nonneg (mul_nonneg (mul_nonneg ha'.le (pow_nonneg (ratio_mem ha).1 _)) hI) (pk_nonneg ha'.le hx k)
  · filter_upwards [ae_half, base_ae a ha ha' f] with x hx hs
    exact hs.tsum_eq.symm.trans (hφ x hx).symm
  · intro j
    let u := (lag_mem j).toLp (laguerreFunction j)
    have hcj (g : H) : laguerreCoeff g j = ⟪g,u⟫_ℝ := (inner_congr Filter.EventuallyEq.rfl (lag_mem j).coeFn_toLp).symm
    rw [hcj, show ⟪baseT a ha f,u⟫_ℝ = ⟪f,baseT a ha u⟫_ℝ from top_symm (baseS a ha ha') f u,
      show baseT a ha u = ((a/(a+1/2)) * (1+(-1/(a+1/2)))^j) • u from base_lag a ha j,
      real_inner_smul_right, ← hcj]
    have hq : 0 ≤ 1+(-1/(a+1/2)) := by
      have h : (1:ℝ)/(a+1/2) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      rw [neg_div]
      linarith
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hq _)) (hc j)
