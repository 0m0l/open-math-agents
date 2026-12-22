import OMAStatements.S_mo_216198

/-!
# Prime factors in residue classes and sums of two squares

Reduction mo-216198.R2, credited to i-qedaudit. The fixed-threshold central limit input
uses the number of distinct prime factors of each integer for normalization. The sharp
zero-cutoff count is the Möbius inversion of the classical two-square counting function.
The original problem is https://mathoverflow.net/questions/216198.
-/

namespace OMA.R_mo_216198_R2
open OMA.S_mo_216198 Filter MeasureTheory
open scoped Topology Classical BigOperators ArithmeticFunction

/-- A central limit theorem at fixed thresholds, normalized using the number of prime factors of each integer. -/
def H1 : Prop :=
  ∀ (k t : ℕ), 2 ≤ k → t < 2^(k-1) →
    let p : ℝ := 1/(2:ℝ)^(k-1)
    ∀ u : ℝ, Tendsto (fun X : ℕ => density X (fun n =>
      ((classCount n k t:ℝ) - p*primeCount n) / Real.sqrt (p*(1-p)*primeCount n) ≤ u))
      atTop (𝓝 (gaussianCDF u))

/-- Landau--Ramanujan's asymptotic for positive integers representable as sums of two squares. -/
def H2 : Prop :=
  let B := fun Y : ℕ => (((Finset.Icc 1 Y).filter (fun n => ∃ x y : ℕ, n = x^2+y^2)).card : ℝ)
  Tendsto (fun X : ℕ => B X * Real.sqrt (Real.log X)/X) atTop (𝓝 (Real.sqrt (8 * ∏' q : ℕ, if q.Prime ∧ q % 4 = 3 then (1 - ((q : ℝ)^2)⁻¹)⁻¹ else 1) / 4))

/-- Convergence, in ordinary integer order, to the reciprocal of L(1,χ₄). -/
def H3 : Prop :=
  let w := fun d : ℕ => ((ArithmeticFunction.moebius d * ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ)
  Tendsto (fun D : ℕ => ∑ d ∈ Finset.Ioc 0 D, w d/d) atTop (𝓝 (4/Real.pi))

/-- The contribution of large divisors in the Möbius inversion of the two-square counting function. -/
def H4 : Prop :=
  let B := fun Y : ℕ => (((Finset.Icc 1 Y).filter (fun n => ∃ x y : ℕ, n = x^2+y^2)).card : ℝ)
  let w := fun d : ℕ => ((ArithmeticFunction.moebius d * ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
    |(∑ d ∈ Finset.Ioc D X, w d * B (X/d)) * Real.sqrt (Real.log X)/X| < ε

theorem good_factors_iff (n : ℕ) : classCount n 2 0 = 0 ↔
    ∀ q ∈ n.primeFactors, q % 4 ≠ 1 := by
  simp [classCount, Finset.filter_eq_empty_iff]

theorem good_factors_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    classCount (m*n) 2 0 = 0 ↔ classCount m 2 0 = 0 ∧ classCount n 2 0 = 0 := by
  simp [good_factors_iff, Nat.primeFactors_mul hm hn, Finset.mem_union, or_imp, forall_and]

theorem good_factors_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    classCount (p^j) 2 0 = 0 ↔ j = 0 ∨ p % 4 ≠ 1 := by
  cases j <;> simp [good_factors_iff, Nat.primeFactors_pow_succ, hp.primeFactors]

theorem two_squares_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (∃ x y : ℕ, p^j = x^2+y^2) ↔ p % 4 ≠ 3 ∨ Even j := by
  let : Fact p.Prime := ⟨hp⟩
  cases j with
  | zero => simp [Nat.eq_sq_add_sq_iff]
  | succ j =>
    simp only [Nat.eq_sq_add_sq_iff, Nat.primeFactors_pow_succ, hp.primeFactors,
      Finset.mem_singleton, forall_eq]
    rw [padicValNat.pow, padicValNat.self hp.one_lt, mul_one]
    tauto

theorem two_squares_coprime_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : m.Coprime n) :
    (∃ x y : ℕ, m*n = x^2+y^2) ↔ (∃ x y : ℕ, m = x^2+y^2) ∧ (∃ x y : ℕ, n = x^2+y^2) := by
  constructor
  · intro h
    have left {a b : ℕ} (hA : a ≠ 0) (hB : b ≠ 0) (cab : a.Coprime b)
        (H : ∃ x y : ℕ, a*b = x^2+y^2) : ∃ x y : ℕ, a = x^2+y^2 := by
      apply Nat.eq_sq_add_sq_iff.mpr
      intro q hq h3
      have qp := Nat.prime_of_mem_primeFactors hq
      let : Fact q.Prime := ⟨qp⟩
      have hnb : ¬q ∣ b := fun ht => Nat.not_coprime_of_dvd_of_dvd qp.one_lt
        (Nat.dvd_of_mem_primeFactors hq) ht cab
      have mem : q ∈ (a*b).primeFactors := by
        rw [Nat.primeFactors_mul hA hB]
        exact Finset.mem_union_left _ hq
      have e := Nat.eq_sq_add_sq_iff.mp H q mem h3
      simpa [padicValNat.mul hA hB, padicValNat.eq_zero_of_not_dvd hnb] using e
    exact ⟨left hm hn hc h, left hn hm hc.symm (by simpa [mul_comm] using h)⟩
  · rintro ⟨⟨a,b,hm'⟩,⟨c,d,hn'⟩⟩
    exact Nat.sq_add_sq_mul hm' hn'

set_option maxHeartbeats 1200000 in
/-- The two Euler products differ exactly by the real character modulo four, also after inversion. -/
theorem coefficient_relations :
    let A : ArithmeticFunction ℤ :=
      ⟨fun n => if n ≠ 0 ∧ classCount n 2 0 = 0 then 1 else 0, by simp⟩
    let B : ArithmeticFunction ℤ :=
      ⟨fun n => if n ≠ 0 ∧ (∃ x y : ℕ, n = x^2+y^2) then 1 else 0, by simp⟩
    let C : ArithmeticFunction ℤ := ⟨fun n => ZMod.χ₄ (n : ZMod 4), by simp⟩
    let M := ArithmeticFunction.moebius.pmul C
    B = A*C ∧ A = M*B := by
  intro A B C M
  have hA : A.IsMultiplicative := by
    apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    constructor
    · simp [A, classCount, Nat.not_prime_one]
    · intro m n hm hn _
      change (if m*n ≠ 0 ∧ _ then _ else _) = (if m ≠ 0 ∧ _ then _ else _) * (if n ≠ 0 ∧ _ then _ else _)
      simp [hm, hn, good_factors_mul hm hn, ite_and] <;> split_ifs <;> rfl
  have hB : B.IsMultiplicative := by
    apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    constructor
    · simp [B, Nat.eq_sq_add_sq_iff]
    · intro m n hm hn hc
      change (if m*n ≠ 0 ∧ _ then _ else _) = (if m ≠ 0 ∧ _ then _ else _) * (if n ≠ 0 ∧ _ then _ else _)
      simp [hm, hn, two_squares_coprime_mul hm hn hc, ite_and] <;> split_ifs <;> rfl
  have cMul (u v : ℕ) : C (u*v) = C u * C v := by
    change ZMod.χ₄ ((u*v : ℕ) : ZMod 4) = _
    rw [Nat.cast_mul, map_mul]
    rfl
  have hC : C.IsMultiplicative := ⟨by simp [C], fun {u v} _ => cMul u v⟩
  have hM : M.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.pmul hC
  have hInv : A = M*B := by
    apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers A hA _ (hM.mul hB)).mpr
    intro p i hp
    cases i with
    | zero => simp [hA, hM.mul hB]
    | succ k =>
      have recStep : (M*B) (p^(k+1)) = B (p^(k+1)) - C p * B (p^k) := by
        rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun u v => M u * B v),
          Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', Finset.sum_range_succ']
        have zero (i : ℕ) : M (p^(i+1+1)) = 0 := by
          simp [M, ArithmeticFunction.pmul_apply, ArithmeticFunction.moebius_apply_prime_pow hp (by omega : i+1+1 ≠ 0)]
        simp only [zero, zero_mul, Finset.sum_const_zero, zero_add, pow_zero, pow_one, Nat.div_one]
        rw [← Nat.pow_sub_one hp.ne_zero (Nat.succ_ne_zero k)]
        have hMp : M p = - C p := by
          change ArithmeticFunction.moebius p * C p = _
          rw [ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]
        simp only [Nat.succ_sub_one, hM.map_one, one_mul, hMp, neg_mul]
        ring
      rw [recStep]
      have evalA (j : ℕ) : A (p^j) = if j = 0 ∨ p % 4 ≠ 1 then 1 else 0 := by
        simp [A, hp.ne_zero, good_factors_prime_pow hp]
      have evalB (j : ℕ) : B (p^j) = if p % 4 ≠ 3 ∨ Even j then 1 else 0 := by
        simp [B, hp.ne_zero, two_squares_prime_pow hp]
      rw [evalA, evalB, evalB]
      change _ = _ - ZMod.χ₄ (p : ZMod 4) * _
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      rcases hp.eq_two_or_odd' with h | h
      · subst p; norm_num
      · have hodd := Nat.odd_iff.mp h
        rcases Nat.odd_mod_four_iff.mp hodd with h1 | h3
        · simp [h1, hodd]
        · by_cases par : Even k <;> simp [h3, hodd, Nat.even_add_one, par]
  have hu : M*C = 1 := by
    ext n
    have ht : (M*C) n = ((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n) * C n := by
      simp only [ArithmeticFunction.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro z hz
      obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hz
      have hne : z.2 ≠ 0 := by intro hh; simp [hh] at he; exact hn he.symm
      rw [← he, cMul]
      simp [M, ArithmeticFunction.pmul_apply, ArithmeticFunction.zeta_apply, hne, mul_comm, mul_left_comm]
    rw [ht, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    by_cases hn : n = 1 <;> simp [hn, C]
  refine ⟨?_, hInv⟩
  rw [hInv]
  calc B = (M*C)*B := by rw [hu, one_mul]
       _ = M*B*C := by ac_rfl

/-- Exact summatory inverse, in which the inner count is over integers, not representations. -/
theorem zero_cutoff_sum (X : ℕ) :
    (((Finset.Icc 1 X).filter (fun n => classCount n 2 0 = 0)).card : ℤ) =
    ∑ d ∈ Finset.Ioc 0 X, (ArithmeticFunction.moebius d * ZMod.χ₄ (d : ZMod 4)) *
      (((Finset.Icc 1 (X/d)).filter (fun n => ∃ x y : ℕ, n = x^2+y^2)).card : ℤ) := by
  let A : ArithmeticFunction ℤ :=
    ⟨fun n => if n ≠ 0 ∧ classCount n 2 0 = 0 then 1 else 0, by simp⟩
  let B : ArithmeticFunction ℤ :=
    ⟨fun n => if n ≠ 0 ∧ (∃ x y : ℕ, n = x^2+y^2) then 1 else 0, by simp⟩
  let C : ArithmeticFunction ℤ := ⟨fun n => ZMod.χ₄ (n : ZMod 4), by simp⟩
  let M := ArithmeticFunction.moebius.pmul C
  have rel : B = A*C ∧ A = M*B := coefficient_relations
  have count (P : ℕ → Prop) [DecidablePred P] (Y : ℕ) :
      (∑ n ∈ Finset.Ioc 0 Y, if n ≠ 0 ∧ P n then (1:ℤ) else 0) =
        (((Finset.Icc 1 Y).filter P).card : ℤ) := by
    have same : (Finset.Ioc 0 Y).filter (fun n => n ≠ 0 ∧ P n) = (Finset.Icc 1 Y).filter P := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hn,hy⟩,_,hp⟩
        exact ⟨⟨hn,hy⟩,hp⟩
      · rintro ⟨⟨hn,hy⟩,hp⟩
        exact ⟨⟨hn,hy⟩,by omega,hp⟩
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one, same]
  calc
    _ = ∑ n ∈ Finset.Ioc 0 X, A n := (count (fun n : ℕ => classCount n 2 0 = 0) X).symm
    _ = ∑ d ∈ Finset.Ioc 0 X, M d * ∑ n ∈ Finset.Ioc 0 (X/d), B n := by
      rw [rel.2, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      change _ * (∑ n ∈ Finset.Ioc 0 (X/d), if n ≠ 0 ∧ _ then (1:ℤ) else 0) = _
      rw [count (fun n : ℕ => ∃ x y : ℕ, n = x^2+y^2) (X/d)]
      rfl

theorem gaussian_cdf_identity : gaussianCDF = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) := by
  funext u
  rw [ProbabilityTheory.cdf_eq_real, MeasureTheory.measureReal_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral 0 (by norm_num : (1 : NNReal) ≠ 0)]
  rw [ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ =>
    ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _)]
  simp [gaussianCDF, ProbabilityTheory.gaussianPDFReal, div_eq_inv_mul]

theorem gaussian_cdf_continuous : Continuous gaussianCDF := by
  let f := ProbabilityTheory.gaussianPDFReal 0 1
  have hi : Integrable f := ProbabilityTheory.integrable_gaussianPDFReal _ _
  have hf : gaussianCDF = fun t : ℝ => (∫ x in Set.Iic 0, f x) + ∫ x in (0:ℝ)..t, f x := by
    funext t
    rw [← intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := t) hi.integrableOn hi.integrableOn]
    simp [f, gaussianCDF, ProbabilityTheory.gaussianPDFReal, div_eq_inv_mul]
  rw [hf]
  exact continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) 0)

theorem gaussian_cdf_atBot : Tendsto gaussianCDF atBot (𝓝 0) := by
  rw [gaussian_cdf_identity]
  apply ProbabilityTheory.tendsto_cdf_atBot

theorem density_nonneg (X : ℕ) (P : ℕ → Prop) : 0 ≤ density X P := by
  unfold density
  positivity

theorem density_mono (X : ℕ) {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) : density X P ≤ density X Q := by
  unfold density
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have sub : (Finset.Icc 1 X).filter P ⊆ (Finset.Icc 1 X).filter Q := by
    intro n hn
    obtain ⟨hn,hp⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hn,h n hp⟩
  exact_mod_cast Finset.card_le_card sub

theorem density_union (X : ℕ) (P Q : ℕ → Prop) :
    density X (fun n => P n ∨ Q n) ≤ density X P + density X Q := by
  unfold density
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  norm_cast
  refine (Finset.card_le_card (t := (Finset.Icc 1 X).filter P ∪ (Finset.Icc 1 X).filter Q) ?_).trans
    (Finset.card_union_le _ _)
  intro n hn
  simp only [Finset.mem_filter] at hn
  obtain ⟨hn, hp | hq⟩ := hn
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,hp⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn,hq⟩)

theorem density_disjoint (X : ℕ) {P Q R : ℕ → Prop} (h : ∀ n, P n ∨ Q n → R n)
    (disj : ∀ n, P n → ¬Q n) : density X P + density X Q ≤ density X R := by
  let a := (Finset.Icc 1 X).filter P
  let b := (Finset.Icc 1 X).filter Q
  have dab : Disjoint a b := Finset.disjoint_left.mpr fun {n} ha hb =>
    disj n (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have card : a.card + b.card ≤ ((Finset.Icc 1 X).filter R).card := by
    rw [← Finset.card_union_of_disjoint dab]
    apply Finset.card_le_card
    intro n hn
    rcases Finset.mem_union.mp hn with ha | hb
    · obtain ⟨hn,hp⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hn,h n (Or.inl hp)⟩
    · obtain ⟨hn,hq⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hn,h n (Or.inr hq)⟩
  unfold density
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card

theorem finite_scores_null {F : ℕ → ℝ}
    (h : ∀ u : ℝ, Tendsto (fun X : ℕ => density X (fun n => F n ≤ u)) atTop (𝓝 (gaussianCDF u)))
    (S : Finset ℝ) : Tendsto (fun X : ℕ => density X (fun n => F n ∈ S)) atTop (𝓝 0) := by
  have atom (u : ℝ) : Tendsto (fun X : ℕ => density X (fun n => F n = u)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have near : ∀ᶠ v in 𝓝[<] u, gaussianCDF u - ε < gaussianCDF v :=
      gaussian_cdf_continuous.continuousAt.continuousWithinAt
        (lt_mem_nhds (by linarith))
    obtain ⟨v,hv,hlt⟩ := (near.and self_mem_nhdsWithin).exists
    have vlt : v < u := hlt
    have lim := (h u).sub (h v)
    have gap := lim.eventually (gt_mem_nhds (show gaussianCDF u - gaussianCDF v < ε by linarith))
    filter_upwards [gap] with X hX
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (density_nonneg _ _)]
    have ha := density_disjoint X (P := fun n => F n = u) (Q := fun n => F n ≤ v)
      (R := fun n => F n ≤ u) (fun n ha => ha.elim (fun h => h.le) (fun h => h.trans vlt.le))
      (fun n hu hv => vlt.not_ge (hu ▸ hv))
    change density X (fun n => F n ≤ u) - density X (fun n => F n ≤ v) < ε at hX
    linarith
  induction S using Finset.induction_on with
  | empty =>
    simpa [density] using (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  | insert a S hS ih =>
    have bound := (atom a).add ih
    apply squeeze_zero' (.of_forall (fun _ => density_nonneg _ _)) (.of_forall ?_) (by simpa using bound)
    intro X
    simpa only [Finset.mem_insert] using density_union X (fun n => F n = a) (fun n => F n ∈ S)

theorem density_covered (X : ℕ) {P Q R : ℕ → Prop} (h : ∀ n, P n → Q n ∨ R n) :
    density X P ≤ density X Q + density X R :=
  (density_mono X h).trans (density_union X Q R)

theorem bounded_index_null (f : ℕ → ℕ → ℝ) (J K : ℕ → ℕ) (hK : ∀ n, K n ≤ J n)
    (h : ∀ u : ℝ, Tendsto (fun X : ℕ => density X (fun n => f (J n) (K n) ≤ u)) atTop
      (𝓝 (gaussianCDF u))) (k : ℕ) :
    Tendsto (fun X : ℕ => density X (fun n => J n ≤ k)) atTop (𝓝 0) := by
  let S := ((Finset.range (k+1)) ×ˢ (Finset.range (k+1))).image (fun x : ℕ × ℕ => f x.1 x.2)
  apply squeeze_zero' (.of_forall (fun _ => density_nonneg _ _)) (.of_forall ?_) (finite_scores_null h S)
  intro X
  apply density_mono X
  intro n hn
  exact Finset.mem_image.mpr ⟨(J n,K n),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by have := hK n; omega)⟩,rfl⟩

/-- A fixed-threshold continuous limit controls a threshold evaluated at a diverging integer statistic. -/
theorem moving_cutoff {F : ℕ → ℝ} {J : ℕ → ℕ}
    (h : ∀ u : ℝ, Tendsto (fun X : ℕ => density X (fun n => F n ≤ u)) atTop (𝓝 (gaussianCDF u)))
    (null : ∀ k : ℕ, Tendsto (fun X : ℕ => density X (fun n => J n ≤ k)) atTop (𝓝 0))
    {T : ℕ → ℝ} {u : ℝ} (ht : Tendsto T atTop (𝓝 u)) :
    Tendsto (fun X : ℕ => density X (fun n => F n ≤ T (J n))) atTop (𝓝 (gaussianCDF u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have e : 0 < ε/3 := by linarith
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (gaussian_cdf_continuous.continuousAt (x := u)) (ε/3) e
  let l := u-δ/2
  let r := u+δ/2
  have hl : l < u := by dsimp [l]; linarith
  have hr : u < r := by dsimp [r]; linarith
  have hGl := hclose (x := l) (by rw [Real.dist_eq, abs_of_nonpos (by linarith : l-u ≤ 0)]; dsimp [l]; linarith)
  have hGr := hclose (x := r) (by rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ r-u)]; dsimp [r]; linarith)
  have evt : ∀ᶠ m in atTop, l < T m ∧ T m < r :=
    (ht.eventually (lt_mem_nhds hl)).and (ht.eventually (gt_mem_nhds hr))
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp evt
  filter_upwards [Metric.tendsto_nhds.mp (h l) (ε/3) e, Metric.tendsto_nhds.mp (h r) (ε/3) e,
    (null k).eventually (gt_mem_nhds e)] with X hL hR hE
  have below := density_covered X (P := fun n => F n ≤ l) (Q := fun n => F n ≤ T (J n))
    (R := fun n => J n ≤ k) (fun n hn => by
      by_cases hj : J n ≤ k
      · exact Or.inr hj
      · exact Or.inl (hn.trans (hk (J n) (by omega)).1.le))
  have above := density_covered X (P := fun n => F n ≤ T (J n)) (Q := fun n => F n ≤ r)
    (R := fun n => J n ≤ k) (fun n hn => by
      by_cases hj : J n ≤ k
      · exact Or.inr hj
      · exact Or.inl (hn.trans (hk (J n) (by omega)).2.le))
  change density X (fun n => J n ≤ k) < ε/3 at hE
  rw [Real.dist_eq, abs_lt] at hGl hGr hL hR ⊢
  constructor <;> linarith

theorem lower_tail_cutoff {F : ℕ → ℝ} {J : ℕ → ℕ}
    (h : ∀ u : ℝ, Tendsto (fun X : ℕ => density X (fun n => F n ≤ u)) atTop (𝓝 (gaussianCDF u)))
    (null : ∀ k : ℕ, Tendsto (fun X : ℕ => density X (fun n => J n ≤ k)) atTop (𝓝 0))
    {T : ℕ → ℝ} (ht : Tendsto T atTop atBot) :
    Tendsto (fun X : ℕ => density X (fun n => F n ≤ T (J n))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have e : 0 < ε/3 := by linarith
  obtain ⟨v,hv⟩ := (gaussian_cdf_atBot.eventually (gt_mem_nhds e)).exists
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp (ht.eventually_le_atBot v)
  have hc : gaussianCDF v < 2*ε/3 := by change gaussianCDF v < ε/3 at hv; linarith
  filter_upwards [(h v).eventually (gt_mem_nhds hc), (null k).eventually (gt_mem_nhds e)] with X hV hE
  have up := density_covered X (P := fun n => F n ≤ T (J n)) (Q := fun n => F n ≤ v)
    (R := fun n => J n ≤ k) (fun n hn => by
      by_cases hj : J n ≤ k
      · exact Or.inr hj
      · exact Or.inl (hn.trans (hk _ (by omega))))
  change density X (fun n => F n ≤ v) < 2*ε/3 at hV
  change density X (fun n => J n ≤ k) < ε/3 at hE
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (density_nonneg _ _)]
  linarith

theorem sublinear_score (p β : ℝ) (hp : 0 < p) (hp' : p < 1) (hβ : β < 1) :
    Tendsto (fun m : ℕ => ((m:ℝ)^β - p*(m:ℝ)) / Real.sqrt (p*(1-p)*(m:ℝ))) atTop atBot := by
  let a := Real.sqrt (p*(1-p))
  have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos hp (sub_pos.mpr hp'))
  have powlim : Tendsto (fun m : ℕ => (m:ℝ)^(β-1)) atTop (𝓝 0) := by
    have t := (tendsto_rpow_neg_atTop (show 0 < 1-β by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def, neg_sub] using t
  have grow : Tendsto (fun m : ℕ => Real.sqrt (m:ℝ) / a) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const ha
  have poslim : Tendsto (fun m : ℕ => (p-(m:ℝ)^(β-1)) * (Real.sqrt (m:ℝ) / a)) atTop atTop := by
    apply Filter.Tendsto.pos_mul_atTop hp _ grow
    simpa using tendsto_const_nhds.sub powlim
  apply (Filter.tendsto_neg_atTop_atBot.comp poslim).congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with m hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hs : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr hm'
  change -((p - (m:ℝ)^(β-1)) * (Real.sqrt (m:ℝ) / a)) = _
  rw [Real.rpow_sub_one hm'.ne', Real.sqrt_mul (mul_pos hp (sub_pos.mpr hp')).le]
  change _ = ((m:ℝ)^β - p*m)/(a*Real.sqrt m)
  field_simp [ne_of_gt ha, ne_of_gt hs, hm'.ne']
  rw [Real.sq_sqrt hm'.le]
  ring

/-- Rescaling the integer cutoff in a Landau--Ramanujan type asymptotic. -/
theorem dilate_count (B : ℕ → ℝ) (K : ℝ)
    (hb : Tendsto (fun X : ℕ => B X * Real.sqrt (Real.log X) / X) atTop (𝓝 K))
    {d : ℕ} (hd : 0 < d) :
    Tendsto (fun X : ℕ => B (X/d) * Real.sqrt (Real.log X)/X) atTop (𝓝 (K/d)) := by
  let Y (X : ℕ) := X/d
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have yTop : Tendsto Y atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro k
    exact Filter.eventually_atTop.mpr ⟨k*d,fun _ hh => (Nat.le_div_iff_mul_le hd).mpr hh⟩
  have inc : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have R : Tendsto (fun X : ℕ => (Y X:ℝ)/(X:ℝ)) atTop (𝓝 (1/(d:ℝ))) := by
    have h := (tendsto_nat_floor_mul_div_atTop (show (0:ℝ) ≤ 1/(d:ℝ) by positivity)).comp inc
    apply h.congr
    intro X
    change (⌊(1/(d:ℝ))*(X:ℝ)⌋₊ : ℝ) / (X:ℝ) = _
    rw [one_div_mul_eq_div, Nat.floor_div_eq_div]
  have L : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp inc
  have small := (R.log (by positivity)).mul (tendsto_inv_atTop_zero.comp L)
  have ratio : Tendsto (fun X : ℕ => Real.log (Y X : ℝ) / Real.log X) atTop (𝓝 1) := by
    have tmp : Tendsto (fun X : ℕ => 1 + Real.log ((Y X:ℝ)/X) * (Real.log X)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add small
    apply tmp.congr'
    filter_upwards [Filter.eventually_gt_atTop 1, yTop.eventually_gt_atTop 0] with X hX hy
    have X1 : (1:ℝ) < X := by exact_mod_cast hX
    have X0 : (X:ℝ) ≠ 0 := by positivity
    have Y0 : (Y X:ℝ) ≠ 0 := by exact_mod_cast hy.ne'
    rw [Real.log_div Y0 X0]
    field_simp [(Real.log_pos X1).ne']
    <;> ring
  have sr : Tendsto (fun X : ℕ => (Real.sqrt (Real.log X) / Real.sqrt (Real.log (Y X:ℝ)))) atTop (𝓝 1) := by
    have hr : Tendsto (fun X : ℕ => (Real.sqrt (Real.log (Y X:ℝ)/Real.log X))⁻¹) atTop (𝓝 1) := by
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp ratio).inv₀ (by norm_num)
    apply hr.congr'
    filter_upwards [yTop.eventually_gt_atTop 1] with X hy
    have hY : 1 < (Y X:ℝ) := by exact_mod_cast hy
    simp [Real.sqrt_div (Real.log_pos hY).le]
  have product := ((hb.comp yTop).mul R).mul sr
  have product' : Tendsto (fun X : ℕ => (B (Y X) * Real.sqrt (Real.log (Y X:ℝ)) / Y X) *
        ((Y X:ℝ)/X) * (Real.sqrt (Real.log X) / Real.sqrt (Real.log (Y X:ℝ)))) atTop (𝓝 (K/d)) := by
    simpa [div_eq_mul_inv] using product
  apply product'.congr'
  filter_upwards [yTop.eventually_gt_atTop 1] with X hy
  have y1 : (1:ℝ) < Y X := by exact_mod_cast hy
  have yn : (Y X:ℝ) ≠ 0 := by positivity
  have ss : Real.sqrt (Real.log (Y X:ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (Real.log_pos y1)).ne'
  change _ = B (Y X) * _ / _
  field_simp [yn,ss]

theorem zero_cutoff_limit (landau : H2) (reciprocal : H3) (tail : H4) :
    Tendsto (fun X : ℕ => density X (fun n => classCount n 2 0 = 0) * Real.sqrt (Real.log X))
      atTop (𝓝 zeroCutoffConstant) := by
  let K : ℝ := (Real.sqrt (8 * ∏' q : ℕ, if q.Prime ∧ q % 4 = 3 then (1 - ((q : ℝ)^2)⁻¹)⁻¹ else 1) / 4)
  let B : ℕ → ℝ := fun Y : ℕ => (((Finset.Icc 1 Y).filter (fun n => ∃ x y : ℕ, n = x^2+y^2)).card : ℝ)
  let w : ℕ → ℝ := fun d : ℕ => ((ArithmeticFunction.moebius d * ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ)
  let C (D : ℕ) : ℝ := K * ∑ d ∈ Finset.Ioc 0 D, w d/d
  let V (D X : ℕ) : ℝ := (∑ d ∈ Finset.Ioc 0 D, w d * B (X/d)) * Real.sqrt (Real.log X)/X
  let W (D X : ℕ) : ℝ := (∑ d ∈ Finset.Ioc D X, w d * B (X/d)) * Real.sqrt (Real.log X)/X
  let Z (X : ℕ) : ℝ := density X (fun n => classCount n 2 0 = 0) * Real.sqrt (Real.log X)
  have value : K*(4/Real.pi) = zeroCutoffConstant := by
    unfold K zeroCutoffConstant
    ring
  have limit : Tendsto C atTop (𝓝 zeroCutoffConstant) := by
    rw [← value]
    exact (show Tendsto _ _ _ from reciprocal).const_mul K
  have fixed (D : ℕ) : Tendsto (V D) atTop (𝓝 (C D)) := by
    have terms (d : ℕ) (hd : d ∈ Finset.Ioc 0 D) :
        Tendsto (fun X : ℕ => w d * (B (X/d) * Real.sqrt (Real.log X)/X)) atTop (𝓝 (w d * (K/d))) :=
      (dilate_count B K landau (Finset.mem_Ioc.mp hd).1).const_mul _
    have sum := tendsto_finsetSum (Finset.Ioc 0 D) terms
    have eq : (∑ d ∈ Finset.Ioc 0 D, w d * (K/d)) = C D := by
      dsimp [C]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    rw [← eq]
    apply sum.congr
    intro X
    dsimp [V]
    rw [Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  have splitAt (D X : ℕ) (hDX : D ≤ X) : Z X = V D X + W D X := by
    have a : (((Finset.Icc 1 X).filter (fun n => classCount n 2 0 = 0)).card : ℝ) =
        ∑ d ∈ Finset.Ioc 0 X, w d * B (X/d) := by
      dsimp only [w,B]
      exact_mod_cast zero_cutoff_sum X
    have id : density X (fun n => classCount n 2 0 = 0) =
        (∑ d ∈ Finset.Ioc 0 X, w d * B (X/d)) / X := by
      unfold density
      rw [← a]
      apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / X)
      apply Finset.ext
      intro n
      simp only [Finset.mem_filter]
    dsimp only [Z,V,W]
    rw [id, ←Finset.sum_Ioc_consecutive (fun d => w d*B (X/d)) (Nat.zero_le D) hDX]
    ring
  change Tendsto Z atTop (𝓝 zeroCutoffConstant)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have e : 0 < ε/3 := by linarith
  have c := Metric.tendsto_nhds.mp limit (ε/3) e
  obtain ⟨D,hD,ht⟩ := (c.and (tail (ε/3) e)).exists
  filter_upwards [Metric.tendsto_nhds.mp (fixed D) (ε/3) e, ht, Filter.eventually_ge_atTop D] with X hV hW hDX
  change |W D X| < ε/3 at hW
  rw [Real.dist_eq, abs_lt] at hD hV ⊢
  rw [abs_lt] at hW
  rw [splitAt D X hDX]
  constructor <;> linarith

theorem modulus_two_count (n : ℕ) : classCount n 1 0 =
    primeCount n - (if 2 ∈ n.primeFactors then 1 else 0) := by
  have filt : n.primeFactors.filter (fun p => p % 2 = 1) = n.primeFactors.erase 2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hp,ho⟩
      exact ⟨by omega,hp⟩
    · rintro ⟨hne,hp⟩
      exact ⟨hp, Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).eq_two_or_odd'.resolve_left hne)⟩
  change (n.primeFactors.filter (fun p => p % 2 = 1)).card = _
  rw [filt]
  by_cases mem : 2 ∈ n.primeFactors
  · simp [mem, Finset.card_erase_of_mem mem, primeCount]
  · simp [mem, primeCount]

theorem color_cutoffs (fixed : H1) (k t : ℕ) (hk : 2 ≤ k) (ht : t < 2^(k-1)) :
    let p : ℝ := 1/(2:ℝ)^(k-1)
    (∀ (r : ℕ → ℕ) (u : ℝ),
      Tendsto (fun m : ℕ => ((r m:ℝ)-p*m)/Real.sqrt (p*(1-p)*m)) atTop (𝓝 u) →
      Tendsto (fun X : ℕ => density X (fun n => classCount n k t ≤ r (primeCount n)))
        atTop (𝓝 (gaussianCDF u))) ∧
    (∀ β : ℝ, 0 < β → Tendsto (fun X : ℕ => density X (fun n =>
      (classCount n k t:ℝ) ≤ (primeCount n:ℝ)^β)) atTop (𝓝 (if β < 1 then 0 else 1))) := by
  intro p
  let f (m a : ℕ) : ℝ := ((a:ℝ)-p*m)/Real.sqrt (p*(1-p)*m)
  let J := primeCount
  let C (n : ℕ) := classCount n k t
  let F (n : ℕ) := f (J n) (C n)
  have leC (n : ℕ) : C n ≤ J n := Finset.card_filter_le _ _
  have distF : ∀ u : ℝ, Tendsto (fun X : ℕ => density X (fun n => F n ≤ u)) atTop (𝓝 (gaussianCDF u)) :=
    fixed k t hk ht
  have null : ∀ z : ℕ, Tendsto (fun X : ℕ => density X (fun n => J n ≤ z)) atTop (𝓝 0) :=
    bounded_index_null f J C leC distF
  have hp : 0 < p := by dsimp [p]; positivity
  have hp' : p < 1 := (div_lt_one (by positivity)).mpr
    (one_lt_pow₀ (by norm_num : (1:ℝ)<2) (by omega : k-1 ≠ 0))
  have compare (n : ℕ) (z : ℝ) (hz : 0 ≤ z) :
      F n ≤ (z-p*J n)/Real.sqrt (p*(1-p)*J n) ↔ (C n:ℝ) ≤ z := by
    change ((C n:ℝ)-p*J n)/_ ≤ _ ↔ _
    by_cases h0 : J n = 0
    · have c0 : C n = 0 := by have hh := leC n; omega
      simp [h0,c0,hz]
    · have pos : 0 < (J n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      rw [div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr (mul_pos (mul_pos hp (sub_pos.mpr hp')) pos))]
      exact sub_le_sub_iff_right _
  constructor
  · intro r u hu
    apply (moving_cutoff distF null hu).congr
    intro X
    apply congrArg (density X)
    funext n
    apply propext
    exact (compare n (r (J n)) (Nat.cast_nonneg _)).trans Nat.cast_le
  · intro β hβ
    by_cases hb : β < 1
    · rw [if_pos hb]
      apply (lower_tail_cutoff distF null (sublinear_score p β hp hp' hb)).congr
      intro X
      apply congrArg (density X)
      funext n
      exact propext (compare n _ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · rw [if_neg hb]
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_gt_atTop 0] with X hX
      have all (n : ℕ) : (classCount n k t:ℝ) ≤ (primeCount n:ℝ)^β := by
        have cc : (C n:ℝ) ≤ J n := by exact_mod_cast leC n
        change (C n:ℝ) ≤ (J n:ℝ)^β
        rcases Nat.eq_zero_or_pos (J n) with hz | hj
        · simpa [hz,Real.zero_rpow hβ.ne'] using cc
        · exact cc.trans (Real.self_le_rpow_of_one_le (by exact_mod_cast hj) (by linarith))
      unfold density
      rw [Finset.filter_eq_self.mpr (fun n _ => all n), Nat.card_Icc]
      simp [Nat.ne_of_gt hX]

/-- The four analytic inputs imply the original four assertions. -/
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_216198.main := by
  intro fixed landau reciprocal tail
  refine ⟨?_, ?_, modulus_two_count, zero_cutoff_limit landau reciprocal tail⟩
  · intro k t hk ht
    exact (color_cutoffs fixed k t hk ht).1
  · intro k t hk ht
    exact (color_cutoffs fixed k t hk ht).2

end OMA.R_mo_216198_R2

