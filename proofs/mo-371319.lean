import OMAStatements.S_mo_371319
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_371319

private theorem hermiteWeight_ge_two (k : ℕ) : 2 ≤ hermiteWeight k := by
  unfold hermiteWeight
  have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

private theorem tensorWeight_pos (p : ℕ) {n : ℕ} (a : MultiIndex n) :
    0 < tensorWeight p a :=
  Finset.prod_pos fun j _ => pow_pos (lt_of_lt_of_le (by norm_num) (hermiteWeight_ge_two (a j))) p

private theorem tensorWeight_add (p q : ℕ) {n : ℕ} (a : MultiIndex n) :
    tensorWeight (p + q) a = tensorWeight p a * tensorWeight q a := by
  simp only [tensorWeight, pow_add, Finset.prod_mul_distrib]

private theorem hasSum_tensor_product {g : ℕ → ℝ} (hg₀ : ∀ k, 0 ≤ g k)
    (hg : Summable g) (n : ℕ) :
    HasSum (fun a : MultiIndex n => ∏ j, g (a j)) ((∑' k, g k) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : ℕ × MultiIndex n ≃ MultiIndex (n + 1) :=
      Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
    let tailTerm (a : MultiIndex n) := ∏ j, g (a j)
    have htail : HasSum tailTerm ((∑' k, g k) ^ n) := ih
    have htail₀ : 0 ≤ tailTerm := fun a => Finset.prod_nonneg fun j _ => hg₀ (a j)
    let term : ℕ × MultiIndex n → ℝ := fun x => g x.1 * tailTerm x.2
    have hprod : Summable term :=
      Summable.mul_of_nonneg (f := g) (g := tailTerm) hg htail.summable hg₀ htail₀
    have hterm (x : ℕ × MultiIndex n) : term x = ∏ j, g (e x j) := by
      simp only [term, tailTerm, e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
    apply e.hasSum_iff.mp
    rw [pow_succ']
    exact (hg.hasSum.mul htail hprod).congr_fun fun x => (hterm x).symm

private theorem summable_inverse_weight :
    Summable (fun a : Sigma MultiIndex => (tensorWeight 1 a.2 ^ 2)⁻¹ / (a.1.factorial : ℝ)) := by
  let g : ℕ → ℝ := fun k => (hermiteWeight k ^ 2)⁻¹
  have hg₀ (k : ℕ) : 0 ≤ g k := by dsimp [g]; positivity
  have hg : Summable g := by
    have hp := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
      Nat.succ_injective
    refine (hp.mul_left (1 / 4 : ℝ)).congr fun k => ?_
    simp only [g, hermiteWeight, mul_pow, mul_inv, one_div]
    norm_num
  have hprod (n : ℕ) (a : MultiIndex n) :
      (tensorWeight 1 a ^ 2)⁻¹ = ∏ j, g (a j) := by
    simp only [g, tensorWeight, pow_one, Finset.prod_inv_distrib, Finset.prod_pow]
  refine (summable_sigma_of_nonneg (fun a => by positivity)).2 ⟨?_, ?_⟩
  · intro n
    simp only [hprod]
    exact (hasSum_tensor_product hg₀ hg n).summable.div_const _
  · simp_rw [hprod, tsum_div_const, (hasSum_tensor_product hg₀ hg _).tsum_eq]
    exact Real.summable_pow_div_factorial _

private theorem summable_weighted_kernel (φ : HidaTest) (p : ℕ) :
    Summable (fun a : Sigma MultiIndex => tensorWeight p a.2 * ‖φ.kernel a.1 a.2‖) := by
  refine Summable.of_nonneg_of_le (fun a => mul_nonneg (tensorWeight_pos p a.2).le (norm_nonneg _))
    ?_ ((φ.squareSummable (p + 1)).add summable_inverse_weight)
  intro a
  let c : ℝ := Real.sqrt (a.1.factorial : ℝ)
  let x : ℝ := tensorWeight (p + 1) a.2 * ‖φ.kernel a.1 a.2‖
  let w : ℝ := tensorWeight 1 a.2
  have hc : 0 < c := Real.sqrt_pos.2 (by exact_mod_cast a.1.factorial_pos)
  have hw : 0 < w := tensorWeight_pos 1 a.2
  have hc_sq : c ^ 2 = (a.1.factorial : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hcancel : (c * x) * (w⁻¹ / c) = tensorWeight p a.2 * ‖φ.kernel a.1 a.2‖ := by
    dsimp only [x]
    rw [tensorWeight_add]
    change (c * (tensorWeight p a.2 * w * ‖φ.kernel a.1 a.2‖)) * (w⁻¹ / c) = _
    field_simp [hc.ne', hw.ne']
  calc
    tensorWeight p a.2 * ‖φ.kernel a.1 a.2‖ = (c * x) * (w⁻¹ / c) := hcancel.symm
    _ ≤ (c * x) ^ 2 + (w⁻¹ / c) ^ 2 := by
      nlinarith [sq_nonneg (c * x - w⁻¹ / c), sq_nonneg (c * x), sq_nonneg (w⁻¹ / c)]
    _ = (a.1.factorial : ℝ) * x ^ 2 + (w ^ 2)⁻¹ / (a.1.factorial : ℝ) := by
      rw [mul_pow, div_pow, inv_pow, hc_sq]

private theorem polynomial_bound {g : ℕ → ℂ}
    (hg : ∃ p : ℕ, ∃ C : ℝ, ∀ k, ‖g k‖ ≤ C * hermiteWeight k ^ p) :
    ∃ p : ℕ, ∀ k, ‖g k‖ ≤ hermiteWeight k ^ p := by
  obtain ⟨p, C, h⟩ := hg
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 2 by norm_num)
  refine ⟨q + p, fun k => (h k).trans ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right
    (hq.le.trans (pow_le_pow_left₀ (by norm_num) (hermiteWeight_ge_two k) q)) (by
      have := hermiteWeight_ge_two k
      positivity)

private theorem summable_degree_pairing (φ : HidaTest) (y ξ : ℕ → ℂ)
    {p : ℕ} (hy : ∀ k, ‖y k‖ ≤ hermiteWeight k ^ p)
    (hξ : ∀ k, ‖ξ k‖ ≤ hermiteWeight k ^ p) :
    Summable (fun a : Σ n : ℕ, MultiIndex (n + 1) =>
      ‖(↑(a.1 + 1) : ℂ) * (tensorCoefficient y ξ a.2 * φ.kernel (a.1 + 1) a.2)‖) := by
  let e : (Σ n : ℕ, MultiIndex (n + 1)) → Sigma MultiIndex := fun a => ⟨a.1 + 1, a.2⟩
  have he : Function.Injective e := by
    intro a b h
    obtain ⟨na, a⟩ := a
    obtain ⟨nb, b⟩ := b
    have hab : na = nb := Nat.succ.inj (congrArg Sigma.fst h)
    subst nb
    cases h
    rfl
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_weighted_kernel φ (1 + p)).comp_injective he)
  rintro ⟨n, a⟩
  have hdegree : (↑(n + 1) : ℝ) ≤ tensorWeight 1 a := calc
    (↑(n + 1) : ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast (n + 1).lt_two_pow_self.le
    _ ≤ tensorWeight 1 a := by
      simpa [tensorWeight] using
        (Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin (n + 1) => (2 : ℝ))
          (g := fun j => hermiteWeight (a j)) (fun _ _ => by norm_num)
          (fun j _ => hermiteWeight_ge_two (a j)))
  have htensor : ‖tensorCoefficient y ξ a‖ ≤ tensorWeight p a := by
    rw [tensorCoefficient, norm_mul, norm_prod, tensorWeight, Fin.prod_univ_succ]
    exact mul_le_mul (hy _) (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hξ _))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by
        have := hermiteWeight_ge_two (a 0)
        positivity)
  change ‖(↑(n + 1) : ℂ) * (tensorCoefficient y ξ a * φ.kernel (n + 1) a)‖ ≤
    tensorWeight (1 + p) a * ‖φ.kernel (n + 1) a‖
  rw [norm_mul, norm_mul, Complex.norm_natCast, ← mul_assoc, tensorWeight_add]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hdegree htensor (norm_nonneg _) (tensorWeight_pos 1 a).le) (norm_nonneg _)

private theorem summable_tensor_fiber (φ : HidaTest) (y ξ : ℕ → ℂ)
    (h : Summable (fun a : Σ n : ℕ, MultiIndex (n + 1) =>
      ‖(↑(a.1 + 1) : ℂ) * (tensorCoefficient y ξ a.2 * φ.kernel (a.1 + 1) a.2)‖))
    (n : ℕ) :
    Summable (fun a : MultiIndex (n + 1) =>
      ‖tensorCoefficient y ξ a * φ.kernel (n + 1) a‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (h.sigma_factor n)
  intro a
  change ‖tensorCoefficient y ξ a * φ.kernel (n + 1) a‖ ≤
    ‖(↑(n + 1) : ℂ) * (tensorCoefficient y ξ a * φ.kernel (n + 1) a)‖
  rw [norm_mul (↑(n + 1) : ℂ), Complex.norm_natCast]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.succ_pos n)

private theorem summable_direction (φ : HidaTest) (y : TemperedCoefficients) {p : ℕ}
    (hy : ∀ k, ‖y.val k‖ ≤ hermiteWeight k ^ p) (n : ℕ) (a : MultiIndex n) :
    Summable (fun k => ‖y.val k * φ.kernel (n + 1) (Fin.cons k a)‖) := by
  let oneSequence : ℕ → ℂ := fun _ => 1
  have hone (k : ℕ) : ‖oneSequence k‖ ≤ hermiteWeight k ^ p := by
    simpa [oneSequence] using one_le_pow₀ (show 1 ≤ hermiteWeight k by
      linarith [hermiteWeight_ge_two k])
  have h := summable_tensor_fiber φ y.val oneSequence (summable_degree_pairing φ y.val
    oneSequence hy hone) n
  have hinj : Function.Injective (fun k : ℕ => (Fin.cons k a : MultiIndex (n + 1))) := by
    intro k l hkl
    simpa only [Fin.cons_zero] using congrFun hkl 0
  simpa [Function.comp_def, tensorCoefficient, oneSequence] using h.comp_injective hinj

private theorem iterated_eq_tensor (φ : HidaTest) (y : TemperedCoefficients)
    (ξ : SchwartzCoefficients) (n : ℕ)
    (h : Summable (fun a : MultiIndex (n + 1) =>
      ‖tensorCoefficient y.val ξ.val a * φ.kernel (n + 1) a‖))
    (hd : ∀ a : MultiIndex n, Summable (fun k => ‖y.val k * φ.kernel (n + 1) (Fin.cons k a)‖)) :
    iteratedPairing φ y ξ n = tensorPairing φ y ξ n := by
  let e := (Equiv.prodComm (MultiIndex n) ℕ).trans (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ))
  let term : MultiIndex (n + 1) → ℂ :=
    fun a => tensorCoefficient y.val ξ.val a * φ.kernel (n + 1) a
  have hp : Summable (term ∘ e) := h.of_norm.comp_injective e.injective
  calc
    iteratedPairing φ y ξ n = ∑' a : MultiIndex n, ∑' k : ℕ, term (e (a, k)) := by
      unfold iteratedPairing applyDirection
      apply tsum_congr
      intro a
      rw [← (hd a).of_norm.tsum_mul_right]
      apply tsum_congr
      intro k
      change y.val k * φ.kernel (n + 1) (Fin.cons k a) * (∏ j, ξ.val (a j)) =
        tensorCoefficient y.val ξ.val (Fin.cons k a) * φ.kernel (n + 1) (Fin.cons k a)
      simp only [tensorCoefficient, Fin.cons_zero, Fin.cons_succ]
      ring
    _ = ∑' x : MultiIndex n × ℕ, term (e x) := hp.tsum_prod.symm
    _ = tensorPairing φ y ξ n := e.tsum_eq term

private theorem tensor_eq_symmetric (φ : HidaTest) (y : TemperedCoefficients)
    (ξ : SchwartzCoefficients) (n : ℕ)
    (h : Summable (fun a : MultiIndex (n + 1) =>
      ‖tensorCoefficient y.val ξ.val a * φ.kernel (n + 1) a‖)) :
    tensorPairing φ y ξ n = symmetricPairing φ y ξ n := by
  let Perm := Equiv.Perm (Fin (n + 1))
  let term (σ : Perm) (a : MultiIndex (n + 1)) :=
    tensorCoefficient y.val ξ.val (a ∘ σ) * φ.kernel (n + 1) a
  have reindex (σ : Perm) : ∃ e : MultiIndex (n + 1) ≃ MultiIndex (n + 1),
      ∀ a, term σ a = tensorCoefficient y.val ξ.val (e a) * φ.kernel (n + 1) (e a) := by
    refine ⟨Equiv.piCongrLeft' (fun _ : Fin (n + 1) => ℕ) σ.symm, fun a => ?_⟩
    change term σ a = tensorCoefficient y.val ξ.val (a ∘ σ.symm.symm) *
      φ.kernel (n + 1) (a ∘ σ.symm.symm)
    rw [Equiv.symm_symm, φ.symmetric]
  have hs (σ : Perm) : Summable (term σ) := by
    obtain ⟨e, he⟩ := reindex σ
    exact (h.of_norm.comp_injective e.injective).congr (fun a => (he a).symm)
  have ht (σ : Perm) : (∑' a, term σ a) = tensorPairing φ y ξ n := by
    obtain ⟨e, he⟩ := reindex σ
    exact (tsum_congr he).trans
      (e.tsum_eq (fun a => tensorCoefficient y.val ξ.val a * φ.kernel (n + 1) a))
  have hcard : (Fintype.card Perm : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩).ne'
  symm
  calc
    symmetricPairing φ y ξ n =
        (Fintype.card Perm : ℂ)⁻¹ * ∑' a : MultiIndex (n + 1), ∑ σ : Perm, term σ a := by
      unfold symmetricPairing
      rw [← tsum_mul_left]
      apply tsum_congr
      intro a
      rw [symmetricTensorCoefficient, mul_assoc, Finset.sum_mul]
    _ = (Fintype.card Perm : ℂ)⁻¹ * ∑ σ : Perm, ∑' a : MultiIndex (n + 1), term σ a := by
      rw [Summable.tsum_finsetSum (fun σ _ => hs σ)]
    _ = tensorPairing φ y ξ n := by
      simp only [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_371319.main := by
  intro φ y ξ
  obtain ⟨py, hy⟩ := polynomial_bound y.property
  obtain ⟨C, hC⟩ := ξ.property 0
  have hξ₀ : ∃ p : ℕ, ∃ B : ℝ, ∀ k, ‖ξ.val k‖ ≤ B * hermiteWeight k ^ p :=
    ⟨0, C, fun k => by simpa using hC k⟩
  obtain ⟨pξ, hξ⟩ := polynomial_bound hξ₀
  have bound (k : ℕ) : 1 ≤ hermiteWeight k :=
    le_trans (by norm_num) (hermiteWeight_ge_two k)
  have h := summable_degree_pairing φ y.val ξ.val
    (fun k => (hy k).trans (pow_le_pow_right₀ (bound k) (le_max_left py pξ)))
    (fun k => (hξ k).trans (pow_le_pow_right₀ (bound k) (le_max_right py pξ)))
  have heq (n : ℕ) : iteratedPairing φ y ξ n = tensorPairing φ y ξ n ∧
      tensorPairing φ y ξ n = symmetricPairing φ y ξ n :=
    let hn := summable_tensor_fiber φ y.val ξ.val h n
    ⟨iterated_eq_tensor φ y ξ n hn (summable_direction φ y hy n),
      tensor_eq_symmetric φ y ξ n hn⟩
  refine ⟨heq, ?_, tsum_congr fun n => congrArg _ ((heq n).1.trans (heq n).2)⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ h.sigma
  intro n
  rw [(heq n).1, tensorPairing, ← tsum_mul_left]
  exact norm_tsum_le_tsum_norm (h.sigma_factor n)
