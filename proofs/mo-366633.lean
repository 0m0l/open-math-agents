import OMAStatements.S_mo_366633
import Mathlib

open Finset BigOperators
open OMA.S_mo_366633

private lemma ecGoodCoeff_eq_sum (q : ℕ) (a : ℤ) (α β : ℂ)
    (hsum : α + β = (a : ℂ)) (hprod : α * β = (q : ℂ)) :
    ∀ k : ℕ, (ecGoodCoeff q a k : ℂ) = ∑ j ∈ range (k + 1), α ^ j * β ^ (k - j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [ecGoodCoeff]
    | 1 =>
      rw [ecGoodCoeff, show range 2 = {0, 1} by decide, Finset.sum_pair (by decide)]
      simp only [pow_zero, pow_one, Nat.sub_self, Nat.sub_zero, one_mul, mul_one]
      exact hsum.symm.trans (add_comm α β)
    | k + 2 =>
      rw [ecGoodCoeff]
      push_cast
      rw [ih (k + 1) (by omega), ih k (by omega), ← hsum, ← hprod]
      have h1 : (α + β) * ∑ j ∈ range (k + 2), α ^ j * β ^ (k + 1 - j) =
          (∑ j ∈ range (k + 2), α ^ (j + 1) * β ^ (k + 1 - j)) +
          (∑ j ∈ range (k + 2), α ^ j * β ^ (k + 2 - j)) := by
        rw [add_mul, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
        · refine Finset.sum_congr rfl fun j hj ↦ by
            have := mem_range.mp hj
            rw [show k + 2 - j = (k + 1 - j) + 1 by omega, pow_succ]; ring
      have h2 : α * β * ∑ j ∈ range (k + 1), α ^ j * β ^ (k - j) =
          ∑ j ∈ range (k + 1), α ^ (j + 1) * β ^ (k + 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ by
          have := mem_range.mp hj
          rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ, pow_succ]; ring
      have h3 : ∑ j ∈ range (k + 2), α ^ (j + 1) * β ^ (k + 1 - j) =
          (∑ j ∈ range (k + 1), α ^ (j + 1) * β ^ (k + 1 - j)) + α ^ (k + 2) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
      have h4 : ∑ j ∈ range (k + 3), α ^ j * β ^ (k + 2 - j) =
          (∑ j ∈ range (k + 2), α ^ j * β ^ (k + 2 - j)) + α ^ (k + 2) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
      rw [h1, h2, h3, h4]; ring

private lemma hasSum_cauchy_range {f g : ℕ → ℂ} {a b : ℂ}
    (h1 : HasSum f a) (h2 : HasSum g b)
    (hn1 : Summable (fun i ↦ ‖f i‖)) (hn2 : Summable (fun j ↦ ‖g j‖)) :
    HasSum (fun k : ℕ ↦ ∑ j ∈ range (k + 1), f j * g (k - j)) (a * b) := by
  have hprod : HasSum (fun p : ℕ × ℕ ↦ f p.1 * g p.2) (a * b) :=
    h1.mul h2 (hn1.mul_of_nonneg hn2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      |>.of_norm_bounded (f := fun p : ℕ × ℕ ↦ f p.1 * g p.2) (fun p ↦ by rw [norm_mul]))
  letI : ∀ k : ℕ, Fintype { p : ℕ × ℕ // p.1 + p.2 = k } := fun k ↦
    Fintype.ofEquiv (Fin (k + 1))
      { toFun := fun i ↦ ⟨(i.val, k - i.val), by omega⟩
        invFun := fun m ↦ ⟨m.1.1, by have := m.2; omega⟩
        left_inv := fun i ↦ by ext; rfl
        right_inv := fun m ↦ by ext <;> dsimp only <;> have := m.2 <;> omega }
  let e := Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 + p.2)
  have hsig : HasSum (fun q : Σ k : ℕ, { p : ℕ × ℕ // p.1 + p.2 = k } ↦ f q.2.1.1 * g q.2.1.2) (a * b) :=
    e.hasSum_iff.mpr hprod
  have hfib : ∀ k : ℕ, HasSum (fun p : { p : ℕ × ℕ // p.1 + p.2 = k } ↦ f p.1.1 * g p.1.2)
      (∑ j ∈ range (k + 1), f j * g (k - j)) := by
    intro k
    have hsum_eq : ∑ p : { p : ℕ × ℕ // p.1 + p.2 = k }, f p.1.1 * g p.1.2 =
        ∑ j ∈ range (k + 1), f j * g (k - j) :=
      Finset.sum_bij (t := range (k + 1))
      (fun (p : { p : ℕ × ℕ // p.1 + p.2 = k }) _ ↦ p.1.1)
      (fun p _ ↦ mem_range.mpr (by have hp : p.1.1 + p.1.2 = k := p.2; omega))
      (fun x _ y _ h ↦ Subtype.ext (Prod.ext h (by
        have hx : x.1.1 + x.1.2 = k := x.2
        have hy : y.1.1 + y.1.2 = k := y.2
        omega)))
      (fun j hj ↦ ⟨⟨(j, k - j), Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hj))⟩, mem_univ _, rfl⟩)
      (fun p _ ↦ by
        have hp : p.1.1 + p.1.2 = k := p.2
        rw [show p.1.2 = k - p.1.1 by omega])
    rw [← hsum_eq]
    exact hasSum_fintype _
  exact hsig.sigma hfib

private lemma countE25_eq_32 : countE25 = 32 := by
  unfold countE25
  have h : ((Finset.univ : Finset ((ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5))).filter
      fun xy ↦ (xy.2.1 * xy.2.1 + 2 * xy.2.2 * xy.2.2, xy.2.1 * xy.2.2 + xy.2.2 * xy.2.1) =
        (((xy.1.1 * xy.1.1 + 2 * xy.1.2 * xy.1.2) * xy.1.1 +
          2 * (xy.1.1 * xy.1.2 + xy.1.2 * xy.1.1) * xy.1.2 - xy.1.1),
         ((xy.1.1 * xy.1.1 + 2 * xy.1.2 * xy.1.2) * xy.1.2 +
          (xy.1.1 * xy.1.2 + xy.1.2 * xy.1.1) * xy.1.1 - xy.1.2))).card = 31 := by
    let sqc : ZMod 5 × ZMod 5 → ℕ := fun c ↦
      ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
        fun y ↦ (y.1 * y.1 + 2 * y.2 * y.2, y.1 * y.2 + y.2 * y.1) = c).card
    have hsum : ((Finset.univ : Finset ((ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5))).filter
        fun xy ↦ (xy.2.1 * xy.2.1 + 2 * xy.2.2 * xy.2.2, xy.2.1 * xy.2.2 + xy.2.2 * xy.2.1) =
          (((xy.1.1 * xy.1.1 + 2 * xy.1.2 * xy.1.2) * xy.1.1 +
            2 * (xy.1.1 * xy.1.2 + xy.1.2 * xy.1.1) * xy.1.2 - xy.1.1),
           ((xy.1.1 * xy.1.1 + 2 * xy.1.2 * xy.1.2) * xy.1.2 +
            (xy.1.1 * xy.1.2 + xy.1.2 * xy.1.1) * xy.1.1 - xy.1.2))).card =
        ∑ x : ZMod 5 × ZMod 5, sqc
          (((x.1 * x.1 + 2 * x.2 * x.2) * x.1 + 2 * (x.1 * x.2 + x.2 * x.1) * x.2 - x.1),
           ((x.1 * x.1 + 2 * x.2 * x.2) * x.2 + (x.1 * x.2 + x.2 * x.1) * x.1 - x.2)) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter,
        show (univ : Finset ((ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5))) = univ ×ˢ univ from rfl,
        Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [sqc, Finset.card_filter]
    rw [hsum]
    decide
  dsimp only
  omega

theorem OMA.solution : type_of% @OMA.S_mo_366633.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Good-reduction Euler factor -> Dirichlet series
    intro q a s hq hhasse hs
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hΔ_nn : 0 ≤ 4 * (q : ℝ) - (a : ℝ) ^ 2 := by
      have hsq : (a : ℝ) ^ 2 ≤ (2 * Real.sqrt (q : ℝ)) ^ 2 := by
        rw [← sq_abs (a : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) hhasse 2
      rw [mul_pow, Real.sq_sqrt hq_pos.le] at hsq
      linarith
    let Δ : ℝ := Real.sqrt (4 * (q : ℝ) - (a : ℝ) ^ 2)
    let α : ℂ := ((a : ℂ) + (Δ : ℂ) * Complex.I) / 2
    let β : ℂ := ((a : ℂ) - (Δ : ℂ) * Complex.I) / 2
    have hΔ_sq : (Δ : ℂ) ^ 2 = 4 * (q : ℂ) - (a : ℂ) ^ 2 := by
      have h : Δ ^ 2 = 4 * (q : ℝ) - (a : ℝ) ^ 2 := Real.sq_sqrt hΔ_nn
      exact_mod_cast h
    have hαβ_sum : α + β = (a : ℂ) := by dsimp only [α, β]; ring
    have hαβ_prod : α * β = (q : ℂ) := by
      dsimp only [α, β]
      calc ((a : ℂ) + (Δ : ℂ) * Complex.I) / 2 * (((a : ℂ) - (Δ : ℂ) * Complex.I) / 2)
          = ((a : ℂ) ^ 2 - (Δ : ℂ) ^ 2 * Complex.I ^ 2) / 4 := by ring
        _ = ((a : ℂ) ^ 2 + (4 * (q : ℂ) - (a : ℂ) ^ 2)) / 4 := by rw [Complex.I_sq, hΔ_sq]; ring
        _ = (q : ℂ) := by ring
    have hnorm_α : ‖α‖ = Real.sqrt (q : ℝ) := by
      have hns : ‖α‖ ^ 2 = (q : ℝ) := by
        have h := Complex.normSq_apply α
        rw [Complex.sq_norm]
        simp only [α, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im,
          Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add] at h ⊢
        have hΔr : Δ ^ 2 = 4 * (q : ℝ) - (a : ℝ) ^ 2 := Real.sq_sqrt hΔ_nn
        nlinarith
      nlinarith [norm_nonneg α, Real.sq_sqrt hq_pos.le, Real.sqrt_nonneg (q : ℝ)]
    have hnorm_β : ‖β‖ = Real.sqrt (q : ℝ) := by
      have hns : ‖β‖ ^ 2 = (q : ℝ) := by
        have h := Complex.normSq_apply β
        rw [Complex.sq_norm]
        simp only [β, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im,
          Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add] at h ⊢
        have hΔr : Δ ^ 2 = 4 * (q : ℝ) - (a : ℝ) ^ 2 := Real.sq_sqrt hΔ_nn
        nlinarith
      nlinarith [norm_nonneg β, Real.sq_sqrt hq_pos.le, Real.sqrt_nonneg (q : ℝ)]
    let x : ℂ := (q : ℂ) ^ (-s)
    have hnorm_x : ‖x‖ = (q : ℝ) ^ (-s.re) := by
      dsimp only [x]
      rw [show (q : ℂ) = ((q : ℝ) : ℂ) by rfl, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
      simp
    have hlt_α : ‖α * x‖ < 1 := by
      rw [norm_mul, hnorm_α, hnorm_x, Real.sqrt_eq_rpow, ← Real.rpow_add hq_pos]
      exact Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 (by linarith)
    have hlt_β : ‖β * x‖ < 1 := by
      rw [norm_mul, hnorm_β, hnorm_x, Real.sqrt_eq_rpow, ← Real.rpow_add hq_pos]
      exact Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 (by linarith)
    have hfac : ecGoodEuler q a s = (1 - α * x) * (1 - β * x) := by
      unfold ecGoodEuler
      have hx2 : (q : ℂ) ^ ((1 : ℂ) - 2 * s) = (q : ℂ) * x ^ 2 := by
        dsimp only [x]
        rw [sq, ← Complex.cpow_add _ _ hq_ne]
        calc (q : ℂ) ^ ((1 : ℂ) - 2 * s)
            = (q : ℂ) ^ ((1 : ℂ) + (-s + -s)) := by congr 1; ring
          _ = (q : ℂ) ^ (1 : ℂ) * (q : ℂ) ^ (-s + -s) := Complex.cpow_add _ _ hq_ne
          _ = (q : ℂ) * (q : ℂ) ^ (-s + -s) := by rw [Complex.cpow_one]
      rw [hx2, show (q : ℂ) * x ^ 2 = (α * β) * x ^ 2 by rw [hαβ_prod],
        show (a : ℂ) * x = (α + β) * x by rw [hαβ_sum]]
      ring
    have hne1 : 1 - α * x ≠ 0 := by
      intro h0
      have : ‖α * x‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      linarith
    have hne2 : 1 - β * x ≠ 0 := by
      intro h0
      have : ‖β * x‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      linarith
    refine ⟨by rw [hfac]; exact mul_ne_zero hne1 hne2, ?_⟩
    have hc := hasSum_cauchy_range
      (hasSum_geometric_of_norm_lt_one hlt_α)
      (hasSum_geometric_of_norm_lt_one hlt_β)
      (by simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg (α * x)) hlt_α)
      (by simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg (β * x)) hlt_β)
    rw [show ((1 - α * x)⁻¹ * (1 - β * x)⁻¹) = (ecGoodEuler q a s)⁻¹ by rw [hfac, mul_inv]] at hc
    refine hc.congr_fun fun k ↦ ?_
    rw [ecGoodCoeff_eq_sum q a α β hαβ_sum hαβ_prod k, Finset.sum_mul]
    have hxk : (q : ℂ) ^ (-(k : ℂ) * s) = x ^ k := by
      dsimp only [x]; rw [← Complex.cpow_nat_mul]; congr 1; ring
    rw [hxk]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [mul_pow, mul_pow, show α ^ j * x ^ j * (β ^ (k - j) * x ^ (k - j)) =
      α ^ j * β ^ (k - j) * (x ^ j * x ^ (k - j)) by ring, ← pow_add, Nat.add_sub_cancel' hjk]
  · -- 2. Bad-reduction Euler factor -> geometric Dirichlet series
    intro q a s hq ha hs
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hnorm : ‖(a : ℂ) * (q : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, Complex.norm_intCast, show (q : ℂ) = ((q : ℝ) : ℂ) by rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
      have hlt : (q : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 (by linarith)
      simp only [Complex.neg_re]
      nlinarith [Real.rpow_nonneg hq_pos.le (-s.re)]
    refine ⟨?_, ?_⟩
    · unfold ecBadEuler
      intro h0
      have : ‖(a : ℂ) * (q : ℂ) ^ (-s)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      linarith
    · refine (hasSum_geometric_of_norm_lt_one hnorm).congr_fun fun k ↦ ?_
      rw [mul_pow, ← Complex.cpow_nat_mul]; congr 2; ring
  · -- 3. Frobenius trace identity and unified quadratic base-change factorization
    intro p a s α β hp hsum hprod
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hp2_pow : ∀ z : ℂ, ((p ^ 2 : ℕ) : ℂ) ^ z = ((p : ℂ) ^ z) ^ 2 := by
      intro z
      have h1 : ((p ^ 2 : ℕ) : ℂ) ^ z = (p : ℂ) ^ ((2 : ℝ) * z) := by
        rw [show ((p ^ 2 : ℕ) : ℂ) = (((p : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) by rw [Real.rpow_two]; push_cast; rfl,
          ← Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg p) (2 : ℝ) z]
        simp
      rw [h1, sq, ← Complex.cpow_add _ _ hp_ne]
      congr 1; push_cast; ring
    have hp2_s : ((p ^ 2 : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ 2 := hp2_pow (-s)
    have hp2_12s : ((p ^ 2 : ℕ) : ℂ) ^ ((1 : ℂ) - 2 * s) = ((p : ℂ) ^ ((1 : ℂ) - 2 * s)) ^ 2 :=
      hp2_pow ((1 : ℂ) - 2 * s)
    have hps_sq : ((p : ℂ) ^ (-s)) ^ 2 * (p : ℂ) = (p : ℂ) ^ ((1 : ℂ) - 2 * s) := by
      rw [sq, ← Complex.cpow_add _ _ hp_ne,
        show (p : ℂ) ^ (-s + -s) * (p : ℂ) = (p : ℂ) ^ (-s + -s) * (p : ℂ) ^ (1 : ℂ) by rw [Complex.cpow_one],
        ← Complex.cpow_add _ _ hp_ne]
      congr 1; ring
    have hinert : ecGoodEuler p a s * (1 + (a : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ ((1 : ℂ) - 2 * s)) =
        ecGoodEuler (p ^ 2) (a ^ 2 - 2 * (p : ℤ)) s := by
      unfold ecGoodEuler
      rw [hp2_s, hp2_12s]; push_cast
      linear_combination -2 * hps_sq
    refine ⟨by linear_combination (α + β + (a : ℂ)) * hsum - 2 * hprod, by rw [sq]; rfl, hinert, ?_⟩
    intro χ hχ
    rcases hχ with rfl | rfl | rfl
    · simp [ecGoodEuler, sq]
    · simp [ecGoodEuler]
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add, neg_sq, one_pow,
        if_neg (by norm_num : (-1 : ℤ) ≠ 1), if_neg (by norm_num : (-1 : ℤ) ≠ 0)]
      exact hinert
  · -- 4. Concrete curve y^2 = x^3 - x over F_5 and F_25
    refine ⟨by decide, by decide, countE25_eq_32, by rw [countE25_eq_32]; norm_num, by decide⟩
  · -- 5. Completed L-function base-change functional equation & conductor identity
    intro LE LT wE chiNegN NE DK s hNE hDK hwE hLE hLT
    refine ⟨?_, ?_⟩
    · simp only [Pi.mul_apply, hLE, hLT]
      calc wE * LE s * (chiNegN * wE * LT s) = chiNegN * wE ^ 2 * (LE s * LT s) := by ring
        _ = chiNegN * (LE s * LT s) := by rw [hwE]; ring
    · rw [← Complex.mul_cpow_ofReal_nonneg hNE.le (by positivity : 0 ≤ DK ^ 2 * NE)]
      congr 1; push_cast; ring
