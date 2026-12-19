import FormalConjectures.Mathoverflow.«339137»

/-! Equivalence of Mathoverflow 339137 and Green problem 28 via generating polynomials.
Forward: shift each finitely supported PMF to start at its support lower bound, build its
coefficient polynomial directly as a finitely supported function and normalize by the leading
coefficient (monic, nonnegative); the product has coefficients proportional to the convolution,
so uniformity of the sum makes it 0/1, and 0/1 factors give uniform marginals.
Backward: turn monic nonnegative polynomials into PMFs normalized by their coefficient sums; the
convolution is the normalized product, uniform since the product is 0/1, and uniformity of the
factors forces equal nonzero coefficients, hence 0/1 since the leading coefficient is 1.
Reused from the incumbent proof (credited to koolkao): the overall two-direction argument via
shifted/normalized polynomials, the lemmas characterizing 0/1 and nonnegative coefficients, the
convolution formula for indepSum and its finite-range version and vanishing for negative
arguments, the uniformity criterion via constant nonzero values with the card times value = 1
computation, the PMF.ofFinset construction from a polynomial, and the coefficient computations
of the product (coeff_mul, antidiagonal to range, toReal_sum / ofReal_sum_of_nonneg). -/

open scoped Polynomial ENNReal
open Polynomial Mathoverflow339137 Green28

theorem zo_iff (P : ℝ[X]) : IsZeroOne P ↔ ∀ n, P.coeff n ≠ 0 → P.coeff n = 1 :=
  ⟨fun h n hn => by simpa using h (coeff_mem_coeffs hn), fun h c hc => by
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc; simpa using h n (mem_support_iff.1 hn)⟩

theorem nn_iff (P : ℝ[X]) : (∀ c ∈ P.coeffs, 0 ≤ c) ↔ ∀ n, 0 ≤ P.coeff n :=
  ⟨fun h n => not_lt.1 fun h' => (h _ (coeff_mem_coeffs h'.ne)).not_gt h', fun h c hc => by
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc; exact h n⟩

theorem unif_eq {U : PMF ℤ} (h : IsUniformOnSupport U) {z w : ℤ} (hz : U z ≠ 0)
    (hw : U w ≠ 0) : U z = U w := by
  obtain ⟨s, hs, rfl⟩ := h
  simp_all

theorem unif_const {U : PMF ℤ} (hfin : U.support.Finite) (κ : ℝ≥0∞)
    (h : ∀ z, U z ≠ 0 → U z = κ) : IsUniformOnSupport U := by
  have hS : hfin.toFinset.card * κ = 1 := by
    rw [← U.tsum_coe, tsum_eq_sum (s := hfin.toFinset) (by simp), ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_congr rfl fun z hz => (h z (by simpa using hz)).symm
  refine ⟨_, hfin.toFinset_nonempty.2 U.support_nonempty, PMF.ext fun z => ?_⟩
  by_cases hz : U z = 0
  · simp [hz]
  · rw [h z hz, ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans hS)]
    simp [hz]

theorem isum_apply (X Y : PMF ℤ) (z : ℤ) :
    indepSum X Y z = ∑' x, X x * Y (z - x) := by
  show (X.bind fun x => Y.bind fun y => PMF.pure (x + y)) z = _
  rw [PMF.bind_apply]
  refine tsum_congr fun x => ?_
  rw [PMF.bind_apply, tsum_eq_single (z - x)]
  · simp
  · intro y hy
    rw [PMF.pure_apply, if_neg (by omega), mul_zero]

theorem isum_nat (X Y : PMF ℤ) (a b : ℤ) (hX : ∀ x < a, X x = 0) (hY : ∀ y < b, Y y = 0)
    (n : ℕ) : indepSum X Y (a + b + n) =
      ∑ i ∈ Finset.range (n + 1), X (a + i) * Y (b + ((n - i : ℕ) : ℤ)) := by
  rw [isum_apply, tsum_eq_sum (s := (Finset.range (n + 1)).image (fun i : ℕ => a + (i : ℤ)))]
  · rw [Finset.sum_image (fun i _ j _ h => by simpa using h)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    congr 2
    push_cast [this]
    ring
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hx
    by_cases hxa : x < a
    · simp [hX x hxa]
    · simp [hY (a + b + n - x) (by by_contra h; exact hx (x - a).toNat (by omega) (by omega))]

theorem isum_neg (X Y : PMF ℤ) (hX : ∀ x < 0, X x = 0) (hY : ∀ y < 0, Y y = 0) (z : ℤ)
    (hz : z < 0) : indepSum X Y z = 0 := by
  rw [isum_apply, ENNReal.tsum_eq_zero]
  intro x
  by_cases hx : x < 0
  · simp [hX x hx]
  · simp [hY (z - x) (by omega)]

theorem shift_poly (X : PMF ℤ) (hfin : X.support.Finite) :
    ∃ a : ℤ, ∃ p : ℝ[X], ∃ α > 0, (∀ x < a, X x = 0) ∧
      (∀ n : ℕ, p.coeff n = (X (a + n)).toReal * α) ∧ p.Monic ∧
      (IsZeroOne p → IsUniformOnSupport X) := by
  obtain ⟨a, ha⟩ := hfin.bddBelow
  obtain ⟨x, hx⟩ := X.support_nonempty
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = a + m := ⟨(x - a).toNat, by have := ha hx; omega⟩
  let p : ℝ[X] := ⟨⟨.ofSupportFinite (fun n : ℕ => (X (a + n)).toReal)
    ((hfin.preimage (f := fun n : ℕ => a + n) fun _ _ _ _ h => by simpa using h).subset
      fun n hn h => hn (by simp_all))⟩⟩
  have hnn : ∀ n, 0 ≤ p.coeff n := fun n => ENNReal.toReal_nonneg
  have hp : p ≠ 0 := fun h =>
    (ENNReal.toReal_ne_zero.2 ⟨hx, X.apply_ne_top _⟩ :
      (X (a + m)).toReal ≠ 0) ((congrArg (coeff · m) h).trans (coeff_zero m))
  have hα := inv_pos.2 ((hnn _).lt_of_ne' (leadingCoeff_ne_zero.2 hp))
  have hlo : ∀ x < a, X x = 0 := fun x h => by by_contra h'; have := ha h'; omega
  have hc : ∀ n : ℕ, (p * C p.leadingCoeff⁻¹).coeff n = (X (a + n)).toReal * p.leadingCoeff⁻¹ :=
    fun n => coeff_mul_C ..
  refine ⟨a, _, _, hα, hlo, hc, monic_mul_leadingCoeff_inv hp, fun h01 =>
    unif_const hfin (ENNReal.ofReal p.leadingCoeff⁻¹⁻¹) fun z hz => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = a + n :=
    ⟨(z - a).toNat, by by_contra h; exact hz (hlo z (by omega))⟩
  have h := (zo_iff _).1 h01 n (by
    rw [hc]; exact mul_ne_zero (ENNReal.toReal_ne_zero.2 ⟨hz, X.apply_ne_top _⟩) hα.ne')
  rw [← eq_inv_of_mul_eq_one_left ((hc n).symm.trans h), ENNReal.ofReal_toReal (X.apply_ne_top _)]

theorem pmf_of_poly (P : ℝ[X]) (hm : P.Monic) (hnn : ∀ n, 0 ≤ P.coeff n) :
    ∃ X : PMF ℤ, ∃ e > 0, X.support.Finite ∧
      (∀ z, X z = if 0 ≤ z then ENNReal.ofReal (P.coeff z.toNat / e) else 0) ∧
      (IsUniformOnSupport X → IsZeroOne P) := by
  have he := (Finset.single_le_sum (fun i _ => hnn i)
    (natDegree_mem_support_of_nonzero hm.ne_zero)).trans_lt'
      (by simp [hm.coeff_natDegree] : (0 : ℝ) < _)
  generalize hE : ∑ k ∈ P.support, P.coeff k = e at he
  set f : ℤ → ℝ≥0∞ := fun z => if 0 ≤ z then ENNReal.ofReal (P.coeff z.toNat / e) else 0
  have k : ∀ n : ℕ, f n = ENNReal.ofReal (P.coeff n / e) := fun n => by simp [f]
  have h0 : ∀ z ∉ P.support.image (fun k : ℕ => (k : ℤ)), f z = 0 := fun z hz => by
    rcases le_or_gt 0 z with h | h
    · lift z to ℕ using h
      simp_all [k]
    · simp [f, h.not_ge]
  have h1 : ∑ z ∈ P.support.image (fun k : ℕ => (k : ℤ)), f z = 1 := by
    rw [Finset.sum_image (fun i _ j _ h => by simpa using h)]
    simp only [k]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hnn i) he.le), ← Finset.sum_div,
      hE, div_self he.ne', ENNReal.ofReal_one]
  refine ⟨PMF.ofFinset f _ h1 h0, e, he, (Finset.finite_toSet _).subset fun z hz =>
    of_not_not fun h => hz (h0 z h), fun z => rfl, fun hU => (zo_iff P).2 fun n hn => ?_⟩
  have := unif_eq hU (z := n) (w := P.natDegree)
  simp only [PMF.ofFinset_apply, k, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    hm.coeff_natDegree] at this
  have := this (div_pos ((hnn n).lt_of_ne' hn) he) (div_pos one_pos he)
  rwa [ENNReal.ofReal_eq_ofReal_iff (div_nonneg (hnn n) he.le) (div_pos one_pos he).le,
    div_left_inj' he.ne'] at this

theorem OMA.solution : type_of% @Mathoverflow339137.mathoverflow_339137_probabilistic := by
  constructor
  · rintro hMO X Y ⟨hX, hY, hU⟩
    obtain ⟨a, p, α, hα, hpa, hpc, hPm, hXu⟩ := shift_poly X hX
    obtain ⟨b, q, β, hβ, hqb, hqc, hQm, hYu⟩ := shift_poly Y hY
    have hpq : ∀ n : ℕ, (p * q).coeff n = (indepSum X Y (a + b + n)).toReal * (α * β) :=
      fun n => by
        rw [isum_nat X Y a b hpa hqb n, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (X.apply_ne_top _) (Y.apply_ne_top _),
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [hpc, hqc, ENNReal.toReal_mul]; ring
    have h01 : IsZeroOne (p * q) := (zo_iff _).2 fun n hn => by
      have h1 := (hPm.mul hQm).coeff_natDegree
      rw [← h1]
      simp only [hpq] at hn h1 ⊢
      rw [unif_eq hU (w := a + b + (p * q).natDegree) (fun h => hn (by simp [h])) (fun h => by simp [h] at h1)]
    obtain ⟨h1, h2⟩ := hMO p q _ hPm hQm
      ((nn_iff _).2 fun n => hpc n ▸ mul_nonneg ENNReal.toReal_nonneg hα.le)
      ((nn_iff _).2 fun n => hqc n ▸ mul_nonneg ENNReal.toReal_nonneg hβ.le) rfl h01
    exact ⟨hXu h1, hYu h2⟩
  · rintro hG P Q R hPm hQm hPnn hQnn rfl hR01
    rw [nn_iff] at hPnn hQnn
    obtain ⟨X, eP, heP, hXf, hX, hXu⟩ := pmf_of_poly P hPm hPnn
    obtain ⟨Y, eQ, heQ, hYf, hY, hYu⟩ := pmf_of_poly Q hQm hQnn
    have hXneg : ∀ x < 0, X x = 0 := fun x hx => by rw [hX, if_neg (by omega)]
    have hYneg : ∀ y < 0, Y y = 0 := fun y hy => by rw [hY, if_neg (by omega)]
    have hUn : ∀ n : ℕ, indepSum X Y n = ENNReal.ofReal ((P * Q).coeff n / (eP * eQ)) := by
      intro n
      have := isum_nat X Y 0 0 hXneg hYneg n
      simp only [zero_add] at this
      rw [this, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div,
        ENNReal.ofReal_sum_of_nonneg fun i _ =>
          div_nonneg (mul_nonneg (hPnn _) (hQnn _)) (mul_pos heP heQ).le]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hX, hY, Nat.cast_nonneg, if_true, Int.toNat_natCast]
      rw [← ENNReal.ofReal_mul (div_nonneg (hPnn _) heP.le), mul_div_mul_comm]
    have hz : ∀ z, indepSum X Y z ≠ 0 → ∃ n : ℕ, z = n ∧ (P * Q).coeff n = 1 := fun z hz => by
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n :=
        ⟨z.toNat, by by_contra h; exact hz (isum_neg X Y hXneg hYneg z (by omega))⟩
      exact ⟨n, rfl, (zo_iff _).1 hR01 n fun h => hz (by simp [hUn, h])⟩
    obtain ⟨h1, h2⟩ := hG X Y ⟨hXf, hYf, unif_const
      (((P * Q).support.image (Nat.cast : ℕ → ℤ)).finite_toSet.subset fun z h => by
        obtain ⟨n, rfl, e⟩ := hz z h; simp [e])
      (ENNReal.ofReal (eP * eQ)⁻¹) fun z h => by obtain ⟨n, rfl, e⟩ := hz z h; simp [hUn, e]⟩
    exact ⟨hXu h1, hYu h2⟩
