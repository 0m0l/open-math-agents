import OMAStatements.S_mo_111126

/-!
# Proof: Canonical Levi Actions on Schubert Cells Are Algebraically Linearizable

Source: https://mathoverflow.net/questions/111126

Let `G ⊆ GL_m(k)` be a split reductive linear algebraic group over a characteristic-zero field
`k` satisfying the standard Bruhat axioms, with standard parabolic `P = P_I` and Schubert cell
`C = B n_w P_I / P_I ⊆ G / P_I`.

1. We prove `stabilizesCell_iff`: a standard parabolic `P_J` stabilizes `C` iff every simple
   root `α_j` (`j ∈ J`) satisfies `w⁻¹(α_j) ∈ Φ(L_I)`. Hence `J_max` defines the unique largest
   stabilizing standard parabolic `Q_max = P_{J_max}`.
2. For any stabilizing standard parabolic `P_J` and any Levi subgroup `L' = u₀ L_J u₀⁻¹`
   (`u₀ ∈ U_J`), `L_J` normalizes the cell Lie algebra `u_w = ⊕_{γ ∈ Φ_w} k X_γ` and fixes the
   base coset `n_w P_I`. Using truncated matrix exponential/logarithm, polynomial BCH, height
   unpeeling, and polynomial unipotent factorization `U = U_w · U_w'`, we construct an
   algebraic linear representation `ρ : L' →* End_k(k^{Φ_w})` and a polynomial automorphism
   `ψ : k^{Φ_w} ≃ k^{Φ_w}` intertwining `ρ` with the canonical `L'-action` on `C`.
-/

namespace OMA.P_mo_111126

open OMA.S_mo_111126

/-! ## Module 1: Truncated Exponential, Logarithm, Adjoint Formula, and Polynomial BCH -/

section ExpLog

variable {k : Type*} [Field k]

/-- Truncated exponential in any `k`-algebra. -/
noncomputable def expAlg (k : Type*) [Field k] {R : Type*} [Ring R] [Algebra k R]
    (m : ℕ) (A : R) : R :=
  ∑ r ∈ Finset.range m, ((Nat.factorial r : k)⁻¹) • A ^ r

/-- Truncated logarithm in any `k`-algebra. -/
noncomputable def logAlg (k : Type*) [Field k] {R : Type*} [Ring R] [Algebra k R]
    (m : ℕ) (u : R) : R :=
  ∑ r ∈ Finset.range m,
    (if r = 0 then (0 : k) else (-1 : k) ^ (r - 1) * (r : k)⁻¹) • (u - 1) ^ r

/-- Truncated exponential polynomial `∑_{r < m} (1/r!) X^r` in `k[X]`. -/
noncomputable def expPoly1 (k : Type*) [Field k] (m : ℕ) : Polynomial k :=
  ∑ r ∈ Finset.range m, Polynomial.C ((Nat.factorial r : k)⁻¹) * Polynomial.X ^ r

/-- Truncated logarithm polynomial `∑_{1 ≤ r < m} ((-1)^{r-1}/r) X^r` in `k[X]`. -/
noncomputable def logPoly1 (k : Type*) [Field k] (m : ℕ) : Polynomial k :=
  ∑ r ∈ Finset.range m,
    Polynomial.C (if r = 0 then (0 : k) else (-1 : k) ^ (r - 1) * (r : k)⁻¹) * Polynomial.X ^ r

lemma expAlg_eq_expMat {m : ℕ} (A : Matrix (Fin m) (Fin m) k) :
    expAlg k m A = expMat A := rfl

lemma aeval_expPoly1 {R : Type*} [Ring R] [Algebra k R] (m : ℕ) (A : R) :
    Polynomial.aeval A (expPoly1 k m) = expAlg k m A := by
  simp only [expPoly1, expAlg, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    ← Algebra.smul_def]

lemma aeval_logPoly1 {R : Type*} [Ring R] [Algebra k R] (m : ℕ) (B : R) :
    Polynomial.aeval B (logPoly1 k m) = logAlg k m (1 + B) := by
  simp only [logPoly1, logAlg, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    ← Algebra.smul_def, add_sub_cancel_left]

lemma coeff_expPoly1 (m r : ℕ) :
    (expPoly1 k m).coeff r = if r < m then ((Nat.factorial r : k)⁻¹) else 0 := by
  simp [expPoly1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

lemma coeff_logPoly1 (m r : ℕ) :
    (logPoly1 k m).coeff r =
      if r < m then (if r = 0 then (0 : k) else (-1 : k) ^ (r - 1) * (r : k)⁻¹) else 0 := by
  simp [logPoly1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

lemma X_pow_dvd_iff_coeff_zero {R : Type*} [CommRing R] (P : Polynomial R) (n : ℕ) :
    Polynomial.X ^ n ∣ P ↔ ∀ r < n, P.coeff r = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩ r hr
    rw [Polynomial.coeff_X_pow_mul']
    simp [hr]
  · intro h
    rw [Polynomial.X_pow_dvd_iff]
    exact h

lemma X_pow_dvd_comp {R : Type*} [CommRing R] (P Q : Polynomial R) (n : ℕ)
    (hQ : Q.coeff 0 = 0) : Polynomial.X ^ n ∣ (P * Polynomial.X ^ n).comp Q := by
  rw [Polynomial.mul_comp, Polynomial.X_pow_comp]
  have hXdvd : Polynomial.X ∣ Q := by rw [Polynomial.X_dvd_iff]; exact hQ
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hXdvd n) _

lemma neg_pow_alg {R : Type*} [Ring R] [Algebra k R] (A : R) (n : ℕ) :
    (-A) ^ n = ((-1 : k) ^ n) • A ^ n := by
  rw [show -A = (-1 : k) • A by simp, smul_pow]

section CharZeroExpLog

variable [CharZero k]

lemma derivative_expPoly1 (m : ℕ) (hm : 1 ≤ m) :
    Polynomial.derivative (expPoly1 k m) = expPoly1 k (m - 1) := by
  ext r
  rw [Polynomial.coeff_derivative, coeff_expPoly1, coeff_expPoly1]
  by_cases hr : r < m - 1
  · have hr1 : r + 1 < m := by omega
    simp only [hr, hr1, ↓reduceIte]
    have hfac : ((r + 1).factorial : k) = ((r : k) + 1) * (r.factorial : k) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hrne : (r : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    rw [hfac, mul_inv, mul_comm ((r : k) + 1)⁻¹, mul_assoc, inv_mul_cancel₀ hrne, mul_one]
  · have hr1 : ¬ (r + 1 < m) := by omega
    simp [hr, hr1]

lemma derivative_logPoly1_mul (m : ℕ) (hm : 1 ≤ m) :
    (1 + Polynomial.X) * Polynomial.derivative (logPoly1 k m) =
      1 - Polynomial.C ((-1 : k) ^ (m - 1)) * Polynomial.X ^ (m - 1) := by
  let D : Polynomial k := ∑ r ∈ Finset.range (m - 1), Polynomial.C ((-1 : k) ^ r) * Polynomial.X ^ r
  have hDcoeff : ∀ r, D.coeff r = if r < m - 1 then (-1 : k) ^ r else 0 := by
    intro r
    simp only [D, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  have hd : Polynomial.derivative (logPoly1 k m) = D := by
    ext r
    rw [Polynomial.coeff_derivative, coeff_logPoly1, hDcoeff]
    by_cases hr : r < m - 1
    · have hr1 : r + 1 < m := by omega
      have hrne : (r : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      simp only [hr, hr1, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add,
        Nat.cast_one]
      rw [mul_assoc, inv_mul_cancel₀ hrne, mul_one]
    · have hr1 : ¬ (r + 1 < m) := by omega
      simp [hr, hr1]
  rw [hd]
  ext r
  rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rcases r with _ | r
  · rw [Polynomial.coeff_X_mul_zero, add_zero, hDcoeff]
    by_cases hm1 : m = 1
    · subst hm1; simp
    · have h0 : 0 < m - 1 := by omega
      have hne : (0 : ℕ) ≠ m - 1 := by omega
      simp [h0, hne]
  · rw [Polynomial.coeff_X_mul, hDcoeff, hDcoeff]
    by_cases hr : r + 1 < m - 1
    · have hr0 : r < m - 1 := by omega
      have hne : r + 1 ≠ m - 1 := by omega
      simp only [hr, hr0, hne, Nat.succ_ne_zero, ↓reduceIte, mul_zero, sub_zero, pow_succ]
      ring
    · by_cases heq : r + 1 = m - 1
      · have hr0 : r < m - 1 := by omega
        rw [← heq]
        simp [pow_succ]
      · have hr0 : ¬ (r < m - 1) := by omega
        simp [hr, hr0, heq]

omit [CharZero k] in
lemma expPoly1_sub_pred (m : ℕ) (hm : 1 ≤ m) :
    expPoly1 k m - expPoly1 k (m - 1) =
      Polynomial.C ((Nat.factorial (m - 1) : k)⁻¹) * Polynomial.X ^ (m - 1) := by
  ext r
  rw [Polynomial.coeff_sub, coeff_expPoly1, coeff_expPoly1,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hr : r = m - 1
  · subst hr
    have hlt : m - 1 < m := by omega
    simp [hlt]
  · by_cases hlt : r < m - 1
    · have hlt2 : r < m := by omega
      simp [hr, hlt, hlt2]
    · have hlt2 : ¬ (r < m) := by omega
      simp [hr, hlt, hlt2]

lemma X_pow_dvd_log_comp_exp_sub_one (m : ℕ) (hm : 1 ≤ m) :
    Polynomial.X ^ m ∣ (logPoly1 k m).comp (expPoly1 k m - 1) - Polynomial.X := by
  set E := expPoly1 k m
  set L := logPoly1 k m
  set P := L.comp (E - 1) - Polynomial.X
  have hE0 : (E - 1).coeff 0 = 0 := by
    rw [Polynomial.coeff_sub, coeff_expPoly1, Polynomial.coeff_one_zero]
    simp [show 0 < m by omega]
  have hP0 : P.coeff 0 = 0 := by
    have hL0 : L.coeff 0 = 0 := by simp [L, coeff_logPoly1]
    change (L.comp (E - 1) - Polynomial.X).coeff 0 = 0
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, sub_zero,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      ← Polynomial.coeff_zero_eq_eval_zero, hE0, ← Polynomial.coeff_zero_eq_eval_zero, hL0]
  have hderiv : Polynomial.X ^ (m - 1) ∣ Polynomial.derivative P := by
    have h1 : Polynomial.derivative P =
        Polynomial.derivative E * (Polynomial.derivative L).comp (E - 1) - 1 := by
      simp [P, Polynomial.derivative_comp]
    rw [h1, derivative_expPoly1 m hm]
    have hmul : (1 + (E - 1)) * (Polynomial.derivative L).comp (E - 1) =
        1 - Polynomial.C ((-1 : k) ^ (m - 1)) * (E - 1) ^ (m - 1) := by
      have := congr_arg (fun q => q.comp (E - 1)) (derivative_logPoly1_mul (k := k) m hm)
      simpa [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp,
        Polynomial.C_comp, Polynomial.X_pow_comp, Polynomial.one_comp] using this
    have hE1 : 1 + (E - 1) = E := by ring
    rw [hE1] at hmul
    have hdiff : expPoly1 k (m - 1) * (Polynomial.derivative L).comp (E - 1) - 1 =
        -((E - expPoly1 k (m - 1)) * (Polynomial.derivative L).comp (E - 1)) -
          Polynomial.C ((-1 : k) ^ (m - 1)) * (E - 1) ^ (m - 1) := by
      linear_combination hmul
    rw [hdiff, expPoly1_sub_pred m hm]
    have hd1 : Polynomial.X ^ (m - 1) ∣
        -((Polynomial.C ((Nat.factorial (m - 1) : k)⁻¹) * Polynomial.X ^ (m - 1)) *
          (Polynomial.derivative L).comp (E - 1)) :=
      dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have hd2 : Polynomial.X ^ (m - 1) ∣ Polynomial.C ((-1 : k) ^ (m - 1)) * (E - 1) ^ (m - 1) := by
      have hXdvd : Polynomial.X ∣ E - 1 := by rw [Polynomial.X_dvd_iff]; exact hE0
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hXdvd (m - 1)) _
    exact dvd_sub hd1 hd2
  rw [X_pow_dvd_iff_coeff_zero] at hderiv ⊢
  intro r hr
  rcases r with _ | r
  · exact hP0
  · have hlt : r < m - 1 := by omega
    have h := hderiv r hlt
    rw [Polynomial.coeff_derivative] at h
    have hrne : (r : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    exact (mul_eq_zero.mp h).resolve_right hrne

lemma X_pow_dvd_exp_comp_log (m : ℕ) (hm : 1 ≤ m) :
    Polynomial.X ^ m ∣ (expPoly1 k m).comp (logPoly1 k m) - (1 + Polynomial.X) := by
  set E := expPoly1 k m
  set L := logPoly1 k m
  set P := E.comp L
  have hL0 : L.coeff 0 = 0 := by simp [L, coeff_logPoly1]
  have hP0 : P.coeff 0 = 1 := by
    have hE0 : E.coeff 0 = 1 := by simp [E, coeff_expPoly1, show 0 < m by omega]
    simp only [P, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    rw [← Polynomial.coeff_zero_eq_eval_zero, hL0, ← Polynomial.coeff_zero_eq_eval_zero, hE0]
  have hode : Polynomial.X ^ (m - 1) ∣ (1 + Polynomial.X) * Polynomial.derivative P - P := by
    have hdP : Polynomial.derivative P =
        Polynomial.derivative L * (Polynomial.derivative E).comp L :=
      Polynomial.derivative_comp E L
    rw [hdP, derivative_expPoly1 m hm]
    have hLmul := derivative_logPoly1_mul (k := k) m hm
    have hrew : (1 + Polynomial.X) * (Polynomial.derivative L * (expPoly1 k (m - 1)).comp L) - P =
        -((E - expPoly1 k (m - 1)).comp L * ((1 + Polynomial.X) * Polynomial.derivative L)) -
          P * (Polynomial.C ((-1 : k) ^ (m - 1)) * Polynomial.X ^ (m - 1)) := by
      have hsub : (E - expPoly1 k (m - 1)).comp L = P - (expPoly1 k (m - 1)).comp L := by
        simp [P, Polynomial.sub_comp]
      rw [hsub]
      linear_combination P * hLmul
    rw [hrew, expPoly1_sub_pred m hm]
    have hd1 : Polynomial.X ^ (m - 1) ∣
        -((Polynomial.C ((Nat.factorial (m - 1) : k)⁻¹) * Polynomial.X ^ (m - 1)).comp L *
          ((1 + Polynomial.X) * Polynomial.derivative L)) :=
      dvd_neg.mpr (dvd_mul_of_dvd_left (X_pow_dvd_comp _ _ _ hL0) _)
    have hd2 : Polynomial.X ^ (m - 1) ∣
        P * (Polynomial.C ((-1 : k) ^ (m - 1)) * Polynomial.X ^ (m - 1)) :=
      dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    exact dvd_sub hd1 hd2
  rw [X_pow_dvd_iff_coeff_zero] at hode ⊢
  have hPcoeff : ∀ r < m, P.coeff r = if r = 0 then 1 else if r = 1 then 1 else 0 := by
    intro r
    induction r with
    | zero => intro _; simp [hP0]
    | succ r ih =>
      intro hr
      have hr1 : r < m - 1 := by omega
      have h := hode r hr1
      simp only [add_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
        Polynomial.coeff_derivative] at h
      have hrne : (r : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      rcases r with _ | r'
      · simp only [Polynomial.coeff_X_mul_zero, add_zero, Nat.cast_zero, zero_add, mul_one,
          hP0, sub_eq_zero] at h
        simp [h]
      · have ih' := ih (by omega)
        simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at h
        rcases r' with _ | r''
        · simp only [Nat.succ_ne_zero, ↓reduceIte] at ih'
          rw [ih'] at h
          have h2 : P.coeff 2 * ((1 : k) + 1) = 0 := by
            push_cast at h; linear_combination h
          have h0 : P.coeff 2 = 0 := (mul_eq_zero.mp h2).resolve_right (by norm_num)
          simp [h0]
        · have ih0 : P.coeff (r'' + 2) = 0 := by simpa using ih'
          rw [ih0] at h
          have h2 : P.coeff (r'' + 3) * (((r'' + 2 : ℕ) : k) + 1) = 0 := by
            push_cast at h ⊢; linear_combination h
          have h0 : P.coeff (r'' + 3) = 0 := (mul_eq_zero.mp h2).resolve_right hrne
          simp [h0]
  intro r hr
  rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    hPcoeff r hr]
  rcases r with _ | _ | r <;> simp

lemma logAlg_expAlg {R : Type*} [Ring R] [Algebra k R] {m : ℕ} (hm : 1 ≤ m) (A : R)
    (hA : A ^ m = 0) : logAlg k m (expAlg k m A) = A := by
  obtain ⟨Q, hQ⟩ := X_pow_dvd_log_comp_exp_sub_one (k := k) m hm
  have hev := congr_arg (Polynomial.aeval A) hQ
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X, hA, zero_mul, sub_eq_zero] at hev
  rw [Polynomial.aeval_comp] at hev
  simp only [map_sub, map_one, aeval_expPoly1, aeval_logPoly1, add_sub_cancel] at hev
  exact hev

lemma expAlg_logAlg {R : Type*} [Ring R] [Algebra k R] {m : ℕ} (hm : 1 ≤ m) (B : R)
    (hB : B ^ m = 0) : expAlg k m (logAlg k m (1 + B)) = 1 + B := by
  obtain ⟨Q, hQ⟩ := X_pow_dvd_exp_comp_log (k := k) m hm
  have hev := congr_arg (Polynomial.aeval B) hQ
  simp only [map_sub, map_add, map_one, map_mul, map_pow, Polynomial.aeval_X, hB, zero_mul,
    sub_eq_zero] at hev
  rw [Polynomial.aeval_comp, aeval_logPoly1, aeval_expPoly1] at hev
  exact hev

omit [CharZero k] in
lemma expAlg_zero {R : Type*} [Ring R] [Algebra k R] {m : ℕ} (hm : 1 ≤ m) :
    expAlg k m (0 : R) = 1 := by
  rw [expAlg, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; simp [zero_pow hb]
  · intro h; exact absurd (Finset.mem_range.mpr hm) h

omit [CharZero k] in
lemma logAlg_one {R : Type*} [Ring R] [Algebra k R] (m : ℕ) :
    logAlg k m (1 : R) = 0 := by
  rw [logAlg]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : r = 0
  · simp [hr]
  · simp [hr, zero_pow hr]

/-- Convolution reindexing for finite sums vanishing outside `i < m, j < m`. -/
lemma sum_range_double_eq_conv {M : Type*} [AddCommMonoid M] (m : ℕ) (F : ℕ → ℕ → M)
    (hF : ∀ i j, m ≤ i ∨ m ≤ j → F i j = 0) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, F i j =
      ∑ r ∈ Finset.range (2 * m), ∑ i ∈ Finset.range (r + 1), F i (r - i) := by
  have hl : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, F i j =
      ∑ i ∈ Finset.range (2 * m), ∑ j ∈ Finset.range (2 * m),
        if i + j < 2 * m then F i j else 0 := by
    have h1 : ∀ i ∈ Finset.range m, ∑ j ∈ Finset.range m, F i j =
        ∑ j ∈ Finset.range (2 * m), if i + j < 2 * m then F i j else 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [← Finset.sum_subset (Finset.range_mono (by omega : m ≤ 2 * m))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        simp [show i + j < 2 * m by omega]
      · intro j _ hnot
        simp only [Finset.mem_range, not_lt] at hnot
        split_ifs
        · exact hF i j (Or.inr hnot)
        · rfl
    rw [Finset.sum_congr rfl h1]
    refine Finset.sum_subset (Finset.range_mono (by omega : m ≤ 2 * m)) fun i _ hnot => ?_
    simp only [Finset.mem_range, not_lt] at hnot
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs
    · exact hF i j (Or.inl hnot)
    · rfl
  rw [hl, ← Finset.sum_product']
  rw [Finset.sum_sigma' (Finset.range (2 * m)) (fun r => Finset.range (r + 1))
    (fun r i => F i (r - i))]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun q => ⟨q.1 + q.2, q.1⟩) (fun p => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro q _; ext <;> simp
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    ext
    · simp; omega
    · simp
  · intro q _; simp

lemma expAlg_add_of_comm {R : Type*} [Ring R] [Algebra k R] {m : ℕ} (hm : 1 ≤ m) {A B : R}
    (hcomm : A * B = B * A) (hAB : ∀ a b, m ≤ a + b → A ^ a * B ^ b = 0) :
    expAlg k m (A + B) = expAlg k m A * expAlg k m B := by
  have hmul : expAlg k m A * expAlg k m B =
      ∑ r ∈ Finset.range (2 * m), ∑ i ∈ Finset.range (r + 1),
        (((i.factorial : k)⁻¹) * (((r - i).factorial : k)⁻¹)) • (A ^ i * B ^ (r - i)) := by
    simp only [expAlg, Finset.sum_mul_sum, smul_mul_smul_comm]
    refine sum_range_double_eq_conv m
      (fun i j => (((i.factorial : k)⁻¹) * ((j.factorial : k)⁻¹)) • (A ^ i * B ^ j)) ?_
    intro i j hij
    have hge : m ≤ i + j := by omega
    rw [hAB i j hge, smul_zero]
  rw [hmul]
  have hsplit : ∑ r ∈ Finset.range (2 * m), ∑ i ∈ Finset.range (r + 1),
        (((i.factorial : k)⁻¹) * (((r - i).factorial : k)⁻¹)) • (A ^ i * B ^ (r - i)) =
      ∑ r ∈ Finset.range m, ∑ i ∈ Finset.range (r + 1),
        (((i.factorial : k)⁻¹) * (((r - i).factorial : k)⁻¹)) • (A ^ i * B ^ (r - i)) := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
    intro r _ hnot
    simp only [Finset.mem_range, not_lt] at hnot
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hAB i (r - i) (by omega), smul_zero]
  rw [hsplit, expAlg]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Commute.add_pow hcomm r, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range_succ_iff] at hi
  rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul k, smul_smul]
  congr 1
  have hch := Nat.choose_mul_factorial_mul_factorial hi
  have hch' : ((r.choose i : k) * (i.factorial : k) * ((r - i).factorial : k)) =
      (r.factorial : k) := by exact_mod_cast hch
  have h1 : (r.factorial : k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have h2 : (i.factorial : k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have h3 : ((r - i).factorial : k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r - i)
  field_simp [h1, h2, h3]
  rw [← hch']

lemma expAlg_mul_expAlg_neg {R : Type*} [Ring R] [Algebra k R] {m : ℕ} (hm : 1 ≤ m) (A : R)
    (hA : A ^ m = 0) : expAlg k m A * expAlg k m (-A) = 1 := by
  have h := expAlg_add_of_comm (k := k) hm (A := A) (B := -A) (by simp) (by
    intro a b hab
    rw [neg_pow_alg (k := k), Algebra.mul_smul_comm, ← pow_add, show A ^ (a + b) = 0 from by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab; rw [hd, pow_add, hA, zero_mul], smul_zero])
  rw [add_neg_cancel, expAlg_zero hm] at h
  exact h.symm

lemma expAlg_neg_mul_expAlg {R : Type*} [Ring R] [Algebra k R] {m : ℕ} (hm : 1 ≤ m) (A : R)
    (hA : A ^ m = 0) : expAlg k m (-A) * expAlg k m A = 1 := by
  have h := expAlg_mul_expAlg_neg (k := k) hm (-A) (by
    rw [neg_pow_alg (k := k), hA, smul_zero])
  simpa using h

omit [CharZero k] in
lemma gl_mul_inv {m : ℕ} (g : Matrix.GeneralLinearGroup (Fin m) k) :
    (g : Matrix (Fin m) (Fin m) k) * (g⁻¹ : Matrix (Fin m) (Fin m) k) = 1 := by
  simp

omit [CharZero k] in
lemma gl_inv_mul {m : ℕ} (g : Matrix.GeneralLinearGroup (Fin m) k) :
    (g⁻¹ : Matrix (Fin m) (Fin m) k) * (g : Matrix (Fin m) (Fin m) k) = 1 := by
  simp

omit [CharZero k] in
lemma gl_mul_val_inv {m : ℕ} (g : Matrix.GeneralLinearGroup (Fin m) k) :
    (g : Matrix (Fin m) (Fin m) k) *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) = 1 := by
  simp

omit [CharZero k] in
lemma gl_val_inv_mul {m : ℕ} (g : Matrix.GeneralLinearGroup (Fin m) k) :
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
      (g : Matrix (Fin m) (Fin m) k) = 1 := by
  simp

omit [CharZero k] in
lemma gl_coe_inv {m : ℕ} (g : Matrix.GeneralLinearGroup (Fin m) k) :
    ((g : Matrix (Fin m) (Fin m) k))⁻¹ =
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) :=
  Matrix.inv_eq_right_inv (gl_mul_val_inv g)

omit [CharZero k] in
lemma expMat_conj {m : ℕ} (g : Matrix.GeneralLinearGroup (Fin m) k)
    (A : Matrix (Fin m) (Fin m) k) :
    (g : Matrix (Fin m) (Fin m) k) * expMat A * (g⁻¹ : Matrix (Fin m) (Fin m) k) =
      expMat ((g : Matrix (Fin m) (Fin m) k) * A * (g⁻¹ : Matrix (Fin m) (Fin m) k)) := by
  have hpow : ∀ r : ℕ, (g : Matrix (Fin m) (Fin m) k) * A ^ r * (g⁻¹ : Matrix (Fin m) (Fin m) k) =
      ((g : Matrix (Fin m) (Fin m) k) * A * (g⁻¹ : Matrix (Fin m) (Fin m) k)) ^ r := by
    intro r
    induction r with
    | zero => simp [gl_mul_inv g]
    | succ r ih =>
      rw [pow_succ, pow_succ, ← ih]
      simp only [mul_assoc]
      rw [← mul_assoc (g⁻¹ : Matrix (Fin m) (Fin m) k) (g : Matrix (Fin m) (Fin m) k),
        gl_inv_mul g, one_mul]
  simp only [expMat, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hpow]

omit [CharZero k] in
lemma logAlg_conj {m : ℕ} (g : Matrix.GeneralLinearGroup (Fin m) k)
    (u : Matrix (Fin m) (Fin m) k) :
    (g : Matrix (Fin m) (Fin m) k) * logAlg k m u * (g⁻¹ : Matrix (Fin m) (Fin m) k) =
      logAlg k m ((g : Matrix (Fin m) (Fin m) k) * u * (g⁻¹ : Matrix (Fin m) (Fin m) k)) := by
  have hsub : (g : Matrix (Fin m) (Fin m) k) * (u - 1) * (g⁻¹ : Matrix (Fin m) (Fin m) k) =
      (g : Matrix (Fin m) (Fin m) k) * u * (g⁻¹ : Matrix (Fin m) (Fin m) k) - 1 := by
    rw [mul_sub, sub_mul, mul_one, gl_mul_inv g]
  have hpow : ∀ r : ℕ,
      (g : Matrix (Fin m) (Fin m) k) * (u - 1) ^ r * (g⁻¹ : Matrix (Fin m) (Fin m) k) =
      ((g : Matrix (Fin m) (Fin m) k) * u * (g⁻¹ : Matrix (Fin m) (Fin m) k) - 1) ^ r := by
    intro r
    rw [← hsub]
    induction r with
    | zero => simp [gl_mul_inv g]
    | succ r ih =>
      rw [pow_succ, pow_succ, ← ih]
      simp only [mul_assoc]
      rw [← mul_assoc (g⁻¹ : Matrix (Fin m) (Fin m) k) (g : Matrix (Fin m) (Fin m) k),
        gl_inv_mul g, one_mul]
  simp only [logAlg, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hpow]

/-- Adjoint operator `ad A B = A * B - B * A` on any ring. -/
def adOp {R : Type*} [Ring R] (A B : R) : R := A * B - B * A

omit [CharZero k] in
lemma adOp_iterate_eq_sum {R : Type*} [Ring R] [Algebra k R] (A B : R) (r : ℕ) :
    (adOp A)^[r] B =
      ∑ x ∈ Finset.range (r + 1),
        ((r.choose x : k) * (-1 : k) ^ (r - x)) • (A ^ x * B * A ^ (r - x)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, adOp]
    simp only [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hL : ∑ x ∈ Finset.range (r + 1),
        ((r.choose x : k) * (-1 : k) ^ (r - x)) • (A * (A ^ x * B * A ^ (r - x))) =
        ∑ x ∈ Finset.range (r + 1),
          ((r.choose x : k) * (-1 : k) ^ (r - x)) • (A ^ (x + 1) * B * A ^ (r - x)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_succ', ← mul_assoc, ← mul_assoc]
    have hR : ∑ x ∈ Finset.range (r + 1),
        ((r.choose x : k) * (-1 : k) ^ (r - x)) • (A ^ x * B * A ^ (r - x) * A) =
        -∑ x ∈ Finset.range (r + 1),
          ((r.choose x : k) * (-1 : k) ^ (r + 1 - x)) • (A ^ x * B * A ^ (r + 1 - x)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range_succ_iff] at hx
      have hsub : r + 1 - x = (r - x) + 1 := by omega
      rw [hsub, pow_succ, pow_succ, mul_assoc, mul_assoc, ← neg_smul]
      congr 1; ring
    rw [hL, hR, sub_neg_eq_add]
    rw [Finset.sum_range_succ' (fun x => (((r + 1).choose x : k) * (-1 : k) ^ (r + 1 - x)) •
      (A ^ x * B * A ^ (r + 1 - x))) (r + 1)]
    rw [Finset.sum_range_succ' (fun x => ((r.choose x : k) * (-1 : k) ^ (r + 1 - x)) •
      (A ^ x * B * A ^ (r + 1 - x))) r]
    rw [Finset.sum_range_succ (fun x => ((r.choose x : k) * (-1 : k) ^ (r - x)) •
      (A ^ (x + 1) * B * A ^ (r - x))) r]
    rw [Finset.sum_range_succ (fun x => (((r + 1).choose (x + 1) : k) *
      (-1 : k) ^ (r + 1 - (x + 1))) • (A ^ (x + 1) * B * A ^ (r + 1 - (x + 1)))) r]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero,
      Nat.add_sub_add_right]
    have hmid : ∑ x ∈ Finset.range r,
        ((r.choose x : k) * (-1 : k) ^ (r - x)) • (A ^ (x + 1) * B * A ^ (r - x)) +
        ∑ x ∈ Finset.range r,
          ((r.choose (x + 1) : k) * (-1 : k) ^ (r - x)) • (A ^ (x + 1) * B * A ^ (r - x)) =
        ∑ x ∈ Finset.range r,
          (((r + 1).choose (x + 1) : k) * (-1 : k) ^ (r - x)) •
            (A ^ (x + 1) * B * A ^ (r - x)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← add_smul, Nat.choose_succ_succ, Nat.cast_add]; congr 1; ring
    have hfin := congr_arg
      (fun z => z + ((1 : k) * (-1 : k) ^ (r + 1)) • (A ^ 0 * B * A ^ (r + 1)) +
        ((1 : k) * (-1 : k) ^ 0) • (A ^ (r + 1) * B * A ^ 0)) hmid
    simpa [add_assoc, add_left_comm, add_comm] using hfin

omit [CharZero k] in
lemma adOp_iterate_eq_zero {R : Type*} [Ring R] [Algebra k R] {m : ℕ} (A B : R)
    (hA : A ^ m = 0) {r : ℕ} (hr : 2 * m ≤ r) : (adOp A)^[r] B = 0 := by
  rw [adOp_iterate_eq_sum (k := k)]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_range_succ_iff] at hx
  by_cases h1 : m ≤ x
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
    rw [hd, pow_add, hA, zero_mul, zero_mul, zero_mul, smul_zero]
  · have h2 : m ≤ r - x := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2
    rw [show A ^ (r - x) = A ^ m * A ^ d by rw [hd, pow_add], hA, zero_mul, mul_zero, smul_zero]

/-- `exp_m(A) * B * exp_m(-A) = ∑_{r < 2m} (1/r!) (ad A)^r B` in any `k`-algebra when `A^m = 0`. -/
lemma exp_conj_eq_ad_sum {R : Type*} [Ring R] [Algebra k R] (m : ℕ) (A B : R) (hA : A ^ m = 0) :
    expAlg k m A * B * expAlg k m (-A) =
    ∑ r ∈ Finset.range (2 * m), ((r.factorial : k)⁻¹) • (adOp A)^[r] B := by
  have hRHS : ∑ r ∈ Finset.range (2 * m), ((r.factorial : k)⁻¹) • (adOp A)^[r] B =
      ∑ r ∈ Finset.range (2 * m), ∑ i ∈ Finset.range (r + 1),
        (((i.factorial : k)⁻¹) * (((r - i).factorial : k)⁻¹) * (-1 : k) ^ (r - i)) •
          (A ^ i * B * A ^ (r - i)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [adOp_iterate_eq_sum (k := k), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range_succ_iff] at hi
    rw [smul_smul]
    congr 1
    have hch := Nat.choose_mul_factorial_mul_factorial hi
    have hch' : ((r.choose i : k) * (i.factorial : k) * ((r - i).factorial : k)) =
        (r.factorial : k) := by exact_mod_cast hch
    have h1 : (r.factorial : k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    have h2 : (i.factorial : k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have h3 : ((r - i).factorial : k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r - i)
    field_simp [h1, h2, h3]
    rw [← hch']
  rw [hRHS, expAlg, expAlg]
  simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Finset.smul_sum, smul_smul]
  have hterm : ∀ i j,
      ((i.factorial : k)⁻¹ * (j.factorial : k)⁻¹) • (A ^ i * B * (-A) ^ j) =
        (((i.factorial : k)⁻¹) * ((j.factorial : k)⁻¹) * (-1 : k) ^ j) • (A ^ i * B * A ^ j) := by
    intro i j
    rw [neg_pow_alg (k := k), Algebra.mul_smul_comm, smul_smul]
  have hLHS : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      ((j.factorial : k)⁻¹ * (i.factorial : k)⁻¹) • (A ^ i * B * (-A) ^ j) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        (((i.factorial : k)⁻¹) * ((j.factorial : k)⁻¹) * (-1 : k) ^ j) • (A ^ i * B * A ^ j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm ((j.factorial : k)⁻¹), hterm i j]
  have hLHS' : ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range m,
      ((j.factorial : k)⁻¹ * (i.factorial : k)⁻¹) • (A ^ i * B * (-A) ^ j) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        (((i.factorial : k)⁻¹) * ((j.factorial : k)⁻¹) * (-1 : k) ^ j) • (A ^ i * B * A ^ j) := by
    rw [Finset.sum_comm, hLHS]
  rw [hLHS']
  refine sum_range_double_eq_conv m
    (fun i j => (((i.factorial : k)⁻¹) * ((j.factorial : k)⁻¹) * (-1 : k) ^ j) •
      (A ^ i * B * A ^ j)) ?_
  intro i j hij
  rcases hij with h1 | h2
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
    rw [hd, pow_add, hA, zero_mul, zero_mul, zero_mul, smul_zero]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2
    rw [show A ^ j = A ^ m * A ^ d by rw [hd, pow_add], hA, zero_mul, mul_zero, smul_zero]

/-- Associative non-unital subalgebra generated by a subset `S` of `M_m(k)`. -/
def assocSpan {m : ℕ} (S : Set (Matrix (Fin m) (Fin m) k)) :
    Submodule k (Matrix (Fin m) (Fin m) k) :=
  Submodule.span k { A | ∃ l : List (Matrix (Fin m) (Fin m) k), l ≠ [] ∧ (∀ x ∈ l, x ∈ S) ∧
    A = l.prod }

omit [CharZero k] in
lemma mem_assocSpan_of_mem {m : ℕ} {S : Set (Matrix (Fin m) (Fin m) k)}
    {A : Matrix (Fin m) (Fin m) k} (hA : A ∈ S) : A ∈ assocSpan S :=
  Submodule.subset_span ⟨[A], List.cons_ne_nil _ _, by simpa using hA, by simp⟩

omit [CharZero k] in
lemma assocSpan_mul_mem {m : ℕ} {S : Set (Matrix (Fin m) (Fin m) k)}
    {A B : Matrix (Fin m) (Fin m) k} (hA : A ∈ assocSpan S) (hB : B ∈ assocSpan S) :
    A * B ∈ assocSpan S := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨l₁, hl₁, hS₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hB
    · rintro _ ⟨l₂, hl₂, hS₂, rfl⟩
      refine Submodule.subset_span ⟨l₁ ++ l₂, by simp [hl₁], ?_, by simp⟩
      intro x hx; rw [List.mem_append] at hx; rcases hx with h | h
      · exact hS₁ x h
      · exact hS₂ x h
    · simp
    · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx
  · simp
  · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

omit [CharZero k] in
lemma assocSpan_prod_eq_zero {m : ℕ} {S : Set (Matrix (Fin m) (Fin m) k)}
    (hS : ∀ f : Fin m → Matrix (Fin m) (Fin m) k,
      (∀ i : Fin m, f i ∈ Submodule.span k S) → (List.ofFn f).prod = 0) :
    ∀ l : List (Matrix (Fin m) (Fin m) k), m ≤ l.length →
      (∀ x ∈ l, x ∈ assocSpan S) → l.prod = 0 := by
  have hbase : ∀ l : List (Matrix (Fin m) (Fin m) k), m ≤ l.length →
      (∀ x ∈ l, x ∈ Submodule.span k S) → l.prod = 0 := by
    intro l hl hmem
    have htake : l.take m ++ l.drop m = l := List.take_append_drop m l
    rw [← htake, List.prod_append]
    have hlen : (l.take m).length = m := List.length_take_of_le hl
    let f : Fin m → Matrix (Fin m) (Fin m) k := fun i => (l.take m).get ⟨i.1, by omega⟩
    have hof : List.ofFn f = l.take m := by
      refine List.ext_get (by simp [hlen]) fun i hi₁ hi₂ => ?_
      simp [f]
    have hfmem : ∀ i : Fin m, f i ∈ Submodule.span k S := fun i =>
      hmem _ (List.mem_of_mem_take (List.get_mem _ _))
    rw [← hof, hS f hfmem, zero_mul]
  have hgen : ∀ l : List (Matrix (Fin m) (Fin m) k), m ≤ l.length →
      (∀ x ∈ l, ∃ t : List (Matrix (Fin m) (Fin m) k), t ≠ [] ∧ (∀ y ∈ t, y ∈ S) ∧ x = t.prod) →
      l.prod = 0 := by
    intro l hl hmem
    have hex : ∃ L : List (Matrix (Fin m) (Fin m) k),
        l.length ≤ L.length ∧ (∀ y ∈ L, y ∈ S) ∧ l.prod = L.prod := by
      clear hl
      induction l with
      | nil => exact ⟨[], le_rfl, by simp, rfl⟩
      | cons u us ih =>
        obtain ⟨tu, htune, htuS, rfl⟩ := hmem u List.mem_cons_self
        obtain ⟨Lus, hLuslen, hLusS, hLusprod⟩ :=
          ih (fun z hz => hmem z (List.mem_cons_of_mem _ hz))
        refine ⟨tu ++ Lus, ?_, ?_, by simp [hLusprod]⟩
        · have := List.length_pos_of_ne_nil htune
          simp only [List.length_append, List.length_cons]; omega
        · intro y hy; rw [List.mem_append] at hy
          rcases hy with h | h; exacts [htuS y h, hLusS y h]
    obtain ⟨L, hLlen, hLS, hLprod⟩ := hex
    rw [hLprod]
    exact hbase L (le_trans hl hLlen) (fun y hy => Submodule.subset_span (hLS y hy))
  intro l hl hmem
  have hall : ∀ (p q : List (Matrix (Fin m) (Fin m) k)),
      m ≤ p.length + q.length →
      (∀ x ∈ p, ∃ t : List (Matrix (Fin m) (Fin m) k), t ≠ [] ∧ (∀ y ∈ t, y ∈ S) ∧ x = t.prod) →
      (∀ x ∈ q, x ∈ assocSpan S) →
      (p ++ q).prod = 0 := by
    intro p q
    induction q generalizing p with
    | nil =>
      intro hlen hp _
      simp only [List.append_nil, List.length_nil, add_zero] at hlen ⊢
      exact hgen p hlen hp
    | cons a qs ih =>
      intro hlen hp hq
      have ha : a ∈ assocSpan S := hq a List.mem_cons_self
      have hqs : ∀ x ∈ qs, x ∈ assocSpan S := fun x hx => hq x (List.mem_cons_of_mem _ hx)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · intro x hx
        have := ih (p ++ [x]) (by simp only [List.length_append,
          List.length_cons] at hlen ⊢; omega) (by
          intro z hz; rw [List.mem_append, List.mem_singleton] at hz
          rcases hz with h | rfl; exacts [hp z h, hx]) hqs
        simpa [List.append_assoc] using this
      · simp
      · intro x y _ _ hx hy
        simp only [List.prod_append, List.prod_cons] at hx hy ⊢
        rw [add_mul, mul_add, hx, hy, add_zero]
      · intro c x _ hx
        simp only [List.prod_append, List.prod_cons] at hx ⊢
        rw [Matrix.smul_mul, Matrix.mul_smul, hx, smul_zero]
  simpa using hall [] l (by simpa using hl) (by simp) hmem

omit [CharZero k] in
lemma assocSpan_pow_eq_zero {m : ℕ} {S : Set (Matrix (Fin m) (Fin m) k)}
    (hS : ∀ f : Fin m → Matrix (Fin m) (Fin m) k,
      (∀ i : Fin m, f i ∈ Submodule.span k S) → (List.ofFn f).prod = 0)
    {A : Matrix (Fin m) (Fin m) k} (hA : A ∈ assocSpan S) : A ^ m = 0 := by
  have := assocSpan_prod_eq_zero hS (List.replicate m A) (by simp) (by
    intro x hx; rw [List.mem_replicate] at hx; exact hx.2 ▸ hA)
  simpa using this

/-- Evaluation at `1` for polynomials over any (possibly noncommutative) ring `R`. -/
def evalOne {R : Type*} [Ring R] (P : Polynomial R) : R :=
  P.sum (fun _ c => c)

lemma evalOne_add {R : Type*} [Ring R] (P Q : Polynomial R) :
    evalOne (P + Q) = evalOne P + evalOne Q := by
  simp only [evalOne]
  exact Polynomial.sum_add_index _ _ _ (fun _ => rfl) (fun _ _ _ => rfl)

lemma evalOne_sub {R : Type*} [Ring R] (P Q : Polynomial R) :
    evalOne (P - Q) = evalOne P - evalOne Q := by
  have h := evalOne_add (P - Q) Q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

omit [CharZero k] in
lemma evalOne_smul {R : Type*} [Ring R] [Algebra k R] (c : k) (P : Polynomial R) :
    evalOne (c • P) = c • evalOne P := by
  simp only [evalOne, Polynomial.sum_def, Polynomial.coeff_smul, Finset.smul_sum]
  refine Finset.sum_subset (Polynomial.support_smul c P) fun i _ hi => ?_
  rw [Polynomial.mem_support_iff, not_not] at hi
  exact hi

lemma evalOne_zero {R : Type*} [Ring R] : evalOne (0 : Polynomial R) = 0 := by
  simp [evalOne]

lemma evalOne_C {R : Type*} [Ring R] (a : R) : evalOne (Polynomial.C a) = a := by
  simp [evalOne, Polynomial.sum_C_index]

lemma evalOne_one {R : Type*} [Ring R] : evalOne (1 : Polynomial R) = 1 := by
  rw [← Polynomial.C_1, evalOne_C]

lemma evalOne_monomial {R : Type*} [Ring R] (n : ℕ) (a : R) :
    evalOne (Polynomial.monomial n a) = a := by
  simp [evalOne, Polynomial.sum_monomial_index]

lemma X_eq_monomial_one {R : Type*} [Ring R] :
    (Polynomial.X : Polynomial R) = Polynomial.monomial 1 1 := by
  apply Polynomial.ext; intro i
  rw [Polynomial.coeff_X, Polynomial.coeff_monomial]

lemma evalOne_X {R : Type*} [Ring R] : evalOne (Polynomial.X : Polynomial R) = 1 := by
  rw [X_eq_monomial_one, evalOne_monomial]

lemma evalOne_mul {R : Type*} [Ring R] (P Q : Polynomial R) :
    evalOne (P * Q) = evalOne P * evalOne Q := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [add_mul, evalOne_add, evalOne_add, ih₁, ih₂, add_mul]
  | monomial n a =>
    induction Q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => rw [mul_add, evalOne_add, evalOne_add, ih₁, ih₂, mul_add]
    | monomial m b =>
      rw [Polynomial.monomial_mul_monomial, evalOne_monomial, evalOne_monomial, evalOne_monomial]

lemma evalOne_pow {R : Type*} [Ring R] (P : Polynomial R) (n : ℕ) :
    evalOne (P ^ n) = (evalOne P) ^ n := by
  induction n with
  | zero => simp [evalOne_one]
  | succ n ih => rw [pow_succ, pow_succ, evalOne_mul, ih]

lemma evalOne_sum {R : Type*} [Ring R] {ι : Type*} (s : Finset ι) (f : ι → Polynomial R) :
    evalOne (∑ i ∈ s, f i) = ∑ i ∈ s, evalOne (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalOne_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalOne_add, ih]

lemma coeff_mul_zero_ring {R : Type*} [Ring R] (P Q : Polynomial R) :
    (P * Q).coeff 0 = P.coeff 0 * Q.coeff 0 := by
  simp [Polynomial.coeff_mul]

/-- Coefficientwise derivative map `Polynomial (Polynomial R) → Polynomial (Polynomial R)`. -/
noncomputable def mapDt {R : Type*} [Ring R] (F : Polynomial (Polynomial R)) :
    Polynomial (Polynomial R) :=
  F.sum (fun i c => Polynomial.monomial i (Polynomial.derivative c))

lemma coeff_mapDt {R : Type*} [Ring R] (F : Polynomial (Polynomial R)) (i : ℕ) :
    (mapDt F).coeff i = Polynomial.derivative (F.coeff i) := by
  classical
  simp only [mapDt, Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · push Not at h; simp [h]

lemma mapDt_C {R : Type*} [Ring R] (P : Polynomial R) :
    mapDt (Polynomial.C P) = Polynomial.C (Polynomial.derivative P) := by
  apply Polynomial.ext; intro i
  simp [coeff_mapDt, Polynomial.coeff_C]; split_ifs <;> simp

lemma mapDt_mul {R : Type*} [Ring R] (F G : Polynomial (Polynomial R)) :
    mapDt (F * G) = mapDt F * G + F * mapDt G := by
  apply Polynomial.ext; intro n
  simp only [coeff_mapDt, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum,
    Polynomial.derivative_mul, Finset.sum_add_distrib]

lemma derivative_mapDt {R : Type*} [Ring R] (F : Polynomial (Polynomial R)) :
    Polynomial.derivative (mapDt F) = mapDt (Polynomial.derivative F) := by
  apply Polynomial.ext; intro n
  rw [Polynomial.coeff_derivative, coeff_mapDt, coeff_mapDt, Polynomial.coeff_derivative]
  have hc : ((n : Polynomial R) + 1) = Polynomial.C ((n : R) + 1) := by simp
  rw [hc, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero]

lemma evalOne_mapDt {R : Type*} [Ring R] (F : Polynomial (Polynomial R)) :
    evalOne (mapDt F) = Polynomial.derivative (evalOne F) := by
  rw [mapDt, Polynomial.sum_def, evalOne_sum, evalOne, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => evalOne_monomial i _

lemma X_mul_C_comm {R : Type*} [Ring R] (A : R) :
    Polynomial.X * Polynomial.C A = Polynomial.C A * Polynomial.X := by
  apply Polynomial.ext; intro i
  rcases i with _ | i
  · simp
  · simp

lemma C_mul_X_mul_C_pow_comm {R : Type*} [Ring R] (A : R) (t : ℕ) :
    Polynomial.C A * (Polynomial.X * Polynomial.C A) ^ t =
      (Polynomial.X * Polynomial.C A) ^ t * Polynomial.C A := by
  induction t with
  | zero => simp
  | succ t iht =>
    rw [pow_succ, ← mul_assoc, iht, mul_assoc, ← mul_assoc (Polynomial.C A) Polynomial.X,
      ← X_mul_C_comm A]
    simp only [mul_assoc]

lemma X_mul_C_pow_eq {R : Type*} [Ring R] (A : R) (t : ℕ) :
    (Polynomial.X * Polynomial.C A) ^ t = Polynomial.X ^ t * Polynomial.C (A ^ t) := by
  induction t with
  | zero => simp
  | succ t iht =>
    rw [pow_succ, iht, pow_succ, pow_succ, map_mul, mul_assoc, ← mul_assoc (Polynomial.C (A ^ t)),
      ← X_mul_C_comm (A ^ t), mul_assoc, mul_assoc]

lemma derivative_X_mul_C_pow {R : Type*} [Ring R] (A : R) (n : ℕ) :
    Polynomial.derivative ((Polynomial.X * Polynomial.C A) ^ n) =
      (n : Polynomial R) * Polynomial.C A * (Polynomial.X * Polynomial.C A) ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Polynomial.derivative_mul, ih]
    have hd : Polynomial.derivative (Polynomial.X * Polynomial.C A) = Polynomial.C A := by
      simp [Polynomial.derivative_mul]
    rw [hd, Nat.add_sub_cancel]
    rcases n with _ | n'
    · simp
    · rw [Nat.add_sub_cancel, mul_assoc, mul_assoc, ← pow_succ,
        ← C_mul_X_mul_C_pow_comm A (n' + 1)]
      push_cast
      noncomm_ring

lemma derivative_expAlg_X_mul_C {R : Type*} [Ring R] [Algebra k R] {m : ℕ} (hm : 1 ≤ m)
    (A : R) (hA : A ^ m = 0) :
    Polynomial.derivative (expAlg k m (Polynomial.X * Polynomial.C A)) =
      Polynomial.C A * expAlg k m (Polynomial.X * Polynomial.C A) := by
  simp only [expAlg, map_sum, Polynomial.derivative_smul, derivative_X_mul_C_pow]
  have hpowm : (Polynomial.X * Polynomial.C A) ^ m = 0 := by
    rw [X_mul_C_pow_eq, hA, map_zero, mul_zero]
  have htop : Polynomial.C A * (Polynomial.X * Polynomial.C A) ^ (m - 1) = 0 := by
    have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    have : Polynomial.X * (Polynomial.C A * (Polynomial.X * Polynomial.C A) ^ (m - 1)) = 0 := by
      rw [← mul_assoc, ← pow_succ', hm1, hpowm]
    apply Polynomial.ext; intro i
    have hi := congr_arg (fun p => p.coeff (i + 1)) this
    simpa [Polynomial.coeff_X_mul] using hi
  rw [Finset.mul_sum]
  have hrg : Finset.range m = Finset.range ((m - 1) + 1) := by rw [Nat.sub_add_cancel hm]
  rw [hrg, Finset.sum_range_succ' _ (m - 1), Finset.sum_range_succ _ (m - 1)]
  simp only [Nat.cast_zero, zero_mul, smul_zero, add_zero, Algebra.mul_smul_comm, htop]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Nat.add_sub_cancel]
  have hfac : ((r + 1).factorial : k) = ((r : k) + 1) * (r.factorial : k) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hrne : (r : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have hnat : ((r + 1 : ℕ) : Polynomial R) * Polynomial.C A =
      ((r : k) + 1) • Polynomial.C A := by
    rw [show ((r : k) + 1) = ((r + 1 : ℕ) : k) by push_cast; rfl, Nat.cast_smul_eq_nsmul,
      nsmul_eq_mul]
  rw [hnat, Algebra.smul_mul_assoc, smul_smul, hfac, mul_inv, mul_comm ((r : k) + 1)⁻¹,
    mul_assoc, inv_mul_cancel₀ hrne, mul_one]

/-- Polynomial Duhamel identity: if `Z : Polynomial R` satisfies `Z^m = 0`, then
`exp(-Z) * d/dt exp(Z) = ∑_{j < 2m} ((-1)^j / (j+1)!) (ad Z)^j (Z')`. -/
lemma duhamel_formula {R : Type*} [Ring R] [Algebra k R] {m : ℕ} (hm : 1 ≤ m)
    (Z : Polynomial R) (hZm : Z ^ m = 0) :
    expAlg k m (-Z) * Polynomial.derivative (expAlg k m Z) =
      ∑ j ∈ Finset.range (2 * m),
        ((-1 : k) ^ j * ((j + 1).factorial : k)⁻¹) • (adOp Z)^[j] (Polynomial.derivative Z) := by
  let ES : Polynomial (Polynomial R) := expAlg k m (Polynomial.X * Polynomial.C Z)
  let EnS : Polynomial (Polynomial R) := expAlg k m (Polynomial.X * Polynomial.C (-Z))
  let H : Polynomial (Polynomial R) := EnS * mapDt ES
  have hnegZm : (-Z) ^ m = 0 := by rw [neg_pow_alg (k := k), hZm, smul_zero]
  have hdEnS : Polynomial.derivative EnS = EnS * Polynomial.C (-Z) := by
    rw [derivative_expAlg_X_mul_C (k := k) hm (-Z) hnegZm]
    simp only [EnS, expAlg, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [C_mul_X_mul_C_pow_comm (-Z) t]
  have hdES : Polynomial.derivative ES = Polynomial.C Z * ES :=
    derivative_expAlg_X_mul_C (k := k) hm Z hZm
  have hdH : Polynomial.derivative H = EnS * Polynomial.C (Polynomial.derivative Z) * ES := by
    change Polynomial.derivative (EnS * mapDt ES) = _
    rw [Polynomial.derivative_mul, hdEnS, derivative_mapDt, hdES, mapDt_mul, mapDt_C,
      Polynomial.C_neg]
    have h1 : EnS * -Polynomial.C Z * mapDt ES = -(EnS * Polynomial.C Z * mapDt ES) := by
      have hm1 : EnS * -Polynomial.C Z = -(EnS * Polynomial.C Z) := by
        apply Polynomial.ext; intro i; simp [Polynomial.coeff_mul]
      rw [hm1]
      apply Polynomial.ext; intro i; simp [Polynomial.coeff_mul]
    rw [h1, mul_add, ← mul_assoc, ← mul_assoc]
    abel
  have hEnS_eq : EnS = expAlg k m (-(Polynomial.X * Polynomial.C Z)) := by
    change expAlg k m (Polynomial.X * Polynomial.C (-Z)) = _
    congr 1
    apply Polynomial.ext; intro i
    rw [Polynomial.coeff_neg, Polynomial.coeff_mul, Polynomial.coeff_mul]
    simp only [Polynomial.C_neg, Polynomial.coeff_neg, mul_neg, Finset.sum_neg_distrib]
  have hpow_XZ : (-(Polynomial.X * Polynomial.C Z)) ^ m = 0 := by
    rw [neg_pow_alg (k := k), X_mul_C_pow_eq, hZm, map_zero, mul_zero, smul_zero]
  have had_eq : EnS * Polynomial.C (Polynomial.derivative Z) * ES =
      ∑ j ∈ Finset.range (2 * m),
        Polynomial.monomial j
          (((-1 : k) ^ j * (j.factorial : k)⁻¹) • (adOp Z)^[j] (Polynomial.derivative Z)) := by
    rw [hEnS_eq]
    have hconj := exp_conj_eq_ad_sum (k := k) m (-(Polynomial.X * Polynomial.C Z))
      (Polynomial.C (Polynomial.derivative Z)) hpow_XZ
    rw [neg_neg] at hconj
    rw [hconj]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiter : ∀ (t : ℕ) (B : Polynomial R),
        (adOp (-(Polynomial.X * Polynomial.C Z)))^[t] (Polynomial.C B) =
          Polynomial.monomial t ((-1 : k) ^ t • (adOp Z)^[t] B) := by
      intro t B
      induction t with
      | zero => simp
      | succ t iht =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iht, adOp, adOp]
        have hXC : -(Polynomial.X * Polynomial.C Z) = Polynomial.monomial 1 (-Z) := by
          rw [X_eq_monomial_one, ← Polynomial.monomial_zero_left,
            Polynomial.monomial_mul_monomial, add_zero, one_mul, ← map_neg]
        rw [hXC, Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial,
          add_comm 1 t, ← map_sub]
        congr 1
        simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, neg_mul, mul_neg,
          sub_neg_eq_add, pow_succ, mul_one, neg_smul]
        rw [← smul_add, ← smul_neg]
        congr 1; abel
    rw [hiter j (Polynomial.derivative Z), Polynomial.smul_monomial, smul_smul]
    congr 1; ring
  rw [had_eq] at hdH
  have hH0 : H.coeff 0 = 0 := by
    change (EnS * mapDt ES).coeff 0 = 0
    rw [coeff_mul_zero_ring, coeff_mapDt]
    have hES0 : ES.coeff 0 = 1 := by
      simp only [ES, expAlg, Polynomial.finsetSum_coeff, Polynomial.coeff_smul]
      have h0 : ∀ r ∈ Finset.range m,
          ((r.factorial : k)⁻¹) • ((Polynomial.X * Polynomial.C Z) ^ r).coeff 0 =
            if r = 0 then (1 : Polynomial R) else 0 := by
        intro r _
        rcases r with _ | r
        · simp
        · rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero, smul_zero]; simp
      rw [Finset.sum_congr rfl h0, Finset.sum_ite_eq']
      simp [show 0 < m by omega]
    rw [hES0, Polynomial.derivative_one, mul_zero]
  have hHcoeff : ∀ j : ℕ, H.coeff (j + 1) =
      if j < 2 * m then
        ((-1 : k) ^ j * ((j + 1).factorial : k)⁻¹) • (adOp Z)^[j] (Polynomial.derivative Z)
      else 0 := by
    intro j
    have hc := congr_arg (fun p => p.coeff j) hdH
    rw [Polynomial.coeff_derivative] at hc
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range] at hc
    have hrne : ((j + 1 : ℕ) : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have hcast : H.coeff (j + 1) * ((j : Polynomial R) + 1) =
        ((j + 1 : ℕ) : k) • H.coeff (j + 1) := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul']; push_cast; rfl
    rw [hcast] at hc
    have hinv := congr_arg (fun x => ((j + 1 : ℕ) : k)⁻¹ • x) hc
    rw [smul_smul, inv_mul_cancel₀ hrne, one_smul] at hinv
    rw [hinv]
    split_ifs with hj
    · rw [smul_smul]
      congr 1
      have hfac : ((j + 1).factorial : k) = ((j + 1 : ℕ) : k) * (j.factorial : k) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac, mul_inv]; ring
    · simp
  have hHsum : H = ∑ j ∈ Finset.range (2 * m),
      Polynomial.monomial (j + 1)
        (((-1 : k) ^ j * ((j + 1).factorial : k)⁻¹) •
          (adOp Z)^[j] (Polynomial.derivative Z)) := by
    apply Polynomial.ext; intro i
    rcases i with _ | j
    · simp [hH0]
    · rw [hHcoeff j]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      have : ∀ x ∈ Finset.range (2 * m),
          (if x + 1 = j + 1 then
            ((-1 : k) ^ x * ((x + 1).factorial : k)⁻¹) • (adOp Z)^[x] (Polynomial.derivative Z)
           else 0) =
          if x = j then
            ((-1 : k) ^ x * ((x + 1).factorial : k)⁻¹) • (adOp Z)^[x] (Polynomial.derivative Z)
          else 0 := by
        intro x _; simp
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      simp
  have hev := congr_arg evalOne hHsum
  have hevH : evalOne H = expAlg k m (-Z) * Polynomial.derivative (expAlg k m Z) := by
    change evalOne (EnS * mapDt ES) = _
    simp only [evalOne_mul, evalOne_mapDt, ES, EnS, expAlg, evalOne_sum, evalOne_smul,
      evalOne_pow, evalOne_X, evalOne_C, one_mul]
  rw [hevH, evalOne_sum] at hev
  refine hev.trans (Finset.sum_congr rfl fun j _ => evalOne_monomial (j + 1) _)

omit [CharZero k] in
lemma poly_pow_eq_zero_of_nilp {m : ℕ} {N : Submodule k (Matrix (Fin m) (Fin m) k)}
    (hNnilp : ∀ l : List (Matrix (Fin m) (Fin m) k), m ≤ l.length →
      (∀ x ∈ l, x ∈ N) → l.prod = 0)
    (P : Polynomial (Matrix (Fin m) (Fin m) k)) (hP : ∀ i, P.coeff i ∈ N) :
    P ^ m = 0 := by
  let M := Matrix (Fin m) (Fin m) k
  suffices h : ∀ l : List (Polynomial M), m ≤ l.length →
      (∀ Q ∈ l, ∀ i, Q.coeff i ∈ N) → l.prod = 0 by
    simpa using h (List.replicate m P) (by simp) (by
      intro Q hQ; rw [List.mem_replicate] at hQ; exact hQ.2 ▸ hP)
  intro l hl hmem
  apply Polynomial.ext; intro d
  rw [Polynomial.coeff_zero]
  have hexp : ∀ (L : List (Polynomial M)) (d : ℕ),
      (∀ Q ∈ L, ∀ i, Q.coeff i ∈ N) →
      (L.prod).coeff d ∈ Submodule.span k
        { A : M | ∃ t : List M, t.length = L.length ∧ (∀ x ∈ t, x ∈ N) ∧ A = t.prod } := by
    intro L
    induction L with
    | nil =>
      intro d _
      simp only [List.prod_nil, Polynomial.coeff_one]
      split_ifs
      · exact Submodule.subset_span ⟨[], rfl, by simp, rfl⟩
      · exact Submodule.zero_mem _
    | cons Q Qs ih =>
      intro d hQ
      rw [List.prod_cons, Polynomial.coeff_mul]
      refine Submodule.sum_mem _ fun ij _ => ?_
      have h1 := hQ Q List.mem_cons_self ij.1
      have h2 := ih ij.2 (fun R hR => hQ R (List.mem_cons_of_mem _ hR))
      refine Submodule.span_induction ?_ ?_ ?_ ?_ h2
      · rintro _ ⟨t, htlen, htN, rfl⟩
        refine Submodule.subset_span ⟨Q.coeff ij.1 :: t, by simp [htlen], ?_, rfl⟩
        intro x hx; rw [List.mem_cons] at hx; rcases hx with rfl | h
        exacts [h1, htN x h]
      · simp
      · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx
  refine Submodule.span_induction ?_ rfl ?_ ?_ (hexp l d hmem)
  · rintro _ ⟨t, htlen, htN, rfl⟩; exact hNnilp t (by omega) htN
  · intro x y _ _ hx hy; rw [hx, hy, add_zero]
  · intro c x _ hx; rw [hx, smul_zero]

/-- BCH closure: if `N` is an associative nilpotent subalgebra of `M_m(k)` (`N^m = 0`) and `𝔩 ≤ N`
is a Lie subalgebra (`[A, B] ∈ 𝔩`), then for any `X, Y ∈ 𝔩`,
`logAlg k m (expMat X * expMat Y) ∈ 𝔩`. -/
lemma bch_mem_lieSub {m : ℕ} {N 𝔩 : Submodule k (Matrix (Fin m) (Fin m) k)}
    (hNmul : ∀ A ∈ N, ∀ B ∈ N, A * B ∈ N)
    (hNnilp : ∀ l : List (Matrix (Fin m) (Fin m) k), m ≤ l.length →
      (∀ x ∈ l, x ∈ N) → l.prod = 0)
    (h𝔩N : 𝔩 ≤ N)
    (h𝔩br : ∀ A ∈ 𝔩, ∀ B ∈ 𝔩, A * B - B * A ∈ 𝔩)
    {X Y : Matrix (Fin m) (Fin m) k} (hX : X ∈ 𝔩) (hY : Y ∈ 𝔩) :
    logAlg k m (expMat X * expMat Y) ∈ 𝔩 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : logAlg k 0 (expMat X * expMat Y) = 0 := Subsingleton.elim _ _
    rw [this]; exact Submodule.zero_mem 𝔩
  · let M := Matrix (Fin m) (Fin m) k
    have hcoeff_mul : ∀ P Q : Polynomial M,
        (∀ i, P.coeff i ∈ N) → (∀ i, Q.coeff i ∈ N) → ∀ i, (P * Q).coeff i ∈ N := by
      intro P Q hP hQ i
      rw [Polynomial.coeff_mul]
      exact Submodule.sum_mem N fun ij _ => hNmul _ (hP ij.1) _ (hQ ij.2)
    have hcoeff_pow : ∀ (P : Polynomial M) (n : ℕ), 1 ≤ n →
        (∀ i, P.coeff i ∈ N) → ∀ i, (P ^ n).coeff i ∈ N := by
      intro P n hn hP
      induction n with
      | zero => omega
      | succ n ih =>
        rcases n with _ | n'
        · simpa using hP
        · rw [pow_succ]; exact hcoeff_mul _ _ (ih (by omega)) hP
    let U : Polynomial M := Polynomial.C (expMat X) * expAlg k m (Polynomial.X * Polynomial.C Y)
    let Z : Polynomial M := logAlg k m U
    have hX_N : X ∈ N := h𝔩N hX
    have hY_N : Y ∈ N := h𝔩N hY
    have hXm : X ^ m = 0 := by
      have := hNnilp (List.replicate m X) (by simp) (by
        intro a ha; rw [List.mem_replicate] at ha; exact ha.2 ▸ hX_N)
      simpa using this
    have hYm : Y ^ m = 0 := by
      have := hNnilp (List.replicate m Y) (by simp) (by
        intro a ha; rw [List.mem_replicate] at ha; exact ha.2 ▸ hY_N)
      simpa using this
    have hrg : Finset.range m = Finset.range ((m - 1) + 1) := by rw [Nat.sub_add_cancel hm]
    have hB1 : expMat X - 1 ∈ N := by
      have hsplit : expMat X - 1 =
          ∑ r ∈ Finset.range (m - 1), ((Nat.factorial (r + 1) : k)⁻¹) • X ^ (r + 1) := by
        rw [expMat, hrg, Finset.sum_range_succ']
        simp
      rw [hsplit]
      refine Submodule.sum_mem N fun r _ => Submodule.smul_mem N _ ?_
      have : ∀ n, 1 ≤ n → X ^ n ∈ N := by
        intro n hn; induction n with
        | zero => omega
        | succ n ih =>
          rcases n with _ | n'
          · simpa using hX_N
          · rw [pow_succ]; exact hNmul _ (ih (by omega)) _ hX_N
      exact this (r + 1) (by omega)
    have hXY_N : ∀ i, (Polynomial.X * Polynomial.C Y).coeff i ∈ N := by
      intro i
      rcases i with _ | i
      · simp
      · rw [Polynomial.coeff_X_mul, Polynomial.coeff_C]
        split_ifs
        · exact hY_N
        · exact Submodule.zero_mem N
    have hB2 : ∀ i, (expAlg k m (Polynomial.X * Polynomial.C Y) - 1).coeff i ∈ N := by
      have hsplit : expAlg k m (Polynomial.X * Polynomial.C Y) - 1 =
          ∑ r ∈ Finset.range (m - 1),
            ((Nat.factorial (r + 1) : k)⁻¹) • (Polynomial.X * Polynomial.C Y) ^ (r + 1) := by
        rw [expAlg, hrg, Finset.sum_range_succ']
        simp
      rw [hsplit]
      intro i
      rw [Polynomial.finsetSum_coeff]
      refine Submodule.sum_mem N fun r _ => ?_
      rw [Polynomial.coeff_smul]
      exact Submodule.smul_mem N _ (hcoeff_pow _ (r + 1) (by omega) hXY_N i)
    have hU_sub_N : ∀ i, (U - 1).coeff i ∈ N := by
      intro i
      have hdecomp : U - 1 = Polynomial.C (expMat X - 1) +
          (expAlg k m (Polynomial.X * Polynomial.C Y) - 1) +
          Polynomial.C (expMat X - 1) * (expAlg k m (Polynomial.X * Polynomial.C Y) - 1) := by
        change Polynomial.C (expMat X) * expAlg k m (Polynomial.X * Polynomial.C Y) - 1 = _
        rw [map_sub, map_one, sub_mul, mul_sub, one_mul, mul_one]
        abel
      rw [hdecomp, Polynomial.coeff_add, Polynomial.coeff_add]
      have hCB1 : ∀ j, (Polynomial.C (expMat X - 1)).coeff j ∈ N := by
        intro j; rw [Polynomial.coeff_C]; split_ifs; exacts [hB1, Submodule.zero_mem N]
      exact Submodule.add_mem N (Submodule.add_mem N (hCB1 i) (hB2 i))
        (hcoeff_mul _ _ hCB1 hB2 i)
    have hZ_N : ∀ i, Z.coeff i ∈ N := by
      intro i
      simp only [Z, logAlg, Polynomial.finsetSum_coeff, Polynomial.coeff_smul]
      refine Submodule.sum_mem N fun r _ => ?_
      split_ifs with hr
      · simp
      · exact Submodule.smul_mem N _ (hcoeff_pow _ r (Nat.pos_of_ne_zero hr) hU_sub_N i)
    have hUm : (U - 1) ^ m = 0 := poly_pow_eq_zero_of_nilp hNnilp (U - 1) hU_sub_N
    have hZm : Z ^ m = 0 := poly_pow_eq_zero_of_nilp hNnilp Z hZ_N
    have hexpZ : expAlg k m Z = U := by
      have h := expAlg_logAlg (k := k) hm (U - 1) hUm
      simpa [Z, add_sub_cancel] using h
    have hway1 : expAlg k m (-Z) * Polynomial.derivative (expAlg k m Z) = Polynomial.C Y := by
      have hdU : Polynomial.derivative U = U * Polynomial.C Y := by
        simp only [U, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
        rw [derivative_expAlg_X_mul_C (k := k) hm Y hYm]
        have hcomm : Polynomial.C Y * expAlg k m (Polynomial.X * Polynomial.C Y) =
            expAlg k m (Polynomial.X * Polynomial.C Y) * Polynomial.C Y := by
          simp only [expAlg, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
            Algebra.smul_mul_assoc]
          refine Finset.sum_congr rfl fun t _ => ?_; rw [C_mul_X_mul_C_pow_comm Y t]
        rw [hcomm, ← mul_assoc]
      rw [hexpZ, hdU, ← mul_assoc, ← hexpZ, expAlg_neg_mul_expAlg (k := k) hm Z hZm, one_mul]
    have heq : Polynomial.C Y =
        ∑ j ∈ Finset.range (2 * m),
          ((-1 : k) ^ j * ((j + 1).factorial : k)⁻¹) • (adOp Z)^[j] (Polynomial.derivative Z) :=
      hway1.symm.trans (duhamel_formula (k := k) hm Z hZm)
    have hZ0 : Z.coeff 0 = X := by
      have hU0 : U.coeff 0 = expMat X := by
        simp only [U, Polynomial.coeff_C_mul]
        have h0 : (expAlg k m (Polynomial.X * Polynomial.C Y)).coeff 0 = 1 := by
          simp only [expAlg, Polynomial.finsetSum_coeff, Polynomial.coeff_smul]
          have h : ∀ r ∈ Finset.range m,
              ((r.factorial : k)⁻¹) • ((Polynomial.X * Polynomial.C Y) ^ r).coeff 0 =
                if r = 0 then (1 : M) else 0 := by
            intro r _
            rcases r with _ | r
            · simp
            · rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero, smul_zero]; simp
          rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
          simp [show 0 < m by omega]
        rw [h0, mul_one]
      have hlog0 : ∀ P : Polynomial M, (logAlg k m P).coeff 0 = logAlg k m (P.coeff 0) := by
        intro P
        simp only [logAlg, Polynomial.finsetSum_coeff, Polynomial.coeff_smul]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hp : ∀ n, ((P - 1) ^ n).coeff 0 = (P.coeff 0 - 1) ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [pow_succ, pow_succ, coeff_mul_zero_ring, ih,
              Polynomial.coeff_sub, Polynomial.coeff_one_zero]
        rw [hp r]
      rw [show Z = logAlg k m U from rfl, hlog0, hU0, ← expAlg_eq_expMat, logAlg_expAlg hm X hXm]
    have hZ_mem : ∀ r : ℕ, Z.coeff r ∈ 𝔩 := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        rcases r with _ | r
        · rw [hZ0]; exact hX
        · have hc := congr_arg (fun p => p.coeff r) heq
          rw [Polynomial.finsetSum_coeff] at hc
          have hsplit : ∀ j : ℕ,
              ((adOp Z)^[j] (Polynomial.derivative Z)).coeff r -
                (adOp X)^[j] (((r + 1 : ℕ) : k) • Z.coeff (r + 1)) ∈ 𝔩 := by
            intro j
            suffices hgen : ∀ (t : ℕ) (B : Polynomial M), (∀ d < r, B.coeff d ∈ 𝔩) →
                ((adOp Z)^[t] B).coeff r - (adOp X)^[t] (B.coeff r) ∈ 𝔩 by
              have hB : ∀ d < r, (Polynomial.derivative Z).coeff d ∈ 𝔩 := by
                intro d hd
                rw [Polynomial.coeff_derivative]
                have hcast : Z.coeff (d + 1) * ((d : M) + 1) =
                    ((d + 1 : ℕ) : k) • Z.coeff (d + 1) := by
                  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul']; push_cast; rfl
                rw [hcast]
                exact Submodule.smul_mem 𝔩 _ (ih (d + 1) (by omega))
              have hBr : (Polynomial.derivative Z).coeff r =
                  ((r + 1 : ℕ) : k) • Z.coeff (r + 1) := by
                rw [Polynomial.coeff_derivative, Nat.cast_smul_eq_nsmul, nsmul_eq_mul']
                push_cast; rfl
              rw [← hBr]
              exact hgen j (Polynomial.derivative Z) hB
            intro t
            induction t with
            | zero => intro B _; simp
            | succ t iht =>
              intro B hB
              have hstep : ∀ (C : Polynomial M), (∀ d < r, C.coeff d ∈ 𝔩) →
                  (adOp Z C).coeff r - adOp X (C.coeff r) ∈ 𝔩 := by
                intro C hC
                rw [adOp, adOp, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul]
                rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => Z.coeff a * C.coeff b)]
                rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => C.coeff a * Z.coeff b)]
                rw [Finset.sum_range_succ' (fun a => Z.coeff a * C.coeff (r - a)) r]
                rw [Finset.sum_range_succ (fun a => C.coeff a * Z.coeff (r - a)) r]
                simp only [Nat.sub_zero, Nat.sub_self, hZ0]
                have hflip : ∑ i ∈ Finset.range r, Z.coeff (i + 1) * C.coeff (r - (i + 1)) =
                    ∑ i ∈ Finset.range r, Z.coeff (r - i) * C.coeff i := by
                  rw [← Finset.sum_range_reflect (fun i => Z.coeff (r - i) * C.coeff i) r]
                  refine Finset.sum_congr rfl fun i hi => ?_
                  rw [Finset.mem_range] at hi
                  have h1 : r - (r - 1 - i) = i + 1 := by omega
                  have h2 : r - 1 - i = r - (i + 1) := by omega
                  rw [h1, h2]
                have hrew : (∑ i ∈ Finset.range r, Z.coeff (i + 1) * C.coeff (r - (i + 1)) +
                    X * C.coeff r) -
                    (∑ i ∈ Finset.range r, C.coeff i * Z.coeff (r - i) + C.coeff r * X) -
                    (X * C.coeff r - C.coeff r * X) =
                    ∑ i ∈ Finset.range r,
                      (Z.coeff (r - i) * C.coeff i - C.coeff i * Z.coeff (r - i)) := by
                  rw [hflip, Finset.sum_sub_distrib]; abel
                rw [hrew]
                refine Submodule.sum_mem 𝔩 fun i hi => ?_
                rw [Finset.mem_range] at hi
                exact h𝔩br _ (ih (r - i) (by omega)) _ (hC i hi)
              have hiter_lt : ∀ d < r, ((adOp Z)^[t] B).coeff d ∈ 𝔩 := by
                intro d hd
                clear iht hstep
                induction t generalizing d with
                | zero => exact hB d hd
                | succ t' ih' =>
                  rw [Function.iterate_succ_apply', adOp, Polynomial.coeff_sub,
                    Polynomial.coeff_mul, Polynomial.coeff_mul]
                  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                    (fun a b => Z.coeff a * ((adOp Z)^[t'] B).coeff b)]
                  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                    (fun a b => ((adOp Z)^[t'] B).coeff a * Z.coeff b)]
                  have hflip : ∑ i ∈ Finset.range (d + 1),
                      Z.coeff i * ((adOp Z)^[t'] B).coeff (d - i) =
                      ∑ i ∈ Finset.range (d + 1),
                        Z.coeff (d - i) * ((adOp Z)^[t'] B).coeff i := by
                    rw [← Finset.sum_range_reflect
                      (fun i => Z.coeff (d - i) * ((adOp Z)^[t'] B).coeff i) (d + 1)]
                    refine Finset.sum_congr rfl fun i hi => ?_
                    rw [Finset.mem_range] at hi
                    have h1 : d - (d - i) = i := by omega
                    simp only [Nat.add_sub_cancel, h1]
                  rw [hflip, ← Finset.sum_sub_distrib]
                  refine Submodule.sum_mem 𝔩 fun i hi => ?_
                  rw [Finset.mem_range] at hi
                  exact h𝔩br _ (ih (d - i) (by omega)) _ (ih' i (by omega))
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              have hadd := Submodule.add_mem 𝔩 (hstep ((adOp Z)^[t] B) hiter_lt)
                (h𝔩br X hX _ (iht B hB))
              have hrew : (adOp Z ((adOp Z)^[t] B)).coeff r - adOp X (((adOp Z)^[t] B).coeff r) +
                  (X * (((adOp Z)^[t] B).coeff r - (adOp X)^[t] (B.coeff r)) -
                    (((adOp Z)^[t] B).coeff r - (adOp X)^[t] (B.coeff r)) * X) =
                  (adOp Z ((adOp Z)^[t] B)).coeff r - adOp X ((adOp X)^[t] (B.coeff r)) := by
                change _ - (X * ((adOp Z)^[t] B).coeff r - ((adOp Z)^[t] B).coeff r * X) + _ =
                  _ - (X * (adOp X)^[t] (B.coeff r) - (adOp X)^[t] (B.coeff r) * X)
                rw [mul_sub, sub_mul]; abel
              rwa [hrew] at hadd
          let Φ : Matrix (Fin m) (Fin m) k → Matrix (Fin m) (Fin m) k := fun A =>
            ∑ j ∈ Finset.range (2 * m),
              ((-1 : k) ^ j * ((j + 1).factorial : k)⁻¹) • (adOp X)^[j] A
          let T : Matrix (Fin m) (Fin m) k → Matrix (Fin m) (Fin m) k := fun A =>
            -∑ j ∈ Finset.Ico 1 (2 * m),
              ((-1 : k) ^ j * ((j + 1).factorial : k)⁻¹) • (adOp X)^[j] A
          have hΦ_eq : ∀ A, Φ A = A - T A := by
            intro A
            simp only [Φ, T, sub_neg_eq_add]
            have h1 : Finset.range (2 * m) = insert 0 (Finset.Ico 1 (2 * m)) := by
              ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [h1, Finset.sum_insert (by simp)]
            simp
          have hΦ_mem : Φ (((r + 1 : ℕ) : k) • Z.coeff (r + 1)) ∈ 𝔩 := by
            have hrem : (Polynomial.C Y).coeff r -
                Φ (((r + 1 : ℕ) : k) • Z.coeff (r + 1)) ∈ 𝔩 := by
              rw [hc]
              simp only [Φ, ← Finset.sum_sub_distrib, Polynomial.coeff_smul, ← smul_sub]
              exact Submodule.sum_mem 𝔩 fun j _ => Submodule.smul_mem 𝔩 _ (hsplit j)
            have hCY : (Polynomial.C Y).coeff r ∈ 𝔩 := by
              rw [Polynomial.coeff_C]; split_ifs; exacts [hY, Submodule.zero_mem 𝔩]
            have := Submodule.sub_mem 𝔩 hCY hrem
            simpa using this
          have hT_mem : ∀ A ∈ 𝔩, T A ∈ 𝔩 := by
            intro A hA
            refine Submodule.neg_mem 𝔩 (Submodule.sum_mem 𝔩 fun j _ => Submodule.smul_mem 𝔩 _ ?_)
            clear hΦ_mem hsplit hc heq
            suffices ∀ n, (adOp X)^[n] A ∈ 𝔩 from this j
            intro n
            induction n with
            | zero => exact hA
            | succ n ihn => rw [Function.iterate_succ_apply', adOp]; exact h𝔩br X hX _ ihn
          have hT_lin : ∀ A B, T (A - B) = T A - T B := by
            intro A B
            have had_sub : ∀ j, (adOp X)^[j] (A - B) = (adOp X)^[j] A - (adOp X)^[j] B := by
              intro j; induction j with
              | zero => simp
              | succ j ihj =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                  Function.iterate_succ_apply', ihj, adOp, adOp, adOp]
                noncomm_ring
            simp only [T, had_sub, smul_sub, Finset.sum_sub_distrib]; abel
          have hT_nilp : ∀ A, T^[2 * m] A = 0 := by
            intro A
            have hT_zero : ∀ (n d : ℕ) (A : M), 2 * m ≤ d + n → T^[n] ((adOp X)^[d] A) = 0 := by
              intro n
              induction n with
              | zero => intro d A hd; simpa using adOp_iterate_eq_zero (k := k) X A hXm hd
              | succ n ihn =>
                intro d A hd
                rw [Function.iterate_succ_apply]
                simp only [T]
                have hT0 : T 0 = 0 := by have := hT_lin 0 0; simpa using this
                have hT_neg : ∀ B, T^[n] (-B) = -T^[n] B := by
                  intro B; clear ihn hd
                  induction n with
                  | zero => simp
                  | succ n' ih' =>
                    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih']
                    have := hT_lin 0 (T^[n'] B); rwa [zero_sub, hT0, zero_sub] at this
                have hT_sum : ∀ (s : Finset ℕ) (g : ℕ → M),
                    T^[n] (∑ i ∈ s, g i) = ∑ i ∈ s, T^[n] (g i) := by
                  intro s g; clear ihn hd hT_neg
                  have hT_add : ∀ B C, T (B + C) = T B + T C := by
                    intro B C
                    have h := hT_lin (B + C) C; rw [add_sub_cancel_right] at h
                    exact eq_add_of_sub_eq h.symm
                  suffices ∀ t (s : Finset ℕ), T^[t] (∑ i ∈ s, g i) = ∑ i ∈ s, T^[t] (g i) from
                    this n s
                  intro t
                  induction t with
                  | zero => intro s; simp
                  | succ t' iht' =>
                    intro s
                    rw [Function.iterate_succ_apply', iht']
                    induction s using Finset.induction_on with
                    | empty => simp [hT0]
                    | insert a s ha ihs =>
                      rw [Finset.sum_insert ha, Finset.sum_insert ha, hT_add, ihs,
                        Function.iterate_succ_apply']
                have hT_smul : ∀ (c : k) (B : M), T^[n] (c • B) = c • T^[n] B := by
                  intro c B; clear ihn hd hT_neg hT_sum
                  have h1 : ∀ B, T (c • B) = c • T B := by
                    intro B
                    have had_smul : ∀ j, (adOp X)^[j] (c • B) = c • (adOp X)^[j] B := by
                      intro j; induction j with
                      | zero => simp
                      | succ j ihj =>
                        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihj, adOp,
                          adOp, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
                    simp only [T, had_smul, smul_neg, Finset.smul_sum]
                    congr 1
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [smul_smul, smul_smul, mul_comm]
                  induction n with
                  | zero => simp
                  | succ n' ih' =>
                    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih', h1]
                rw [hT_neg, hT_sum, neg_eq_zero]
                refine Finset.sum_eq_zero fun j hj => ?_
                rw [Finset.mem_Ico] at hj
                rw [hT_smul, ← Function.iterate_add_apply, ihn (j + d) A (by omega), smul_zero]
            exact hT_zero (2 * m) 0 A (by omega)
          have htele : ∀ A, ∑ i ∈ Finset.range (2 * m), T^[i] (Φ A) = A := by
            intro A
            have hT_sub : ∀ (i : ℕ) (B C : M), T^[i] (B - C) = T^[i] B - T^[i] C := by
              intro i; induction i with
              | zero => intro B C; simp
              | succ i ihi =>
                intro B C; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                  Function.iterate_succ_apply', ihi, hT_lin]
            have hterm : ∀ i, T^[i] (Φ A) = T^[i] A - T^[i + 1] A := by
              intro i; rw [hΦ_eq, hT_sub, Function.iterate_succ_apply]
            simp only [hterm]
            rw [Finset.sum_range_sub' (fun i => T^[i] A) (2 * m), hT_nilp A, sub_zero]
            rfl
          have hsmul_mem : ((r + 1 : ℕ) : k) • Z.coeff (r + 1) ∈ 𝔩 := by
            rw [← htele (((r + 1 : ℕ) : k) • Z.coeff (r + 1))]
            refine Submodule.sum_mem 𝔩 fun i _ => ?_
            clear htele hT_nilp hΦ_eq hsplit hc heq
            suffices ∀ n, T^[n] (Φ (((r + 1 : ℕ) : k) • Z.coeff (r + 1))) ∈ 𝔩 from this i
            intro n
            induction n with
            | zero => exact hΦ_mem
            | succ n ihn => rw [Function.iterate_succ_apply']; exact hT_mem _ ihn
          have hrne : ((r + 1 : ℕ) : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
          have := Submodule.smul_mem 𝔩 (((r + 1 : ℕ) : k)⁻¹) hsmul_mem
          rwa [smul_smul, inv_mul_cancel₀ hrne, one_smul] at this
    have hevZ : evalOne Z = logAlg k m (expMat X * expMat Y) := by
      simp only [Z, logAlg, evalOne_sum, evalOne_smul, evalOne_pow, evalOne_sub, evalOne_one]
      have hevU : evalOne U = expMat X * expMat Y := by
        simp only [U, evalOne_mul, evalOne_C, expAlg, expMat, evalOne_sum, evalOne_smul,
          evalOne_pow, evalOne_X, one_mul]
      rw [hevU]
    rw [← hevZ, evalOne, Polynomial.sum_def]
    exact Submodule.sum_mem 𝔩 fun r _ => hZ_mem r

end CharZeroExpLog

end ExpLog

/-! ## Module 2: Root System, Separating Functional, `T`-Weights, and Weyl Action -/

section RootSystem

variable {k : Type} [Field k] [CharZero k] {m r s : ℕ} (G : SplitReductiveGroup k m r s)

/-- Cast an integer weight vector `Fin r → ℤ` to `Fin r → ℝ`. -/
def toReal (α : Fin r → ℤ) : Fin r → ℝ := fun i => (α i : ℝ)

lemma toReal_add (α β : Fin r → ℤ) : toReal (α + β) = toReal α + toReal β := by
  ext i; simp [toReal]

lemma toReal_neg (α : Fin r → ℤ) : toReal (-α) = -toReal α := by
  ext i; simp [toReal]

lemma toReal_zsmul (c : ℤ) (α : Fin r → ℤ) : toReal (c • α) = (c : ℝ) • toReal α := by
  ext i; simp [toReal]

lemma toReal_sum {ι : Type*} (t : Finset ι) (f : ι → Fin r → ℤ) :
    toReal (∑ i ∈ t, f i) = ∑ i ∈ t, toReal (f i) := by
  ext j; simp [toReal]

lemma simple_zcomb_eq_zero {c : Fin s → ℤ} (h : ∑ j : Fin s, c j • G.simple j = 0) :
    ∀ j : Fin s, c j = 0 := by
  have hR : ∑ j : Fin s, (c j : ℝ) • toReal (G.simple j) = 0 := by
    have h0 := congr_arg toReal h
    rw [toReal_sum] at h0
    have h1 : ∑ j : Fin s, (c j : ℝ) • toReal (G.simple j) =
        ∑ j : Fin s, toReal (c j • G.simple j) :=
      Finset.sum_congr rfl fun j _ => (toReal_zsmul (c j) (G.simple j)).symm
    rw [h1, h0]
    ext i; simp [toReal]
  have hlin := Fintype.linearIndependent_iff.mp G.simple_linIndep (fun j => (c j : ℝ)) hR
  intro j
  exact_mod_cast hlin j

lemma simple_zcomb_unique {c₁ c₂ : Fin s → ℤ}
    (h : ∑ j : Fin s, c₁ j • G.simple j = ∑ j : Fin s, c₂ j • G.simple j) :
    c₁ = c₂ := by
  ext j
  have hsub : ∑ i : Fin s, (c₁ i - c₂ i) • G.simple i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  have := simple_zcomb_eq_zero G hsub j
  omega

lemma rootHeight_eq_of_comb {α : Fin r → ℤ} (hα : α ∈ G.posRoots) {c : Fin s → ℕ}
    (hc : α = ∑ j : Fin s, (c j : ℤ) • G.simple j) :
    G.rootHeight α = ∑ j : Fin s, c j := by
  simp only [SplitReductiveGroup.rootHeight, hα, ↓reduceDIte]
  have hchoose := Classical.choose_spec (G.posRoots_nonneg_comb α hα)
  have heq : (fun j => (Classical.choose (G.posRoots_nonneg_comb α hα) j : ℤ)) =
      (fun j => (c j : ℤ)) :=
    simple_zcomb_unique G (hchoose.symm.trans hc)
  refine Finset.sum_congr rfl fun j _ => ?_
  have := congr_fun heq j
  exact_mod_cast this

lemma rootHeight_pos {α : Fin r → ℤ} (hα : α ∈ G.posRoots) : 1 ≤ G.rootHeight α := by
  obtain ⟨c, hc⟩ := G.posRoots_nonneg_comb α hα
  rw [rootHeight_eq_of_comb G hα hc]
  by_contra h
  have h0 : ∑ j : Fin s, c j = 0 := by omega
  have hcj : ∀ j : Fin s, c j = 0 := fun j =>
    (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)
  have hα0 : α = 0 := by simp [hc, hcj]
  exact G.zero_not_mem_roots (hα0 ▸ G.posRoots_sub hα)

lemma rootHeight_add {α β : Fin r → ℤ} (hα : α ∈ G.posRoots) (hβ : β ∈ G.posRoots)
    (hαβ : α + β ∈ G.posRoots) :
    G.rootHeight (α + β) = G.rootHeight α + G.rootHeight β := by
  obtain ⟨c₁, hc₁⟩ := G.posRoots_nonneg_comb α hα
  obtain ⟨c₂, hc₂⟩ := G.posRoots_nonneg_comb β hβ
  have hsum : α + β = ∑ j : Fin s, ((c₁ j + c₂ j : ℕ) : ℤ) • G.simple j := by
    rw [hc₁, hc₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; rw [add_smul]
  rw [rootHeight_eq_of_comb G hαβ hsum, rootHeight_eq_of_comb G hα hc₁,
    rootHeight_eq_of_comb G hβ hc₂, Finset.sum_add_distrib]

lemma posRoots_add_mem {α β : Fin r → ℤ} (hα : α ∈ G.posRoots) (hβ : β ∈ G.posRoots)
    (hαβ : α + β ∈ G.roots) : α + β ∈ G.posRoots := by
  rcases G.roots_dichotomy (α + β) hαβ with h | hneg
  · exact h
  · exfalso
    obtain ⟨c₁, hc₁⟩ := G.posRoots_nonneg_comb α hα
    obtain ⟨c₂, hc₂⟩ := G.posRoots_nonneg_comb β hβ
    obtain ⟨c₃, hc₃⟩ := G.posRoots_nonneg_comb (-(α + β)) hneg
    have h0 : ∑ j : Fin s, ((c₁ j + c₂ j + c₃ j : ℕ) : ℤ) • G.simple j = 0 := by
      have hcancel : (α + β) + (-(α + β)) = 0 := add_neg_cancel _
      rw [hc₃, hc₁, hc₂] at hcancel
      rw [← hcancel, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; rw [add_smul, add_smul]
    have hzero := simple_zcomb_eq_zero G h0
    have hc1 : ∀ j, c₁ j = 0 := fun j => by have := hzero j; omega
    exact G.zero_not_mem_roots (by simpa [hc₁, hc1] using G.posRoots_sub hα)

/-- Separating real linear functional `f_I : ℝ^r → ℝ` with `f_I(simple j) = 0` for `j ∈ I` and
`f_I(simple j) = 1` for `j ∉ I`. -/
lemma exists_sep_functional (I : Finset (Fin s)) :
    ∃ f : (Fin r → ℝ) →ₗ[ℝ] ℝ, ∀ j : Fin s, f (toReal (G.simple j)) = if j ∈ I then 0 else 1 := by
  let b := Module.Basis.span G.simple_linIndep
  let g := b.constr ℝ (fun j : Fin s => if j ∈ I then (0 : ℝ) else 1)
  obtain ⟨f, hf⟩ := g.exists_extend
  refine ⟨f, fun j => ?_⟩
  have hbj : (b j : Fin r → ℝ) = toReal (G.simple j) := by
    simp only [b, Module.Basis.span_apply]; rfl
  rw [← hbj]
  have h1 : f (b j : Fin r → ℝ) = g (b j) := LinearMap.ext_iff.mp hf (b j)
  rw [h1]
  exact b.constr_basis ℝ (fun j : Fin s => if j ∈ I then (0 : ℝ) else 1) j

lemma mem_leviRoots_iff (I : Finset (Fin s)) (α : Fin r → ℤ) :
    α ∈ G.leviRoots I ↔ α ∈ G.roots ∧ ∃ c : Fin s → ℤ, (∀ j, j ∉ I → c j = 0) ∧
      α = ∑ j : Fin s, c j • G.simple j := by
  simp [SplitReductiveGroup.leviRoots]

lemma simple_mem_leviRoots {I : Finset (Fin s)} {j : Fin s} (hj : j ∈ I) :
    G.simple j ∈ G.leviRoots I := by
  rw [mem_leviRoots_iff G]
  refine ⟨G.posRoots_sub (G.simple_mem_pos j), fun i => if i = j then 1 else 0, ?_, ?_⟩
  · intro i hi; simp [show i ≠ j from fun h => hi (h ▸ hj)]
  · simp

lemma neg_mem_leviRoots {I : Finset (Fin s)} {α : Fin r → ℤ} (hα : α ∈ G.leviRoots I) :
    -α ∈ G.leviRoots I := by
  rw [mem_leviRoots_iff G] at hα ⊢
  obtain ⟨hr, c, hc0, rfl⟩ := hα
  refine ⟨G.neg_mem_roots _ hr, fun j => -c j, fun j hj => by simp [hc0 j hj], ?_⟩
  simp [Finset.sum_neg_distrib]

lemma sep_functional_pos_iff {I : Finset (Fin s)} {f : (Fin r → ℝ) →ₗ[ℝ] ℝ}
    (hf : ∀ j : Fin s, f (toReal (G.simple j)) = if j ∈ I then 0 else 1) :
    (∀ α ∈ G.roots, f (toReal α) = 0 ↔ α ∈ G.leviRoots I) ∧
    (∀ α ∈ G.roots, 0 < f (toReal α) ↔ α ∈ G.radRoots I) ∧
    (∀ α ∈ G.roots, f (toReal α) < 0 ↔ α ∈ G.oppRadRoots I) := by
  have hpos_nonneg : ∀ α ∈ G.posRoots,
      0 ≤ f (toReal α) ∧ (f (toReal α) = 0 ↔ α ∈ G.leviRoots I) := by
    intro α hα
    obtain ⟨c, hc⟩ := G.posRoots_nonneg_comb α hα
    have hval : f (toReal α) = ∑ j : Fin s, if j ∈ I then (0 : ℝ) else (c j : ℝ) := by
      rw [hc, toReal_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [toReal_zsmul, map_smul, hf j, smul_eq_mul]
      split_ifs <;> simp
    have hnn : 0 ≤ f (toReal α) := by
      rw [hval]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    refine ⟨hnn, ?_⟩
    constructor
    · intro h0
      rw [hval, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by split_ifs <;> positivity)] at h0
      rw [mem_leviRoots_iff G]
      refine ⟨G.posRoots_sub hα, fun j => (c j : ℤ), ?_, hc⟩
      intro j hj
      have hterm := h0 j (Finset.mem_univ j)
      simp only [hj, ↓reduceIte] at hterm
      change (c j : ℤ) = 0
      exact_mod_cast hterm
    · intro hL
      rw [mem_leviRoots_iff G] at hL
      obtain ⟨_, c', hc'0, hc'eq⟩ := hL
      rw [hc'eq, toReal_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [toReal_zsmul, map_smul, hf j, smul_eq_mul]
      by_cases hj : j ∈ I
      · simp [hj]
      · simp [hj, hc'0 j hj]
  have hzero_iff : ∀ α ∈ G.roots, f (toReal α) = 0 ↔ α ∈ G.leviRoots I := by
    intro α hα
    rcases G.roots_dichotomy α hα with hp | hn
    · exact (hpos_nonneg α hp).2
    · have := (hpos_nonneg (-α) hn).2
      rw [toReal_neg, map_neg, neg_eq_zero] at this
      exact this.trans ⟨fun h => by simpa using neg_mem_leviRoots G h, neg_mem_leviRoots G⟩
  have hgt_iff : ∀ α ∈ G.roots, 0 < f (toReal α) ↔ α ∈ G.radRoots I := by
    intro α hα
    simp only [SplitReductiveGroup.radRoots, Finset.mem_sdiff]
    constructor
    · intro hgt
      rcases G.roots_dichotomy α hα with hp | hn
      · exact ⟨hp, fun hL => (ne_of_gt hgt) ((hzero_iff α hα).mpr hL)⟩
      · have hle : 0 ≤ f (toReal (-α)) := (hpos_nonneg (-α) hn).1
        rw [toReal_neg, map_neg] at hle
        linarith
    · rintro ⟨hp, hnotL⟩
      have hnn := (hpos_nonneg α hp).1
      have hne : f (toReal α) ≠ 0 := fun h0 => hnotL ((hzero_iff α hα).mp h0)
      exact lt_of_le_of_ne hnn hne.symm
  have hlt_iff : ∀ α ∈ G.roots, f (toReal α) < 0 ↔ α ∈ G.oppRadRoots I := by
    intro α hα
    simp only [SplitReductiveGroup.oppRadRoots, Finset.mem_image]
    constructor
    · intro hlt
      have hgt : 0 < f (toReal (-α)) := by rw [toReal_neg, map_neg]; linarith
      exact ⟨-α, (hgt_iff (-α) (G.neg_mem_roots α hα)).mp hgt, neg_neg α⟩
    · rintro ⟨β, hβ, rfl⟩
      have hβr : β ∈ G.roots := G.posRoots_sub (Finset.mem_sdiff.mp hβ).1
      have hgt := (hgt_iff β hβr).mpr hβ
      rw [toReal_neg, map_neg]; linarith
  exact ⟨hzero_iff, hgt_iff, hlt_iff⟩

lemma weylSubgroup_preserves_sep {I : Finset (Fin s)} {f : (Fin r → ℝ) →ₗ[ℝ] ℝ}
    (hf : ∀ j : Fin s, f (toReal (G.simple j)) = if j ∈ I then 0 else 1)
    {w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)} (hw : w ∈ G.weylSubgroup I) :
    ∀ α : Fin r → ℤ, f (toReal (w α)) = f (toReal α) := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨j, hj, rfl⟩ α
    rw [G.simpleRefl_eq j α, sub_eq_add_neg, toReal_add, toReal_neg, toReal_zsmul, map_add,
      map_neg, map_smul, hf j]
    simp [Finset.mem_coe.mp hj]
  · intro α; rfl
  · intro w₁ w₂ _ _ ih₁ ih₂ α
    exact (ih₁ (w₂ α)).trans (ih₂ α)
  · intro w₁ _ ih α
    have := ih (w₁⁻¹ α)
    simpa using this.symm

omit [CharZero k] in
lemma evalChar_add (α β : Fin r → ℤ) (x : Fin r → kˣ) :
    evalChar (α + β) x = evalChar α x * evalChar β x := by
  simp only [evalChar, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact zpow_add₀ (Units.ne_zero (x i)) (α i) (β i)

omit [CharZero k] in
lemma evalChar_zero (x : Fin r → kˣ) : evalChar (0 : Fin r → ℤ) x = 1 := by
  simp [evalChar]

omit [CharZero k] in
lemma evalChar_ne_zero (α : Fin r → ℤ) (x : Fin r → kˣ) : evalChar α x ≠ 0 := by
  simp only [evalChar]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero (α i) (Units.ne_zero (x i))

lemma evalChar_nontriv {α : Fin r → ℤ} (hα : α ≠ 0) :
    ∃ x : Fin r → kˣ, evalChar α x ≠ 1 := by
  have hi : ∃ i : Fin r, α i ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (funext h)
  obtain ⟨i₀, hi₀⟩ := hi
  let u2 : kˣ := Units.mk0 (2 : k) two_ne_zero
  refine ⟨fun j => if j = i₀ then u2 else 1, ?_⟩
  have hev : evalChar α (fun j => if j = i₀ then u2 else 1) = (2 : k) ^ (α i₀) := by
    simp only [evalChar]
    rw [Finset.prod_eq_single i₀]
    · simp [u2]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [hev]
  intro h1
  have hq : (((2 : ℚ) ^ (α i₀) : ℚ) : k) = ((1 : ℚ) : k) := by
    rw [Rat.cast_zpow, Rat.cast_ofNat, Rat.cast_one, h1]
  have hq2 : (2 : ℚ) ^ (α i₀) = 1 := Rat.cast_injective hq
  rcases lt_or_gt_of_ne hi₀ with hneg | hpos
  · have hlt : (2 : ℚ) ^ (α i₀) < 1 := by
      have hp : (1 : ℚ) < (2 : ℚ) ^ (-α i₀) := by
        have heq : (-α i₀) = ((-α i₀).toNat : ℤ) := by omega
        rw [heq, zpow_natCast]
        exact one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) (by omega)
      have hinv : (2 : ℚ) ^ (α i₀) = ((2 : ℚ) ^ (-α i₀))⁻¹ := by
        rw [zpow_neg, inv_inv]
      rw [hinv]
      exact inv_lt_one_of_one_lt₀ hp
    linarith
  · have hgt : (1 : ℚ) < (2 : ℚ) ^ (α i₀) := by
      have heq : α i₀ = ((α i₀).toNat : ℤ) := by omega
      rw [heq, zpow_natCast]
      exact one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) (by omega)
    linarith

/-- Distinct `T`-weight vectors in `M_m(k)` are linearly independent (any finite sum of
`T`-weight vectors with distinct weights that vanishes must vanish term-by-term). -/
lemma torus_weight_sum_eq_zero {W : Finset (Fin r → ℤ)}
    {v : (Fin r → ℤ) → Matrix (Fin m) (Fin m) k}
    (hw : ∀ α ∈ W, ∀ x : Fin r → kˣ,
      (G.torus x : Matrix (Fin m) (Fin m) k) * v α * ((G.torus x)⁻¹ : Matrix (Fin m) (Fin m) k) =
        evalChar α x • v α)
    (hsum : ∑ α ∈ W, v α = 0) : ∀ α ∈ W, v α = 0 := by
  classical
  induction hcard : W.card generalizing W v with
  | zero =>
    intro α hα; exfalso
    rw [Finset.card_eq_zero] at hcard; subst hcard; exact Finset.notMem_empty α hα
  | succ n ih =>
    intro α hα
    by_cases h1 : W.card = 1
    · rw [Finset.card_eq_one] at h1
      obtain ⟨β, rfl⟩ := h1
      simp only [Finset.mem_singleton] at hα
      subst hα
      simpa using hsum
    · have hex : ∃ β ∈ W, β ≠ α := by
        by_contra hno
        push Not at hno
        have hsub : W ⊆ {α} := fun β hβ => Finset.mem_singleton.mpr (hno β hβ)
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hle
        have hpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨α, hα⟩
        omega
      obtain ⟨β, hβ, hβα⟩ := hex
      have hne0 : α - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβα)
      obtain ⟨x, hx⟩ := evalChar_nontriv (k := k) hne0
      have hchar_ne : evalChar α x ≠ evalChar β x := by
        intro heq
        apply hx
        have hmul := evalChar_add (k := k) (α - β) β x
        rw [sub_add_cancel, heq] at hmul
        exact mul_right_cancel₀ (evalChar_ne_zero (k := k) β x) (by simpa using hmul.symm)
      let v' : (Fin r → ℤ) → Matrix (Fin m) (Fin m) k :=
        fun γ => (evalChar γ x - evalChar β x) • v γ
      have hsum' : ∑ γ ∈ W.erase β, v' γ = 0 := by
        have hconj : ∑ γ ∈ W, evalChar γ x • v γ = 0 := by
          have := congr_arg (fun A => (G.torus x : Matrix (Fin m) (Fin m) k) * A *
            ((G.torus x)⁻¹ : Matrix (Fin m) (Fin m) k)) hsum
          simp only [Finset.mul_sum, Finset.sum_mul, mul_zero, zero_mul] at this
          rw [← this]
          exact Finset.sum_congr rfl fun γ hγ => (hw γ hγ x).symm
        have hdiff : ∑ γ ∈ W, v' γ = 0 := by
          simp only [v', sub_smul, Finset.sum_sub_distrib, hconj, ← Finset.smul_sum, hsum,
            smul_zero, sub_zero]
        rw [← Finset.add_sum_erase W v' hβ] at hdiff
        simpa [v'] using hdiff
      have hw' : ∀ γ ∈ W.erase β, ∀ y : Fin r → kˣ,
          (G.torus y : Matrix (Fin m) (Fin m) k) * v' γ *
            ((G.torus y)⁻¹ : Matrix (Fin m) (Fin m) k) = evalChar γ y • v' γ := by
        intro γ hγ y
        simp only [v', Matrix.mul_smul, Matrix.smul_mul, hw γ (Finset.mem_of_mem_erase hγ) y,
          smul_smul, mul_comm]
      have hcard' : (W.erase β).card = n := by
        rw [Finset.card_erase_of_mem hβ, hcard]; simp
      have hv'α := ih hw' hsum' hcard' α (Finset.mem_erase.mpr ⟨Ne.symm hβα, hα⟩)
      exact (smul_eq_zero.mp hv'α).resolve_left (sub_ne_zero.mpr hchar_ne)

lemma X_linearIndep : LinearIndependent k (fun α : G.roots => G.X α.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∑ α ∈ G.roots, (if h : α ∈ G.roots then c ⟨α, h⟩ • G.X α else 0) = 0 := by
    have h1 : ∑ α ∈ G.roots, (if h : α ∈ G.roots then c ⟨α, h⟩ • G.X α else 0) =
        ∑ α : G.roots, c α • G.X α.1 := by
      rw [← Finset.sum_coe_sort G.roots
        (fun α => if h : α ∈ G.roots then c ⟨α, h⟩ • G.X α else 0)]
      exact Finset.sum_congr rfl fun α _ => by simp [α.2]
    exact h1.trans hc
  have hw : ∀ α ∈ G.roots, ∀ x : Fin r → kˣ,
      (G.torus x : Matrix (Fin m) (Fin m) k) *
        (if h : α ∈ G.roots then c ⟨α, h⟩ • G.X α else 0) *
        ((G.torus x)⁻¹ : Matrix (Fin m) (Fin m) k) =
      evalChar α x • (if h : α ∈ G.roots then c ⟨α, h⟩ • G.X α else 0) := by
    intro α hα x
    simp only [hα, ↓reduceDIte, Matrix.mul_smul, Matrix.smul_mul, G.X_torus_conj α hα x,
      smul_smul, mul_comm]
  have h0 := torus_weight_sum_eq_zero G hw hsum
  intro ⟨α, hα⟩
  have hα0 := h0 α hα
  simp only [hα, ↓reduceDIte] at hα0
  exact (smul_eq_zero.mp hα0).resolve_right (G.X_ne_zero α hα)

lemma hasWeylAction_unique {g : Matrix.GeneralLinearGroup (Fin m) k}
    {w₁ w₂ : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)}
    (h₁ : HasWeylAction G.torus g w₁) (h₂ : HasWeylAction G.torus g w₂) : w₁ = w₂ := by
  have hsymm : w₁.symm = w₂.symm := by
    ext α i
    have hdiff : ∀ x : Fin r → kˣ, evalChar (w₁.symm α - w₂.symm α) x = (1 : k) := by
      intro x
      obtain ⟨y₁, hy₁, hch₁⟩ := h₁ x
      obtain ⟨y₂, hy₂, hch₂⟩ := h₂ x
      have hy : y₁ = y₂ := G.torus_inj (hy₁.symm.trans hy₂)
      have heq : evalChar (w₁.symm α) x = evalChar (w₂.symm α) x :=
        (hch₁ α).symm.trans ((congr_arg (evalChar α) hy).trans (hch₂ α))
      have hmul := evalChar_add (k := k) (w₁.symm α - w₂.symm α) (w₂.symm α) x
      rw [sub_add_cancel, heq] at hmul
      exact mul_right_cancel₀ (evalChar_ne_zero (k := k) (w₂.symm α) x) (by simpa using hmul.symm)
    by_contra hne
    have hne0 : w₁.symm α - w₂.symm α ≠ 0 := fun h0 =>
      hne (sub_eq_zero.mp (congr_fun h0 i))
    obtain ⟨x, hx⟩ := evalChar_nontriv (k := k) hne0
    exact hx (hdiff x)
  have := congr_arg LinearEquiv.symm hsymm
  simpa using this

lemma hasWeylAction_one :
    HasWeylAction G.torus (1 : Matrix.GeneralLinearGroup (Fin m) k) 1 := by
  intro x; refine ⟨x, by simp, fun α => rfl⟩

lemma hasWeylAction_torus (z : Fin r → kˣ) :
    HasWeylAction G.torus (G.torus z) 1 := by
  intro x
  refine ⟨x, ?_, fun α => rfl⟩
  rw [← map_mul, ← map_inv, ← map_mul]
  congr 1; ext i; simp [mul_assoc]

lemma hasWeylAction_mul {g₁ g₂ : Matrix.GeneralLinearGroup (Fin m) k}
    {w₁ w₂ : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)}
    (h₁ : HasWeylAction G.torus g₁ w₁) (h₂ : HasWeylAction G.torus g₂ w₂) :
    HasWeylAction G.torus (g₁ * g₂) (w₁ * w₂) := by
  intro x
  obtain ⟨y₂, hy₂, hch₂⟩ := h₂ x
  obtain ⟨y₁, hy₁, hch₁⟩ := h₁ y₂
  refine ⟨y₁, ?_, ?_⟩
  · calc (g₁ * g₂) * G.torus x * (g₁ * g₂)⁻¹
        = g₁ * (g₂ * G.torus x * g₂⁻¹) * g₁⁻¹ := by group
      _ = g₁ * G.torus y₂ * g₁⁻¹ := by rw [hy₂]
      _ = G.torus y₁ := hy₁
  · intro α
    rw [hch₁ α, hch₂ (w₁.symm α)]
    rfl

lemma hasWeylAction_inv {g : Matrix.GeneralLinearGroup (Fin m) k}
    {w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)} (h : HasWeylAction G.torus g w) :
    HasWeylAction G.torus g⁻¹ w⁻¹ := by
  intro x
  let y : Fin r → kˣ := fun i => Units.mk0 (evalChar (w (Pi.single i 1)) x)
    (evalChar_ne_zero (k := k) _ _)
  have hy_eval : ∀ α : Fin r → ℤ, evalChar α y = evalChar (w α) x := by
    intro α
    have hα : α = ∑ i : Fin r, α i • Pi.single i (1 : ℤ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hwα : w α = ∑ i : Fin r, α i • w (Pi.single i 1) := by
      conv_lhs => rw [hα]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_zsmul w (α i) _
    rw [hwα]
    have hprod : ∀ (t : Finset (Fin r)) (f : Fin r → Fin r → ℤ),
        evalChar (∑ i ∈ t, f i) x = ∏ i ∈ t, evalChar (f i) x := by
      intro t f
      classical
      induction t using Finset.induction_on with
      | empty => simp [evalChar_zero]
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, evalChar_add, ih]
    rw [hprod]
    have hzsmul : ∀ (z : ℤ) (β : Fin r → ℤ), evalChar (z • β) x = (evalChar β x) ^ z := by
      intro z β
      simp only [evalChar, Pi.smul_apply, smul_eq_mul, ← Finset.prod_zpow]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_comm, zpow_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hzsmul]
    simp [y, evalChar]
  obtain ⟨x', hx', hch'⟩ := h y
  have hxx' : x' = x := by
    ext i
    have h1 : evalChar (Pi.single i 1) x' = evalChar (Pi.single i 1) x := by
      rw [hch', hy_eval, LinearEquiv.apply_symm_apply]
    have hev : ∀ z : Fin r → kˣ, evalChar (Pi.single i 1) z = (z i : k) := by
      intro z
      simp only [evalChar]
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h0; exact absurd (Finset.mem_univ i) h0
    rw [hev, hev] at h1
    exact h1
  subst hxx'
  refine ⟨y, ?_, fun α => show evalChar α y = evalChar (w⁻¹.symm α) x' from hy_eval α⟩
  have := congr_arg (fun u => g⁻¹ * u * g) hx'
  simpa [mul_assoc] using this.symm

lemma weylNormalizer_conj_X {n : Matrix.GeneralLinearGroup (Fin m) k}
    (hn : n ∈ G.weylNormalizer) {w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)}
    (hw : HasWeylAction G.torus n w) :
    (∀ α ∈ G.roots, w α ∈ G.roots) ∧
    (∀ α ∈ G.roots, ∃ c : kˣ,
      (n : Matrix (Fin m) (Fin m) k) * G.X α * ((n : Matrix (Fin m) (Fin m) k))⁻¹ =
        (c : k) • G.X (w α)) := by
  suffices h : ∃ w₀ : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ),
      HasWeylAction G.torus n w₀ ∧
      (∀ α ∈ G.roots, w₀ α ∈ G.roots) ∧
      (∀ α ∈ G.roots, ∃ c : kˣ,
        (n : Matrix (Fin m) (Fin m) k) * G.X α * ((n : Matrix (Fin m) (Fin m) k))⁻¹ =
          (c : k) • G.X (w₀ α)) by
    obtain ⟨w₀, hw₀, h1, h2⟩ := h
    have : w₀ = w := hasWeylAction_unique G hw₀ hw
    subst this; exact ⟨h1, h2⟩
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hn
  · rintro g (⟨x, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨1, hasWeylAction_torus G x, fun α hα => hα, fun α hα => ?_⟩
      exact ⟨Units.mk0 (evalChar α x) (evalChar_ne_zero (k := k) α x), G.X_torus_conj α hα x⟩
    · exact ⟨G.simpleRefl j, G.sRep_conj_torus j, G.simpleRefl_mem_roots j, G.sRep_conj_X j⟩
  · refine ⟨1, hasWeylAction_one G, fun α hα => hα, fun α _ => ⟨1, by simp⟩⟩
  · rintro g₁ g₂ _ _ ⟨w₁, hw₁, hr₁, hX₁⟩ ⟨w₂, hw₂, hr₂, hX₂⟩
    refine ⟨w₁ * w₂, hasWeylAction_mul G hw₁ hw₂, fun α hα => hr₁ _ (hr₂ α hα), fun α hα => ?_⟩
    obtain ⟨c₂, hc₂⟩ := hX₂ α hα
    obtain ⟨c₁, hc₁⟩ := hX₁ (w₂ α) (hr₂ α hα)
    refine ⟨c₁ * c₂, ?_⟩
    rw [gl_coe_inv g₁] at hc₁
    rw [gl_coe_inv g₂] at hc₂
    rw [gl_coe_inv (g₁ * g₂)]
    have hmul : ((g₁ * g₂ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) =
        (g₁ : Matrix (Fin m) (Fin m) k) * (g₂ : Matrix (Fin m) (Fin m) k) := rfl
    have hinv : (((g₁ * g₂)⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) =
        ((g₂⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
        ((g₁⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) := by
      rw [mul_inv_rev]; rfl
    rw [hmul, hinv]
    calc (g₁ : Matrix (Fin m) (Fin m) k) * (g₂ : Matrix (Fin m) (Fin m) k) * G.X α *
          (((g₂⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
            ((g₁⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k))
        = (g₁ : Matrix (Fin m) (Fin m) k) *
            ((g₂ : Matrix (Fin m) (Fin m) k) * G.X α *
              ((g₂⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k)) *
            ((g₁⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) := by
          simp only [mul_assoc]
      _ = (g₁ : Matrix (Fin m) (Fin m) k) * ((c₂ : k) • G.X (w₂ α)) *
            ((g₁⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) := by
          rw [hc₂]
      _ = (c₂ : k) • ((g₁ : Matrix (Fin m) (Fin m) k) * G.X (w₂ α) *
            ((g₁⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (c₂ : k) • ((c₁ : k) • G.X (w₁ (w₂ α))) := by rw [hc₁]
      _ = ((c₁ * c₂ : kˣ) : k) • G.X ((w₁ * w₂) α) := by
          rw [smul_smul, mul_comm (c₂ : k)]; rfl
  · rintro g _ ⟨w₁, hw₁, hr₁, hX₁⟩
    have hr_inv : ∀ α ∈ G.roots, w₁⁻¹ α ∈ G.roots := by
      have himg : G.roots.image (fun α => w₁ α) = G.roots := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro β hβ; rw [Finset.mem_image] at hβ; obtain ⟨α, hα, rfl⟩ := hβ; exact hr₁ α hα
        · rw [Finset.card_image_of_injective _ w₁.injective]
      intro α hα
      rw [← himg, Finset.mem_image] at hα
      obtain ⟨β, hβ, hβα⟩ := hα
      have : w₁⁻¹ α = β := by rw [← hβα]; exact w₁.symm_apply_apply β
      rwa [this]
    refine ⟨w₁⁻¹, hasWeylAction_inv G hw₁, hr_inv, fun α hα => ?_⟩
    obtain ⟨c, hc⟩ := hX₁ (w₁⁻¹ α) (hr_inv α hα)
    refine ⟨c⁻¹, ?_⟩
    rw [gl_coe_inv g⁻¹, inv_inv]
    rw [gl_coe_inv g] at hc
    have h1 := congr_arg (fun A =>
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) * A *
        (g : Matrix (Fin m) (Fin m) k)) hc
    have hL : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
        ((g : Matrix (Fin m) (Fin m) k) * G.X (w₁⁻¹ α) *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k)) *
        (g : Matrix (Fin m) (Fin m) k) = G.X (w₁⁻¹ α) := by
      calc _ = (((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
              (g : Matrix (Fin m) (Fin m) k)) * G.X (w₁⁻¹ α) *
              (((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
                (g : Matrix (Fin m) (Fin m) k)) := by simp only [mul_assoc]
        _ = 1 * G.X (w₁⁻¹ α) * 1 := by rw [gl_val_inv_mul g]
        _ = G.X (w₁⁻¹ α) := by simp
    rw [hL, Matrix.mul_smul, Matrix.smul_mul] at h1
    have hw_eq : w₁ (w₁⁻¹ α) = α := w₁.apply_symm_apply α
    rw [hw_eq] at h1
    have h2 := congr_arg (fun A => ((c⁻¹ : kˣ) : k) • A) h1
    rw [smul_smul, Units.inv_mul, one_smul] at h2
    exact h2.symm

end RootSystem

/-! ## Module 3: Root Coordinates, Height Ideal, Unipotent Subgroups, and Polynomial Maps -/

section UnipotentSubgroups

variable {k : Type} [Field k] [CharZero k] {m r s : ℕ} (G : SplitReductiveGroup k m r s)

/-- Global `k`-linear functional extracting the `X α`-coordinate on `span_k {X β | β ∈ roots}`. -/
noncomputable def rootCoord (α : Fin r → ℤ) : Matrix (Fin m) (Fin m) k →ₗ[k] k :=
  if h : α ∈ G.roots then
    Classical.choose (((Module.Basis.span (X_linearIndep G)).coord ⟨α, h⟩).exists_extend)
  else 0

lemma rootCoord_X {α β : Fin r → ℤ} (hα : α ∈ G.roots) (hβ : β ∈ G.roots) :
    rootCoord G α (G.X β) = if α = β then 1 else 0 := by
  simp only [rootCoord, hα, ↓reduceDIte]
  set b := Module.Basis.span (X_linearIndep G)
  have hext := Classical.choose_spec ((b.coord ⟨α, hα⟩).exists_extend)
  have hbβ : (b ⟨β, hβ⟩ : Matrix (Fin m) (Fin m) k) = G.X β := by
    simp only [b, Module.Basis.span_apply]
  rw [← hbβ]
  have h1 : Classical.choose ((b.coord ⟨α, hα⟩).exists_extend)
      (b ⟨β, hβ⟩ : Matrix (Fin m) (Fin m) k) =
      b.coord ⟨α, hα⟩ (b ⟨β, hβ⟩) := LinearMap.ext_iff.mp hext (b ⟨β, hβ⟩)
  rw [h1, Module.Basis.coord_apply, Module.Basis.repr_self]
  by_cases h : α = β
  · subst h; simp
  · simp [h]

/-- A subset of positive roots closed under root addition. -/
def IsClosedPos (S : Finset (Fin r → ℤ)) : Prop :=
  S ⊆ G.posRoots ∧ ∀ α ∈ S, ∀ β ∈ S, α + β ∈ G.roots → α + β ∈ S

/-- Lie subspace `span_k {X α | α ∈ S}`. -/
def lieSub (S : Finset (Fin r → ℤ)) : Submodule k (Matrix (Fin m) (Fin m) k) :=
  Submodule.span k (G.X '' (S : Set (Fin r → ℤ)))

/-- Unipotent subgroup generated by `{exp(t X_α) | α ∈ S, t ∈ k}`. -/
noncomputable def unipSub (S : Finset (Fin r → ℤ)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin m) k) :=
  Subgroup.closure
    { g : Matrix.GeneralLinearGroup (Fin m) k |
      ∃ α ∈ S, ∃ t : k, (g : Matrix (Fin m) (Fin m) k) = expMat (t • G.X α) }

/-- Associative nilpotent subalgebra generated by positive root vectors. -/
def assocPos : Submodule k (Matrix (Fin m) (Fin m) k) :=
  assocSpan (G.X '' (G.posRoots : Set (Fin r → ℤ)))

lemma assocPos_mul_mem {A B : Matrix (Fin m) (Fin m) k}
    (hA : A ∈ assocPos G) (hB : B ∈ assocPos G) : A * B ∈ assocPos G :=
  assocSpan_mul_mem hA hB

lemma assocPos_prod_eq_zero (l : List (Matrix (Fin m) (Fin m) k)) (hl : m ≤ l.length)
    (hmem : ∀ x ∈ l, x ∈ assocPos G) : l.prod = 0 :=
  assocSpan_prod_eq_zero G.pos_assoc_nilp l hl hmem

lemma assocPos_pow_eq_zero {A : Matrix (Fin m) (Fin m) k} (hA : A ∈ assocPos G) : A ^ m = 0 :=
  assocSpan_pow_eq_zero G.pos_assoc_nilp hA

lemma lieSub_le_assocPos {S : Finset (Fin r → ℤ)} (hS : S ⊆ G.posRoots) :
    lieSub G S ≤ assocPos G := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨α, hα, rfl⟩
  exact mem_assocSpan_of_mem ⟨α, hS hα, rfl⟩

lemma X_pow_m_eq_zero {α : Fin r → ℤ} (hα : α ∈ G.roots) : (G.X α) ^ m = 0 := by
  rcases G.roots_dichotomy α hα with hp | hn
  · exact assocPos_pow_eq_zero G (mem_assocSpan_of_mem ⟨α, hp, rfl⟩)
  · exact assocSpan_pow_eq_zero G.neg_assoc_nilp
      (mem_assocSpan_of_mem
        ⟨α, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨-α, hn, neg_neg α⟩), rfl⟩)

lemma rootElem_mem_G {α : Fin r → ℤ} (hα : α ∈ G.roots) (t : k) : G.rootElem α t ∈ G.G := by
  simp only [SplitReductiveGroup.rootElem, hα, ↓reduceDIte]
  exact (Classical.choose_spec (G.root_mem_G α hα t)).1

lemma rootElem_coe {α : Fin r → ℤ} (hα : α ∈ G.roots) (t : k) :
    (G.rootElem α t : Matrix (Fin m) (Fin m) k) = expMat (t • G.X α) := by
  simp only [SplitReductiveGroup.rootElem, hα, ↓reduceDIte]
  exact (Classical.choose_spec (G.root_mem_G α hα t)).2

lemma eq_rootElem_of_coe {α : Fin r → ℤ} (hα : α ∈ G.roots) {t : k}
    {g : Matrix.GeneralLinearGroup (Fin m) k}
    (hg : (g : Matrix (Fin m) (Fin m) k) = expMat (t • G.X α)) :
    g = G.rootElem α t :=
  Units.ext (hg.trans (rootElem_coe G hα t).symm)

lemma rootElem_mem_unipSub {S : Finset (Fin r → ℤ)} {α : Fin r → ℤ}
    (hS : S ⊆ G.roots) (hα : α ∈ S) (t : k) : G.rootElem α t ∈ unipSub G S :=
  Subgroup.subset_closure ⟨α, hα, t, rootElem_coe G (hS hα) t⟩

lemma lieSub_bracket {S : Finset (Fin r → ℤ)} (hS : IsClosedPos G S)
    {A B : Matrix (Fin m) (Fin m) k} (hA : A ∈ lieSub G S) (hB : B ∈ lieSub G S) :
    A * B - B * A ∈ lieSub G S := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨α, hα, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hB
    · rintro _ ⟨β, hβ, rfl⟩
      have hαp : α ∈ G.posRoots := hS.1 hα
      have hβp : β ∈ G.posRoots := hS.1 hβ
      have hne0 : α + β ≠ 0 := by
        intro h0
        have : -α = β := neg_eq_of_add_eq_zero_right h0
        exact G.posRoots_disj α hαp (this ▸ hβp)
      have hbr := G.X_bracket α (G.posRoots_sub hαp) β (G.posRoots_sub hβp) hne0
      by_cases hmem : α + β ∈ G.roots
      · obtain ⟨c, hc⟩ := hbr.1 hmem
        rw [hc]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨α + β, hS.2 α hα β hβ hmem, rfl⟩)
      · rw [hbr.2 hmem]; exact Submodule.zero_mem _
    · simp
    · intro x y _ _ hx hy
      rw [mul_add, add_mul, show G.X α * x + G.X α * y - (x * G.X α + y * G.X α) =
        (G.X α * x - x * G.X α) + (G.X α * y - y * G.X α) by abel]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      exact Submodule.smul_mem _ c hx
  · simp
  · intro x y _ _ hx hy
    rw [add_mul, mul_add, show x * B + y * B - (B * x + B * y) =
      (x * B - B * x) + (y * B - B * y) by abel]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    exact Submodule.smul_mem _ c hx

lemma lieSub_eq_sum_coord {S : Finset (Fin r → ℤ)} (hS : S ⊆ G.roots)
    {Y : Matrix (Fin m) (Fin m) k} (hY : Y ∈ lieSub G S) :
    Y = ∑ α ∈ S, rootCoord G α Y • G.X α := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
  · rintro _ ⟨β, hβ, rfl⟩
    have h1 : ∀ α ∈ S, rootCoord G α (G.X β) • G.X α = if α = β then G.X β else 0 := by
      intro α hα
      rw [rootCoord_X G (hS hα) (hS hβ)]
      split_ifs with heq
      · subst heq; simp
      · simp
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    simp [Finset.mem_coe.mp hβ]
  · simp
  · intro x y _ _ hx hy
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_add, add_smul]
  · intro c x _ hx
    conv_lhs => rw [hx]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, smul_eq_mul, smul_smul]

lemma mem_lieSub_of_coord_zero {S₁ S₂ : Finset (Fin r → ℤ)} (hS₂ : S₂ ⊆ G.roots)
    (h12 : S₁ ⊆ S₂) {Y : Matrix (Fin m) (Fin m) k} (hY : Y ∈ lieSub G S₂)
    (hzero : ∀ α ∈ S₂, α ∉ S₁ → rootCoord G α Y = 0) : Y ∈ lieSub G S₁ := by
  rw [lieSub_eq_sum_coord G hS₂ hY]
  have hsub : ∑ α ∈ S₂, rootCoord G α Y • G.X α = ∑ α ∈ S₁, rootCoord G α Y • G.X α := by
    refine (Finset.sum_subset h12 fun α hα hnot => ?_).symm
    rw [hzero α hα hnot, zero_smul]
  rw [hsub]
  exact Submodule.sum_mem _ fun α hα =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hα, rfl⟩)

/-- Height-graded associative ideal generated by nonempty products of positive root vectors with
total height `≥ h`. -/
noncomputable def htIdeal (h : ℕ) : Submodule k (Matrix (Fin m) (Fin m) k) :=
  Submodule.span k
    { A : Matrix (Fin m) (Fin m) k |
      ∃ l : List (Fin r → ℤ), l ≠ [] ∧ (∀ α ∈ l, α ∈ G.posRoots) ∧
        h ≤ (l.map G.rootHeight).sum ∧ A = (l.map G.X).prod }

lemma htIdeal_mono {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) : htIdeal G h₂ ≤ htIdeal G h₁ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, hp, hsum, rfl⟩
  exact Submodule.subset_span ⟨l, hl, hp, le_trans hle hsum, rfl⟩

lemma htIdeal_mul {h₁ h₂ : ℕ} {A B : Matrix (Fin m) (Fin m) k}
    (hA : A ∈ htIdeal G h₁) (hB : B ∈ htIdeal G h₂) : A * B ∈ htIdeal G (h₁ + h₂) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨l₁, hl₁, hp₁, hs₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hB
    · rintro _ ⟨l₂, hl₂, hp₂, hs₂, rfl⟩
      refine Submodule.subset_span ⟨l₁ ++ l₂, by simp [hl₁], ?_, ?_, by simp⟩
      · intro α hα; rw [List.mem_append] at hα; rcases hα with h | h
        exacts [hp₁ α h, hp₂ α h]
      · simp only [List.map_append, List.sum_append]; omega
    · simp
    · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx
  · simp
  · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

lemma X_mem_htIdeal {α : Fin r → ℤ} (hα : α ∈ G.posRoots) :
    G.X α ∈ htIdeal G (G.rootHeight α) :=
  Submodule.subset_span ⟨[α], List.cons_ne_nil _ _, by simpa using hα, by simp, by simp⟩

lemma htIdeal_le_assocPos (h : ℕ) : htIdeal G h ≤ assocPos G := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, hp, _, rfl⟩
  refine Submodule.subset_span ⟨l.map G.X, by simp [hl], ?_, rfl⟩
  intro x hx; rw [List.mem_map] at hx; obtain ⟨α, hα, rfl⟩ := hx
  exact ⟨α, hp α hα, rfl⟩

lemma htIdeal_pow_mem {h n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin m) (Fin m) k}
    (hA : A ∈ htIdeal G h) : A ^ n ∈ htIdeal G (n * h) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n'
    · simpa using hA
    · rw [pow_succ, show (n' + 1 + 1) * h = (n' + 1) * h + h by ring]
      exact htIdeal_mul G (ih (by omega)) hA

lemma expMat_sub_one_sub_mem_htIdeal {h : ℕ} (hh : 1 ≤ h)
    {A : Matrix (Fin m) (Fin m) k} (hA : A ∈ htIdeal G h) :
    expMat A - (1 + A) ∈ htIdeal G (h + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : expMat A - (1 + A) = 0 := Subsingleton.elim _ _
    rw [this]; exact Submodule.zero_mem _
  · by_cases hm1 : m = 1
    · subst hm1
      have hA0 : A = 0 := by simpa using assocPos_pow_eq_zero G (htIdeal_le_assocPos G h hA)
      subst hA0; simp [expMat]
    · have hm2 : 2 ≤ m := by omega
      have hrg : Finset.range m = insert 0 (insert 1 (Finset.Ico 2 m)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hsplit : expMat A - (1 + A) =
          ∑ r ∈ Finset.Ico 2 m, ((r.factorial : k)⁻¹) • A ^ r := by
        rw [expMat, hrg, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
          Nat.factorial_one, pow_one]
        abel
      rw [hsplit]
      refine Submodule.sum_mem _ fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      refine Submodule.smul_mem _ _ (htIdeal_mono G (by nlinarith : h + 1 ≤ r * h) ?_)
      exact htIdeal_pow_mem G (by omega) hA

lemma expMat_sub_one_mem_htIdeal {h : ℕ} (hh : 1 ≤ h)
    {A : Matrix (Fin m) (Fin m) k} (hA : A ∈ htIdeal G h) :
    expMat A - 1 ∈ htIdeal G h := by
  have h1 := expMat_sub_one_sub_mem_htIdeal G hh hA
  have h2 := Submodule.add_mem (htIdeal G h) (htIdeal_mono G (by omega : h ≤ h + 1) h1) hA
  simpa [sub_add_eq_add_sub, add_sub_cancel_right] using h2

lemma logAlg_one_add_sub_mem_htIdeal {h : ℕ} (hh : 1 ≤ h)
    {B : Matrix (Fin m) (Fin m) k} (hB : B ∈ htIdeal G h) :
    logAlg k m (1 + B) - B ∈ htIdeal G (h + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : logAlg k 0 (1 + B) - B = 0 := Subsingleton.elim _ _
    rw [this]; exact Submodule.zero_mem _
  · by_cases hm1 : m = 1
    · subst hm1
      have hB0 : B = 0 := by simpa using assocPos_pow_eq_zero G (htIdeal_le_assocPos G h hB)
      subst hB0; simp [logAlg]
    · have hm2 : 2 ≤ m := by omega
      have hrg : Finset.range m = insert 0 (insert 1 (Finset.Ico 2 m)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hsplit : logAlg k m (1 + B) - B =
          ∑ r ∈ Finset.Ico 2 m, ((-1 : k) ^ (r - 1) * (r : k)⁻¹) • B ^ r := by
        rw [logAlg, hrg, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [add_sub_cancel_left, ↓reduceIte, zero_smul, zero_add, one_ne_zero,
          Nat.sub_self, pow_zero, Nat.cast_one, inv_one, mul_one, pow_one, one_smul,
          add_sub_cancel_left]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_Ico] at hr
        simp [show r ≠ 0 by omega]
      rw [hsplit]
      refine Submodule.sum_mem _ fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      refine Submodule.smul_mem _ _ (htIdeal_mono G (by nlinarith : h + 1 ≤ r * h) ?_)
      exact htIdeal_pow_mem G (by omega) hB

lemma logAlg_expMat_mul_sub_mem_htIdeal {h : ℕ} (hh : 1 ≤ h)
    {A B : Matrix (Fin m) (Fin m) k} (hA : A ∈ htIdeal G h) (hB : B ∈ htIdeal G h) :
    logAlg k m (expMat A * expMat B) - (A + B) ∈ htIdeal G (h + 1) := by
  have hEA := expMat_sub_one_sub_mem_htIdeal G hh hA
  have hEB := expMat_sub_one_sub_mem_htIdeal G hh hB
  set E₁ := expMat A - (1 + A)
  set E₂ := expMat B - (1 + B)
  have hAeq : expMat A = 1 + A + E₁ := by simp [E₁]
  have hBeq : expMat B = 1 + B + E₂ := by simp [E₂]
  set C := expMat A * expMat B - 1
  have hC_sub : C - (A + B) ∈ htIdeal G (h + 1) := by
    have hrew : C - (A + B) = E₁ + E₂ + A * B + A * E₂ + E₁ * B + E₁ * E₂ := by
      simp only [C, hAeq, hBeq]; noncomm_ring
    rw [hrew]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ hEA hEB)
        (htIdeal_mono G (by omega : h + 1 ≤ h + h) (htIdeal_mul G hA hB)))
      (htIdeal_mono G (by omega : h + 1 ≤ h + (h + 1)) (htIdeal_mul G hA hEB)))
      (htIdeal_mono G (by omega : h + 1 ≤ (h + 1) + h) (htIdeal_mul G hEA hB)))
      (htIdeal_mono G (by omega : h + 1 ≤ (h + 1) + (h + 1)) (htIdeal_mul G hEA hEB))
  have hC_mem : C ∈ htIdeal G h := by
    have := Submodule.add_mem (htIdeal G h) (htIdeal_mono G (by omega : h ≤ h + 1) hC_sub)
      (Submodule.add_mem (htIdeal G h) hA hB)
    simpa [sub_add_cancel] using this
  have hlog := logAlg_one_add_sub_mem_htIdeal G hh hC_mem
  have h1C : 1 + C = expMat A * expMat B := by simp [C]
  rw [h1C] at hlog
  have := Submodule.add_mem (htIdeal G (h + 1)) hlog hC_sub
  simpa [sub_add_sub_cancel] using this

lemma torus_conj_listProd_X (l : List (Fin r → ℤ)) (hl : ∀ α ∈ l, α ∈ G.roots)
    (x : Fin r → kˣ) :
    (G.torus x : Matrix (Fin m) (Fin m) k) * (l.map G.X).prod *
      ((G.torus x : Matrix (Fin m) (Fin m) k))⁻¹ =
    evalChar l.sum x • (l.map G.X).prod := by
  induction l with
  | nil =>
    rw [gl_coe_inv (G.torus x)]
    simp [evalChar_zero]
  | cons α ls ih =>
    have hα : α ∈ G.roots := hl α List.mem_cons_self
    have hls : ∀ β ∈ ls, β ∈ G.roots := fun β hβ => hl β (List.mem_cons_of_mem _ hβ)
    rw [List.map_cons, List.prod_cons, List.sum_cons, evalChar_add]
    have hconj1 := G.X_torus_conj α hα x
    have hconj2 := ih hls
    rw [gl_coe_inv (G.torus x)] at hconj1 hconj2 ⊢
    calc (G.torus x : Matrix (Fin m) (Fin m) k) * (G.X α * (ls.map G.X).prod) *
          (((G.torus x)⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k)
        = ((G.torus x : Matrix (Fin m) (Fin m) k) * G.X α *
            (((G.torus x)⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k)) *
          ((G.torus x : Matrix (Fin m) (Fin m) k) * (ls.map G.X).prod *
            (((G.torus x)⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) :
              Matrix (Fin m) (Fin m) k)) := by
          simp only [mul_assoc]
          rw [← mul_assoc (((G.torus x)⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) :
            Matrix (Fin m) (Fin m) k) (G.torus x : Matrix (Fin m) (Fin m) k),
            gl_val_inv_mul (G.torus x), one_mul]
      _ = (evalChar α x • G.X α) * (evalChar ls.sum x • (ls.map G.X).prod) := by
          rw [hconj1, hconj2]
      _ = (evalChar α x * evalChar ls.sum x) • (G.X α * (ls.map G.X).prod) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma rootCoord_eq_zero_of_mem_htIdeal {h : ℕ} {Y : Matrix (Fin m) (Fin m) k}
    (hYpos : Y ∈ lieSub G G.posRoots) (hYht : Y ∈ htIdeal G (h + 1))
    {α : Fin r → ℤ} (hα : α ∈ G.posRoots) (hht : G.rootHeight α ≤ h) :
    rootCoord G α Y = 0 := by
  classical
  -- Express `Y ∈ htIdeal G (h + 1)` as a finite sum of `T`-weight vectors of height ≥ h + 1
  have hrep : ∃ (W : Finset (Fin r → ℤ)) (v : (Fin r → ℤ) → Matrix (Fin m) (Fin m) k),
      (∀ β ∈ W, ∃ c : Fin s → ℕ,
        β = ∑ j : Fin s, (c j : ℤ) • G.simple j ∧ h + 1 ≤ ∑ j : Fin s, c j) ∧
      (∀ β ∈ W, ∀ x : Fin r → kˣ,
        (G.torus x : Matrix (Fin m) (Fin m) k) * v β *
          ((G.torus x : Matrix (Fin m) (Fin m) k))⁻¹ = evalChar β x • v β) ∧
      Y = ∑ β ∈ W, v β := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hYht
    · rintro _ ⟨l, _, hp, hsum, rfl⟩
      refine ⟨{l.sum}, fun _ => (l.map G.X).prod, ?_, ?_, by simp⟩
      · intro β hβ; rw [Finset.mem_singleton] at hβ; subst hβ
        have hcomb : ∀ (t : List (Fin r → ℤ)), (∀ γ ∈ t, γ ∈ G.posRoots) →
            ∃ c : Fin s → ℕ, t.sum = ∑ j : Fin s, (c j : ℤ) • G.simple j ∧
              (t.map G.rootHeight).sum = ∑ j : Fin s, c j := by
          intro t; induction t with
          | nil => intro _; exact ⟨fun _ => 0, by simp, by simp⟩
          | cons γ ts iht =>
            intro hts
            have hγ := hts γ List.mem_cons_self
            obtain ⟨c₁, hc₁⟩ := G.posRoots_nonneg_comb γ hγ
            obtain ⟨c₂, hc₂, hs₂⟩ := iht (fun δ hδ => hts δ (List.mem_cons_of_mem _ hδ))
            refine ⟨fun j => c₁ j + c₂ j, ?_, ?_⟩
            · rw [List.sum_cons, hc₁, hc₂, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_; push_cast; rw [add_smul]
            · rw [List.map_cons, List.sum_cons, rootHeight_eq_of_comb G hγ hc₁, hs₂,
                Finset.sum_add_distrib]
        obtain ⟨c, hc, hs⟩ := hcomb l hp
        exact ⟨c, hc, hs ▸ hsum⟩
      · intro β hβ x; rw [Finset.mem_singleton] at hβ; subst hβ
        exact torus_conj_listProd_X G l (fun γ hγ => G.posRoots_sub (hp γ hγ)) x
    · exact ⟨∅, fun _ => 0, by simp, by simp, by simp⟩
    · rintro x y _ _ ⟨W₁, v₁, hc₁, hw₁, rfl⟩ ⟨W₂, v₂, hc₂, hw₂, rfl⟩
      refine ⟨W₁ ∪ W₂, fun β => (if β ∈ W₁ then v₁ β else 0) + (if β ∈ W₂ then v₂ β else 0),
        ?_, ?_, ?_⟩
      · intro β hβ; rw [Finset.mem_union] at hβ; rcases hβ with h | h; exacts [hc₁ β h, hc₂ β h]
      · intro β _ t
        rw [mul_add, add_mul, smul_add]
        congr 1
        · split_ifs with h1; exacts [hw₁ β h1 t, by simp]
        · split_ifs with h2; exacts [hw₂ β h2 t, by simp]
      · rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
        have hf1 : (W₁ ∪ W₂).filter (· ∈ W₁) = W₁ := by ext z; simp
        have hf2 : (W₁ ∪ W₂).filter (· ∈ W₂) = W₂ := by ext z; simp
        rw [hf1, hf2]
    · rintro a x _ ⟨W₁, v₁, hc₁, hw₁, rfl⟩
      refine ⟨W₁, fun β => a • v₁ β, hc₁, fun β hβ t => ?_, by rw [Finset.smul_sum]⟩
      rw [Matrix.mul_smul, Matrix.smul_mul, hw₁ β hβ t, smul_smul, smul_smul, mul_comm]
  obtain ⟨W, v, hWc, hWv, hYsum⟩ := hrep
  have hα_not_W : α ∉ W := by
    intro hαW
    obtain ⟨c₁, hc₁⟩ := G.posRoots_nonneg_comb α hα
    obtain ⟨c₂, hc₂, hs₂⟩ := hWc α hαW
    have heq : (fun j => (c₁ j : ℤ)) = (fun j => (c₂ j : ℤ)) :=
      simple_zcomb_unique G (hc₁.symm.trans hc₂)
    have hsum_eq : ∑ j : Fin s, c₁ j = ∑ j : Fin s, c₂ j :=
      Finset.sum_congr rfl fun j _ => by have := congr_fun heq j; exact_mod_cast this
    have hhtα := rootHeight_eq_of_comb G hα hc₁
    omega
  have hYpos_sum := lieSub_eq_sum_coord G G.posRoots_sub hYpos
  let u : (Fin r → ℤ) → Matrix (Fin m) (Fin m) k := fun β =>
    (if β ∈ G.posRoots then rootCoord G β Y • G.X β else 0) - (if β ∈ W then v β else 0)
  have hsum0 : ∑ β ∈ G.posRoots ∪ W, u β = 0 := by
    simp only [u, Finset.sum_sub_distrib, ← Finset.sum_filter]
    have hf1 : (G.posRoots ∪ W).filter (· ∈ G.posRoots) = G.posRoots := by ext z; simp
    have hf2 : (G.posRoots ∪ W).filter (· ∈ W) = W := by ext z; simp
    rw [hf1, hf2, ← hYpos_sum, ← hYsum, sub_self]
  have hwu : ∀ β ∈ G.posRoots ∪ W, ∀ x : Fin r → kˣ,
      (G.torus x : Matrix (Fin m) (Fin m) k) * u β *
        ((G.torus x : Matrix (Fin m) (Fin m) k))⁻¹ = evalChar β x • u β := by
    intro β _ x
    simp only [u, mul_sub, sub_mul, smul_sub]
    congr 1
    · split_ifs with hp
      · rw [Matrix.mul_smul, Matrix.smul_mul, G.X_torus_conj β (G.posRoots_sub hp) x,
          smul_smul, smul_smul, mul_comm]
      · simp
    · split_ifs with hw
      · exact hWv β hw x
      · simp
  have huα := torus_weight_sum_eq_zero G hwu hsum0 α (Finset.mem_union_left W hα)
  simp only [u, hα, hα_not_W, ↓reduceIte, sub_zero] at huα
  exact (smul_eq_zero.mp huα).resolve_right (G.X_ne_zero α (G.posRoots_sub hα))

/-- Ordered product of root exponentials along a list of roots. -/
noncomputable def bruhatProdList (L : List (Fin r → ℤ)) (c : (Fin r → ℤ) → k) :
    Matrix (Fin m) (Fin m) k :=
  (L.map (fun γ => expMat (c γ • G.X γ))).prod

/-- Recursive height-peeling inverse of `bruhatProdList`. -/
noncomputable def bruhatUnpeel (L : List (Fin r → ℤ)) (u : Matrix (Fin m) (Fin m) k) :
    (Fin r → ℤ) → k :=
  match L with
  | [] => fun _ => 0
  | γ :: L' =>
    let cγ := rootCoord G γ (logAlg k m u)
    let u' := expMat ((-cγ) • G.X γ) * u
    Function.update (bruhatUnpeel L' u') γ cγ

lemma isClosedPos_tail {γ : Fin r → ℤ} {L' : List (Fin r → ℤ)}
    (_hnd : (γ :: L').Nodup)
    (hsort : List.Pairwise (fun a b => G.rootHeight a ≤ G.rootHeight b) (γ :: L'))
    (hcl : IsClosedPos G (γ :: L').toFinset) :
    IsClosedPos G L'.toFinset := by
  refine ⟨fun δ hδ => hcl.1 (by simpa using Or.inr (List.mem_toFinset.mp hδ)), ?_⟩
  intro α hα β hβ hsum
  have hαL : α ∈ L' := List.mem_toFinset.mp hα
  have hβL : β ∈ L' := List.mem_toFinset.mp hβ
  have hmem : α + β ∈ (γ :: L').toFinset :=
    hcl.2 α (by simpa using Or.inr hαL) β (by simpa using Or.inr hβL) hsum
  rw [List.toFinset_cons, Finset.mem_insert] at hmem
  rcases hmem with heq | hmem'
  · exfalso
    have hαp : α ∈ G.posRoots := hcl.1 (by simpa using Or.inr hαL)
    have hβp : β ∈ G.posRoots := hcl.1 (by simpa using Or.inr hβL)
    have hγp : γ ∈ G.posRoots := hcl.1 (by simp)
    have hle : G.rootHeight γ ≤ G.rootHeight α := (List.pairwise_cons.mp hsort).1 α hαL
    have hposβ : 1 ≤ G.rootHeight β := rootHeight_pos G hβp
    have hadd := rootHeight_add G hαp hβp (heq ▸ hγp)
    rw [heq] at hadd; omega
  · exact hmem'

lemma bch_expMat_mem_lieSub {S : Finset (Fin r → ℤ)} (hS : IsClosedPos G S)
    {A B : Matrix (Fin m) (Fin m) k} (hA : A ∈ lieSub G S) (hB : B ∈ lieSub G S) :
    ∃ Y ∈ lieSub G S, expMat A * expMat B = expMat Y := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, Submodule.zero_mem _, Subsingleton.elim _ _⟩
  · refine ⟨logAlg k m (expMat A * expMat B),
      bch_mem_lieSub (fun A hA B hB => assocPos_mul_mem G hA hB) (assocPos_prod_eq_zero G)
        (lieSub_le_assocPos G hS.1) (fun A hA B hB => lieSub_bracket G hS hA hB) hA hB, ?_⟩
    have hEA : expMat A - 1 ∈ assocPos G :=
      htIdeal_le_assocPos G 1 (expMat_sub_one_mem_htIdeal G le_rfl
        (Submodule.span_le.mpr (by
          rintro _ ⟨α, hα, rfl⟩
          exact htIdeal_mono G (rootHeight_pos G (hS.1 hα)) (X_mem_htIdeal G (hS.1 hα))) hA))
    have hEB : expMat B - 1 ∈ assocPos G :=
      htIdeal_le_assocPos G 1 (expMat_sub_one_mem_htIdeal G le_rfl
        (Submodule.span_le.mpr (by
          rintro _ ⟨α, hα, rfl⟩
          exact htIdeal_mono G (rootHeight_pos G (hS.1 hα)) (X_mem_htIdeal G (hS.1 hα))) hB))
    have hprod_sub : expMat A * expMat B - 1 ∈ assocPos G := by
      have hrew : expMat A * expMat B - 1 =
          (expMat A - 1) + (expMat B - 1) + (expMat A - 1) * (expMat B - 1) := by
        rw [sub_mul, mul_sub, one_mul, mul_one]; abel
      rw [hrew]
      exact Submodule.add_mem _ (Submodule.add_mem _ hEA hEB) (assocPos_mul_mem G hEA hEB)
    have hpow : (expMat A * expMat B - 1) ^ m = 0 := assocPos_pow_eq_zero G hprod_sub
    have h := expAlg_logAlg (k := k) hm (expMat A * expMat B - 1) hpow
    simpa [expAlg_eq_expMat, add_sub_cancel] using h.symm

lemma lieSub_le_htIdeal {S : Finset (Fin r → ℤ)} {h : ℕ}
    (hS : S ⊆ G.posRoots) (hht : ∀ α ∈ S, h ≤ G.rootHeight α) :
    lieSub G S ≤ htIdeal G h := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨α, hα, rfl⟩
  exact htIdeal_mono G (hht α hα) (X_mem_htIdeal G (hS hα))

lemma bruhatProdList_mem_exp (L : List (Fin r → ℤ)) (hcl : IsClosedPos G L.toFinset)
    (hnd : L.Nodup) (hsort : List.Pairwise (fun a b => G.rootHeight a ≤ G.rootHeight b) L)
    (c : (Fin r → ℤ) → k) :
    ∃ Y ∈ lieSub G L.toFinset, bruhatProdList G L c = expMat Y := by
  induction L with
  | nil =>
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Subsingleton.elim _ _
    · simp [bruhatProdList, ← expAlg_eq_expMat, expAlg_zero hm]
  | cons γ L' ih =>
    have hcl' := isClosedPos_tail G hnd hsort hcl
    obtain ⟨Y', hY', hprod'⟩ := ih hcl' (List.nodup_cons.mp hnd).2 (List.pairwise_cons.mp hsort).2
    rw [bruhatProdList, List.map_cons, List.prod_cons, ← bruhatProdList, hprod']
    have hγ : c γ • G.X γ ∈ lieSub G (γ :: L').toFinset :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, by simp, rfl⟩)
    have hY'L : Y' ∈ lieSub G (γ :: L').toFinset :=
      Submodule.span_mono (Set.image_mono (by
        intro x hx; simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons] at hx ⊢
        exact Or.inr hx)) hY'
    exact bch_expMat_mem_lieSub G hcl hγ hY'L

lemma bruhatUnpeel_bruhatProdList (L : List (Fin r → ℤ)) (hcl : IsClosedPos G L.toFinset)
    (hnd : L.Nodup) (hsort : List.Pairwise (fun a b => G.rootHeight a ≤ G.rootHeight b) L)
    (c : (Fin r → ℤ) → k) :
    ∀ γ ∈ L, bruhatUnpeel G L (bruhatProdList G L c) γ = c γ := by
  induction L with
  | nil => intro γ hγ; cases hγ
  | cons γ L' ih =>
    have hcl' := isClosedPos_tail G hnd hsort hcl
    have hnd' := (List.nodup_cons.mp hnd).2
    have hγnot : γ ∉ L' := (List.nodup_cons.mp hnd).1
    have hsort' := (List.pairwise_cons.mp hsort).2
    have hmin : ∀ δ ∈ L', G.rootHeight γ ≤ G.rootHeight δ := (List.pairwise_cons.mp hsort).1
    have hγp : γ ∈ G.posRoots := hcl.1 (by simp)
    have hγht : 1 ≤ G.rootHeight γ := rootHeight_pos G hγp
    obtain ⟨Y', hY', hprod'⟩ := bruhatProdList_mem_exp G L' hcl' hnd' hsort' c
    have hA_ht : c γ • G.X γ ∈ htIdeal G (G.rootHeight γ) :=
      Submodule.smul_mem _ _ (X_mem_htIdeal G hγp)
    have hY'_ht : Y' ∈ htIdeal G (G.rootHeight γ) :=
      lieSub_le_htIdeal G hcl'.1 (fun δ hδ => hmin δ (List.mem_toFinset.mp hδ)) hY'
    have hprod_eq : bruhatProdList G (γ :: L') c = expMat (c γ • G.X γ) * expMat Y' := by
      rw [bruhatProdList, List.map_cons, List.prod_cons, ← bruhatProdList, hprod']
    have hlog_sub : logAlg k m (bruhatProdList G (γ :: L') c) - (c γ • G.X γ + Y') ∈
        htIdeal G (G.rootHeight γ + 1) := by
      rw [hprod_eq]
      exact logAlg_expMat_mul_sub_mem_htIdeal G hγht hA_ht hY'_ht
    have hlog_lie : logAlg k m (bruhatProdList G (γ :: L') c) ∈ lieSub G G.posRoots := by
      rw [hprod_eq]
      have hA_pos : c γ • G.X γ ∈ lieSub G G.posRoots :=
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hγp, rfl⟩)
      have hY'_pos : Y' ∈ lieSub G G.posRoots :=
        Submodule.span_mono (Set.image_mono (by exact_mod_cast hcl'.1)) hY'
      exact bch_mem_lieSub (fun A hA B hB => assocPos_mul_mem G hA hB) (assocPos_prod_eq_zero G)
        (lieSub_le_assocPos G (Finset.Subset.refl _))
        (fun A hA B hB => lieSub_bracket G
          ⟨Finset.Subset.refl _, fun α hα β hβ hsum => posRoots_add_mem G hα hβ hsum⟩ hA hB)
        hA_pos hY'_pos
    have hdiff_pos : logAlg k m (bruhatProdList G (γ :: L') c) - (c γ • G.X γ + Y') ∈
        lieSub G G.posRoots := by
      refine Submodule.sub_mem _ hlog_lie (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hγp, rfl⟩))
        (Submodule.span_mono (Set.image_mono (by exact_mod_cast hcl'.1)) hY'))
    have hcoord0 := rootCoord_eq_zero_of_mem_htIdeal G hdiff_pos hlog_sub hγp le_rfl
    have hY'_coord : rootCoord G γ Y' = 0 := by
      rw [lieSub_eq_sum_coord G (hcl'.1.trans G.posRoots_sub) hY', map_sum]
      refine Finset.sum_eq_zero fun δ hδ => ?_
      rw [map_smul, rootCoord_X G (G.posRoots_sub hγp) (G.posRoots_sub (hcl'.1 hδ))]
      have hne : γ ≠ δ := fun heq => hγnot (List.mem_toFinset.mp (heq ▸ hδ))
      simp [hne]
    have hcγ : rootCoord G γ (logAlg k m (bruhatProdList G (γ :: L') c)) = c γ := by
      rw [map_sub, map_add, map_smul, rootCoord_X G (G.posRoots_sub hγp) (G.posRoots_sub hγp),
        hY'_coord] at hcoord0
      simp only [↓reduceIte, smul_eq_mul, mul_one, add_zero, sub_eq_zero] at hcoord0
      exact hcoord0
    have hpeel :
        expMat ((-c γ) • G.X γ) * bruhatProdList G (γ :: L') c = bruhatProdList G L' c := by
      rw [hprod_eq, ← mul_assoc, neg_smul]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Subsingleton.elim _ _
      · have hnil : (c γ • G.X γ) ^ m = 0 := by
          rw [smul_pow, X_pow_m_eq_zero G (G.posRoots_sub hγp), smul_zero]
        rw [← expAlg_eq_expMat, ← expAlg_eq_expMat, expAlg_neg_mul_expAlg hm _ hnil,
          one_mul, hprod']
    intro δ hδ
    simp only [bruhatUnpeel, hcγ, hpeel]
    rw [List.mem_cons] at hδ
    rcases hδ with rfl | hδ'
    · simp
    · have hne : δ ≠ γ := fun heq => hγnot (heq ▸ hδ')
      rw [Function.update_of_ne hne]
      exact ih hcl' hnd' hsort' δ hδ'

lemma bruhatProdList_bruhatUnpeel (L : List (Fin r → ℤ)) (hcl : IsClosedPos G L.toFinset)
    (hnd : L.Nodup) (hsort : List.Pairwise (fun a b => G.rootHeight a ≤ G.rootHeight b) L) :
    ∀ Y ∈ lieSub G L.toFinset, bruhatProdList G L (bruhatUnpeel G L (expMat Y)) = expMat Y := by
  induction L with
  | nil =>
    intro Y hY
    have hY0 : Y = 0 := by simpa [lieSub] using hY
    subst hY0
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Subsingleton.elim _ _
    · simp [bruhatProdList, ← expAlg_eq_expMat, expAlg_zero hm]
  | cons γ L' ih =>
    intro Y hY
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Subsingleton.elim _ _
    · have hcl' := isClosedPos_tail G hnd hsort hcl
      have hnd' := (List.nodup_cons.mp hnd).2
      have hγnot : γ ∉ L' := (List.nodup_cons.mp hnd).1
      have hsort' := (List.pairwise_cons.mp hsort).2
      have hmin : ∀ δ ∈ L', G.rootHeight γ ≤ G.rootHeight δ := (List.pairwise_cons.mp hsort).1
      have hγp : γ ∈ G.posRoots := hcl.1 (by simp)
      have hγht : 1 ≤ G.rootHeight γ := rootHeight_pos G hγp
      have hYm : Y ^ m = 0 := assocPos_pow_eq_zero G (lieSub_le_assocPos G hcl.1 hY)
      have hlogY : logAlg k m (expMat Y) = Y := logAlg_expAlg hm Y hYm
      set cγ := rootCoord G γ Y
      set u' := expMat ((-cγ) • G.X γ) * expMat Y
      have hnegA : (-cγ) • G.X γ ∈ lieSub G (γ :: L').toFinset :=
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, by simp, rfl⟩)
      obtain ⟨Y', hY'L, hu'⟩ := bch_expMat_mem_lieSub G hcl hnegA hY
      have hY'm : Y' ^ m = 0 := assocPos_pow_eq_zero G (lieSub_le_assocPos G hcl.1 hY'L)
      have hY_ht : Y ∈ htIdeal G (G.rootHeight γ) :=
        lieSub_le_htIdeal G hcl.1 (fun δ hδ => by
          rw [List.toFinset_cons, Finset.mem_insert] at hδ
          rcases hδ with rfl | hδ'; exacts [le_rfl, hmin δ (List.mem_toFinset.mp hδ')]) hY
      have hnegA_ht : (-cγ) • G.X γ ∈ htIdeal G (G.rootHeight γ) :=
        Submodule.smul_mem _ _ (X_mem_htIdeal G hγp)
      have hlog_diff : Y' - ((-cγ) • G.X γ + Y) ∈ htIdeal G (G.rootHeight γ + 1) := by
        have h := logAlg_expMat_mul_sub_mem_htIdeal G hγht hnegA_ht hY_ht
        rwa [hu', ← expAlg_eq_expMat, logAlg_expAlg hm Y' hY'm] at h
      have hdiff_pos : Y' - ((-cγ) • G.X γ + Y) ∈ lieSub G G.posRoots :=
        Submodule.sub_mem _ (Submodule.span_mono (Set.image_mono (by exact_mod_cast hcl.1)) hY'L)
          (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hγp, rfl⟩))
            (Submodule.span_mono (Set.image_mono (by exact_mod_cast hcl.1)) hY))
      have hcoord0 := rootCoord_eq_zero_of_mem_htIdeal G hdiff_pos hlog_diff hγp le_rfl
      have hY'γ : rootCoord G γ Y' = 0 := by
        rw [map_sub, map_add, map_smul, rootCoord_X G (G.posRoots_sub hγp) (G.posRoots_sub hγp)]
          at hcoord0
        simp only [↓reduceIte, smul_eq_mul, mul_one, cγ, neg_add_cancel, sub_zero] at hcoord0
        exact hcoord0
      have hY'in : Y' ∈ lieSub G L'.toFinset := by
        refine mem_lieSub_of_coord_zero G (hcl.1.trans G.posRoots_sub)
          (fun x hx => by simp only [List.toFinset_cons, Finset.mem_insert]; exact Or.inr hx)
          hY'L fun δ hδ hnot => ?_
        rw [List.toFinset_cons, Finset.mem_insert] at hδ
        rcases hδ with rfl | hδ'
        · exact hY'γ
        · exact absurd hδ' hnot
      have hrec := ih hcl' hnd' hsort' Y' hY'in
      have hupd : bruhatProdList G L' (Function.update (bruhatUnpeel G L' (expMat Y')) γ cγ) =
          bruhatProdList G L' (bruhatUnpeel G L' (expMat Y')) := by
        simp only [bruhatProdList]
        congr 1
        refine List.map_congr_left fun δ hδ => ?_
        have hne : δ ≠ γ := fun heq => hγnot (heq ▸ hδ)
        rw [Function.update_of_ne hne]
      have hnil : (cγ • G.X γ) ^ m = 0 := by
        rw [smul_pow, X_pow_m_eq_zero G (G.posRoots_sub hγp), smul_zero]
      simp only [bruhatUnpeel, hlogY, bruhatProdList, List.map_cons, List.prod_cons]
      change expMat (Function.update (bruhatUnpeel G L' u') γ cγ γ • G.X γ) *
          bruhatProdList G L' (Function.update (bruhatUnpeel G L' u') γ cγ) = expMat Y
      rw [Function.update_self, show u' = expMat Y' from hu', hupd, hrec, ← hu']
      simp only [← mul_assoc, neg_smul, ← expAlg_eq_expMat,
        expAlg_mul_expAlg_neg hm _ hnil, one_mul]

/-- Exact exponential characterization of `unipSub G S` for any closed `S ⊆ G.posRoots`. -/
lemma exp_lieSub_eq_unipSub {S : Finset (Fin r → ℤ)} (hS : IsClosedPos G S)
    (g : Matrix.GeneralLinearGroup (Fin m) k) :
    g ∈ unipSub G S ↔ ∃ Y ∈ lieSub G S, (g : Matrix (Fin m) (Fin m) k) = expMat Y := by
  constructor
  · intro hg
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · rintro u ⟨α, hα, t, hu⟩
      exact ⟨t • G.X α, Submodule.smul_mem _ t (Submodule.subset_span ⟨α, hα, rfl⟩), hu⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨0, Submodule.zero_mem _, Subsingleton.elim _ _⟩
      · exact ⟨0, Submodule.zero_mem _, by simp [← expAlg_eq_expMat, expAlg_zero hm]⟩
    · rintro u₁ u₂ _ _ ⟨Y₁, hY₁, hu₁⟩ ⟨Y₂, hY₂, hu₂⟩
      obtain ⟨Y, hY, hprod⟩ := bch_expMat_mem_lieSub G hS hY₁ hY₂
      refine ⟨Y, hY, ?_⟩
      change (u₁ : Matrix (Fin m) (Fin m) k) * (u₂ : Matrix (Fin m) (Fin m) k) = expMat Y
      rw [hu₁, hu₂, hprod]
    · rintro u _ ⟨Y, hY, hu⟩
      refine ⟨-Y, Submodule.neg_mem _ hY, ?_⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Subsingleton.elim _ _
      · have hYm : Y ^ m = 0 := assocPos_pow_eq_zero G (lieSub_le_assocPos G hS.1 hY)
        have hmul : (u : Matrix (Fin m) (Fin m) k) * expMat (-Y) = 1 := by
          rw [hu, ← expAlg_eq_expMat, ← expAlg_eq_expMat, expAlg_mul_expAlg_neg hm Y hYm]
        have := congr_arg (fun A =>
          ((u⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) * A) hmul
        rw [← mul_assoc, gl_val_inv_mul u, one_mul, mul_one] at this
        exact this.symm
  · rintro ⟨Y, hY, hg⟩
    let L : List (Fin r → ℤ) := S.toList.mergeSort (fun a b => G.rootHeight a ≤ G.rootHeight b)
    have hperm : L.Perm S.toList := List.mergeSort_perm _ _
    have hnd : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList S)
    have hsort : List.Pairwise (fun a b => G.rootHeight a ≤ G.rootHeight b) L :=
      (List.pairwise_mergeSort
        (le := fun a b => decide (G.rootHeight a ≤ G.rootHeight b))
        (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
        (fun a b => by
          rcases le_total (G.rootHeight a) (G.rootHeight b) with h | h
          · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (decide_eq_true h))
          · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true h)))
        S.toList).imp (fun h => of_decide_eq_true h)
    have htoFin : L.toFinset = S := by
      ext α; simp only [List.mem_toFinset, hperm.mem_iff, Finset.mem_toList]
    have hclL : IsClosedPos G L.toFinset := htoFin ▸ hS
    have hprod := bruhatProdList_bruhatUnpeel G L hclL hnd hsort Y (htoFin.symm ▸ hY)
    set c := bruhatUnpeel G L (expMat Y)
    let g' : Matrix.GeneralLinearGroup (Fin m) k :=
      (L.map (fun γ => G.rootElem γ (c γ))).prod
    have hg'_mem : g' ∈ unipSub G S := by
      refine Subgroup.list_prod_mem _ fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨γ, hγ, rfl⟩ := hx
      have hγS : γ ∈ S := htoFin ▸ List.mem_toFinset.mpr hγ
      exact rootElem_mem_unipSub G (hS.1.trans G.posRoots_sub) hγS (c γ)
    have hg'_coe : (g' : Matrix (Fin m) (Fin m) k) = bruhatProdList G L c := by
      have hmap : ∀ (t : List (Fin r → ℤ)), (∀ γ ∈ t, γ ∈ G.roots) →
          ((t.map (fun γ => G.rootElem γ (c γ))).prod : Matrix (Fin m) (Fin m) k) =
            bruhatProdList G t c := by
        intro t; induction t with
        | nil => intro _; rfl
        | cons γ ts iht =>
          intro hts
          have hγ := hts γ List.mem_cons_self
          have hts' := fun δ hδ => hts δ (List.mem_cons_of_mem _ hδ)
          simp only [List.map_cons, List.prod_cons, bruhatProdList]
          change (G.rootElem γ (c γ) : Matrix (Fin m) (Fin m) k) *
              ((ts.map (fun δ => G.rootElem δ (c δ))).prod : Matrix (Fin m) (Fin m) k) = _
          rw [rootElem_coe G hγ, iht hts']; rfl
      exact hmap L (fun γ hγ => G.posRoots_sub (hS.1 (htoFin ▸ List.mem_toFinset.mpr hγ)))
    have hgeq : g = g' := Units.ext (hg.trans (hprod.symm.trans hg'_coe.symm))
    exact hgeq ▸ hg'_mem

/-- Maximum root height across `G.posRoots`. -/
noncomputable def maxHt : ℕ := G.posRoots.sup G.rootHeight

/-- Single height-`h` peeling step for factoring `U_{S₁ ∪ S₂} = U_{S₁} · U_{S₂}`. -/
noncomputable def factorStep (S₁ S₂ : Finset (Fin r → ℤ)) (h : ℕ)
    (P : Matrix (Fin m) (Fin m) k × Matrix (Fin m) (Fin m) k) :
    Matrix (Fin m) (Fin m) k × Matrix (Fin m) (Fin m) k :=
  let Y := logAlg k m P.2
  let A := ∑ α ∈ S₁.filter (fun α => G.rootHeight α = h), rootCoord G α Y • G.X α
  let B := ∑ α ∈ S₂.filter (fun α => G.rootHeight α = h), rootCoord G α Y • G.X α
  (P.1 * expMat A, expMat (-A) * P.2 * expMat (-B))

/-- Iterate `factorStep` from height `1` up to height `H`. -/
noncomputable def factorIter (S₁ S₂ : Finset (Fin r → ℤ)) :
    ℕ → Matrix (Fin m) (Fin m) k → Matrix (Fin m) (Fin m) k × Matrix (Fin m) (Fin m) k
  | 0, u => (1, u)
  | h + 1, u => factorStep G S₁ S₂ (h + 1) (factorIter S₁ S₂ h u)

/-- Explicit polynomial projection `U_{S₁ ∪ S₂} → U_{S₁}` along `U_{S₂}`. -/
noncomputable def factorUnip (S₁ S₂ : Finset (Fin r → ℤ)) (u : Matrix (Fin m) (Fin m) k) :
    Matrix (Fin m) (Fin m) k :=
  (factorIter G S₁ S₂ (maxHt G) u).1

lemma factorUnip_spec {S₁ S₂ : Finset (Fin r → ℤ)}
    (hS₁ : IsClosedPos G S₁) (hS₂ : IsClosedPos G S₂)
    (hS : IsClosedPos G (S₁ ∪ S₂)) (hdisj : Disjoint S₁ S₂)
    {u : Matrix.GeneralLinearGroup (Fin m) k} (hu : u ∈ unipSub G (S₁ ∪ S₂)) :
    ∃ u₁ ∈ unipSub G S₁, ∃ u₂ ∈ unipSub G S₂,
      (u₁ : Matrix (Fin m) (Fin m) k) = factorUnip G S₁ S₂ (u : Matrix (Fin m) (Fin m) k) ∧
      u = u₁ * u₂ := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, Subsingleton.elim _ _,
      Units.ext (Subsingleton.elim _ _)⟩
  · have hinv : ∀ h : ℕ,
        let P := factorIter G S₁ S₂ h (u : Matrix (Fin m) (Fin m) k)
        (∃ Y₁ ∈ lieSub G S₁, P.1 = expMat Y₁) ∧
        (∃ Y₂ ∈ lieSub G S₂, (u : Matrix (Fin m) (Fin m) k) = P.1 * P.2 * expMat Y₂) ∧
        (∃ Yr ∈ lieSub G (S₁ ∪ S₂), P.2 = expMat Yr ∧ Yr ∈ htIdeal G (h + 1)) := by
      intro h
      induction h with
      | zero =>
        obtain ⟨Y, hY, huY⟩ := (exp_lieSub_eq_unipSub G hS u).mp hu
        refine ⟨⟨0, Submodule.zero_mem _, by simp [factorIter, ← expAlg_eq_expMat, expAlg_zero hm]⟩,
          ⟨0, Submodule.zero_mem _, by simp [factorIter, ← expAlg_eq_expMat, expAlg_zero hm]⟩,
          ⟨Y, hY, huY, lieSub_le_htIdeal G hS.1 (fun α hα => rootHeight_pos G (hS.1 hα)) hY⟩⟩
      | succ h ih =>
        obtain ⟨⟨Y₁, hY₁, hP1⟩, ⟨Y₂, hY₂, hu_eq⟩, ⟨Yr, hYr, hP2, hYr_ht⟩⟩ := ih
        simp only [factorIter, factorStep]
        have hYrm : Yr ^ m = 0 := assocPos_pow_eq_zero G (lieSub_le_assocPos G hS.1 hYr)
        have hlogP2 : logAlg k m (factorIter G S₁ S₂ h (u : Matrix (Fin m) (Fin m) k)).2 = Yr := by
          rw [hP2, ← expAlg_eq_expMat, logAlg_expAlg hm Yr hYrm]
        set A := ∑ α ∈ S₁.filter (fun α => G.rootHeight α = h + 1), rootCoord G α Yr • G.X α
        set B := ∑ α ∈ S₂.filter (fun α => G.rootHeight α = h + 1), rootCoord G α Yr • G.X α
        have hA_lie : A ∈ lieSub G S₁ :=
          Submodule.sum_mem _ fun α hα =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, (Finset.mem_filter.mp hα).1, rfl⟩)
        have hB_lie : B ∈ lieSub G S₂ :=
          Submodule.sum_mem _ fun α hα =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, (Finset.mem_filter.mp hα).1, rfl⟩)
        have hA_ht : A ∈ htIdeal G (h + 1) :=
          Submodule.sum_mem _ fun α hα => by
            have hh := (Finset.mem_filter.mp hα).2
            rw [← hh]
            exact Submodule.smul_mem _ _ (X_mem_htIdeal G (hS₁.1 (Finset.mem_filter.mp hα).1))
        have hB_ht : B ∈ htIdeal G (h + 1) :=
          Submodule.sum_mem _ fun α hα => by
            have hh := (Finset.mem_filter.mp hα).2
            rw [← hh]
            exact Submodule.smul_mem _ _ (X_mem_htIdeal G (hS₂.1 (Finset.mem_filter.mp hα).1))
        have hAm : A ^ m = 0 := assocPos_pow_eq_zero G (lieSub_le_assocPos G hS₁.1 hA_lie)
        have hBm : B ^ m = 0 := assocPos_pow_eq_zero G (lieSub_le_assocPos G hS₂.1 hB_lie)
        obtain ⟨Y₁', hY₁', hprod1⟩ := bch_expMat_mem_lieSub G hS₁ hY₁ hA_lie
        obtain ⟨Y₂', hY₂', hprod2⟩ := bch_expMat_mem_lieSub G hS₂ hB_lie hY₂
        have hA_S : -A ∈ lieSub G (S₁ ∪ S₂) :=
          Submodule.neg_mem _ (Submodule.span_mono (Set.image_mono (by
            intro x hx; exact Finset.mem_coe.mpr (Finset.mem_union_left S₂ hx))) hA_lie)
        have hB_S : -B ∈ lieSub G (S₁ ∪ S₂) :=
          Submodule.neg_mem _ (Submodule.span_mono (Set.image_mono (by
            intro x hx; exact Finset.mem_coe.mpr (Finset.mem_union_right S₁ hx))) hB_lie)
        obtain ⟨Ymid, hYmid, hprod_mid⟩ := bch_expMat_mem_lieSub G hS hA_S hYr
        obtain ⟨Yr', hYr', hprod_r⟩ := bch_expMat_mem_lieSub G hS hYmid hB_S
        have hYr'_eq : expMat (-A) * expMat Yr * expMat (-B) = expMat Yr' := by
          rw [hprod_mid, hprod_r]
        have hYr'_ht : Yr' ∈ htIdeal G (h + 1 + 1) := by
          have h1 := logAlg_expMat_mul_sub_mem_htIdeal G (by omega : 1 ≤ h + 1)
            (Submodule.neg_mem _ hA_ht) hYr_ht
          have hYmidm : Ymid ^ m = 0 := assocPos_pow_eq_zero G (lieSub_le_assocPos G hS.1 hYmid)
          rw [hprod_mid, ← expAlg_eq_expMat, logAlg_expAlg hm Ymid hYmidm] at h1
          have hYmid_ht : Ymid ∈ htIdeal G (h + 1) := by
            have := Submodule.add_mem (htIdeal G (h + 1))
              (htIdeal_mono G (by omega : h + 1 ≤ h + 1 + 1) h1)
              (Submodule.add_mem (htIdeal G (h + 1)) (Submodule.neg_mem _ hA_ht) hYr_ht)
            simpa [sub_add_cancel] using this
          have h2 := logAlg_expMat_mul_sub_mem_htIdeal G (by omega : 1 ≤ h + 1)
            hYmid_ht (Submodule.neg_mem _ hB_ht)
          have hYr'm : Yr' ^ m = 0 := assocPos_pow_eq_zero G (lieSub_le_assocPos G hS.1 hYr')
          rw [hprod_r, ← expAlg_eq_expMat, logAlg_expAlg hm Yr' hYr'm] at h2
          have hdiff : Yr' - (Yr - A - B) ∈ htIdeal G (h + 1 + 1) := by
            have := Submodule.add_mem (htIdeal G (h + 1 + 1)) h2 h1
            have hrew : Yr' - (Ymid + -B) + (Ymid - (-A + Yr)) = Yr' - (Yr - A - B) := by abel
            rwa [hrew] at this
          have hrem : Yr - A - B ∈ htIdeal G (h + 1 + 1) := by
            have hsumYr := lieSub_eq_sum_coord G (hS.1.trans G.posRoots_sub) hYr
            have hYr_pos : Yr ∈ lieSub G G.posRoots :=
              Submodule.span_mono (Set.image_mono (by exact_mod_cast hS.1)) hYr
            have hYr_low : ∀ α ∈ S₁ ∪ S₂, G.rootHeight α ≤ h → rootCoord G α Yr = 0 :=
              fun α hα hle => rootCoord_eq_zero_of_mem_htIdeal G hYr_pos hYr_ht (hS.1 hα) hle
            have hAB : A + B = ∑ α ∈ (S₁ ∪ S₂).filter (fun α => G.rootHeight α = h + 1),
                rootCoord G α Yr • G.X α := by
              rw [Finset.filter_union, Finset.sum_union
                (Finset.disjoint_filter_filter hdisj)]
            have hYr_sub : Yr - A - B =
                ∑ α ∈ (S₁ ∪ S₂).filter (fun α => h + 2 ≤ G.rootHeight α),
                  rootCoord G α Yr • G.X α := by
              rw [sub_sub, hAB]
              conv_lhs => arg 1; rw [hsumYr]
              have hpart : ∑ α ∈ S₁ ∪ S₂, rootCoord G α Yr • G.X α =
                  ∑ α ∈ (S₁ ∪ S₂).filter (fun α => G.rootHeight α = h + 1),
                    rootCoord G α Yr • G.X α +
                  ∑ α ∈ (S₁ ∪ S₂).filter (fun α => h + 2 ≤ G.rootHeight α),
                    rootCoord G α Yr • G.X α := by
                have hsplit1 := (Finset.sum_filter_add_sum_filter_not (S₁ ∪ S₂)
                  (fun α => G.rootHeight α = h + 1) (fun α => rootCoord G α Yr • G.X α)).symm
                rw [hsplit1]
                congr 1
                refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
                · intro α hα hnot
                  have := (Finset.mem_filter.mp hα)
                  by_cases hge : h + 2 ≤ G.rootHeight α
                  · exact absurd (Finset.mem_filter.mpr ⟨this.1, hge⟩) hnot
                  · rw [hYr_low α this.1 (by omega), zero_smul]
                · intro α hα hnot
                  exfalso; apply hnot
                  have := Finset.mem_filter.mp hα
                  exact Finset.mem_filter.mpr ⟨this.1, by omega⟩
                · intro _ _ _; rfl
              rw [hpart, add_sub_cancel_left]
            rw [hYr_sub]
            refine Submodule.sum_mem _ fun α hα => ?_
            have hf := Finset.mem_filter.mp hα
            exact Submodule.smul_mem _ _
              (htIdeal_mono G hf.2 (X_mem_htIdeal G (hS.1 hf.1)))
          have := Submodule.add_mem (htIdeal G (h + 1 + 1)) hdiff hrem
          simpa [sub_add_cancel] using this
        refine ⟨⟨Y₁', hY₁', by rw [hlogP2, hP1, hprod1]⟩,
          ⟨Y₂', hY₂', ?_⟩,
          ⟨Yr', hYr', by rw [hlogP2, hP2, hYr'_eq], hYr'_ht⟩⟩
        rw [hlogP2, hP1, hP2, ← hprod2, hu_eq, hP1, hP2]
        calc expMat Y₁ * expMat Yr * expMat Y₂
            = (expMat Y₁ * expMat A) * (expMat (-A) * expMat Yr * expMat (-B)) *
                (expMat B * expMat Y₂) := by
              have hAinv : expMat A * expMat (-A) = 1 := by
                rw [← expAlg_eq_expMat, ← expAlg_eq_expMat, expAlg_mul_expAlg_neg hm A hAm]
              have hBinv : expMat (-B) * expMat B = 1 := by
                rw [← expAlg_eq_expMat, ← expAlg_eq_expMat, expAlg_neg_mul_expAlg hm B hBm]
              calc expMat Y₁ * expMat Yr * expMat Y₂
                  = expMat Y₁ * (expMat A * expMat (-A)) * expMat Yr *
                      (expMat (-B) * expMat B) * expMat Y₂ := by rw [hAinv, hBinv]; simp
                _ = (expMat Y₁ * expMat A) * (expMat (-A) * expMat Yr * expMat (-B)) *
                      (expMat B * expMat Y₂) := by simp only [mul_assoc]
          _ = expMat Y₁ * expMat A * (expMat (-A) * expMat Yr * expMat (-B)) *
                (expMat B * expMat Y₂) := by simp only [mul_assoc]
    obtain ⟨⟨Y₁, hY₁, hP1⟩, ⟨Y₂, hY₂, hu_eq⟩, ⟨Yr, hYr, hP2, hYr_ht⟩⟩ := hinv (maxHt G)
    have hYr0 : Yr = 0 := by
      have hYr_pos : Yr ∈ lieSub G G.posRoots :=
        Submodule.span_mono (Set.image_mono (by exact_mod_cast hS.1)) hYr
      rw [lieSub_eq_sum_coord G (hS.1.trans G.posRoots_sub) hYr]
      refine Finset.sum_eq_zero fun α hα => ?_
      have hle : G.rootHeight α ≤ maxHt G := Finset.le_sup (f := G.rootHeight) (hS.1 hα)
      rw [rootCoord_eq_zero_of_mem_htIdeal G hYr_pos hYr_ht (hS.1 hα) hle, zero_smul]
    have hP2_one : (factorIter G S₁ S₂ (maxHt G) (u : Matrix (Fin m) (Fin m) k)).2 = 1 := by
      rw [hP2, hYr0, ← expAlg_eq_expMat, expAlg_zero hm]
    have hY₁m : Y₁ ^ m = 0 := assocPos_pow_eq_zero G (lieSub_le_assocPos G hS₁.1 hY₁)
    have hY₂m : Y₂ ^ m = 0 := assocPos_pow_eq_zero G (lieSub_le_assocPos G hS₂.1 hY₂)
    let u₁ : Matrix.GeneralLinearGroup (Fin m) k :=
      ⟨expMat Y₁, expMat (-Y₁),
        by rw [← expAlg_eq_expMat, ← expAlg_eq_expMat, expAlg_mul_expAlg_neg hm Y₁ hY₁m],
        by rw [← expAlg_eq_expMat, ← expAlg_eq_expMat, expAlg_neg_mul_expAlg hm Y₁ hY₁m]⟩
    let u₂ : Matrix.GeneralLinearGroup (Fin m) k :=
      ⟨expMat Y₂, expMat (-Y₂),
        by rw [← expAlg_eq_expMat, ← expAlg_eq_expMat, expAlg_mul_expAlg_neg hm Y₂ hY₂m],
        by rw [← expAlg_eq_expMat, ← expAlg_eq_expMat, expAlg_neg_mul_expAlg hm Y₂ hY₂m]⟩
    refine ⟨u₁, (exp_lieSub_eq_unipSub G hS₁ u₁).mpr ⟨Y₁, hY₁, rfl⟩,
      u₂, (exp_lieSub_eq_unipSub G hS₂ u₂).mpr ⟨Y₂, hY₂, rfl⟩,
      hP1.symm, Units.ext ?_⟩
    rw [hu_eq, hP1, hP2_one, mul_one]; rfl

end UnipotentSubgroups

/-! ## Module 3B: Polynomial Map Mini-Library -/

section PolyMaps

variable {k : Type*} [Field k]

/-- A matrix-valued map `(I → k) → M_m(k)` is polynomial if every matrix entry is a polynomial. -/
def IsPolyMat {m : ℕ} {I : Type*} (f : (I → k) → Matrix (Fin m) (Fin m) k) : Prop :=
  ∀ i j : Fin m, ∃ p : MvPolynomial I k, ∀ x : I → k, f x i j = MvPolynomial.eval x p

lemma isPolyMat_const {m : ℕ} {I : Type*} (A : Matrix (Fin m) (Fin m) k) :
    IsPolyMat (fun _ : I → k => A) :=
  fun i j => ⟨MvPolynomial.C (A i j), fun _ => by simp⟩

lemma isPolyMat_add {m : ℕ} {I : Type*} {f g : (I → k) → Matrix (Fin m) (Fin m) k}
    (hf : IsPolyMat f) (hg : IsPolyMat g) : IsPolyMat (fun x => f x + g x) := by
  intro i j
  obtain ⟨pf, hpf⟩ := hf i j
  obtain ⟨pg, hpg⟩ := hg i j
  exact ⟨pf + pg, fun x => by simp [hpf x, hpg x]⟩

lemma isPolyMat_sub {m : ℕ} {I : Type*} {f g : (I → k) → Matrix (Fin m) (Fin m) k}
    (hf : IsPolyMat f) (hg : IsPolyMat g) : IsPolyMat (fun x => f x - g x) := by
  intro i j
  obtain ⟨pf, hpf⟩ := hf i j
  obtain ⟨pg, hpg⟩ := hg i j
  exact ⟨pf - pg, fun x => by simp [hpf x, hpg x]⟩

lemma isPolyMat_neg {m : ℕ} {I : Type*} {f : (I → k) → Matrix (Fin m) (Fin m) k}
    (hf : IsPolyMat f) : IsPolyMat (fun x => -f x) := by
  intro i j
  obtain ⟨pf, hpf⟩ := hf i j
  exact ⟨-pf, fun x => by simp [hpf x]⟩

lemma isPolyMat_smul {m : ℕ} {I : Type*} {c : (I → k) → k}
    {f : (I → k) → Matrix (Fin m) (Fin m) k}
    (hc : ∃ p : MvPolynomial I k, ∀ x, c x = MvPolynomial.eval x p) (hf : IsPolyMat f) :
    IsPolyMat (fun x => c x • f x) := by
  intro i j
  obtain ⟨pc, hpc⟩ := hc
  obtain ⟨pf, hpf⟩ := hf i j
  exact ⟨pc * pf, fun x => by simp [hpc x, hpf x]⟩

lemma isPolyMat_mul {m : ℕ} {I : Type*} {f g : (I → k) → Matrix (Fin m) (Fin m) k}
    (hf : IsPolyMat f) (hg : IsPolyMat g) : IsPolyMat (fun x => f x * g x) := by
  intro i j
  choose pf hpf using hf
  choose pg hpg using hg
  refine ⟨∑ t : Fin m, pf i t * pg t j, fun x => ?_⟩
  simp [Matrix.mul_apply, map_sum, hpf, hpg]

lemma isPolyMat_pow {m : ℕ} {I : Type*} {f : (I → k) → Matrix (Fin m) (Fin m) k}
    (hf : IsPolyMat f) (n : ℕ) : IsPolyMat (fun x => (f x) ^ n) := by
  induction n with
  | zero => simpa using isPolyMat_const (I := I) (1 : Matrix (Fin m) (Fin m) k)
  | succ n ih => simpa [pow_succ] using isPolyMat_mul ih hf

lemma isPolyMat_sum {m : ℕ} {I ι : Type*} (t : Finset ι)
    (f : ι → (I → k) → Matrix (Fin m) (Fin m) k) (hf : ∀ a ∈ t, IsPolyMat (f a)) :
    IsPolyMat (fun x => ∑ a ∈ t, f a x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isPolyMat_const (I := I) (0 : Matrix (Fin m) (Fin m) k)
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    simpa [Finset.sum_insert ha] using isPolyMat_add h1 h2

lemma isPolyMat_expMat {m : ℕ} {I : Type*} {f : (I → k) → Matrix (Fin m) (Fin m) k}
    (hf : IsPolyMat f) : IsPolyMat (fun x => expMat (f x)) := by
  refine isPolyMat_sum (Finset.range m) _ fun r _ => ?_
  exact isPolyMat_smul ⟨MvPolynomial.C ((r.factorial : k)⁻¹), fun _ => by simp⟩
    (isPolyMat_pow hf r)

lemma isPolyMat_logAlg {m : ℕ} {I : Type*} {f : (I → k) → Matrix (Fin m) (Fin m) k}
    (hf : IsPolyMat f) : IsPolyMat (fun x => logAlg k m (f x)) := by
  refine isPolyMat_sum (Finset.range m) _ fun r _ => ?_
  exact isPolyMat_smul
    ⟨MvPolynomial.C (if r = 0 then (0 : k) else (-1 : k) ^ (r - 1) * (r : k)⁻¹),
      fun _ => by simp⟩
    (isPolyMat_pow (isPolyMat_sub hf (isPolyMat_const 1)) r)

lemma isPolyScalar_of_linear {m : ℕ} {I : Type*} (φ : Matrix (Fin m) (Fin m) k →ₗ[k] k)
    {f : (I → k) → Matrix (Fin m) (Fin m) k} (hf : IsPolyMat f) :
    ∃ p : MvPolynomial I k, ∀ x : I → k, φ (f x) = MvPolynomial.eval x p := by
  choose pf hpf using hf
  refine ⟨∑ i : Fin m, ∑ j : Fin m,
    MvPolynomial.C (φ (Matrix.single i j (1 : k))) * pf i j, fun x => ?_⟩
  have hdec : f x = ∑ i : Fin m, ∑ j : Fin m, (f x i j) • Matrix.single i j (1 : k) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  conv_lhs => rw [hdec]
  simp only [map_sum, map_smul, smul_eq_mul, map_mul, MvPolynomial.eval_C, hpf]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma isPolyMat_factorIter {k : Type} [Field k] [CharZero k] {m r s : ℕ}
    (G : SplitReductiveGroup k m r s) (S₁ S₂ : Finset (Fin r → ℤ)) (H : ℕ)
    {I : Type*} {f : (I → k) → Matrix (Fin m) (Fin m) k} (hf : IsPolyMat f) :
    IsPolyMat (fun x => (factorIter G S₁ S₂ H (f x)).1) ∧
    IsPolyMat (fun x => (factorIter G S₁ S₂ H (f x)).2) := by
  induction H with
  | zero => exact ⟨isPolyMat_const 1, hf⟩
  | succ h ih =>
    have hlog := isPolyMat_logAlg ih.2
    have hA : IsPolyMat (fun x =>
        ∑ α ∈ S₁.filter (fun α => G.rootHeight α = h + 1),
          rootCoord G α (logAlg k m (factorIter G S₁ S₂ h (f x)).2) • G.X α) :=
      isPolyMat_sum _ _ fun α _ =>
        isPolyMat_smul (isPolyScalar_of_linear (rootCoord G α) hlog) (isPolyMat_const _)
    have hB : IsPolyMat (fun x =>
        ∑ α ∈ S₂.filter (fun α => G.rootHeight α = h + 1),
          rootCoord G α (logAlg k m (factorIter G S₁ S₂ h (f x)).2) • G.X α) :=
      isPolyMat_sum _ _ fun α _ =>
        isPolyMat_smul (isPolyScalar_of_linear (rootCoord G α) hlog) (isPolyMat_const _)
    exact ⟨isPolyMat_mul ih.1 (isPolyMat_expMat hA),
      isPolyMat_mul (isPolyMat_mul (isPolyMat_expMat (isPolyMat_neg hA)) ih.2)
        (isPolyMat_expMat (isPolyMat_neg hB))⟩

lemma isPolyMap_bruhatUnpeel {k : Type} [Field k] [CharZero k] {m r s : ℕ}
    (G : SplitReductiveGroup k m r s) (L : List (Fin r → ℤ))
    {I J : Type*} (emb : J → Fin r → ℤ)
    {f : (I → k) → Matrix (Fin m) (Fin m) k} (hf : IsPolyMat f) :
    IsPolyMap (fun x j => bruhatUnpeel G L (f x) (emb j)) := by
  induction L generalizing f with
  | nil => intro j; exact ⟨0, fun _ => by simp [bruhatUnpeel]⟩
  | cons γ L' ih =>
    intro j
    have hcγ := isPolyScalar_of_linear (rootCoord G γ) (isPolyMat_logAlg hf)
    have hu' : IsPolyMat (fun x => expMat ((-(rootCoord G γ (logAlg k m (f x)))) • G.X γ) * f x) :=
      isPolyMat_mul
        (isPolyMat_expMat (isPolyMat_smul (by
          obtain ⟨p, hp⟩ := hcγ; exact ⟨-p, fun x => by simp [hp x]⟩) (isPolyMat_const _))) hf
    by_cases h : emb j = γ
    · obtain ⟨p, hp⟩ := hcγ
      exact ⟨p, fun x => by simp [bruhatUnpeel, h, hp x]⟩
    · obtain ⟨p, hp⟩ := ih hu' j
      exact ⟨p, fun x => by dsimp only [bruhatUnpeel]; rw [Function.update_of_ne h]; exact hp x⟩

end PolyMaps

/-! ## Module 4: Schubert Cell Stabilizer Characterization and Algebraic Linearization -/

section SchubertLinearization

variable {k : Type} [Field k] [CharZero k] {m r s : ℕ} (G : SplitReductiveGroup k m r s)

lemma mem_cellRoots {I : Finset (Fin s)} {w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)} {γ : Fin r → ℤ} :
    γ ∈ G.cellRoots I w ↔ γ ∈ G.posRoots ∧ w.symm γ ∈ G.oppRadRoots I := by
  simp only [SplitReductiveGroup.cellRoots, Finset.mem_filter]

lemma cellRoots_subset_posRoots (I : Finset (Fin s)) (w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) :
    G.cellRoots I w ⊆ G.posRoots :=
  fun _ h => ((mem_cellRoots G).mp h).1

lemma isClosedPos_posRoots : IsClosedPos G G.posRoots :=
  ⟨Finset.Subset.refl _, fun _ hα _ hβ hsum => posRoots_add_mem G hα hβ hsum⟩

lemma isClosedPos_cellRoots (I : Finset (Fin s)) {n_w : Matrix.GeneralLinearGroup (Fin m) k}
    (hnw : n_w ∈ G.weylNormalizer) {w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)}
    (hw : HasWeylAction G.torus n_w w) :
    IsClosedPos G (G.cellRoots I w) := by
  obtain ⟨f, hf⟩ := exists_sep_functional G I
  have ⟨_, _, hlt⟩ := sep_functional_pos_iff G hf
  have hwinv : ∀ α ∈ G.roots, w.symm α ∈ G.roots :=
    (weylNormalizer_conj_X G (Subgroup.inv_mem _ hnw) (hasWeylAction_inv G hw)).1
  refine ⟨cellRoots_subset_posRoots G I w, fun α hα β hβ hsum => ?_⟩
  rw [mem_cellRoots G] at hα hβ ⊢
  refine ⟨posRoots_add_mem G hα.1 hβ.1 hsum, ?_⟩
  rw [← hlt _ (hwinv _ hsum), map_add, toReal_add, map_add]
  have h1 := (hlt _ (hwinv _ (G.posRoots_sub hα.1))).mpr hα.2
  have h2 := (hlt _ (hwinv _ (G.posRoots_sub hβ.1))).mpr hβ.2
  linarith

lemma isClosedPos_complCellRoots (I : Finset (Fin s)) {n_w : Matrix.GeneralLinearGroup (Fin m) k}
    (hnw : n_w ∈ G.weylNormalizer) {w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)}
    (hw : HasWeylAction G.torus n_w w) :
    IsClosedPos G (G.posRoots \ G.cellRoots I w) := by
  obtain ⟨f, hf⟩ := exists_sep_functional G I
  have ⟨_, _, hlt⟩ := sep_functional_pos_iff G hf
  have hwinv : ∀ α ∈ G.roots, w.symm α ∈ G.roots :=
    (weylNormalizer_conj_X G (Subgroup.inv_mem _ hnw) (hasWeylAction_inv G hw)).1
  refine ⟨Finset.sdiff_subset, fun α hα β hβ hsum => ?_⟩
  simp only [Finset.mem_sdiff, SplitReductiveGroup.cellRoots, Finset.mem_filter] at hα hβ ⊢
  have hp := posRoots_add_mem G hα.1 hβ.1 hsum
  refine ⟨hp, fun hbad => ?_⟩
  have h1 : 0 ≤ f (toReal (w.symm α)) := by
    by_contra hneg; push Not at hneg
    exact hα.2 ⟨hα.1, (hlt _ (hwinv _ (G.posRoots_sub hα.1))).mp hneg⟩
  have h2 : 0 ≤ f (toReal (w.symm β)) := by
    by_contra hneg; push Not at hneg
    exact hβ.2 ⟨hβ.1, (hlt _ (hwinv _ (G.posRoots_sub hβ.1))).mp hneg⟩
  have h3 := (hlt _ (hwinv _ hsum)).mpr hbad.2
  rw [map_add, toReal_add, map_add] at h3
  linarith

lemma leviRoots_empty : G.leviRoots ∅ = ∅ := by
  ext α
  simp only [mem_leviRoots_iff G, Finset.notMem_empty, iff_false, not_and, not_exists]
  intro hα c hc0 hsum
  have : α = 0 := by simp [hsum, hc0]
  exact G.zero_not_mem_roots (this ▸ hα)

lemma radRoots_empty : G.radRoots ∅ = G.posRoots := by
  simp [SplitReductiveGroup.radRoots, leviRoots_empty G]

lemma levi_empty_eq_torus :
    G.levi ∅ = Subgroup.closure (Set.range G.torus) := by
  simp [SplitReductiveGroup.levi, leviRoots_empty G]

lemma torus_normalizes_unipSub {S : Finset (Fin r → ℤ)} (hS : S ⊆ G.roots)
    (x : Fin r → kˣ) {u : Matrix.GeneralLinearGroup (Fin m) k} (hu : u ∈ unipSub G S) :
    G.torus x * u * (G.torus x)⁻¹ ∈ unipSub G S := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
  · rintro g ⟨α, hα, t, hg⟩
    refine Subgroup.subset_closure ⟨α, hα, evalChar α x * t, ?_⟩
    have h1 : ((G.torus x * g * (G.torus x)⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) :
        Matrix (Fin m) (Fin m) k) =
        (G.torus x : Matrix (Fin m) (Fin m) k) * (g : Matrix (Fin m) (Fin m) k) *
          ((G.torus x : Matrix (Fin m) (Fin m) k))⁻¹ := by
      rw [gl_coe_inv]; rfl
    rw [h1, hg, expMat_conj, Matrix.mul_smul, Matrix.smul_mul, G.X_torus_conj α (hS hα) x,
      smul_smul, mul_comm]
  · simp
  · intro g₁ g₂ _ _ ih₁ ih₂
    have : G.torus x * (g₁ * g₂) * (G.torus x)⁻¹ =
        (G.torus x * g₁ * (G.torus x)⁻¹) * (G.torus x * g₂ * (G.torus x)⁻¹) := by group
    rw [this]; exact Subgroup.mul_mem _ ih₁ ih₂
  · intro g _ ih
    have : G.torus x * g⁻¹ * (G.torus x)⁻¹ = (G.torus x * g * (G.torus x)⁻¹)⁻¹ := by group
    rw [this]; exact Subgroup.inv_mem _ ih

lemma borel_eq_unip_mul_torus {b : Matrix.GeneralLinearGroup (Fin m) k} (hb : b ∈ G.borel) :
    ∃ u ∈ unipSub G G.posRoots, ∃ x : Fin r → kˣ, b = u * G.torus x := by
  have hB : G.borel = Subgroup.closure (Set.range G.torus) ⊔ unipSub G G.posRoots := by
    simp [SplitReductiveGroup.borel, SplitReductiveGroup.parabolic, levi_empty_eq_torus G,
      SplitReductiveGroup.radSubgroup, radRoots_empty G, unipSub]
  rw [hB, Subgroup.sup_eq_closure] at hb
  have hT_range : ∀ g ∈ Subgroup.closure (Set.range G.torus), ∃ x : Fin r → kˣ, g = G.torus x := by
    intro g hg
    refine Subgroup.closure_induction ?_ ⟨1, by simp⟩ ?_ ?_ hg
    · rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩
    · rintro _ _ _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩; exact ⟨x₁ * x₂, by simp⟩
    · rintro _ _ ⟨x, rfl⟩; exact ⟨x⁻¹, by simp⟩
  refine Subgroup.closure_induction ?_ ⟨1, Subgroup.one_mem _, 1, by simp⟩ ?_ ?_ hb
  · rintro g (hgT | hgU)
    · obtain ⟨x, rfl⟩ := hT_range g hgT
      exact ⟨1, Subgroup.one_mem _, x, by simp⟩
    · exact ⟨g, hgU, 1, by simp⟩
  · rintro _ _ _ _ ⟨u₁, hu₁, x₁, rfl⟩ ⟨u₂, hu₂, x₂, rfl⟩
    refine ⟨u₁ * (G.torus x₁ * u₂ * (G.torus x₁)⁻¹),
      Subgroup.mul_mem _ hu₁ (torus_normalizes_unipSub G G.posRoots_sub x₁ hu₂),
      x₁ * x₂, ?_⟩
    rw [map_mul]; group
  · rintro _ _ ⟨u, hu, x, rfl⟩
    refine ⟨G.torus x⁻¹ * u⁻¹ * (G.torus x⁻¹)⁻¹,
      torus_normalizes_unipSub G G.posRoots_sub x⁻¹ (Subgroup.inv_mem _ hu),
      x⁻¹, ?_⟩
    rw [map_inv]; group

lemma cellUnip_conj_mem_oppRad (I : Finset (Fin s)) {n_w : Matrix.GeneralLinearGroup (Fin m) k}
    (hnw : n_w ∈ G.weylNormalizer) {w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)}
    (hw : HasWeylAction G.torus n_w w)
    {u : Matrix.GeneralLinearGroup (Fin m) k} (hu : u ∈ unipSub G (G.cellRoots I w)) :
    n_w⁻¹ * u * n_w ∈ G.oppRadSubgroup I := by
  have hconj := (weylNormalizer_conj_X G (Subgroup.inv_mem _ hnw) (hasWeylAction_inv G hw)).2
  refine Subgroup.closure_induction ?_ (by simp) ?_ ?_ hu
  · rintro g ⟨γ, hγ, t, hg⟩
    have hγf := (mem_cellRoots G).mp hγ
    obtain ⟨c, hc⟩ := hconj γ (G.posRoots_sub hγf.1)
    refine Subgroup.subset_closure ⟨w.symm γ, hγf.2, (c : k) * t, ?_⟩
    have h1 : ((n_w⁻¹ * g * n_w : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) =
        ((n_w⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
          (g : Matrix (Fin m) (Fin m) k) *
          (((n_w⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k))⁻¹ := by
      rw [gl_coe_inv n_w⁻¹, inv_inv]; rfl
    rw [h1, hg, expMat_conj, Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul, mul_comm]; rfl
  · intro g₁ g₂ _ _ ih₁ ih₂
    have : n_w⁻¹ * (g₁ * g₂) * n_w = (n_w⁻¹ * g₁ * n_w) * (n_w⁻¹ * g₂ * n_w) := by group
    rw [this]; exact Subgroup.mul_mem _ ih₁ ih₂
  · intro g _ ih
    have : n_w⁻¹ * g⁻¹ * n_w = (n_w⁻¹ * g * n_w)⁻¹ := by group
    rw [this]; exact Subgroup.inv_mem _ ih

lemma complCellUnip_conj_mem_parabolic (I : Finset (Fin s))
    {n_w : Matrix.GeneralLinearGroup (Fin m) k} (hnw : n_w ∈ G.weylNormalizer)
    {w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)} (hw : HasWeylAction G.torus n_w w)
    {u : Matrix.GeneralLinearGroup (Fin m) k}
    (hu : u ∈ unipSub G (G.posRoots \ G.cellRoots I w)) :
    n_w⁻¹ * u * n_w ∈ G.parabolic I := by
  have ⟨hwinv, hconj⟩ := weylNormalizer_conj_X G (Subgroup.inv_mem _ hnw) (hasWeylAction_inv G hw)
  obtain ⟨f, hf⟩ := exists_sep_functional G I
  have ⟨hz, hgt, hlt⟩ := sep_functional_pos_iff G hf
  refine Subgroup.closure_induction ?_ (by simp) ?_ ?_ hu
  · rintro g ⟨γ, hγ, t, hg⟩
    have hγs := Finset.mem_sdiff.mp hγ
    have hγr : γ ∈ G.roots := G.posRoots_sub hγs.1
    have hwγr : w.symm γ ∈ G.roots := hwinv γ hγr
    obtain ⟨c, hc⟩ := hconj γ hγr
    have hcoe : ((n_w⁻¹ * g * n_w : Matrix.GeneralLinearGroup (Fin m) k) :
        Matrix (Fin m) (Fin m) k) = expMat (((c : k) * t) • G.X (w.symm γ)) := by
      have h1 : ((n_w⁻¹ * g * n_w : Matrix.GeneralLinearGroup (Fin m) k) :
          Matrix (Fin m) (Fin m) k) =
          ((n_w⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
            (g : Matrix (Fin m) (Fin m) k) *
            (((n_w⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k))⁻¹ := by
        rw [gl_coe_inv n_w⁻¹, inv_inv]; rfl
      rw [h1, hg, expMat_conj, Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul, mul_comm]; rfl
    have hnonneg : 0 ≤ f (toReal (w.symm γ)) := by
      by_contra hneg; push Not at hneg
      exact hγs.2 ((mem_cellRoots G).mpr ⟨hγs.1, (hlt _ hwγr).mp hneg⟩)
    rcases eq_or_lt_of_le hnonneg with h0 | hpos
    · exact Subgroup.mem_sup_left (Subgroup.subset_closure
        (Or.inr ⟨w.symm γ, (hz _ hwγr).mp h0.symm, (c : k) * t, hcoe⟩))
    · exact Subgroup.mem_sup_right (Subgroup.subset_closure
        ⟨w.symm γ, (hgt _ hwγr).mp hpos, (c : k) * t, hcoe⟩)
  · intro g₁ g₂ _ _ ih₁ ih₂
    have : n_w⁻¹ * (g₁ * g₂) * n_w = (n_w⁻¹ * g₁ * n_w) * (n_w⁻¹ * g₂ * n_w) := by group
    rw [this]; exact Subgroup.mul_mem _ ih₁ ih₂
  · intro g _ ih
    have : n_w⁻¹ * g⁻¹ * n_w = (n_w⁻¹ * g * n_w)⁻¹ := by group
    rw [this]; exact Subgroup.inv_mem _ ih

lemma cellUnip_coset_inj (I : Finset (Fin s)) (hBr : G.HasStandardBruhat)
    {n_w : Matrix.GeneralLinearGroup (Fin m) k} (hnw : n_w ∈ G.weylNormalizer)
    {w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)} (hw : HasWeylAction G.torus n_w w)
    {u₁ u₂ : Matrix.GeneralLinearGroup (Fin m) k}
    (hu₁ : u₁ ∈ unipSub G (G.cellRoots I w)) (hu₂ : u₂ ∈ unipSub G (G.cellRoots I w))
    (heq : (↑(u₁ * n_w) : Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) = ↑(u₂ * n_w)) :
    u₁ = u₂ := by
  rw [QuotientGroup.eq] at heq
  have hP : n_w⁻¹ * (u₁⁻¹ * u₂) * n_w ∈ G.parabolic I := by
    have : (u₁ * n_w)⁻¹ * (u₂ * n_w) = n_w⁻¹ * (u₁⁻¹ * u₂) * n_w := by group
    rwa [← this]
  have hO : n_w⁻¹ * (u₁⁻¹ * u₂) * n_w ∈ G.oppRadSubgroup I :=
    cellUnip_conj_mem_oppRad G I hnw hw (Subgroup.mul_mem _ (Subgroup.inv_mem _ hu₁) hu₂)
  have hmem : n_w⁻¹ * (u₁⁻¹ * u₂) * n_w ∈ G.oppRadSubgroup I ⊓ G.parabolic I := ⟨hO, hP⟩
  rw [hBr.1 I, Subgroup.mem_bot] at hmem
  have h1 : u₁⁻¹ * u₂ = 1 := by
    have := congr_arg (fun g => n_w * g * n_w⁻¹) hmem
    simpa [mul_assoc] using this
  exact inv_mul_eq_one.mp h1

lemma cellUnip_mem_schubertCell (I : Finset (Fin s))
    {n_w : Matrix.GeneralLinearGroup (Fin m) k} {w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)}
    {u : Matrix.GeneralLinearGroup (Fin m) k} (hu : u ∈ unipSub G (G.cellRoots I w)) :
    (↑(u * n_w) : Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) ∈ G.schubertCell I n_w := by
  refine ⟨u, ?_, rfl⟩
  have hle : unipSub G (G.cellRoots I w) ≤ G.radSubgroup ∅ := by
    refine Subgroup.closure_mono ?_
    rintro g ⟨γ, hγ, t, hg⟩
    exact ⟨γ, by rw [radRoots_empty G]; exact ((mem_cellRoots G).mp hγ).1, t, hg⟩
  exact Subgroup.mem_sup_right (hle hu)

lemma schubertCell_eq_cellUnip (I : Finset (Fin s))
    {n_w : Matrix.GeneralLinearGroup (Fin m) k} (hnw : n_w ∈ G.weylNormalizer)
    {w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)} (hw : HasWeylAction G.torus n_w w)
    {q : Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I}
    (hq : q ∈ G.schubertCell I n_w) :
    ∃ u ∈ unipSub G (G.cellRoots I w), q = ↑(u * n_w) := by
  obtain ⟨b, hb, rfl⟩ := hq
  obtain ⟨u, hu, x, rfl⟩ := borel_eq_unip_mul_torus G hb
  have hS1 := isClosedPos_cellRoots G I hnw hw
  have hS2 := isClosedPos_complCellRoots G I hnw hw
  have hunion : G.cellRoots I w ∪ (G.posRoots \ G.cellRoots I w) = G.posRoots :=
    Finset.union_sdiff_of_subset (cellRoots_subset_posRoots G I w)
  have hu' : u ∈ unipSub G (G.cellRoots I w ∪ (G.posRoots \ G.cellRoots I w)) :=
    hunion.symm ▸ hu
  obtain ⟨u₁, hu₁, u₂, hu₂, _, rfl⟩ := factorUnip_spec G hS1 hS2
    (hunion.symm ▸ isClosedPos_posRoots G) disjoint_sdiff_self_right hu'
  refine ⟨u₁, hu₁, ?_⟩
  rw [QuotientGroup.eq]
  have hrew : (u₁ * u₂ * G.torus x * n_w)⁻¹ * (u₁ * n_w) =
      (n_w⁻¹ * G.torus x⁻¹ * n_w) * (n_w⁻¹ * u₂⁻¹ * n_w) := by
    rw [map_inv]; group
  rw [hrew]
  obtain ⟨y, hy, _⟩ := (hasWeylAction_inv G hw) x⁻¹
  have hT : n_w⁻¹ * G.torus x⁻¹ * n_w ∈ G.parabolic I := by
    have : n_w⁻¹ * G.torus x⁻¹ * n_w = G.torus y := by simpa using hy
    rw [this]; exact Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inl ⟨y, rfl⟩))
  exact Subgroup.mul_mem _ hT
    (complCellUnip_conj_mem_parabolic G I hnw hw (Subgroup.inv_mem _ hu₂))

lemma bruhatList_props (I : Finset (Fin s)) (w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) :
    (G.bruhatList I w).Nodup ∧
    List.Pairwise (fun a b => G.rootHeight a ≤ G.rootHeight b) (G.bruhatList I w) ∧
    (G.bruhatList I w).toFinset = G.cellRoots I w := by
  have hperm : (G.bruhatList I w).Perm (G.cellRoots I w).toList := List.mergeSort_perm _ _
  refine ⟨hperm.nodup_iff.mpr (Finset.nodup_toList _), ?_, ?_⟩
  · exact (List.pairwise_mergeSort
      (le := fun a b => decide (G.rootHeight a ≤ G.rootHeight b))
      (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by
        rcases le_total (G.rootHeight a) (G.rootHeight b) with h | h
        · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (decide_eq_true h))
        · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true h)))
      (G.cellRoots I w).toList).imp (fun h => of_decide_eq_true h)
  · ext α; simp only [List.mem_toFinset, hperm.mem_iff, Finset.mem_toList]

lemma bruhatElem_coe (I : Finset (Fin s)) (w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ))
    (c : G.cellRoots I w → k) :
    (G.bruhatElem I w c : Matrix (Fin m) (Fin m) k) =
      bruhatProdList G (G.bruhatList I w)
        (fun γ => if h : γ ∈ G.cellRoots I w then c ⟨γ, h⟩ else 0) := by
  have hmem : ∀ γ ∈ G.bruhatList I w, γ ∈ G.cellRoots I w := fun γ hγ =>
    (bruhatList_props G I w).2.2 ▸ List.mem_toFinset.mpr hγ
  simp only [SplitReductiveGroup.bruhatElem, bruhatProdList]
  have hgen : ∀ (t : List (Fin r → ℤ)), (∀ γ ∈ t, γ ∈ G.cellRoots I w) →
      ((t.map (fun γ => if h : γ ∈ G.cellRoots I w then G.rootElem γ (c ⟨γ, h⟩) else 1)).prod :
        Matrix (Fin m) (Fin m) k) =
      (t.map (fun γ =>
        expMat ((if h : γ ∈ G.cellRoots I w then c ⟨γ, h⟩ else 0) • G.X γ))).prod := by
    intro t; induction t with
    | nil => intro _; rfl
    | cons γ ts iht =>
      intro hts
      have hγ := hts γ List.mem_cons_self
      have hts' := fun δ hδ => hts δ (List.mem_cons_of_mem _ hδ)
      simp only [List.map_cons, List.prod_cons, hγ, ↓reduceDIte, Units.val_mul]
      rw [rootElem_coe G (G.posRoots_sub ((mem_cellRoots G).mp hγ).1), iht hts']
  exact hgen (G.bruhatList I w) hmem

lemma bruhatElem_mem_cellUnip (I : Finset (Fin s)) (w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ))
    (c : G.cellRoots I w → k) : G.bruhatElem I w c ∈ unipSub G (G.cellRoots I w) := by
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨γ, _, rfl⟩ := hx
  split_ifs with h
  · exact rootElem_mem_unipSub G ((cellRoots_subset_posRoots G I w).trans G.posRoots_sub) h _
  · exact Subgroup.one_mem _

lemma unique_torus_fixed_point (I : Finset (Fin s)) (hBr : G.HasStandardBruhat)
    {n_w : Matrix.GeneralLinearGroup (Fin m) k} (hnw : n_w ∈ G.weylNormalizer)
    {w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)} (hw : HasWeylAction G.torus n_w w)
    {q : Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I}
    (hq : q ∈ G.schubertCell I n_w) (hfix : ∀ x : Fin r → kˣ, G.torus x • q = q) :
    q = ↑n_w := by
  obtain ⟨u, hu, rfl⟩ := schubertCell_eq_cellUnip G I hnw hw hq
  have hcl := isClosedPos_cellRoots G I hnw hw
  have hconj_eq : ∀ x : Fin r → kˣ, G.torus x * u * (G.torus x)⁻¹ = u := by
    intro x
    refine cellUnip_coset_inj G I hBr hnw hw
      (torus_normalizes_unipSub G (hcl.1.trans G.posRoots_sub) x hu) hu ?_
    have h1 := hfix x
    have h2 : (↑((G.torus x * u * (G.torus x)⁻¹) * n_w) :
        Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) = G.torus x • ↑(u * n_w) := by
      change (↑((G.torus x * u * (G.torus x)⁻¹) * n_w) :
        Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) = ↑(G.torus x * (u * n_w))
      rw [QuotientGroup.eq]
      have hrew : ((G.torus x * u * (G.torus x)⁻¹) * n_w)⁻¹ * (G.torus x * (u * n_w)) =
          n_w⁻¹ * G.torus x * n_w := by group
      rw [hrew]
      obtain ⟨y, hy, _⟩ := (hasWeylAction_inv G hw) x
      have : n_w⁻¹ * G.torus x * n_w = G.torus y := by simpa using hy
      rw [this]; exact Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inl ⟨y, rfl⟩))
    exact h2.trans h1
  obtain ⟨Y, hY, huY⟩ := (exp_lieSub_eq_unipSub G hcl u).mp hu
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : u = 1 := Units.ext (Subsingleton.elim _ _)
    simp [this]
  · have hYm : Y ^ m = 0 := assocPos_pow_eq_zero G (lieSub_le_assocPos G hcl.1 hY)
    have hY_conj : ∀ x : Fin r → kˣ,
        (G.torus x : Matrix (Fin m) (Fin m) k) * Y *
          ((G.torus x : Matrix (Fin m) (Fin m) k))⁻¹ = Y := by
      intro x
      have hc := congr_arg (fun g : Matrix.GeneralLinearGroup (Fin m) k =>
        logAlg k m (g : Matrix (Fin m) (Fin m) k)) (hconj_eq x)
      have h1 : ((G.torus x * u * (G.torus x)⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) :
          Matrix (Fin m) (Fin m) k) =
          (G.torus x : Matrix (Fin m) (Fin m) k) * (u : Matrix (Fin m) (Fin m) k) *
            ((G.torus x : Matrix (Fin m) (Fin m) k))⁻¹ := by
        rw [gl_coe_inv]; rfl
      rw [h1, ← logAlg_conj, huY, ← expAlg_eq_expMat, logAlg_expAlg hm Y hYm] at hc
      exact hc
    have hY0 : Y = 0 := by
      rw [lieSub_eq_sum_coord G (hcl.1.trans G.posRoots_sub) hY]
      refine Finset.sum_eq_zero fun γ hγ => ?_
      have hγr : γ ∈ G.roots := G.posRoots_sub (hcl.1 hγ)
      have hne0 : γ ≠ 0 := fun h0 => G.zero_not_mem_roots (h0 ▸ hγr)
      obtain ⟨x, hx⟩ := evalChar_nontriv (k := k) hne0
      have hsub : ∑ δ ∈ G.cellRoots I w, ((evalChar δ x - 1) * rootCoord G δ Y) • G.X δ = 0 := by
        have hYsum := lieSub_eq_sum_coord G (hcl.1.trans G.posRoots_sub) hY
        have hc := hY_conj x
        conv_lhs at hc => rw [hYsum]
        conv_rhs at hc => rw [hYsum]
        simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at hc
        have hc' : ∑ δ ∈ G.cellRoots I w, (evalChar δ x * rootCoord G δ Y) • G.X δ =
            ∑ δ ∈ G.cellRoots I w, rootCoord G δ Y • G.X δ := by
          rw [← hc]
          refine Finset.sum_congr rfl fun δ hδ => ?_
          rw [G.X_torus_conj δ (G.posRoots_sub (hcl.1 hδ)) x, smul_smul, mul_comm]
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hc'
        rw [← hc']
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [sub_mul, one_mul, sub_smul]
      have h0 := torus_weight_sum_eq_zero G (fun δ hδ t => by
        rw [Matrix.mul_smul, Matrix.smul_mul, G.X_torus_conj δ (G.posRoots_sub (hcl.1 hδ)) t,
          smul_smul, smul_smul, mul_comm]) hsub γ hγ
      have hc0 := (mul_eq_zero.mp
        ((smul_eq_zero.mp h0).resolve_right (G.X_ne_zero γ hγr))).resolve_left
        (sub_ne_zero.mpr hx)
      rw [hc0, zero_smul]
    have hu1 : u = 1 := Units.ext (by rw [huY, hY0, ← expAlg_eq_expMat, expAlg_zero hm]; rfl)
    simp [hu1]

lemma sRep_mem_levi {J : Finset (Fin s)} {j : Fin s} (hj : j ∈ J) : G.sRep j ∈ G.levi J := by
  refine Subgroup.closure_mono ?_ (G.sRep_mem_sl2 j)
  rintro g (hg | ⟨t, h1 | h2⟩)
  · exact Or.inl hg
  · exact Or.inr ⟨G.simple j, simple_mem_leviRoots G hj, t, h1⟩
  · exact Or.inr ⟨-G.simple j, neg_mem_leviRoots G (simple_mem_leviRoots G hj), t, h2⟩

lemma levi_conj_mem_levi {J I : Finset (Fin s)} {n_w : Matrix.GeneralLinearGroup (Fin m) k}
    (hnw : n_w ∈ G.weylNormalizer) {w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)}
    (hw : HasWeylAction G.torus n_w w)
    (hJ : ∀ j ∈ J, w.symm (G.simple j) ∈ G.leviRoots I)
    {l : Matrix.GeneralLinearGroup (Fin m) k} (hl : l ∈ G.levi J) :
    n_w⁻¹ * l * n_w ∈ G.levi I := by
  have ⟨hwinv, hconj⟩ := weylNormalizer_conj_X G (Subgroup.inv_mem _ hnw) (hasWeylAction_inv G hw)
  have hw_levi : ∀ α ∈ G.leviRoots J, w.symm α ∈ G.leviRoots I := by
    intro α hα
    rw [mem_leviRoots_iff G] at hα ⊢
    obtain ⟨hαr, c, hc0, rfl⟩ := hα
    refine ⟨hwinv _ hαr, ?_⟩
    choose d hd0 hdsum using fun j (hj : j ∈ J) => ((mem_leviRoots_iff G I _).mp (hJ j hj)).2
    refine ⟨fun i => ∑ j : Fin s, if hj : j ∈ J then c j * d j hj i else 0, ?_, ?_⟩
    · intro i hi
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · rw [hd0 j hj i hi, mul_zero]
      · rfl
    · rw [map_sum]
      calc ∑ j : Fin s, w.symm (c j • G.simple j)
          = ∑ j : Fin s, if hj : j ∈ J then c j • (∑ i : Fin s, d j hj i • G.simple i) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hj
            · rw [map_zsmul, hdsum j hj]
            · rw [hc0 j hj, zero_smul, map_zero]
        _ = ∑ j : Fin s, ∑ i : Fin s, (if hj : j ∈ J then c j * d j hj i else 0) • G.simple i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hj
            · rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun i _ => by rw [mul_smul]
            · simp
        _ = ∑ i : Fin s, (∑ j : Fin s, if hj : j ∈ J then c j * d j hj i else 0) • G.simple i := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => (Finset.sum_smul).symm
  refine Subgroup.closure_induction ?_ (by simp) ?_ ?_ hl
  · rintro g (⟨x, rfl⟩ | ⟨α, hα, t, hg⟩)
    · obtain ⟨y, hy, _⟩ := (hasWeylAction_inv G hw) x
      have : n_w⁻¹ * G.torus x * n_w = G.torus y := by simpa using hy
      rw [this]; exact Subgroup.subset_closure (Or.inl ⟨y, rfl⟩)
    · have hαr : α ∈ G.roots := ((mem_leviRoots_iff G J α).mp hα).1
      obtain ⟨c, hc⟩ := hconj α hαr
      refine Subgroup.subset_closure (Or.inr ⟨w.symm α, hw_levi α hα, (c : k) * t, ?_⟩)
      have h1 : ((n_w⁻¹ * g * n_w : Matrix.GeneralLinearGroup (Fin m) k) :
          Matrix (Fin m) (Fin m) k) =
          ((n_w⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
            (g : Matrix (Fin m) (Fin m) k) *
            (((n_w⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k))⁻¹ := by
        rw [gl_coe_inv n_w⁻¹, inv_inv]; rfl
      rw [h1, hg, expMat_conj, Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul, mul_comm]; rfl
  · intro g₁ g₂ _ _ ih₁ ih₂
    have : n_w⁻¹ * (g₁ * g₂) * n_w = (n_w⁻¹ * g₁ * n_w) * (n_w⁻¹ * g₂ * n_w) := by group
    rw [this]; exact Subgroup.mul_mem _ ih₁ ih₂
  · intro g _ ih
    have : n_w⁻¹ * g⁻¹ * n_w = (n_w⁻¹ * g * n_w)⁻¹ := by group
    rw [this]; exact Subgroup.inv_mem _ ih

lemma levi_preserves_cellLie {J I : Finset (Fin s)} {n_w : Matrix.GeneralLinearGroup (Fin m) k}
    (hnw : n_w ∈ G.weylNormalizer) {w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)}
    (hw : HasWeylAction G.torus n_w w)
    (hJ : ∀ j ∈ J, w.symm (G.simple j) ∈ G.leviRoots I)
    {l : Matrix.GeneralLinearGroup (Fin m) k} (hl : l ∈ G.levi J) :
    ∀ Y ∈ lieSub G (G.cellRoots I w),
      (l : Matrix (Fin m) (Fin m) k) * Y * ((l : Matrix (Fin m) (Fin m) k))⁻¹ ∈
        lieSub G (G.cellRoots I w) := by
  obtain ⟨fI, hfI⟩ := exists_sep_functional G I
  have ⟨hzI, _, hltI⟩ := sep_functional_pos_iff G hfI
  obtain ⟨fJ, hfJ⟩ := exists_sep_functional G J
  have ⟨hzJ, hgtJ, _⟩ := sep_functional_pos_iff G hfJ
  have hwinv : ∀ α ∈ G.roots, w.symm α ∈ G.roots :=
    (weylNormalizer_conj_X G (Subgroup.inv_mem _ hnw) (hasWeylAction_inv G hw)).1
  -- Show for any `α ∈ G.leviRoots J` and `γ ∈ G.cellRoots I w`, `adOp (t • G.X α)` preserves `u_w`
  have hroot_step : ∀ α ∈ G.leviRoots J, ∀ γ ∈ G.cellRoots I w, ∀ t : k,
      adOp (t • G.X α) (G.X γ) ∈ lieSub G (G.cellRoots I w) := by
    intro α hα γ hγ t
    have hαr : α ∈ G.roots := ((mem_leviRoots_iff G J α).mp hα).1
    have hγf := (mem_cellRoots G).mp hγ
    have hγr : γ ∈ G.roots := G.posRoots_sub hγf.1
    have hfJ_α : fJ (toReal α) = 0 := (hzJ α hαr).mpr hα
    have hfI_wα : fI (toReal (w.symm α)) = 0 := by
      have hwα : w.symm α ∈ G.leviRoots I := by
        -- from `hJ` and `mem_leviRoots_iff`
        rw [mem_leviRoots_iff G] at hα ⊢
        obtain ⟨_, c, hc0, rfl⟩ := hα
        refine ⟨hwinv _ hαr, ?_⟩
        choose d hd0 hdsum using fun j (hj : j ∈ J) => ((mem_leviRoots_iff G I _).mp (hJ j hj)).2
        refine ⟨fun i => ∑ j : Fin s, if hj : j ∈ J then c j * d j hj i else 0, ?_, ?_⟩
        · intro i hi; refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hj; exacts [by rw [hd0 j hj i hi, mul_zero], rfl]
        · rw [map_sum]
          calc ∑ j : Fin s, w.symm (c j • G.simple j)
              = ∑ j : Fin s, if hj : j ∈ J then c j • (∑ i, d j hj i • G.simple i) else 0 := by
                refine Finset.sum_congr rfl fun j _ => ?_
                split_ifs with hj
                · rw [map_zsmul, hdsum j hj]
                · rw [hc0 j hj, zero_smul, map_zero]
            _ = ∑ j : Fin s, ∑ i : Fin s,
                  (if hj : j ∈ J then c j * d j hj i else 0) • G.simple i := by
                refine Finset.sum_congr rfl fun j _ => ?_
                split_ifs with hj
                · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_smul]
                · simp
            _ = ∑ i : Fin s,
                  (∑ j : Fin s, if hj : j ∈ J then c j * d j hj i else 0) • G.simple i := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_smul).symm
      exact (hzI _ (hwinv α hαr)).mpr hwα
    have hfI_wγ : fI (toReal (w.symm γ)) < 0 := (hltI _ (hwinv γ hγr)).mpr hγf.2
    have hγ_not_leviJ : γ ∉ G.leviRoots J := by
      intro hbad
      have : fI (toReal (w.symm γ)) = 0 := by
        rw [mem_leviRoots_iff G] at hbad
        obtain ⟨_, c, hc0, rfl⟩ := hbad
        rw [map_sum, toReal_sum, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j ∈ J
        · rw [map_zsmul, toReal_zsmul, map_smul,
            (hzI _ (hwinv _ (G.posRoots_sub (G.simple_mem_pos j)))).mpr (hJ j hj), smul_zero]
        · rw [hc0 j hj, zero_smul, map_zero,
            show toReal (0 : Fin r → ℤ) = 0 by ext i; simp [toReal], map_zero]
      linarith
    have hfJ_γ : 0 < fJ (toReal γ) := (hgtJ γ hγr).mpr (Finset.mem_sdiff.mpr ⟨hγf.1, hγ_not_leviJ⟩)
    have hne0 : α + γ ≠ 0 := by
      intro h0
      have h1 : fJ (toReal (α + γ)) = 0 := by
        rw [h0, show toReal (0 : Fin r → ℤ) = 0 by ext i; simp [toReal], map_zero]
      rw [toReal_add, map_add, hfJ_α, zero_add] at h1; linarith
    have hbr := G.X_bracket α hαr γ hγr hne0
    rw [adOp, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    by_cases hmem : α + γ ∈ G.roots
    · obtain ⟨c, hc⟩ := hbr.1 hmem
      rw [hc, smul_smul]
      have hpos : α + γ ∈ G.posRoots := by
        have hgt : 0 < fJ (toReal (α + γ)) := by
          rw [toReal_add, map_add, hfJ_α, zero_add]; exact hfJ_γ
        exact (Finset.mem_sdiff.mp ((hgtJ _ hmem).mp hgt)).1
      have hopp : w.symm (α + γ) ∈ G.oppRadRoots I := by
        rw [← hltI _ (hwinv _ hmem), map_add, toReal_add, map_add, hfI_wα, zero_add]
        exact hfI_wγ
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨α + γ, (mem_cellRoots G).mpr ⟨hpos, hopp⟩, rfl⟩)
    · rw [hbr.2 hmem, smul_zero]; exact Submodule.zero_mem _
  have had_mem : ∀ α ∈ G.leviRoots J, ∀ t : k, ∀ Y ∈ lieSub G (G.cellRoots I w),
      adOp (t • G.X α) Y ∈ lieSub G (G.cellRoots I w) := by
    intro α hα t Y hY
    refine Submodule.span_induction ?_ (by simp [adOp]) ?_ ?_ hY
    · rintro _ ⟨γ, hγ, rfl⟩; exact hroot_step α hα γ hγ t
    · intro x y _ _ hx hy
      rw [adOp, mul_add, add_mul, show t • G.X α * x + t • G.X α * y -
        (x * (t • G.X α) + y * (t • G.X α)) = adOp (t • G.X α) x + adOp (t • G.X α) y by
        simp only [adOp]; abel]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      have hrew : adOp (t • G.X α) (c • x) = c • adOp (t • G.X α) x := by
        simp only [adOp]
        rw [Matrix.mul_smul (t • G.X α) c x, Matrix.smul_mul c x (t • G.X α), ← smul_sub]
      rw [hrew]
      exact Submodule.smul_mem _ c hx
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hl
  · rintro g (⟨x, rfl⟩ | ⟨α, hα, t, hg⟩) Y hY
    · refine Submodule.span_induction ?_ (by simp) ?_ ?_ hY
      · rintro _ ⟨γ, hγ, rfl⟩
        rw [G.X_torus_conj γ (G.posRoots_sub ((mem_cellRoots G).mp hγ).1) x]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hγ, rfl⟩)
      · intro a b _ _ ha hb; rw [mul_add, add_mul]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c ha
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · have : (g : Matrix (Fin 0) (Fin 0) k) * Y * ((g : Matrix (Fin 0) (Fin 0) k))⁻¹ = 0 :=
          Subsingleton.elim _ _
        rw [this]; exact Submodule.zero_mem _
      · have hαr : α ∈ G.roots := ((mem_leviRoots_iff G J α).mp hα).1
        have hnil : (t • G.X α) ^ m = 0 := by rw [smul_pow, X_pow_m_eq_zero G hαr, smul_zero]
        have hinv : ((g : Matrix (Fin m) (Fin m) k))⁻¹ = expMat (-(t • G.X α)) := by
          have hmul : (g : Matrix (Fin m) (Fin m) k) * expMat (-(t • G.X α)) = 1 := by
            rw [hg, ← expAlg_eq_expMat, ← expAlg_eq_expMat, expAlg_mul_expAlg_neg hm _ hnil]
          exact (Matrix.inv_eq_right_inv hmul)
        rw [hinv, hg, ← expAlg_eq_expMat, ← expAlg_eq_expMat,
          exp_conj_eq_ad_sum (k := k) m _ Y hnil]
        refine Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ ?_
        clear hinv hg hn
        induction n with
        | zero => exact hY
        | succ n ihn => rw [Function.iterate_succ_apply']; exact had_mem α hα t _ ihn
  · intro Y hY; simp [hY]
  · intro g₁ g₂ _ _ ih₁ ih₂ Y hY
    rw [gl_coe_inv (g₁ * g₂)]
    have hmul : ((g₁ * g₂ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) =
        (g₁ : Matrix (Fin m) (Fin m) k) * (g₂ : Matrix (Fin m) (Fin m) k) := rfl
    have hinv : (((g₁ * g₂)⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) =
        ((g₂⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
        ((g₁⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) := by
      rw [mul_inv_rev]; rfl
    rw [hmul, hinv]
    have hrew : (g₁ : Matrix (Fin m) (Fin m) k) * (g₂ : Matrix (Fin m) (Fin m) k) * Y *
        (((g₂⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
          ((g₁⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k)) =
        (g₁ : Matrix (Fin m) (Fin m) k) *
          ((g₂ : Matrix (Fin m) (Fin m) k) * Y * ((g₂ : Matrix (Fin m) (Fin m) k))⁻¹) *
          ((g₁ : Matrix (Fin m) (Fin m) k))⁻¹ := by
      rw [gl_coe_inv g₁, gl_coe_inv g₂]; simp only [mul_assoc]
    rw [hrew]
    exact ih₁ _ (ih₂ Y hY)
  · -- Inverse case: `l ↦ l Y l⁻¹` is an injective `k`-linear endomorphism of the finite-dim
    -- space `lieSub G (G.cellRoots I w)`, hence surjective!
    intro g _ ih Y hY
    let V := lieSub G (G.cellRoots I w)
    have : FiniteDimensional k V :=
      Submodule.finiteDimensional_of_le (le_top : V ≤ ⊤)
    let φ : V →ₗ[k] V :=
      { toFun := fun v =>
          ⟨(g : Matrix (Fin m) (Fin m) k) * v.1 * ((g : Matrix (Fin m) (Fin m) k))⁻¹,
          ih v.1 v.2⟩
        map_add' := fun a b => Subtype.ext (by simp [mul_add, add_mul])
        map_smul' := fun c a => Subtype.ext (by simp) }
    have hinj : Function.Injective φ := by
      intro a b hab
      apply Subtype.ext
      have h1 : (g : Matrix (Fin m) (Fin m) k) * a.1 * ((g : Matrix (Fin m) (Fin m) k))⁻¹ =
          (g : Matrix (Fin m) (Fin m) k) * b.1 * ((g : Matrix (Fin m) (Fin m) k))⁻¹ :=
        congr_arg Subtype.val hab
      rw [gl_coe_inv g] at h1
      have h2 := congr_arg (fun A =>
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) * A *
          (g : Matrix (Fin m) (Fin m) k)) h1
      have hcancel : ∀ Z : Matrix (Fin m) (Fin m) k,
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
            ((g : Matrix (Fin m) (Fin m) k) * Z *
              ((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k)) *
            (g : Matrix (Fin m) (Fin m) k) = Z := fun Z => by
        calc _ = (((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
              (g : Matrix (Fin m) (Fin m) k)) * Z *
              (((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
                (g : Matrix (Fin m) (Fin m) k)) := by simp only [mul_assoc]
          _ = Z := by rw [gl_val_inv_mul g]; simp
      rwa [hcancel a.1, hcancel b.1] at h2
    have hsurj : Function.Surjective φ := LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨⟨Z, hZ⟩, hφZ⟩ := hsurj ⟨Y, hY⟩
    have h1 : (g : Matrix (Fin m) (Fin m) k) * Z * ((g : Matrix (Fin m) (Fin m) k))⁻¹ = Y :=
      congr_arg Subtype.val hφZ
    rw [gl_coe_inv g] at h1
    rw [gl_coe_inv g⁻¹, inv_inv]
    have h2 : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) * Y *
        (g : Matrix (Fin m) (Fin m) k) = Z := by
      rw [← h1]
      calc _ = (((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
            (g : Matrix (Fin m) (Fin m) k)) * Z *
            (((g⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
              (g : Matrix (Fin m) (Fin m) k)) := by simp only [mul_assoc]
        _ = Z := by rw [gl_val_inv_mul g]; simp
    exact h2 ▸ hZ

/-- Exact characterization of standard parabolics stabilizing `C = B n_w P_I / P_I`. -/
lemma stabilizesCell_iff (I : Finset (Fin s)) (hBr : G.HasStandardBruhat)
    {n_w : Matrix.GeneralLinearGroup (Fin m) k} (hnw : n_w ∈ G.weylNormalizer)
    {w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)} (hw : HasWeylAction G.torus n_w w)
    (J : Finset (Fin s)) :
    G.StabilizesCell J I n_w ↔ ∀ j ∈ J, w.symm (G.simple j) ∈ G.leviRoots I := by
  constructor
  · intro hstab j hj
    have hsj : G.sRep j ∈ G.parabolic J := Subgroup.mem_sup_left (sRep_mem_levi G hj)
    have hxw :
        (↑n_w : Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) ∈ G.schubertCell I n_w :=
      ⟨1, Subgroup.one_mem _, by simp⟩
    have hq_mem : G.sRep j • (↑n_w : Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) ∈
        G.schubertCell I n_w := hstab (G.sRep j) hsj _ hxw
    have hq_fix : ∀ x : Fin r → kˣ,
        G.torus x • (G.sRep j • (↑n_w : Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I)) =
          G.sRep j • ↑n_w := by
      intro x
      obtain ⟨y, hy, _⟩ := (hasWeylAction_inv G (G.sRep_conj_torus j)) x
      have h1 : G.torus x * G.sRep j = G.sRep j * G.torus y := by
        have := congr_arg (fun g => G.sRep j * g) hy
        simpa [mul_assoc] using this
      change (↑(G.torus x * (G.sRep j * n_w)) :
          Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) = ↑(G.sRep j * n_w)
      rw [← mul_assoc, h1, mul_assoc, QuotientGroup.eq]
      have hrew : (G.sRep j * (G.torus y * n_w))⁻¹ * (G.sRep j * n_w) =
          n_w⁻¹ * G.torus y⁻¹ * n_w := by rw [map_inv]; group
      rw [hrew]
      obtain ⟨z, hz, _⟩ := (hasWeylAction_inv G hw) y⁻¹
      have : n_w⁻¹ * G.torus y⁻¹ * n_w = G.torus z := by simpa using hz
      rw [this]; exact Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inl ⟨z, rfl⟩))
    have heq := unique_torus_fixed_point G I hBr hnw hw hq_mem hq_fix
    change (↑(G.sRep j * n_w) : Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) = ↑n_w at heq
    rw [QuotientGroup.eq] at heq
    have hconjP : n_w⁻¹ * G.sRep j * n_w ∈ G.parabolic I := by
      have : ((G.sRep j * n_w)⁻¹ * n_w)⁻¹ = n_w⁻¹ * G.sRep j * n_w := by group
      rw [← this]; exact Subgroup.inv_mem _ heq
    have hwa : HasWeylAction G.torus (n_w⁻¹ * G.sRep j * n_w) (w⁻¹ * G.simpleRefl j * w) :=
      hasWeylAction_mul G (hasWeylAction_mul G (hasWeylAction_inv G hw) (G.sRep_conj_torus j)) hw
    have hw_mem : w⁻¹ * G.simpleRefl j * w ∈ G.weylSubgroup I := hBr.2 I _ _ hconjP hwa
    obtain ⟨f, hf⟩ := exists_sep_functional G I
    have ⟨hz, _, _⟩ := sep_functional_pos_iff G hf
    have hwinv : ∀ α ∈ G.roots, w.symm α ∈ G.roots :=
      (weylNormalizer_conj_X G (Subgroup.inv_mem _ hnw) (hasWeylAction_inv G hw)).1
    have hβr : w.symm (G.simple j) ∈ G.roots := hwinv _ (G.posRoots_sub (G.simple_mem_pos j))
    have hneg : (w⁻¹ * G.simpleRefl j * w) (w.symm (G.simple j)) = -(w.symm (G.simple j)) := by
      change w.symm (G.simpleRefl j (w (w.symm (G.simple j)))) = _
      rw [LinearEquiv.apply_symm_apply, G.simpleRefl_eq, G.coroot_self,
        show G.simple j - (2 : ℤ) • G.simple j = -(G.simple j) by rw [two_zsmul]; abel, map_neg]
    have hf0 : f (toReal (w.symm (G.simple j))) = 0 := by
      have hpres := weylSubgroup_preserves_sep G hf hw_mem (w.symm (G.simple j))
      rw [hneg, toReal_neg, map_neg] at hpres
      linarith
    exact (hz _ hβr).mp hf0
  · intro hJ g hg q hq
    -- `parabolic J = levi J ⊔ radSubgroup J`; both stabilize `schubertCell I n_w`
    have hrad_le_borel : G.radSubgroup J ≤ G.borel := by
      refine le_trans (Subgroup.closure_mono ?_) le_sup_right
      rintro x ⟨α, hα, t, hx⟩
      exact ⟨α, by rw [radRoots_empty G]; exact (Finset.mem_sdiff.mp hα).1, t, hx⟩
    have hstab_borel : ∀ b ∈ G.borel,
        ∀ q' ∈ G.schubertCell I n_w, b • q' ∈ G.schubertCell I n_w := by
      rintro b hb _ ⟨b₀, hb₀, rfl⟩
      exact ⟨b * b₀, Subgroup.mul_mem _ hb hb₀, by
        change (↑(b * (b₀ * n_w)) : Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) =
          ↑(b * b₀ * n_w)
        rw [mul_assoc]⟩
    have hstab_levi : ∀ l ∈ G.levi J,
        ∀ q' ∈ G.schubertCell I n_w, l • q' ∈ G.schubertCell I n_w := by
      intro l hl q' hq'
      obtain ⟨u, hu, rfl⟩ := schubertCell_eq_cellUnip G I hnw hw hq'
      have hcl := isClosedPos_cellRoots G I hnw hw
      obtain ⟨Y, hY, huY⟩ := (exp_lieSub_eq_unipSub G hcl u).mp hu
      have hconj_mem : l * u * l⁻¹ ∈ unipSub G (G.cellRoots I w) := by
        rw [exp_lieSub_eq_unipSub G hcl]
        refine ⟨(l : Matrix (Fin m) (Fin m) k) * Y * ((l : Matrix (Fin m) (Fin m) k))⁻¹,
          levi_preserves_cellLie G hnw hw hJ hl Y hY, ?_⟩
        have h1 : ((l * u * l⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) :
            Matrix (Fin m) (Fin m) k) =
            (l : Matrix (Fin m) (Fin m) k) * (u : Matrix (Fin m) (Fin m) k) *
              ((l : Matrix (Fin m) (Fin m) k))⁻¹ := by
          rw [gl_coe_inv]; rfl
        rw [h1, huY, expMat_conj]
      have hcos : l • (↑(u * n_w) : Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) =
          ↑((l * u * l⁻¹) * n_w) := by
        change (↑(l * (u * n_w)) : Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) = _
        rw [QuotientGroup.eq]
        have hrew : (l * (u * n_w))⁻¹ * ((l * u * l⁻¹) * n_w) = n_w⁻¹ * l⁻¹ * n_w := by group
        rw [hrew]
        exact Subgroup.mem_sup_left (levi_conj_mem_levi G hnw hw hJ (Subgroup.inv_mem _ hl))
      rw [hcos]
      exact cellUnip_mem_schubertCell G I hconj_mem
    -- Induct on `g ∈ levi J ⊔ radSubgroup J` with the symmetric predicate
    rw [SplitReductiveGroup.parabolic, Subgroup.sup_eq_closure] at hg
    have hsym : (∀ q' ∈ G.schubertCell I n_w, g • q' ∈ G.schubertCell I n_w) ∧
        (∀ q' ∈ G.schubertCell I n_w, g⁻¹ • q' ∈ G.schubertCell I n_w) := by
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
      · rintro x (hxL | hxR)
        · exact ⟨hstab_levi x hxL, hstab_levi x⁻¹ (Subgroup.inv_mem _ hxL)⟩
        · exact ⟨hstab_borel x (hrad_le_borel hxR),
            hstab_borel x⁻¹ (Subgroup.inv_mem _ (hrad_le_borel hxR))⟩
      · exact ⟨fun q' hq' => by simpa using hq', fun q' hq' => by simpa using hq'⟩
      · intro x y _ _ ihx ihy
        refine ⟨fun q' hq' => by rw [mul_smul]; exact ihx.1 _ (ihy.1 q' hq'),
          fun q' hq' => by rw [mul_inv_rev, mul_smul]; exact ihy.2 _ (ihx.2 q' hq')⟩
      · intro x _ ihx
        exact ⟨ihx.2, fun q' hq' => by simpa using ihx.1 q' hq'⟩
    exact hsym.1 q hq

lemma isPolyMat_bruhatElem (I : Finset (Fin s)) (w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) :
    IsPolyMat (fun c : G.cellRoots I w → k =>
      (G.bruhatElem I w c : Matrix (Fin m) (Fin m) k)) := by
  have hgen : ∀ L : List (Fin r → ℤ),
      IsPolyMat (fun c : G.cellRoots I w → k =>
        bruhatProdList G L (fun γ => if h : γ ∈ G.cellRoots I w then c ⟨γ, h⟩ else 0)) := by
    intro L
    induction L with
    | nil =>
      simpa [bruhatProdList] using
        isPolyMat_const (I := G.cellRoots I w) (1 : Matrix (Fin m) (Fin m) k)
    | cons γ ts ih =>
      simp only [bruhatProdList, List.map_cons, List.prod_cons]
      refine isPolyMat_mul (isPolyMat_expMat (isPolyMat_smul ?_ (isPolyMat_const _))) ih
      by_cases h : γ ∈ G.cellRoots I w
      · exact ⟨MvPolynomial.X ⟨γ, h⟩, fun c => by simp [h]⟩
      · exact ⟨0, fun c => by simp [h]⟩
  intro i j
  obtain ⟨p, hp⟩ := hgen (G.bruhatList I w) i j
  exact ⟨p, fun c => by dsimp only; rw [bruhatElem_coe G I w c]; exact hp c⟩

/-- Constructive algebraic linearization of `L' = u₀ L_J u₀⁻¹` acting on `C = B n_w P_I / P_I`. -/
lemma linearize_schubertCell (I : Finset (Fin s)) (hBr : G.HasStandardBruhat)
    {n_w : Matrix.GeneralLinearGroup (Fin m) k} (hnw : n_w ∈ G.weylNormalizer)
    {w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)} (hw : HasWeylAction G.torus n_w w)
    (J : Finset (Fin s)) (hstab : G.StabilizesCell J I n_w)
    (u₀ : Matrix.GeneralLinearGroup (Fin m) k) (hu₀ : u₀ ∈ G.radSubgroup J) :
    ∃ (ρ : G.conjLevi J u₀ →* Module.End k (G.cellRoots I w → k))
      (ψ : (G.cellRoots I w → k) ≃ (G.cellRoots I w → k)),
      IsAlgebraicRep (G.conjLevi J u₀) ρ ∧
      IsPolyMap ψ ∧
      IsPolyMap ψ.symm ∧
      Set.BijOn (fun v => G.bruhatChart I n_w w (ψ v)) Set.univ (G.schubertCell I n_w) ∧
      ∀ (l : G.conjLevi J u₀) (v : G.cellRoots I w → k),
        (l : Matrix.GeneralLinearGroup (Fin m) k) • G.bruhatChart I n_w w (ψ v) =
          G.bruhatChart I n_w w (ψ (ρ l v)) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hno : ∀ a : G.cellRoots I w, False := fun a =>
      G.X_ne_zero a.1 (G.posRoots_sub (cellRoots_subset_posRoots G I w a.2))
        (Subsingleton.elim _ _)
    refine ⟨1, Equiv.refl _, ?_, ?_, ?_, ?_, ?_⟩
    · intro a; exact (hno a).elim
    · intro a; exact (hno a).elim
    · intro a; exact (hno a).elim
    · refine ⟨fun v _ => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩,
        fun v₁ _ v₂ _ _ => funext (fun a => (hno a).elim),
        fun q _ => ⟨0, Set.mem_univ _, Subsingleton.elim _ _⟩⟩
    · intro _ _; exact Subsingleton.elim _ _
  · set S := G.cellRoots I w
    set S' := G.posRoots \ G.cellRoots I w
    have hJ : ∀ j ∈ J, w.symm (G.simple j) ∈ G.leviRoots I :=
      (stabilizesCell_iff G I hBr hnw hw J).mp hstab
    have hS : IsClosedPos G S := isClosedPos_cellRoots G I hnw hw
    have hS' : IsClosedPos G S' := isClosedPos_complCellRoots G I hnw hw
    have hunion : S ∪ S' = G.posRoots :=
      Finset.union_sdiff_of_subset (cellRoots_subset_posRoots G I w)
    have hSS' : IsClosedPos G (S ∪ S') := hunion.symm ▸ isClosedPos_posRoots G
    have hdisj : Disjoint S S' := disjoint_sdiff_self_right
    have ⟨hLnd, hLsort, hLfin⟩ := bruhatList_props G I w
    have hu₀_pos : u₀ ∈ unipSub G G.posRoots :=
      Subgroup.closure_mono
        (by rintro g ⟨α, hα, t, hg⟩; exact ⟨α, (Finset.mem_sdiff.mp hα).1, t, hg⟩) hu₀
    have hu₀_borel : u₀ ∈ G.borel := by
      have hle : G.radSubgroup J ≤ G.borel :=
        le_trans (Subgroup.closure_mono (by
          rintro g ⟨α, hα, t, hg⟩
          exact ⟨α, by rw [radRoots_empty G]; exact (Finset.mem_sdiff.mp hα).1, t, hg⟩))
          le_sup_right
      exact hle hu₀
    have hl_conj : ∀ l : G.conjLevi J u₀, u₀⁻¹ * l.1 * u₀ ∈ G.levi J := by
      intro l
      obtain ⟨l₀, hl₀, hl_eq⟩ := l.2
      have h1 : u₀ * l₀ * u₀⁻¹ = l.1 := hl_eq
      have h2 : u₀⁻¹ * l.1 * u₀ = l₀ := by rw [← h1]; group
      exact h2 ▸ hl₀
    let Y_of (v : S → k) : Matrix (Fin m) (Fin m) k := ∑ δ : S, v δ • G.X δ.1
    have hY_of_mem : ∀ v : S → k, Y_of v ∈ lieSub G S := fun v =>
      Submodule.sum_mem _ fun δ _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨δ.1, δ.2, rfl⟩)
    have hcoord_Y_of : ∀ (v : S → k) (γ : S), rootCoord G γ.1 (Y_of v) = v γ := by
      intro v γ
      simp only [Y_of, map_sum, map_smul, smul_eq_mul]
      have h1 : ∀ δ : S, v δ * rootCoord G γ.1 (G.X δ.1) = if δ = γ then v γ else 0 := by
        intro δ
        rw [rootCoord_X G (G.posRoots_sub (hS.1 γ.2)) (G.posRoots_sub (hS.1 δ.2))]
        by_cases h : δ = γ
        · subst h; simp
        · have hne : γ.1 ≠ δ.1 := fun heq => h (Subtype.ext heq.symm)
          simp [h, hne]
      simp [h1]
    have hY_of_coord : ∀ {Y : Matrix (Fin m) (Fin m) k}, Y ∈ lieSub G S →
        Y_of (fun γ => rootCoord G γ.1 Y) = Y := by
      intro Y hY
      conv_rhs => rw [lieSub_eq_sum_coord G (hS.1.trans G.posRoots_sub) hY]
      exact Finset.sum_coe_sort S (fun α => rootCoord G α Y • G.X α)
    let conjMat (l : G.conjLevi J u₀) (A : Matrix (Fin m) (Fin m) k) : Matrix (Fin m) (Fin m) k :=
      ((u₀⁻¹ * l.1 * u₀ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) * A *
        (((u₀⁻¹ * l.1 * u₀ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k))⁻¹
    let ρFun (l : G.conjLevi J u₀) : Module.End k (S → k) :=
      { toFun := fun v γ => rootCoord G γ.1 (conjMat l (Y_of v))
        map_add' := fun v₁ v₂ => by
          ext γ
          have hadd : Y_of (v₁ + v₂) = Y_of v₁ + Y_of v₂ := by
            simp only [Y_of, Pi.add_apply, add_smul, Finset.sum_add_distrib]
          simp only [conjMat, hadd, mul_add, add_mul, map_add, Pi.add_apply]
        map_smul' := fun c v => by
          ext γ
          have hsmul : Y_of (c • v) = c • Y_of v := by
            simp only [Y_of, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
          simp only [conjMat, hsmul, Matrix.mul_smul, Matrix.smul_mul, map_smul,
            RingHom.id_apply, Pi.smul_apply, smul_eq_mul] }
    have hY_ρ : ∀ (l : G.conjLevi J u₀) (v : S → k), Y_of (ρFun l v) = conjMat l (Y_of v) :=
      fun l v => hY_of_coord (levi_preserves_cellLie G hnw hw hJ (hl_conj l) (Y_of v) (hY_of_mem v))
    let ρ : G.conjLevi J u₀ →* Module.End k (S → k) :=
      { toFun := ρFun
        map_one' := by
          apply LinearMap.ext; intro v; funext γ
          change rootCoord G γ.1 (conjMat 1 (Y_of v)) = v γ
          have h1 : u₀⁻¹ * (1 : G.conjLevi J u₀).1 * u₀ = 1 := by simp
          simp only [conjMat, h1, gl_coe_inv, inv_one, Units.val_one, one_mul, mul_one]
          exact hcoord_Y_of v γ
        map_mul' := fun l₁ l₂ => by
          apply LinearMap.ext; intro v; funext γ
          change rootCoord G γ.1 (conjMat (l₁ * l₂) (Y_of v)) =
            rootCoord G γ.1 (conjMat l₁ (Y_of (ρFun l₂ v)))
          rw [hY_ρ l₂ v]
          congr 1
          set g₁ : Matrix.GeneralLinearGroup (Fin m) k := u₀⁻¹ * l₁.1 * u₀
          set g₂ : Matrix.GeneralLinearGroup (Fin m) k := u₀⁻¹ * l₂.1 * u₀
          have hg12 : u₀⁻¹ * (l₁ * l₂).1 * u₀ = g₁ * g₂ := by
            change u₀⁻¹ * (l₁.1 * l₂.1) * u₀ = (u₀⁻¹ * l₁.1 * u₀) * (u₀⁻¹ * l₂.1 * u₀)
            group
          simp only [conjMat]
          rw [hg12]
          change ((g₁ * g₂ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
              Y_of v * (((g₁ * g₂ : Matrix.GeneralLinearGroup (Fin m) k) :
                Matrix (Fin m) (Fin m) k))⁻¹ =
            (g₁ : Matrix (Fin m) (Fin m) k) *
              ((g₂ : Matrix (Fin m) (Fin m) k) * Y_of v * ((g₂ : Matrix (Fin m) (Fin m) k))⁻¹) *
              ((g₁ : Matrix (Fin m) (Fin m) k))⁻¹
          rw [gl_coe_inv (g₁ * g₂), gl_coe_inv g₁, gl_coe_inv g₂, mul_inv_rev]
          simp only [Units.val_mul, mul_assoc] }
    have hρ_alg : IsAlgebraicRep (G.conjLevi J u₀) ρ := by
      intro a b
      let F : (Fin m × Fin m ⊕ Fin m × Fin m → k) → Matrix (Fin m) (Fin m) k := fun x =>
        ((u₀⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
          Matrix.of (fun i j => x (Sum.inl (i, j))) *
          (u₀ : Matrix (Fin m) (Fin m) k) *
          G.X b.1 *
          (((u₀⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
            Matrix.of (fun i j => x (Sum.inr (i, j))) *
            (u₀ : Matrix (Fin m) (Fin m) k))
      have hF : IsPolyMat F :=
        isPolyMat_mul
          (isPolyMat_mul
            (isPolyMat_mul
              (isPolyMat_mul (isPolyMat_const _)
                (fun i j => ⟨MvPolynomial.X (Sum.inl (i, j)), fun _ => by simp⟩))
              (isPolyMat_const _))
            (isPolyMat_const _))
          (isPolyMat_mul
            (isPolyMat_mul (isPolyMat_const _)
              (fun i j => ⟨MvPolynomial.X (Sum.inr (i, j)), fun _ => by simp⟩))
            (isPolyMat_const _))
      obtain ⟨p, hp⟩ := isPolyScalar_of_linear (rootCoord G a.1) hF
      refine ⟨p, fun l => ?_⟩
      rw [← hp]
      change rootCoord G a.1 (conjMat l (Y_of (Pi.single b (1 : k)))) = _
      congr 1
      have hsingle : Y_of (Pi.single b (1 : k)) = G.X b.1 := by
        simp only [Y_of]
        rw [Finset.sum_eq_single b]
        · simp
        · intro δ _ hne; simp [Pi.single_eq_of_ne hne]
        · intro hnot; exact (hnot (Finset.mem_univ b)).elim
      rw [hsingle]
      simp only [conjMat, F, gl_coe_inv (u₀⁻¹ * l.1 * u₀)]
      have hinv_eq : (u₀⁻¹ * l.1 * u₀)⁻¹ = u₀⁻¹ * (l.1)⁻¹ * u₀ := by group
      rw [hinv_eq]
      have hmatL : Matrix.of (fun i j => Sum.elim
          (fun ij : Fin m × Fin m => (l.1 : Matrix (Fin m) (Fin m) k) ij.1 ij.2)
          (fun ij : Fin m × Fin m => ((l.1)⁻¹ : Matrix (Fin m) (Fin m) k) ij.1 ij.2)
          (Sum.inl (i, j))) = (l.1 : Matrix (Fin m) (Fin m) k) := by
        ext i j; rfl
      have hmatR : Matrix.of (fun i j => Sum.elim
          (fun ij : Fin m × Fin m => (l.1 : Matrix (Fin m) (Fin m) k) ij.1 ij.2)
          (fun ij : Fin m × Fin m => ((l.1)⁻¹ : Matrix (Fin m) (Fin m) k) ij.1 ij.2)
          (Sum.inr (i, j))) =
            (((l.1)⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) := by
        ext i j; exact congr_fun (congr_fun (gl_coe_inv l.1) i) j
      rw [hmatL, hmatR]
      simp only [Units.val_mul]
    let expGL (v : S → k) : Matrix.GeneralLinearGroup (Fin m) k :=
      ⟨expMat (Y_of v), expMat (-Y_of v),
        by
          have hnil := assocPos_pow_eq_zero G (lieSub_le_assocPos G hS.1 (hY_of_mem v))
          rw [← expAlg_eq_expMat, ← expAlg_eq_expMat, expAlg_mul_expAlg_neg hm _ hnil],
        by
          have hnil := assocPos_pow_eq_zero G (lieSub_le_assocPos G hS.1 (hY_of_mem v))
          rw [← expAlg_eq_expMat, ← expAlg_eq_expMat, expAlg_neg_mul_expAlg hm _ hnil]⟩
    have hexpGL_mem : ∀ v : S → k, expGL v ∈ unipSub G S := fun v =>
      (exp_lieSub_eq_unipSub G hS (expGL v)).mpr ⟨Y_of v, hY_of_mem v, rfl⟩
    have hexpGL_pos : ∀ v : S → k, expGL v ∈ unipSub G G.posRoots := fun v =>
      Subgroup.closure_mono (by rintro g ⟨α, hα, t, hg⟩; exact ⟨α, hS.1 hα, t, hg⟩) (hexpGL_mem v)
    have hexpGL_inj : ∀ v₁ v₂ : S → k, expGL v₁ = expGL v₂ → v₁ = v₂ := by
      intro v₁ v₂ heq
      have hmat : expMat (Y_of v₁) = expMat (Y_of v₂) := congr_arg Units.val heq
      have hnil1 := assocPos_pow_eq_zero G (lieSub_le_assocPos G hS.1 (hY_of_mem v₁))
      have hnil2 := assocPos_pow_eq_zero G (lieSub_le_assocPos G hS.1 (hY_of_mem v₂))
      have hYeq : Y_of v₁ = Y_of v₂ := by
        have := congr_arg (logAlg k m) hmat
        simpa [← expAlg_eq_expMat, logAlg_expAlg hm _ hnil1, logAlg_expAlg hm _ hnil2] using this
      ext γ
      rw [← hcoord_Y_of v₁ γ, ← hcoord_Y_of v₂ γ, hYeq]
    let ψ_fun (v : S → k) : S → k := fun γ =>
      bruhatUnpeel G (G.bruhatList I w)
        (factorUnip G S S' ((u₀ : Matrix (Fin m) (Fin m) k) * expMat (Y_of v))) γ.1
    let ψ_inv (c : S → k) : S → k := fun γ =>
      rootCoord G γ.1
        (logAlg k m
          (factorUnip G S S'
            (((u₀⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
              (G.bruhatElem I w c : Matrix (Fin m) (Fin m) k))))
    have hchart_ψ : ∀ v : S → k,
        G.bruhatChart I n_w w (ψ_fun v) =
          u₀ • (↑(expGL v * n_w) : Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) := by
      intro v
      have hu_mem : u₀ * expGL v ∈ unipSub G (S ∪ S') :=
        hunion.symm ▸ Subgroup.mul_mem _ hu₀_pos (hexpGL_pos v)
      obtain ⟨u₁, hu₁, u₂, hu₂, hu₁_eq, hfac⟩ := factorUnip_spec G hS hS' hSS' hdisj hu_mem
      obtain ⟨Y₁, hY₁, hu₁Y⟩ := (exp_lieSub_eq_unipSub G hS u₁).mp hu₁
      have hbr_eq : G.bruhatElem I w (ψ_fun v) = u₁ := by
        apply Units.ext
        rw [bruhatElem_coe G I w (ψ_fun v)]
        have hcongr : bruhatProdList G (G.bruhatList I w)
            (fun γ => if h : γ ∈ S then ψ_fun v ⟨γ, h⟩ else 0) =
            bruhatProdList G (G.bruhatList I w)
              (bruhatUnpeel G (G.bruhatList I w) (expMat Y₁)) := by
          simp only [bruhatProdList]
          congr 1
          refine List.map_congr_left fun γ hγ => ?_
          have hγS : γ ∈ S := by
            change γ ∈ G.cellRoots I w
            rw [← hLfin]
            exact List.mem_toFinset.mpr hγ
          have hfu : factorUnip G S S' ((u₀ : Matrix (Fin m) (Fin m) k) * expMat (Y_of v)) =
              expMat Y₁ := by
            rw [← hu₁Y]
            exact hu₁_eq.symm
          simp only [hγS, ↓reduceDIte, ψ_fun, hfu]
        rw [hcongr, bruhatProdList_bruhatUnpeel G (G.bruhatList I w) (hLfin.symm ▸ hS) hLnd hLsort
          Y₁ (hLfin.symm ▸ hY₁), ← hu₁Y]
      change (↑(G.bruhatElem I w (ψ_fun v) * n_w) :
          Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) = ↑(u₀ * (expGL v * n_w))
      rw [hbr_eq, ← mul_assoc, hfac, QuotientGroup.eq]
      have hrew : (u₁ * n_w)⁻¹ * (u₁ * u₂ * n_w) = n_w⁻¹ * u₂ * n_w := by group
      rw [hrew]
      exact complCellUnip_conj_mem_parabolic G I hnw hw hu₂
    have hchart_inv : ∀ c : S → k,
        u₀ • (↑(expGL (ψ_inv c) * n_w) : Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) =
          G.bruhatChart I n_w w c := by
      intro c
      have hbc_pos : G.bruhatElem I w c ∈ unipSub G G.posRoots :=
        Subgroup.closure_mono (by rintro g ⟨α, hα, t, hg⟩; exact ⟨α, hS.1 hα, t, hg⟩)
          (bruhatElem_mem_cellUnip G I w c)
      have hu_mem : u₀⁻¹ * G.bruhatElem I w c ∈ unipSub G (S ∪ S') :=
        hunion.symm ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ hu₀_pos) hbc_pos
      obtain ⟨v₁, hv₁, v₂, hv₂, hv₁_eq, hfac⟩ := factorUnip_spec G hS hS' hSS' hdisj hu_mem
      obtain ⟨Z, hZ, hv₁Z⟩ := (exp_lieSub_eq_unipSub G hS v₁).mp hv₁
      have hZm : Z ^ m = 0 := assocPos_pow_eq_zero G (lieSub_le_assocPos G hS.1 hZ)
      have hexp_eq : expGL (ψ_inv c) = v₁ := by
        apply Units.ext
        change expMat (Y_of (ψ_inv c)) = (v₁ : Matrix (Fin m) (Fin m) k)
        have hψZ : ψ_inv c = fun γ => rootCoord G γ.1 Z := by
          ext γ
          simp only [ψ_inv]
          have hfu : factorUnip G S S'
              (((u₀⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k) *
                (G.bruhatElem I w c : Matrix (Fin m) (Fin m) k)) = expMat Z := by
            rw [← hv₁Z]
            exact hv₁_eq.symm
          rw [hfu, ← expAlg_eq_expMat, logAlg_expAlg hm Z hZm]
        rw [hψZ, hY_of_coord hZ, ← hv₁Z]
      change (↑(u₀ * (expGL (ψ_inv c) * n_w)) :
          Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) = ↑(G.bruhatElem I w c * n_w)
      rw [hexp_eq, QuotientGroup.eq]
      have hbc : G.bruhatElem I w c = u₀ * v₁ * v₂ := by
        have := congr_arg (fun g => u₀ * g) hfac
        simpa [mul_assoc] using this
      rw [hbc]
      have hrew : (u₀ * (v₁ * n_w))⁻¹ * (u₀ * v₁ * v₂ * n_w) = n_w⁻¹ * v₂ * n_w := by group
      rw [hrew]
      exact complCellUnip_conj_mem_parabolic G I hnw hw hv₂
    have hleft : Function.LeftInverse ψ_inv ψ_fun := by
      intro v
      have hcos : u₀ • (↑(expGL (ψ_inv (ψ_fun v)) * n_w) :
          Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) =
          u₀ • ↑(expGL v * n_w) :=
        (hchart_inv (ψ_fun v)).trans (hchart_ψ v)
      have hcos' : (↑(expGL (ψ_inv (ψ_fun v)) * n_w) :
          Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) = ↑(expGL v * n_w) := by
        have := congr_arg (fun q => u₀⁻¹ • q) hcos
        simpa using this
      exact hexpGL_inj _ _
        (cellUnip_coset_inj G I hBr hnw hw (hexpGL_mem _) (hexpGL_mem _) hcos')
    have hright : Function.RightInverse ψ_inv ψ_fun := by
      intro c
      have hcos : G.bruhatChart I n_w w (ψ_fun (ψ_inv c)) = G.bruhatChart I n_w w c :=
        (hchart_ψ (ψ_inv c)).trans (hchart_inv c)
      have hbr := cellUnip_coset_inj G I hBr hnw hw
        (bruhatElem_mem_cellUnip G I w _) (bruhatElem_mem_cellUnip G I w _) hcos
      ext γ
      have hγL : γ.1 ∈ G.bruhatList I w := List.mem_toFinset.mp (hLfin.symm ▸ γ.2)
      have hunp : ∀ d : S → k,
          bruhatUnpeel G (G.bruhatList I w) (G.bruhatElem I w d : Matrix (Fin m) (Fin m) k) γ.1 =
            d γ := fun d => by
        rw [bruhatElem_coe G I w d,
          bruhatUnpeel_bruhatProdList G (G.bruhatList I w) (hLfin.symm ▸ hS) hLnd hLsort _ γ.1 hγL]
        simp
      rw [← hunp (ψ_fun (ψ_inv c)), ← hunp c, hbr]
    let ψ : (S → k) ≃ (S → k) := ⟨ψ_fun, ψ_inv, hleft, hright⟩
    have hY_of_poly : IsPolyMat Y_of :=
      isPolyMat_sum Finset.univ _ fun δ _ =>
        isPolyMat_smul ⟨MvPolynomial.X δ, fun _ => by simp⟩ (isPolyMat_const _)
    have hψ_poly : IsPolyMap ψ :=
      isPolyMap_bruhatUnpeel G (G.bruhatList I w) Subtype.val
        (isPolyMat_factorIter G S S' (maxHt G)
          (isPolyMat_mul (isPolyMat_const _) (isPolyMat_expMat hY_of_poly))).1
    have hψ_inv_poly : IsPolyMap ψ.symm := fun γ =>
      isPolyScalar_of_linear (rootCoord G γ.1)
        (isPolyMat_logAlg
          (isPolyMat_factorIter G S S' (maxHt G)
            (isPolyMat_mul (isPolyMat_const _) (isPolyMat_bruhatElem G I w))).1)
    have hchart_ψ' : ∀ v : S → k,
        G.bruhatChart I n_w w (ψ v) =
          u₀ • (↑(expGL v * n_w) : Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) :=
      hchart_ψ
    have hbij : Set.BijOn (fun v => G.bruhatChart I n_w w (ψ v))
        Set.univ (G.schubertCell I n_w) := by
      refine ⟨?_, ?_, ?_⟩
      · intro v _
        dsimp only
        rw [hchart_ψ' v]
        have hstab_b : ∀ b ∈ G.borel, ∀ q ∈ G.schubertCell I n_w, b • q ∈ G.schubertCell I n_w := by
          rintro b hb _ ⟨b₀, hb₀, rfl⟩
          exact ⟨b * b₀, Subgroup.mul_mem _ hb hb₀, by
            change (↑(b * (b₀ * n_w)) : Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) =
              ↑(b * b₀ * n_w)
            rw [mul_assoc]⟩
        exact hstab_b u₀ hu₀_borel _ (cellUnip_mem_schubertCell G I (hexpGL_mem v))
      · intro v₁ _ v₂ _ heq
        dsimp only at heq
        rw [hchart_ψ' v₁, hchart_ψ' v₂] at heq
        have hcos' : (↑(expGL v₁ * n_w) :
            Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) = ↑(expGL v₂ * n_w) := by
          have := congr_arg (fun q => u₀⁻¹ • q) heq
          simpa using this
        exact hexpGL_inj _ _
          (cellUnip_coset_inj G I hBr hnw hw (hexpGL_mem v₁) (hexpGL_mem v₂) hcos')
      · intro q hq
        have hq' : u₀⁻¹ • q ∈ G.schubertCell I n_w := by
          obtain ⟨b₀, hb₀, rfl⟩ := hq
          exact ⟨u₀⁻¹ * b₀, Subgroup.mul_mem _ (Subgroup.inv_mem _ hu₀_borel) hb₀, by
            change (↑(u₀⁻¹ * (b₀ * n_w)) : Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) =
              ↑(u₀⁻¹ * b₀ * n_w)
            rw [mul_assoc]⟩
        obtain ⟨u, hu, hqu⟩ := schubertCell_eq_cellUnip G I hnw hw hq'
        obtain ⟨Y, hY, huY⟩ := (exp_lieSub_eq_unipSub G hS u).mp hu
        refine ⟨fun γ => rootCoord G γ.1 Y, Set.mem_univ _, ?_⟩
        dsimp only
        rw [hchart_ψ']
        have hexp_u : expGL (fun γ => rootCoord G γ.1 Y) = u :=
          Units.ext (by
            change expMat (Y_of (fun γ => rootCoord G γ.1 Y)) = _
            rw [hY_of_coord hY, huY])
        rw [hexp_u, ← hqu, smul_inv_smul]
    have hequiv : ∀ (l : G.conjLevi J u₀) (v : S → k),
        (l : Matrix.GeneralLinearGroup (Fin m) k) • G.bruhatChart I n_w w (ψ v) =
          G.bruhatChart I n_w w (ψ (ρ l v)) := by
      intro l v
      rw [hchart_ψ' v, hchart_ψ' (ρ l v)]
      set l₀ : Matrix.GeneralLinearGroup (Fin m) k := u₀⁻¹ * l.1 * u₀
      have hexp_conj : expGL (ρ l v) = l₀ * expGL v * l₀⁻¹ := by
        apply Units.ext
        change expMat (Y_of (ρFun l v)) =
          ((l₀ * expGL v * l₀⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) : Matrix (Fin m) (Fin m) k)
        rw [hY_ρ l v]
        have h1 : ((l₀ * expGL v * l₀⁻¹ : Matrix.GeneralLinearGroup (Fin m) k) :
            Matrix (Fin m) (Fin m) k) =
            (l₀ : Matrix (Fin m) (Fin m) k) * expMat (Y_of v) *
              ((l₀ : Matrix (Fin m) (Fin m) k))⁻¹ := by
          rw [gl_coe_inv l₀]; rfl
        rw [h1, ← expMat_conj]
      change (↑(l.1 * (u₀ * (expGL v * n_w))) :
          Matrix.GeneralLinearGroup (Fin m) k ⧸ G.parabolic I) = ↑(u₀ * (expGL (ρ l v) * n_w))
      rw [hexp_conj, QuotientGroup.eq]
      have hl_eq : l.1 * u₀ = u₀ * l₀ := by simp only [l₀]; group
      have hrew : (l.1 * (u₀ * (expGL v * n_w)))⁻¹ * (u₀ * (l₀ * expGL v * l₀⁻¹ * n_w)) =
          n_w⁻¹ * l₀⁻¹ * n_w := by
        have h1 : l.1 * (u₀ * (expGL v * n_w)) = (l.1 * u₀) * expGL v * n_w := by group
        rw [h1, hl_eq]; group
      rw [hrew]
      exact Subgroup.mem_sup_left (levi_conj_mem_levi G hnw hw hJ (Subgroup.inv_mem _ (hl_conj l)))
    exact ⟨ρ, ψ, hρ_alg, hψ_poly, hψ_inv_poly, hbij, hequiv⟩

/-- Main theorem proving existence of `Q_max` and algebraic linearization of every Levi action. -/
theorem main_proof :
    ∀ (k : Type) [Field k] [CharZero k] (m r s : ℕ)
      (G : SplitReductiveGroup k m r s),
      G.HasStandardBruhat →
      ∀ (I : Finset (Fin s)) (n_w : Matrix.GeneralLinearGroup (Fin m) k)
        (w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)),
        n_w ∈ G.weylNormalizer →
        HasWeylAction G.torus n_w w →
        (∃ J_max : Finset (Fin s),
          ∀ J : Finset (Fin s), G.StabilizesCell J I n_w ↔ J ⊆ J_max) ∧
        (∀ (J : Finset (Fin s)), G.StabilizesCell J I n_w →
          ∀ u₀ ∈ G.radSubgroup J,
            ∃ (ρ : G.conjLevi J u₀ →* Module.End k (G.cellRoots I w → k))
              (ψ : (G.cellRoots I w → k) ≃ (G.cellRoots I w → k)),
              IsAlgebraicRep (G.conjLevi J u₀) ρ ∧
              IsPolyMap ψ ∧
              IsPolyMap ψ.symm ∧
              Set.BijOn (fun v => G.bruhatChart I n_w w (ψ v)) Set.univ
                (G.schubertCell I n_w) ∧
              ∀ (l : G.conjLevi J u₀) (v : G.cellRoots I w → k),
                (l : Matrix.GeneralLinearGroup (Fin m) k) • G.bruhatChart I n_w w (ψ v) =
                  G.bruhatChart I n_w w (ψ (ρ l v))) := by
  intro k _ _ m r s G hBr I n_w w hnw hw
  classical
  refine ⟨?_, ?_⟩
  · refine ⟨Finset.univ.filter (fun j => w.symm (G.simple j) ∈ G.leviRoots I), fun J => ?_⟩
    rw [stabilizesCell_iff G I hBr hnw hw J]
    simp [Finset.subset_iff]
  · intro J hstab u₀ hu₀
    exact linearize_schubertCell G I hBr hnw hw J hstab u₀ hu₀

end SchubertLinearization

end OMA.P_mo_111126

theorem OMA.solution : type_of% @OMA.S_mo_111126.main :=
  OMA.P_mo_111126.main_proof
