import OMAReductions.R_wpc_exponential_closedness_R1

/-!
# One-Dimensional Exponential-Algebraic Closedness (`wpc-exponential-closedness.R1.H1`)

Proves Marker's 2006 / D'Aquino-Macintyre-Terzo 2010 theorem: every prime ideal
`I ≠ ⊥` in `ℂ[x, y]` that contains no coordinate specialization `x - c` or `y - c`
(in particular `y ∉ I`) admits a complex point `z : ℂ` with `p(z, exp z) = 0` for all `p ∈ I`.

Proof architecture:
1. **Algebraic reduction to a single minimal-degree generator (`pseudo_div_in_J`)**:
   Identify `PolyRing 1 = MvPolynomial (Fin 1 ⊕ Fin 1) ℂ` with `(Polynomial ℂ)[y]`, pulling `I`
   back to a nonzero prime ideal `J` containing no nonzero constant polynomial `C r` (`r ∈ ℂ[x]`,
   by `IsAlgClosed ℂ` and `x - c ∉ I`). Choosing a nonzero `P ∈ J` of minimal `y`-degree `≥ 1`,
   pseudo-division in `ℂ[x][y]` yields `∀ Q ∈ J, ∃ k A, (C P.leadingCoeff) ^ k * Q = A * P`.
   Hence it suffices to find `z : ℂ` with `P(z, exp z) = 0` and `P.leadingCoeff.eval z ≠ 0`.
2. **Entire zero-factorization, logarithm, and Borel-Caratheodory linearity**:
   Suppose for contradiction that every zero of the entire function `f(z) = P(z, exp z)` is a root
   of `P.leadingCoeff`. Since `f ≢ 0` (no nonzero bivariate polynomial vanishes on `(z, exp z)`),
   peeling off the finite order of `f` at each root of `P.leadingCoeff` via `dslope` gives a monic
   polynomial `Q ∈ ℂ[x]` and a zero-free entire function `h` with `f(z) = Q(z) * h(z)`.
   Since `ℂ` is simply connected, `h = exp ∘ g` for an entire `g : ℂ → ℂ` satisfying
   `(g z).re ≤ A + D * ‖z‖`. Applying the Schwarz lemma (`Complex.dist_le_div_mul_dist_of_mapsTo_ball`)
   to the Cayley transform `w ↦ (g w - g 0) / (2 M - (g w - g 0))` bounds `‖g z‖ ≤ C₁ + C₂ ‖z‖`,
   and Liouville's theorem on `dslope (dslope (g - g 0) 0) 0` forces `g(z) = c₀ + c₁ z`.
3. **Finite-difference rigidity (`poly_eq_poly_mul_geom_imp`)**:
   Evaluating `P(z, exp z) = Q(z) * exp(c₀ + c₁ z)` along `z = 2πi n` (`n : ℕ`) yields a polynomial
   identity `A(n) = B(n) * λ ^ n` with `λ = exp(2πi c₁) ≠ 0` and `B ≠ 0`. Applying the forward
   difference operator `A.natDegree + 1` times forces `λ = 1`, hence `c₁ = m ∈ ℤ`.
   Then `P(x, y)` must equal `C (C (exp c₀) * Q) * y ^ m` (`m ≥ 1`), which by primality of `J`
   and `C (C (exp c₀) * Q) ∉ J` forces `y ∈ J`, contradicting `y - 0 ∉ I`.
-/

namespace ExpClosed1D

open OMA.S_wpc_exponential_closedness
open scoped BigOperators

/- ### Part 1: Equivalence `PolyRing 1 ≃+* Polynomial (Polynomial ℂ)` and Pseudo-Division -/

private noncomputable def toPoly : PolyRing 1 →+* Polynomial (Polynomial ℂ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    (Sum.elim (fun _ => Polynomial.C Polynomial.X) (fun _ => Polynomial.X))

private noncomputable def fromPoly : Polynomial (Polynomial ℂ) →+* PolyRing 1 :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inl 0)))
    (MvPolynomial.X (Sum.inr 0))

private lemma fromPoly_toPoly (p : PolyRing 1) : fromPoly (toPoly p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [toPoly, fromPoly]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
  | mul_X p idx hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    rcases idx with i | i
    · fin_cases i; simp [toPoly, fromPoly]
    · fin_cases i; simp [toPoly, fromPoly]

private lemma toPoly_fromPoly_C (r : Polynomial ℂ) :
    toPoly (fromPoly (Polynomial.C r)) = Polynomial.C r := by
  induction r using Polynomial.induction_on' with
  | add r₁ r₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, h₁, h₂]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
    simp [fromPoly, toPoly]

private lemma toPoly_fromPoly (q : Polynomial (Polynomial ℂ)) : toPoly (fromPoly q) = q := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, toPoly_fromPoly_C]
    simp [fromPoly, toPoly]

private noncomputable def evalBiv (z w : ℂ) : Polynomial (Polynomial ℂ) →+* ℂ :=
  (Polynomial.evalRingHom w).comp (Polynomial.mapRingHom (Polynomial.evalRingHom z))

private lemma evalBiv_toPoly (z w : ℂ) (p : PolyRing 1) :
    evalBiv z w (toPoly p) = MvPolynomial.eval (Sum.elim (fun _ => z) (fun _ => w)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [evalBiv, toPoly]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p idx hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    rcases idx with i | i
    · fin_cases i; simp [evalBiv, toPoly]
    · fin_cases i; simp [evalBiv, toPoly]

private lemma evalBiv_eq_sum (z w : ℂ) (P : Polynomial (Polynomial ℂ)) :
    evalBiv z w P = ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).eval z * w ^ k := by
  simp only [evalBiv, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_evalRingHom,
    Polynomial.coe_mapRingHom]
  rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1)
    (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Polynomial.coeff_map]

private lemma C_not_mem_of_no_linear {J : Ideal (Polynomial (Polynomial ℂ))} (hprime : J.IsPrime)
    (hlin : ∀ c : ℂ, Polynomial.C (Polynomial.X - Polynomial.C c) ∉ J) :
    ∀ r : Polynomial ℂ, r ≠ 0 → Polynomial.C r ∉ J := by
  intro r
  suffices h : ∀ d : ℕ, ∀ r : Polynomial ℂ, r.natDegree = d → r ≠ 0 → Polynomial.C r ∉ J from
    h r.natDegree r rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro r hrdeg hr0 hmem
    by_cases hd0 : d = 0
    · let c : ℂ := r.coeff 0
      have hrC : r = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero (hrdeg.trans hd0)
      have hc0 : c ≠ 0 := fun hc => hr0 (by rw [hrC, hc, map_zero])
      have h1 : (1 : Polynomial (Polynomial ℂ)) ∈ J := by
        have hmul := J.mul_mem_left (Polynomial.C (Polynomial.C c⁻¹)) hmem
        rw [hrC, ← map_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one, map_one] at hmul
        exact hmul
      exact hprime.ne_top (J.eq_top_iff_one.mpr h1)
    · have hr_deg_ne : r.degree ≠ 0 := by
        intro h0
        exact hd0 (hrdeg.symm.trans (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)))
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root r hr_deg_ne
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hc
      have hq0 : q ≠ 0 := fun h0 => hr0 (by rw [hq, h0, mul_zero])
      have hqdeg : q.natDegree < d := by
        have h1 : (Polynomial.X - Polynomial.C c).natDegree = 1 := Polynomial.natDegree_X_sub_C c
        have hsum : r.natDegree = (Polynomial.X - Polynomial.C c).natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq0]
        omega
      rw [hq, map_mul] at hmem
      rcases hprime.mem_or_mem hmem with h1 | h2
      · exact hlin c h1
      · exact ih q.natDegree hqdeg q rfl hq0 h2

private lemma pseudo_div_in_J {J : Ideal (Polynomial (Polynomial ℂ))} {P : Polynomial (Polynomial ℂ)}
    (hPJ : P ∈ J) (hP0 : P ≠ 0)
    (hmin : ∀ Q ∈ J, Q ≠ 0 → P.natDegree ≤ Q.natDegree) :
    ∀ Q ∈ J, ∃ (k : ℕ) (A : Polynomial (Polynomial ℂ)),
      (Polynomial.C P.leadingCoeff) ^ k * Q = A * P := by
  suffices h : ∀ d : ℕ, ∀ Q ∈ J, Q.natDegree ≤ d →
      ∃ (k : ℕ) (A : Polynomial (Polynomial ℂ)),
        (Polynomial.C P.leadingCoeff) ^ k * Q = A * P from
    fun Q hQJ => h Q.natDegree Q hQJ le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro Q hQJ hQd
    by_cases hQ0 : Q = 0
    · exact ⟨0, 0, by simp [hQ0]⟩
    · have hPQ : P.natDegree ≤ Q.natDegree := hmin Q hQJ hQ0
      let B : Polynomial (Polynomial ℂ) :=
        Polynomial.C Q.leadingCoeff * Polynomial.X ^ (Q.natDegree - P.natDegree)
      let Q' : Polynomial (Polynomial ℂ) := Polynomial.C P.leadingCoeff * Q - B * P
      have hQ'J : Q' ∈ J := J.sub_mem (J.mul_mem_left _ hQJ) (J.mul_mem_left _ hPJ)
      by_cases hQ'0 : Q' = 0
      · refine ⟨1, B, ?_⟩
        rw [pow_one]
        exact sub_eq_zero.mp hQ'0
      · have hQ'lt : Q'.natDegree < Q.natDegree := by
          have hQpos : 0 < Q.natDegree := by
            by_contra h0
            have hQz : Q.natDegree = 0 := by omega
            have hPz : P.natDegree = 0 := by omega
            let a : Polynomial ℂ := P.leadingCoeff
            let b : Polynomial ℂ := Q.leadingCoeff
            have hQeq : Q = Polynomial.C b := by
              dsimp only [b]; rw [Polynomial.leadingCoeff, hQz]; exact Polynomial.eq_C_of_natDegree_eq_zero hQz
            have hPeq : P = Polynomial.C a := by
              dsimp only [a]; rw [Polynomial.leadingCoeff, hPz]; exact Polynomial.eq_C_of_natDegree_eq_zero hPz
            have : Q' = 0 := by
              change Polynomial.C a * Q - (Polynomial.C b * Polynomial.X ^ (Q.natDegree - P.natDegree)) * P = 0
              rw [hQz, hPz, Nat.sub_self, pow_zero, mul_one, hQeq, hPeq]
              ring
            exact hQ'0 this
          refine (Polynomial.natDegree_lt_iff_degree_lt hQ'0).mpr ?_
          rw [Polynomial.degree_lt_iff_coeff_zero]
          intro m hm
          have hmge : Q.natDegree ≤ m := by exact_mod_cast hm
          dsimp only [Q', B]
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow_mul']
          by_cases hmeq : m = Q.natDegree
          · subst hmeq
            rw [if_pos (Nat.sub_le _ _), show Q.natDegree - (Q.natDegree - P.natDegree) = P.natDegree by omega]
            rw [← Polynomial.leadingCoeff, ← Polynomial.leadingCoeff, mul_comm, sub_self]
          · have hmgt : Q.natDegree < m := lt_of_le_of_ne hmge (Ne.symm hmeq)
            have h1 : Q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hmgt
            have h2 : P.coeff (m - (Q.natDegree - P.natDegree)) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [h1, mul_zero, zero_sub, neg_eq_zero]
            split_ifs
            · rw [h2, mul_zero]
            · rw [mul_zero]
        have hQ'd : Q'.natDegree < d := lt_of_lt_of_le hQ'lt hQd
        obtain ⟨k, A', hA'⟩ := ih Q'.natDegree hQ'd Q' hQ'J le_rfl
        refine ⟨k + 1, A' + (Polynomial.C P.leadingCoeff) ^ k * B, ?_⟩
        have hexp : (Polynomial.C P.leadingCoeff) ^ k * Q' =
            (Polynomial.C P.leadingCoeff) ^ (k + 1) * Q - (Polynomial.C P.leadingCoeff) ^ k * B * P := by
          dsimp only [Q']
          ring
        rw [hA'] at hexp
        have hsum : (Polynomial.C P.leadingCoeff) ^ (k + 1) * Q =
            A' * P + (Polynomial.C P.leadingCoeff) ^ k * B * P := eq_add_of_sub_eq hexp.symm
        rw [hsum, add_mul]

/- ### Part 2: Entire Functions, Zero Factorization, Logarithm, and Borel-Caratheodory -/

private lemma evalBiv_exp_differentiable (P : Polynomial (Polynomial ℂ)) :
    Differentiable ℂ (fun z : ℂ => evalBiv z (Complex.exp z) P) := by
  have heq : (fun z : ℂ => evalBiv z (Complex.exp z) P) =
      fun z => ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).eval z * (Complex.exp z) ^ k :=
    funext fun z => evalBiv_eq_sum z (Complex.exp z) P
  rw [heq]
  refine Differentiable.fun_sum fun k _ => ?_
  exact ((P.coeff k).differentiable_aeval).mul (Complex.differentiable_exp.pow k)

private lemma poly_norm_le_exp (r : Polynomial ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖r.eval z‖ ≤ C * Real.exp ((r.natDegree : ℝ) * ‖z‖) := by
  let C : ℝ := ∑ k ∈ Finset.range (r.natDegree + 1), ‖r.coeff k‖
  refine ⟨C, Finset.sum_nonneg fun k _ => norm_nonneg _, fun z => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ k ∈ Finset.range (r.natDegree + 1), r.coeff k * z ^ k‖
      ≤ ∑ k ∈ Finset.range (r.natDegree + 1), ‖r.coeff k * z ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (r.natDegree + 1), ‖r.coeff k‖ * Real.exp ((r.natDegree : ℝ) * ‖z‖) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [norm_mul, norm_pow]
        have hk_le : k ≤ r.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hz_le : ‖z‖ ^ k ≤ Real.exp ((r.natDegree : ℝ) * ‖z‖) := by
          have h1 : ‖z‖ ≤ Real.exp ‖z‖ := le_trans (by linarith) (Real.add_one_le_exp ‖z‖)
          have h2 : ‖z‖ ^ k ≤ (Real.exp ‖z‖) ^ k := pow_le_pow_left₀ (norm_nonneg z) h1 k
          rw [← Real.exp_nat_mul] at h2
          refine le_trans h2 (Real.exp_le_exp.mpr ?_)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) (norm_nonneg z)
        exact mul_le_mul_of_nonneg_left hz_le (norm_nonneg _)
    _ = C * Real.exp ((r.natDegree : ℝ) * ‖z‖) := (Finset.sum_mul _ _ _).symm

private lemma evalBiv_exp_growth (P : Polynomial (Polynomial ℂ)) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ z : ℂ, ‖evalBiv z (Complex.exp z) P‖ ≤ C * Real.exp (D * ‖z‖) := by
  have hpoly : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℂ, ‖(P.coeff k).eval z‖ ≤ C * Real.exp (((P.coeff k).natDegree : ℝ) * ‖z‖) :=
    fun k => poly_norm_le_exp (P.coeff k)
  choose Ck hCk0 hCk using hpoly
  let N : ℕ := (Finset.range (P.natDegree + 1)).sup fun k => (P.coeff k).natDegree
  let C : ℝ := ∑ k ∈ Finset.range (P.natDegree + 1), Ck k
  let D : ℝ := (N : ℝ) + (P.natDegree : ℝ)
  refine ⟨C, D, Finset.sum_nonneg fun k _ => hCk0 k, by positivity, fun z => ?_⟩
  rw [evalBiv_eq_sum]
  calc ‖∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).eval z * (Complex.exp z) ^ k‖
      ≤ ∑ k ∈ Finset.range (P.natDegree + 1), ‖(P.coeff k).eval z * (Complex.exp z) ^ k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (P.natDegree + 1), Ck k * Real.exp (D * ‖z‖) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [norm_mul, norm_pow, Complex.norm_exp, ← Real.exp_nat_mul]
        have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hN_le : (P.coeff k).natDegree ≤ N :=
          Finset.le_sup (f := fun k => (P.coeff k).natDegree) hk
        have h1 := hCk k z
        have h2 : Real.exp ((k : ℝ) * z.re) ≤ Real.exp ((P.natDegree : ℝ) * ‖z‖) := by
          refine Real.exp_le_exp.mpr ?_
          calc (k : ℝ) * z.re ≤ (k : ℝ) * ‖z‖ :=
                mul_le_mul_of_nonneg_left (Complex.re_le_norm z) (Nat.cast_nonneg k)
            _ ≤ (P.natDegree : ℝ) * ‖z‖ :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) (norm_nonneg z)
        have h3 : ‖(P.coeff k).eval z‖ * Real.exp ((k : ℝ) * z.re) ≤
            (Ck k * Real.exp (((P.coeff k).natDegree : ℝ) * ‖z‖)) *
              Real.exp ((P.natDegree : ℝ) * ‖z‖) :=
          mul_le_mul h1 h2 (Real.exp_nonneg _) (mul_nonneg (hCk0 k) (Real.exp_nonneg _))
        refine le_trans h3 ?_
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hCk0 k)
        dsimp only [D]
        have hN' : ((P.coeff k).natDegree : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_le
        nlinarith [norm_nonneg z]
    _ = C * Real.exp (D * ‖z‖) := (Finset.sum_mul _ _ _).symm

private lemma poly_eq_zero_of_eval_nat {r : Polynomial ℂ} (h : ∀ n : ℕ, r.eval (n : ℂ) = 0) :
    r = 0 := by
  by_contra hr0
  have hsub : (Finset.range (r.natDegree + 1)).image (fun n : ℕ => (n : ℂ)) ⊆ r.roots.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨n, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr0).mpr (h n))
  have hinj : Function.Injective (fun n : ℕ => (n : ℂ)) := Nat.cast_injective
  have hcard1 : ((Finset.range (r.natDegree + 1)).image (fun n : ℕ => (n : ℂ))).card =
      r.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hcard2 : r.roots.toFinset.card ≤ r.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' r)
  have hle := Finset.card_le_card hsub
  omega

private lemma evalBiv_exp_ne_zero' {P : Polynomial (Polynomial ℂ)} (hP : P ≠ 0) :
    ∃ z : ℂ, evalBiv z (Complex.exp z) P ≠ 0 := by
  by_contra hall
  push Not at hall
  have hzero_on_ne : ∀ w : ℂ, w ≠ 0 →
      (∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (w ^ k) * P.coeff k) = 0 := by
    intro w hw
    let r : Polynomial ℂ := ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (w ^ k) * P.coeff k
    let z₀ : ℂ := Complex.log w
    have hz₀ : Complex.exp z₀ = w := Complex.exp_log hw
    have hroots : ∀ n : ℕ, r.eval (z₀ + (n : ℂ) * (2 * Real.pi * Complex.I)) = 0 := by
      intro n
      have hexp : Complex.exp (z₀ + (n : ℂ) * (2 * Real.pi * Complex.I)) = w := by
        rw [Complex.exp_add, hz₀, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
      have hev := hall (z₀ + (n : ℂ) * (2 * Real.pi * Complex.I))
      rw [hexp, evalBiv_eq_sum] at hev
      dsimp only [r]
      rw [Polynomial.eval_finset_sum]
      simpa [mul_comm] using hev
    let r' : Polynomial ℂ :=
      r.comp (Polynomial.C z₀ + Polynomial.C (2 * Real.pi * Complex.I) * Polynomial.X)
    have hr'0 : r' = 0 := poly_eq_zero_of_eval_nat fun n => by
      simp only [r', Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, mul_comm (2 * (Real.pi : ℂ) * Complex.I)]
      exact hroots n
    by_contra hr0
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
    have hdeg1 : (Polynomial.C z₀ + Polynomial.C (2 * Real.pi * Complex.I) * Polynomial.X).natDegree = 1 := by
      rw [add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul h2pi, Polynomial.natDegree_X]
    have hr'_ne : r' ≠ 0 := by
      intro h0
      have hsurj : ∀ u : ℂ, r.eval u = 0 := fun u => by
        let t : ℂ := (u - z₀) / (2 * Real.pi * Complex.I)
        have ht : z₀ + (2 * Real.pi * Complex.I) * t = u := by
          dsimp only [t]; field_simp [h2pi]; ring
        have hev := congrArg (fun q : Polynomial ℂ => q.eval t) h0
        simp only [r', Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at hev
        rwa [ht] at hev
      exact hr0 (poly_eq_zero_of_eval_nat fun n => hsurj n)
    exact hr'_ne hr'0
  -- For every `x : ℂ`, `P.map (evalRingHom x)` vanishes at every `w = (n + 1 : ℂ) ≠ 0`, hence is `0`!
  have hmap_zero : ∀ x : ℂ, P.map (Polynomial.evalRingHom x) = 0 := by
    intro x
    let q : Polynomial ℂ := P.map (Polynomial.evalRingHom x)
    have hq_shift : q.comp (Polynomial.X + 1) = 0 := by
      apply poly_eq_zero_of_eval_nat
      intro n
      have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h0 := congrArg (Polynomial.eval x) (hzero_on_ne ((n : ℂ) + 1) hne)
      simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_zero] at h0
      simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have hsum := evalBiv_eq_sum x ((n : ℂ) + 1) P
      simp only [evalBiv, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_evalRingHom,
        Polynomial.coe_mapRingHom] at hsum
      rw [hsum]
      simpa [mul_comm] using h0
    have hback : q = (q.comp (Polynomial.X + 1)).comp (Polynomial.X - 1) := by
      rw [Polynomial.comp_assoc]; simp
    change q = 0
    rw [hback, hq_shift, Polynomial.zero_comp]
  apply hP
  refine Polynomial.ext fun k => ?_
  apply poly_eq_zero_of_eval_nat
  intro n
  have := congrArg (fun q => q.coeff k) (hmap_zero (n : ℂ))
  simpa [Polynomial.coeff_map] using this

private lemma factor_point {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0) (z₀ : ℂ) :
    ∃ (k : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g z₀ ≠ 0 ∧ ∀ z : ℂ, f z = (z - z₀) ^ k * g z := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  obtain ⟨w, hw⟩ := hne
  have hne_top : analyticOrderAt f z₀ ≠ ⊤ := by
    have hord_w : analyticOrderAt f w = 0 := (han w (Set.mem_univ w)).analyticOrderAt_eq_zero.mpr hw
    have hne_w : analyticOrderAt f w ≠ ⊤ := by rw [hord_w]; exact ENat.coe_ne_top 0
    exact han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ w)
      (Set.mem_univ z₀) hne_w
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  suffices h : ∀ n : ℕ, ∀ f : ℂ → ℂ, Differentiable ℂ f → analyticOrderAt f z₀ = (n : ℕ∞) →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g z₀ ≠ 0 ∧ ∀ z : ℂ, f z = (z - z₀) ^ n * g z by
    obtain ⟨g, hg, hgz, hfeq⟩ := h n f hf hn.symm
    exact ⟨n, g, hg, hgz, hfeq⟩
  intro n
  induction n with
  | zero =>
    intro f hf hord
    have hfz0 : f z₀ ≠ 0 := (hf.analyticAt z₀).analyticOrderAt_eq_zero.mp hord
    exact ⟨f, hf, hfz0, fun z => by simp⟩
  | succ n ih =>
    intro f hf hord
    have hfz0 : f z₀ = 0 := by
      by_contra hne0
      have h0 := (hf.analyticAt z₀).analyticOrderAt_eq_zero.mpr hne0
      rw [hord] at h0
      exact Nat.succ_ne_zero n (Nat.cast_injective h0)
    let f₁ : ℂ → ℂ := dslope f z₀
    have hf₁ : Differentiable ℂ f₁ :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)
    have hfeq : ∀ z : ℂ, f z = (z - z₀) * f₁ z := fun z => by
      have := sub_smul_dslope f z₀ z
      rw [hfz0, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hord1 : analyticOrderAt f₁ z₀ = (n : ℕ∞) := by
      have heq_f : f = (fun z => z - z₀) * f₁ := funext hfeq
      have hsub_an : AnalyticAt ℂ (fun z : ℂ => z - z₀) z₀ :=
        (analyticAt_id (𝕜 := ℂ) (z := z₀)).sub analyticAt_const
      have hsub_ord : analyticOrderAt (fun z : ℂ => z - z₀) z₀ = 1 :=
        analyticOrderAt_id_sub_const_self (c := z₀)
      have hmul := analyticOrderAt_mul hsub_an (hf₁.analyticAt z₀)
      rw [← heq_f, hord, hsub_ord] at hmul
      have hadd : (1 : ℕ∞) + analyticOrderAt f₁ z₀ = (1 : ℕ∞) + (n : ℕ∞) := by
        rw [← hmul]; push_cast; ring
      exact WithTop.add_left_cancel (ENat.natCast_ne_top 1) hadd
    obtain ⟨g, hg, hgz, hf₁eq⟩ := ih f₁ hf₁ hord1
    refine ⟨g, hg, hgz, fun z => ?_⟩
    rw [hfeq z, hf₁eq z, pow_succ', mul_assoc]

private lemma factor_finite_zeros (S : Finset ℂ) :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → (∃ z, f z ≠ 0) → (∀ z, f z = 0 → z ∈ S) →
      ∃ (Q : Polynomial ℂ) (h : ℂ → ℂ),
        Q.Monic ∧ Differentiable ℂ h ∧ (∀ z, h z ≠ 0) ∧ ∀ z, f z = Q.eval z * h z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro f hf _ hzeros
    refine ⟨1, f, Polynomial.monic_one, hf, fun z hz => Finset.notMem_empty z (hzeros z hz),
      fun z => by simp⟩
  | @insert z₀ S hz₀ ih =>
    intro f hf hne hzeros
    obtain ⟨k, g, hg, hgz0, hfeq⟩ := factor_point hf hne z₀
    have hg_ne : ∃ z, g z ≠ 0 := ⟨z₀, hgz0⟩
    have hg_zeros : ∀ z, g z = 0 → z ∈ S := by
      intro z hgz
      have hfz : f z = 0 := by rw [hfeq z, hgz, mul_zero]
      rcases Finset.mem_insert.mp (hzeros z hfz) with rfl | hzS
      · exact absurd hgz hgz0
      · exact hzS
    obtain ⟨Q₁, h, hQ₁m, hh, hhne, hgeq⟩ := ih g hg hg_ne hg_zeros
    refine ⟨(Polynomial.X - Polynomial.C z₀) ^ k * Q₁, h,
      (Polynomial.monic_X_sub_C z₀).pow k |>.mul hQ₁m, hh, hhne, fun z => ?_⟩
    rw [hfeq z, hgeq z, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, mul_assoc]

private lemma exists_entire_log {h : ℂ → ℂ} (hh : Differentiable ℂ h) (hne : ∀ z, h z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z : ℂ, Complex.exp (g z) = h z := by
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) := by
    rw [IsSimplyConnected]
    exact (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace
  have hnot0 : (0 : ℂ) ∉ h '' Set.univ := by
    rintro ⟨z, _, hz⟩
    exact hne z hz
  obtain ⟨g, hg_cont, hcomp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ hh.continuous.continuousOn hnot0
  have hg_all : ∀ z : ℂ, Complex.exp (g z) = h z := fun z => hcomp (Set.mem_univ z)
  have hg_diff : Differentiable ℂ g := fun z => by
    have hcont_at : ContinuousAt g z := hg_cont.continuousAt Filter.univ_mem
    have hderiv := (Complex.hasDerivAt_exp (g z)).of_comp_left hcont_at (hh z).hasDerivAt
      (Complex.exp_ne_zero (g z)) (Filter.Eventually.of_forall hg_all)
    exact hderiv.differentiableAt
  exact ⟨g, hg_diff, hg_all⟩

private lemma norm_le_of_re_le {w : ℂ} {M : ℝ} (hM : 0 < M) (hre : w.re ≤ M) :
    ‖w‖ ≤ ‖(2 * (M : ℂ)) - w‖ := by
  have hsq : ‖w‖ ^ 2 ≤ ‖(2 * (M : ℂ)) - w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith
  nlinarith [norm_nonneg w, norm_nonneg ((2 * (M : ℂ)) - w)]

private lemma borel_caratheodory_linear {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {A D : ℝ} (hD : 0 ≤ D) (hre : ∀ z : ℂ, (g z).re ≤ A + D * ‖z‖) :
    ∀ z : ℂ, g z = g 0 + deriv g 0 * z := by
  let g₁ : ℂ → ℂ := fun z => g z - g 0
  have hg₁ : Differentiable ℂ g₁ := hg.sub_const (g 0)
  have hg₁0 : g₁ 0 = 0 := sub_self (g 0)
  let A₁ : ℝ := max 1 (A - (g 0).re)
  have hA₁_pos : 0 < A₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg₁_re : ∀ z : ℂ, (g₁ z).re ≤ A₁ + D * ‖z‖ := fun z => by
    have := hre z
    simp only [g₁, Complex.sub_re]
    linarith [le_max_right 1 (A - (g 0).re)]
  -- Linear norm bound on `g₁` via the Cayley transform + Schwarz lemma
  have hbound : ∀ z : ℂ, ‖g₁ z‖ ≤ 2 * A₁ + 2 * D * (2 * ‖z‖ + 1) := by
    intro z
    let R : ℝ := 2 * ‖z‖ + 1
    have hR : 0 < R := by positivity
    let M : ℝ := A₁ + D * R
    have hM : 0 < M := by positivity
    let φ : ℂ → ℂ := fun w => g₁ w / ((2 * (M : ℂ)) - g₁ w)
    have hden_ne : ∀ w ∈ Metric.ball (0 : ℂ) R, (2 * (M : ℂ)) - g₁ w ≠ 0 := by
      intro w hw
      have hwR : ‖w‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball] using hw)
      have hre_w : (g₁ w).re ≤ M := le_trans (hg₁_re w) (by dsimp only [M]; nlinarith)
      intro h0
      have hre0 := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre0
      linarith
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 R) := fun w hw =>
      ((hg₁ w).div (differentiableAt_const _ |>.sub (hg₁ w)) (hden_ne w hw)).differentiableWithinAt
    have hφ0 : φ 0 = 0 := by simp [φ, hg₁0]
    have hmaps : Set.MapsTo φ (Metric.ball 0 R) (Metric.closedBall (φ 0) 1) := by
      intro w hw
      rw [hφ0, Metric.mem_closedBall, dist_zero_right]
      have hwR : ‖w‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball] using hw)
      have hre_w : (g₁ w).re ≤ M := le_trans (hg₁_re w) (by dsimp only [M]; nlinarith)
      dsimp only [φ]
      rw [norm_div, div_le_one (norm_pos_iff.mpr (hden_ne w hw))]
      exact norm_le_of_re_le hM hre_w
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [R]; linarith [norm_nonneg z]
    have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hφ_diff hmaps hz_ball
    rw [hφ0, dist_zero_right, dist_zero_right] at hschwarz
    have hφz_le : ‖φ z‖ ≤ 1 / 2 := by
      refine le_trans hschwarz ?_
      dsimp only [R]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [norm_nonneg z]
    have h1_add_ne : 1 + φ z ≠ 0 := by
      intro h0
      have hφ_neg : φ z = -1 := by linear_combination h0
      rw [hφ_neg, norm_neg, norm_one] at hφz_le
      linarith
    have h1_add_ge : (1 : ℝ) / 2 ≤ ‖1 + φ z‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖φ z‖ ≤ ‖(1 : ℂ) + φ z‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-φ z)
        simpa [sub_neg_eq_add, norm_neg] using this
      rw [norm_one] at htri
      linarith
    have hg₁_eq : g₁ z = (2 * (M : ℂ)) * φ z / (1 + φ z) := by
      have hden := hden_ne z hz_ball
      have hmul : φ z * ((2 * (M : ℂ)) - g₁ z) = g₁ z := div_mul_cancel₀ _ hden
      rw [eq_div_iff h1_add_ne]
      linear_combination -hmul
    rw [hg₁_eq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hM)]
    have hnum : 2 * M * ‖φ z‖ ≤ 2 * M * (1 / 2) :=
      mul_le_mul_of_nonneg_left hφz_le (by positivity)
    have hdiv : 2 * M * ‖φ z‖ / ‖1 + φ z‖ ≤ (2 * M * (1 / 2)) / (1 / 2) :=
      div_le_div₀ (by positivity) hnum (by norm_num) h1_add_ge
    have hsimp : (2 * M * (1 / 2)) / (1 / 2) = 2 * M := by ring
    rw [hsimp] at hdiv
    dsimp only [M, R] at hdiv
    linarith
  -- Apply Liouville's theorem to `q = dslope (dslope g₁ 0) 0`
  let q₁ : ℂ → ℂ := dslope g₁ 0
  have hq₁ : Differentiable ℂ q₁ :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hg₁.differentiableOn)
  let q₂ : ℂ → ℂ := dslope q₁ 0
  have hq₂ : Differentiable ℂ q₂ :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hq₁.differentiableOn)
  have hq₂_bound_far : ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖q₂ z‖ ≤ (2 * A₁ + 2 * D + 4 * D + ‖deriv g₁ 0‖) / ‖z‖ := by
    intro z hz1
    have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz1; linarith
    have hq₁_z : q₁ z = g₁ z / z := by
      simp only [q₁, dslope_of_ne _ hz0, slope_def_field, hg₁0, sub_zero]
    have hq₁_0 : q₁ 0 = deriv g₁ 0 := dslope_same g₁ 0
    have hq₂_z : q₂ z = (g₁ z / z - deriv g₁ 0) / z := by
      simp only [q₂, dslope_of_ne _ hz0, slope_def_field, hq₁_z, hq₁_0, sub_zero]
    rw [hq₂_z, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg z)
    calc ‖g₁ z / z - deriv g₁ 0‖
        ≤ ‖g₁ z / z‖ + ‖deriv g₁ 0‖ := norm_sub_le _ _
      _ = ‖g₁ z‖ / ‖z‖ + ‖deriv g₁ 0‖ := by rw [norm_div]
      _ ≤ (2 * A₁ + 2 * D * (2 * ‖z‖ + 1)) / ‖z‖ + ‖deriv g₁ 0‖ := by
          gcongr; exact hbound z
      _ ≤ (2 * A₁ + 2 * D + 4 * D) + ‖deriv g₁ 0‖ := by
          have h1 : (2 * A₁ + 2 * D * (2 * ‖z‖ + 1)) / ‖z‖ ≤ 2 * A₁ + 2 * D + 4 * D := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          linarith
  have hq₂_bdd : Bornology.IsBounded (Set.range q₂) := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hq₂.continuous.continuousOn
    let B : ℝ := max (max M₀ 0) (2 * A₁ + 2 * D + 4 * D + ‖deriv g₁ 0‖)
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨B, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hz : ‖z‖ ≤ 1
    · exact le_trans (hM₀ z (by simpa [Metric.mem_closedBall] using hz))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    · have hz1 : 1 ≤ ‖z‖ := le_of_not_ge hz
      have hle := hq₂_bound_far z hz1
      have hdiv : (2 * A₁ + 2 * D + 4 * D + ‖deriv g₁ 0‖) / ‖z‖ ≤
          2 * A₁ + 2 * D + 4 * D + ‖deriv g₁ 0‖ :=
        div_le_self (by positivity) hz1
      exact le_trans (le_trans hle hdiv) (le_max_right _ _)
  have hq₂_const : ∀ z : ℂ, q₂ z = q₂ 0 := fun z =>
    hq₂.apply_eq_apply_of_bounded hq₂_bdd z 0
  have hq₂_zero : q₂ 0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖q₂ 0‖ := norm_pos_iff.mpr hne
    let K : ℝ := 2 * A₁ + 2 * D + 4 * D + ‖deriv g₁ 0‖
    let R : ℝ := max 1 (K / ‖q₂ 0‖ + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hle := hq₂_bound_far (R : ℂ) (by simpa [Real.norm_of_nonneg (le_of_lt hRpos)] using hR1)
    rw [hq₂_const (R : ℂ), Complex.norm_real, Real.norm_of_nonneg (le_of_lt hRpos)] at hle
    have hlt : K / R < ‖q₂ 0‖ := by
      rw [div_lt_iff₀ hRpos]
      have hR2 : K / ‖q₂ 0‖ + 1 ≤ R := le_max_right _ _
      have := mul_le_mul_of_nonneg_right hR2 (le_of_lt hpos)
      rw [add_mul, div_mul_cancel₀ K (ne_of_gt hpos)] at this
      linarith
    linarith
  intro z
  have hq₂z : q₂ z = 0 := (hq₂_const z).trans hq₂_zero
  have hq₁z : q₁ z = deriv g₁ 0 := by
    have hq10 : q₁ 0 = deriv g₁ 0 := dslope_same g₁ 0
    have := sub_smul_dslope q₁ 0 z
    change (z - 0) • q₂ z = q₁ z - q₁ 0 at this
    rw [hq₂z, smul_zero, hq10] at this
    exact (sub_eq_zero.mp this.symm)
  have hg₁z : g₁ z = deriv g₁ 0 * z := by
    have := sub_smul_dslope g₁ 0 z
    change (z - 0) • q₁ z = g₁ z - g₁ 0 at this
    rw [hq₁z, hg₁0, sub_zero, sub_zero, smul_eq_mul, mul_comm] at this
    exact this.symm
  have hd_eq : deriv g₁ 0 = deriv g 0 := deriv_sub_const (g 0)
  rw [hd_eq] at hg₁z
  dsimp only [g₁] at hg₁z
  linear_combination hg₁z

private lemma div_monic_growth {f h : ℂ → ℂ} {Q : Polynomial ℂ} (hQm : Q.Monic)
    (hh_cont : Continuous h) (hfeq : ∀ z : ℂ, f z = Q.eval z * h z)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hf_le : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (D * ‖z‖)) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, ‖h z‖ ≤ M * Real.exp (D * ‖z‖) := by
  let S : ℝ := ∑ k ∈ Finset.range Q.natDegree, ‖Q.coeff k‖
  let R₀ : ℝ := max 1 (S + 1)
  have hR₀1 : 1 ≤ R₀ := le_max_left _ _
  have hQ_ge : ∀ z : ℂ, R₀ ≤ ‖z‖ → 1 ≤ ‖Q.eval z‖ := by
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := le_trans hR₀1 hz
    by_cases hd0 : Q.natDegree = 0
    · have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQm hd0
      simp [hQ1]
    · have hsplit : Q.eval z = z ^ Q.natDegree +
          ∑ k ∈ Finset.range Q.natDegree, Q.coeff k * z ^ k := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
        have hlead : Q.coeff Q.natDegree = 1 := hQm
        rw [hlead, one_mul]
      have hrest : ‖∑ k ∈ Finset.range Q.natDegree, Q.coeff k * z ^ k‖ ≤
          S * ‖z‖ ^ (Q.natDegree - 1) := by
        calc ‖∑ k ∈ Finset.range Q.natDegree, Q.coeff k * z ^ k‖
            ≤ ∑ k ∈ Finset.range Q.natDegree, ‖Q.coeff k * z ^ k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range Q.natDegree, ‖Q.coeff k‖ * ‖z‖ ^ (Q.natDegree - 1) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [norm_mul, norm_pow]
              have hk' : k ≤ Q.natDegree - 1 := by
                have := Finset.mem_range.mp hk; omega
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hk') (norm_nonneg _)
          _ = S * ‖z‖ ^ (Q.natDegree - 1) := (Finset.sum_mul _ _ _).symm
      have htri : ‖z‖ ^ Q.natDegree - ‖∑ k ∈ Finset.range Q.natDegree, Q.coeff k * z ^ k‖ ≤
          ‖Q.eval z‖ := by
        rw [hsplit]
        have := norm_sub_norm_le (z ^ Q.natDegree) (-(∑ k ∈ Finset.range Q.natDegree, Q.coeff k * z ^ k))
        simpa [sub_neg_eq_add, norm_neg, norm_pow] using this
      have hpow : ‖z‖ ^ Q.natDegree = ‖z‖ * ‖z‖ ^ (Q.natDegree - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)]
      have hpow_ge1 : 1 ≤ ‖z‖ ^ (Q.natDegree - 1) := one_le_pow₀ hz1
      have hzS : S + 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hz
      nlinarith
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    hh_cont.continuousOn
  let M : ℝ := max (max M₀ 0) C + 1
  refine ⟨M, by positivity, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ R₀
  · have h1 : ‖h z‖ ≤ M₀ := hM₀ z (by simpa [Metric.mem_closedBall] using hz)
    have h2 : M₀ ≤ M := by dsimp only [M]; linarith [le_max_left (max M₀ 0) C, le_max_left M₀ 0]
    have h3 : (1 : ℝ) ≤ Real.exp (D * ‖z‖) := Real.one_le_exp (mul_nonneg hD (norm_nonneg z))
    have hMpos : 0 ≤ M := by positivity
    nlinarith
  · have hQ1 : 1 ≤ ‖Q.eval z‖ := hQ_ge z (le_of_not_ge hz)
    have hfn : ‖f z‖ = ‖Q.eval z‖ * ‖h z‖ := by rw [hfeq z, norm_mul]
    have hle : ‖h z‖ ≤ ‖f z‖ := by rw [hfn]; nlinarith [norm_nonneg (h z)]
    have hCM : C ≤ M := by dsimp only [M]; linarith [le_max_right (max M₀ 0) C]
    exact le_trans hle (le_trans (hf_le z) (mul_le_mul_of_nonneg_right hCM (Real.exp_nonneg _)))

/- ### Part 3: Forward-Difference Rigidity and Final Proof -/

private def fwdDiff (φ : ℕ → ℂ) : ℕ → ℂ := fun n => φ (n + 1) - φ n

private lemma natDegree_X_add_one_pow (i : ℕ) :
    ((Polynomial.X + 1 : Polynomial ℂ) ^ i).natDegree = i := by
  have h1 : (Polynomial.X + 1 : Polynomial ℂ) = Polynomial.X + Polynomial.C 1 := by simp
  rw [h1, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]

private lemma coeff_X_add_one_pow_self (i : ℕ) :
    ((Polynomial.X + 1 : Polynomial ℂ) ^ i).coeff i = 1 := by
  have h1 : (Polynomial.X + 1 : Polynomial ℂ) = Polynomial.X + Polynomial.C 1 := by simp
  have hmon : ((Polynomial.X + 1 : Polynomial ℂ) ^ i).Monic := by
    rw [h1]; exact (Polynomial.monic_X_add_C 1).pow i
  have hlead := hmon.leadingCoeff
  rwa [Polynomial.leadingCoeff, natDegree_X_add_one_pow] at hlead

private lemma fwdDiff_iter_poly (A : Polynomial ℂ) :
    ∀ n : ℕ, (fwdDiff^[A.natDegree + 1] (fun k : ℕ => A.eval (k : ℂ))) n = 0 := by
  suffices h : ∀ d : ℕ, ∀ A : Polynomial ℂ, A.natDegree ≤ d →
      ∀ n : ℕ, (fwdDiff^[d + 1] (fun k : ℕ => A.eval (k : ℂ))) n = 0 from
    h A.natDegree A le_rfl
  intro d
  induction d with
  | zero =>
    intro A hA n
    let c : ℂ := A.coeff 0
    have hAc : A = Polynomial.C c :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hA)
    rw [Function.iterate_one]
    simp only [fwdDiff, hAc, Polynomial.eval_C, sub_self]
  | succ d ih =>
    intro A hA n
    let A₁ : Polynomial ℂ := A.comp (Polynomial.X + 1) - A
    have hstep : fwdDiff (fun k : ℕ => A.eval (k : ℂ)) = fun k : ℕ => A₁.eval (k : ℂ) := by
      funext k
      simp only [fwdDiff, A₁, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_one]
    have hA₁_deg : A₁.natDegree ≤ d := by
      by_cases h0 : A₁ = 0
      · simp [h0]
      · refine Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr ?_)
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        have hmge : d + 1 ≤ m := by exact_mod_cast hm
        have hcomp_eq : A.comp (Polynomial.X + 1) =
            ∑ i ∈ Finset.range (A.natDegree + 1), Polynomial.C (A.coeff i) * (Polynomial.X + 1) ^ i := by
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow A]
          simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.pow_comp]
        dsimp only [A₁]
        rw [Polynomial.coeff_sub, hcomp_eq, Polynomial.finsetSum_coeff]
        by_cases hmeq : m = d + 1
        · subst hmeq
          have hsum_single : (∑ i ∈ Finset.range (A.natDegree + 1),
              (Polynomial.C (A.coeff i) * (Polynomial.X + 1) ^ i).coeff (d + 1)) = A.coeff (d + 1) := by
            by_cases hAd : A.natDegree = d + 1
            · rw [hAd, Finset.sum_range_succ]
              have hlt : ∑ i ∈ Finset.range (d + 1),
                  (Polynomial.C (A.coeff i) * (Polynomial.X + 1) ^ i).coeff (d + 1) = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                rw [Polynomial.coeff_C_mul]
                have hi_lt : ((Polynomial.X + 1 : Polynomial ℂ) ^ i).natDegree < d + 1 := by
                  rw [natDegree_X_add_one_pow]; exact Finset.mem_range.mp hi
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi_lt, mul_zero]
              rw [hlt, zero_add, Polynomial.coeff_C_mul, coeff_X_add_one_pow_self, mul_one]
            · have hAlt : A.natDegree < d + 1 := lt_of_le_of_ne hA hAd
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hAlt]
              refine Finset.sum_eq_zero fun i hi => ?_
              rw [Polynomial.coeff_C_mul]
              have hi_lt : ((Polynomial.X + 1 : Polynomial ℂ) ^ i).natDegree < d + 1 := by
                rw [natDegree_X_add_one_pow]
                exact lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hAlt
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi_lt, mul_zero]
          rw [hsum_single, sub_self]
        · have hmgt : d + 1 < m := lt_of_le_of_ne hmge (Ne.symm hmeq)
          have h1 : A.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA hmgt)
          have h2 : ∑ i ∈ Finset.range (A.natDegree + 1),
              (Polynomial.C (A.coeff i) * (Polynomial.X + 1) ^ i).coeff m = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            rw [Polynomial.coeff_C_mul]
            have hi_lt : ((Polynomial.X + 1 : Polynomial ℂ) ^ i).natDegree < m := by
              rw [natDegree_X_add_one_pow]
              exact lt_of_le_of_lt (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hA) hmgt
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi_lt, mul_zero]
          rw [h1, h2, sub_self]
    rw [Function.iterate_succ_apply, hstep]
    exact ih A₁ hA₁_deg n

private lemma fwdDiff_iter_poly_mul_geom {lam : ℂ} (hlam : lam ≠ 1) :
    ∀ N : ℕ, ∀ B : Polynomial ℂ, B ≠ 0 →
      ∃ B' : Polynomial ℂ, B' ≠ 0 ∧
        fwdDiff^[N] (fun k : ℕ => B.eval (k : ℂ) * lam ^ k) =
          fun k : ℕ => B'.eval (k : ℂ) * lam ^ k := by
  intro N
  induction N with
  | zero =>
    intro B hB
    exact ⟨B, hB, rfl⟩
  | succ N ih =>
    intro B hB
    let B₁ : Polynomial ℂ := Polynomial.C lam * B.comp (Polynomial.X + 1) - B
    have hstep : fwdDiff (fun k : ℕ => B.eval (k : ℂ) * lam ^ k) =
        fun k : ℕ => B₁.eval (k : ℂ) * lam ^ k := by
      funext k
      simp only [fwdDiff, B₁, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    have hB₁_ne : B₁ ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : Polynomial ℂ => q.coeff B.natDegree) h0
      simp only [B₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hc
      have hcomp_coeff : (B.comp (Polynomial.X + 1)).coeff B.natDegree = B.leadingCoeff := by
        have hcomp_eq : B.comp (Polynomial.X + 1) =
            ∑ i ∈ Finset.range (B.natDegree + 1), Polynomial.C (B.coeff i) * (Polynomial.X + 1) ^ i := by
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow B]
          simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.pow_comp]
        rw [hcomp_eq, Polynomial.finsetSum_coeff, Finset.sum_range_succ]
        have hlt : ∑ i ∈ Finset.range B.natDegree,
            (Polynomial.C (B.coeff i) * (Polynomial.X + 1) ^ i).coeff B.natDegree = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Polynomial.coeff_C_mul]
          have hi_lt : ((Polynomial.X + 1 : Polynomial ℂ) ^ i).natDegree < B.natDegree := by
            rw [natDegree_X_add_one_pow]; exact Finset.mem_range.mp hi
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi_lt, mul_zero]
        rw [hlt, zero_add, Polynomial.coeff_C_mul, coeff_X_add_one_pow_self, mul_one,
          Polynomial.leadingCoeff]
      rw [hcomp_coeff, ← Polynomial.leadingCoeff] at hc
      have hfac : (lam - 1) * B.leadingCoeff = 0 := by linear_combination hc
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hlam (sub_eq_zero.mp h1)
      · exact Polynomial.leadingCoeff_ne_zero.mpr hB h2
    rw [Function.iterate_succ_apply, hstep]
    exact ih B₁ hB₁_ne

private lemma poly_eq_poly_mul_geom_imp {A B : Polynomial ℂ} (hB : B ≠ 0) {lam : ℂ} (hlam0 : lam ≠ 0)
    (heq : ∀ n : ℕ, A.eval (n : ℂ) = B.eval (n : ℂ) * lam ^ n) : lam = 1 := by
  by_contra hlam1
  obtain ⟨B', hB'0, hiter⟩ := fwdDiff_iter_poly_mul_geom hlam1 (A.natDegree + 1) B hB
  have hfn : (fun k : ℕ => A.eval (k : ℂ)) = fun k : ℕ => B.eval (k : ℂ) * lam ^ k :=
    funext heq
  have hzero : ∀ n : ℕ, B'.eval (n : ℂ) = 0 := by
    intro n
    have h1 := fwdDiff_iter_poly A n
    rw [hfn, hiter] at h1
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero n hlam0)
  exact hB'0 (poly_eq_zero_of_eval_nat hzero)

end ExpClosed1D

theorem OMA.solution : OMA.R_wpc_exponential_closedness_R1.H1 := by
  intro I hIbot hIprime hprod haddC hmulC _ _ _
  classical
  let J : Ideal (Polynomial (Polynomial ℂ)) := I.comap ExpClosed1D.fromPoly
  have hJprime : J.IsPrime := Ideal.IsPrime.comap ExpClosed1D.fromPoly
  have hJlin : ∀ c : ℂ, Polynomial.C (Polynomial.X - Polynomial.C c) ∉ J := by
    intro c hmem
    have hI : ExpClosed1D.fromPoly (Polynomial.C (Polynomial.X - Polynomial.C c)) ∈ I := hmem
    have heq : ExpClosed1D.fromPoly (Polynomial.C (Polynomial.X - Polynomial.C c)) =
        MvPolynomial.X (Sum.inl 0) - MvPolynomial.C c := by
      simp [ExpClosed1D.fromPoly]
    rw [heq] at hI
    exact haddC 0 c hI
  have hJX : Polynomial.X ∉ J := by
    intro hmem
    have hI : ExpClosed1D.fromPoly Polynomial.X ∈ I := hmem
    have hX0 : MvPolynomial.X (Sum.inr 0) - MvPolynomial.C (0 : ℂ) ∈ I := by
      simpa [ExpClosed1D.fromPoly] using hI
    exact hmulC 0 0 hX0
  have hCnot : ∀ r : Polynomial ℂ, r ≠ 0 → Polynomial.C r ∉ J :=
    ExpClosed1D.C_not_mem_of_no_linear hJprime hJlin
  have hex_nz : ∃ d : ℕ, ∃ P ∈ J, P ≠ 0 ∧ P.natDegree = d := by
    have hex_I : ∃ p ∈ I, p ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hIbot (le_bot_iff.mp fun p hp => Ideal.mem_bot.mpr (hno p hp))
    obtain ⟨p, hpI, hp0⟩ := hex_I
    let P := ExpClosed1D.toPoly p
    have hPJ : P ∈ J := by
      change ExpClosed1D.fromPoly (ExpClosed1D.toPoly p) ∈ I
      rwa [ExpClosed1D.fromPoly_toPoly]
    have hP0 : P ≠ 0 := fun h => hp0 (by
      rw [← ExpClosed1D.fromPoly_toPoly p]
      change ExpClosed1D.fromPoly P = 0
      rw [h, map_zero])
    exact ⟨P.natDegree, P, hPJ, hP0, rfl⟩
  let d₀ := Nat.find hex_nz
  obtain ⟨P, hPJ, hP0, hPdeg⟩ := Nat.find_spec hex_nz
  have hmin : ∀ Q ∈ J, Q ≠ 0 → P.natDegree ≤ Q.natDegree := by
    intro Q hQJ hQ0
    rw [hPdeg]
    exact Nat.find_min' hex_nz ⟨Q, hQJ, hQ0, rfl⟩
  have hPdeg_pos : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : P.natDegree = 0 := by omega
    have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc0 : P.coeff 0 ≠ 0 := fun h => hP0 (by rw [hPC, h, map_zero])
    exact hCnot (P.coeff 0) hc0 (hPC ▸ hPJ)
  -- Main claim: `∃ z : ℂ, evalBiv z (exp z) P = 0 ∧ P.leadingCoeff.eval z ≠ 0`
  have hex_root : ∃ z : ℂ, ExpClosed1D.evalBiv z (Complex.exp z) P = 0 ∧
      P.leadingCoeff.eval z ≠ 0 := by
    by_contra hno
    push Not at hno
    let f : ℂ → ℂ := fun z => ExpClosed1D.evalBiv z (Complex.exp z) P
    have hf_diff : Differentiable ℂ f := ExpClosed1D.evalBiv_exp_differentiable P
    have hf_ne : ∃ z : ℂ, f z ≠ 0 := ExpClosed1D.evalBiv_exp_ne_zero' hP0
    have hlead0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    let S : Finset ℂ := P.leadingCoeff.roots.toFinset
    have hf_zeros : ∀ z : ℂ, f z = 0 → z ∈ S := fun z hz =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlead0).mpr (hno z hz))
    obtain ⟨Q, h, hQm, hh_diff, hh_ne, hfeq⟩ :=
      ExpClosed1D.factor_finite_zeros S f hf_diff hf_ne hf_zeros
    obtain ⟨C, D, hC0, hD0, hf_le⟩ := ExpClosed1D.evalBiv_exp_growth P
    obtain ⟨M, hMpos, hh_le⟩ :=
      ExpClosed1D.div_monic_growth hQm hh_diff.continuous hfeq hC0 hD0 hf_le
    obtain ⟨g, hg_diff, hge⟩ := ExpClosed1D.exists_entire_log hh_diff hh_ne
    have hgre : ∀ z : ℂ, (g z).re ≤ Real.log M + D * ‖z‖ := by
      intro z
      have h1 : Real.exp (g z).re = ‖h z‖ := by rw [← hge z, Complex.norm_exp]
      have h2 : Real.exp (g z).re ≤ Real.exp (Real.log M + D * ‖z‖) := by
        rw [h1, Real.exp_add, Real.exp_log hMpos]
        exact hh_le z
      exact Real.exp_le_exp.mp h2
    have hglin := ExpClosed1D.borel_caratheodory_linear hg_diff hD0 hgre
    let c₀ : ℂ := g 0
    let c₁ : ℂ := deriv g 0
    have hfid : ∀ z : ℂ, ExpClosed1D.evalBiv z (Complex.exp z) P =
        Q.eval z * Complex.exp (c₀ + c₁ * z) := fun z => by
      change f z = _
      rw [hfeq z, ← hge z, hglin z]
    -- Evaluate at `z = 2πi * n` (`n : ℕ`) to force `exp (2πi * c₁) = 1`
    let ω : ℂ := 2 * Real.pi * Complex.I
    have hω0 : ω ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    let A : Polynomial ℂ :=
      (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k).comp (Polynomial.C ω * Polynomial.X)
    let B : Polynomial ℂ :=
      Polynomial.C (Complex.exp c₀) * Q.comp (Polynomial.C ω * Polynomial.X)
    have hB0 : B ≠ 0 := by
      intro h0
      have hQcomp0 : Q.comp (Polynomial.C ω * Polynomial.X) = 0 := by
        have := congrArg (fun q => Polynomial.C (Complex.exp c₀)⁻¹ * q) h0
        simp only [B, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Complex.exp_ne_zero c₀),
          map_one, one_mul, mul_zero] at this
        exact this
      have hQ0 : Q = 0 := by
        have hback : Q = (Q.comp (Polynomial.C ω * Polynomial.X)).comp (Polynomial.C ω⁻¹ * Polynomial.X) := by
          rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
            ← mul_assoc, ← map_mul, mul_inv_cancel₀ hω0, map_one, one_mul, Polynomial.comp_X]
        rw [hback, hQcomp0, Polynomial.zero_comp]
      exact hQm.ne_zero hQ0
    let lam : ℂ := Complex.exp (c₁ * ω)
    have heq_nat : ∀ n : ℕ, A.eval (n : ℂ) = B.eval (n : ℂ) * lam ^ n := by
      intro n
      have hexp1 : Complex.exp (ω * (n : ℂ)) = 1 := by
        rw [mul_comm, Complex.exp_nat_mul]
        dsimp only [ω]
        rw [Complex.exp_two_pi_mul_I, one_pow]
      have h1 := hfid (ω * (n : ℂ))
      rw [hexp1, ExpClosed1D.evalBiv_eq_sum] at h1
      have hA : A.eval (n : ℂ) = ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).eval (ω * (n : ℂ)) * 1 ^ k := by
        simp [A, Polynomial.eval_comp, Polynomial.eval_finset_sum]
      rw [hA, h1]
      simp only [B, lam, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
      rw [Complex.exp_add, ← Complex.exp_nat_mul]
      have hmul : (n : ℂ) * (c₁ * ω) = c₁ * (ω * (n : ℂ)) := by ring
      rw [hmul]; ring
    have hlam1 : lam = 1 :=
      ExpClosed1D.poly_eq_poly_mul_geom_imp hB0 (Complex.exp_ne_zero _) heq_nat
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hlam1
    have hc₁_eq : c₁ = (m : ℂ) := by
      have hm' : c₁ * ω = (m : ℂ) * ω := by dsimp only [ω]; linear_combination hm
      exact mul_right_cancel₀ hω0 hm'
    -- Now `P(z, exp z) = exp c₀ * Q(z) * (exp z) ^ m` for all `z : ℂ`!
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · -- Nonnegative integer `m = k`
      let P' : Polynomial (Polynomial ℂ) :=
        P - Polynomial.C (Polynomial.C (Complex.exp c₀) * Q) * Polynomial.X ^ k
      have hP'0 : P' = 0 := by
        by_contra hne
        obtain ⟨z, hz⟩ := ExpClosed1D.evalBiv_exp_ne_zero' hne
        apply hz
        dsimp only [P']
        rw [map_sub, hfid z, hc₁_eq, Int.cast_natCast, Complex.exp_add,
          Complex.exp_nat_mul, map_mul, map_pow]
        simp only [ExpClosed1D.evalBiv, RingHom.coe_comp, Function.comp_apply,
          Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.map_C,
          Polynomial.eval_C, Polynomial.map_X, Polynomial.eval_X, Polynomial.eval_mul,
          Polynomial.eval_C]
        ring
      have hP_eq : P = Polynomial.C (Polynomial.C (Complex.exp c₀) * Q) * Polynomial.X ^ k :=
        sub_eq_zero.mp hP'0
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, mul_one] at hP_eq
        have hdeg0 : P.natDegree = 0 := by rw [hP_eq, Polynomial.natDegree_C]
        omega
      have hCQ_ne : Polynomial.C (Complex.exp c₀) * Q ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr (Complex.exp_ne_zero c₀)) hQm.ne_zero
      rw [hP_eq] at hPJ
      rcases hJprime.mem_or_mem hPJ with h1 | h2
      · exact hCnot _ hCQ_ne h1
      · exact hJX (hJprime.mem_of_pow_mem k h2)
    · -- Negative integer `m = -k` (`k ≥ 1`)
      by_cases hk0 : k = 0
      · subst hk0
        let P' : Polynomial (Polynomial ℂ) :=
          P - Polynomial.C (Polynomial.C (Complex.exp c₀) * Q)
        have hP'0 : P' = 0 := by
          by_contra hne
          obtain ⟨z, hz⟩ := ExpClosed1D.evalBiv_exp_ne_zero' hne
          apply hz
          dsimp only [P']
          rw [map_sub, hfid z, hc₁_eq]
          simp only [Nat.cast_zero, neg_zero, Int.cast_zero, zero_mul, add_zero,
            ExpClosed1D.evalBiv, RingHom.coe_comp, Function.comp_apply,
            Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.map_C,
            Polynomial.eval_C, Polynomial.eval_mul]
          ring
        have hP_eq : P = Polynomial.C (Polynomial.C (Complex.exp c₀) * Q) := sub_eq_zero.mp hP'0
        have hdeg0 : P.natDegree = 0 := by rw [hP_eq, Polynomial.natDegree_C]
        omega
      · let P' : Polynomial (Polynomial ℂ) :=
          P * Polynomial.X ^ k - Polynomial.C (Polynomial.C (Complex.exp c₀) * Q)
        have hP'0 : P' = 0 := by
          by_contra hne
          obtain ⟨z, hz⟩ := ExpClosed1D.evalBiv_exp_ne_zero' hne
          apply hz
          dsimp only [P']
          rw [map_sub, map_mul, map_pow, hfid z, hc₁_eq, Int.cast_neg, Int.cast_natCast,
            Complex.exp_add]
          have hinv : Complex.exp (-(k : ℂ) * z) * (Complex.exp z) ^ k = 1 := by
            rw [← Complex.exp_nat_mul, ← Complex.exp_add]
            have : -(k : ℂ) * z + (k : ℂ) * z = 0 := by ring
            rw [this, Complex.exp_zero]
          simp only [ExpClosed1D.evalBiv, RingHom.coe_comp, Function.comp_apply,
            Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.map_C,
            Polynomial.eval_C, Polynomial.map_X, Polynomial.eval_X, Polynomial.eval_mul]
          calc Q.eval z * (Complex.exp c₀ * Complex.exp (-(k : ℂ) * z)) * (Complex.exp z) ^ k -
                Complex.exp c₀ * Q.eval z
              = Q.eval z * Complex.exp c₀ * (Complex.exp (-(k : ℂ) * z) * (Complex.exp z) ^ k) -
                Complex.exp c₀ * Q.eval z := by ring
            _ = 0 := by rw [hinv]; ring
        have hP_eq : P * Polynomial.X ^ k = Polynomial.C (Polynomial.C (Complex.exp c₀) * Q) :=
          sub_eq_zero.mp hP'0
        have hc0_eq := congrArg (fun q => q.coeff 0) hP_eq
        rw [Polynomial.coeff_mul_X_pow', if_neg (by omega), Polynomial.coeff_C_zero] at hc0_eq
        exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Complex.exp_ne_zero c₀)) hQm.ne_zero hc0_eq.symm
  -- Lift the witness `z` from `P` to every `p ∈ I` via `pseudo_div_in_J`!
  obtain ⟨z, hPz, hleadz⟩ := hex_root
  refine ⟨fun _ => z, fun p hpI => ?_⟩
  let Q := ExpClosed1D.toPoly p
  have hQJ : Q ∈ J := by
    change ExpClosed1D.fromPoly (ExpClosed1D.toPoly p) ∈ I
    rwa [ExpClosed1D.fromPoly_toPoly]
  obtain ⟨k, A, hdiv⟩ := ExpClosed1D.pseudo_div_in_J hPJ hP0 hmin Q hQJ
  have hev := congrArg (ExpClosed1D.evalBiv z (Complex.exp z)) hdiv
  rw [map_mul, map_pow, map_mul, hPz, mul_zero] at hev
  have hlead_ev : ExpClosed1D.evalBiv z (Complex.exp z) (Polynomial.C P.leadingCoeff) =
      P.leadingCoeff.eval z := by
    simp [ExpClosed1D.evalBiv]
  rw [hlead_ev] at hev
  have hQz : ExpClosed1D.evalBiv z (Complex.exp z) Q = 0 :=
    (mul_eq_zero.mp hev).resolve_left (pow_ne_zero k hleadz)
  have hcompat := ExpClosed1D.evalBiv_toPoly z (Complex.exp z) p
  rw [← hcompat]
  exact hQz
