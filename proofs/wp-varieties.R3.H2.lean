import OMAReductions.R_wp_varieties_R3

/-!
# Multiplicity of a polynomial germ = least total degree of a monomial

For `P : MvPolynomial (Fin n) ℂ` and `f z = eval z P` we show
`{k | iteratedFDeriv ℂ k f 0 ≠ 0} = {k | ∃ m ∈ P.support, |m| = k}`.

* `⊆`: a monomial of degree `j` satisfies `g (2 • z) = 2 ^ j * g z`; comparing the `k`-th
  derivative at `0` of both sides gives `2 ^ k • D = 2 ^ j • D`, hence `D = 0` for `k ≠ j`.
* `⊇`: on the diagonal, `D^k f 0 (v, …, v)` is the `k`-th derivative at `0` of
  `t ↦ f (t • v)`, which is `k! * eval v Q` for `Q` the degree-`k` part of `P`. As `Q ≠ 0`
  and `ℂ` is infinite, some `v` has `eval v Q ≠ 0`.
-/

namespace OMA.WpVarMult

theorem deg_eq {n : ℕ} (d : Fin n →₀ ℕ) : d.sum (fun _ e => e) = ∑ i, d i :=
  Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)

theorem eval_mono {n : ℕ} (d : Fin n →₀ ℕ) (a : ℂ) (z : Fin n → ℂ) :
    MvPolynomial.eval z (MvPolynomial.monomial d a) = a * ∏ i, z i ^ d i := by
  have h : (d.prod fun n e => z n ^ e) = ∏ i, z i ^ d i :=
    Finsupp.prod_fintype d (fun n e => z n ^ e) (fun i => pow_zero (z i))
  rw [MvPolynomial.eval_monomial, h]

theorem mono_scale {n : ℕ} (d : Fin n →₀ ℕ) (a c : ℂ) (z : Fin n → ℂ) :
    MvPolynomial.eval (c • z) (MvPolynomial.monomial d a) =
      c ^ (∑ i, d i) * MvPolynomial.eval z (MvPolynomial.monomial d a) := by
  rw [eval_mono, eval_mono]
  have h : ∀ i, (c • z) i ^ d i = c ^ d i * z i ^ d i := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  simp only [h]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem eval_expand {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) :
    MvPolynomial.eval z P =
      ∑ d ∈ P.support, MvPolynomial.eval z (MvPolynomial.monomial d (MvPolynomial.coeff d P)) := by
  have h : MvPolynomial.eval z
      (∑ d ∈ P.support, MvPolynomial.monomial d (MvPolynomial.coeff d P)) =
      MvPolynomial.eval z P := by
    rw [MvPolynomial.support_sum_monomial_coeff]
  rw [map_sum] at h
  exact h.symm

theorem smooth {n : ℕ} (φ : MvPolynomial (Fin n) ℂ) (m : WithTop ℕ∞) :
    ContDiff ℂ m (fun z : Fin n → ℂ => MvPolynomial.eval z φ) := by
  induction φ using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply ℂ ℂ i)

/-- A smooth function with `g (2 • z) = 2 ^ j * g z` has vanishing `k`-th derivative at `0`
for every `k ≠ j`. -/
theorem scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (j k : ℕ)
    (hg : ContDiff ℂ k g) (hjk : k ≠ j) (h : ∀ z, g ((2 : ℂ) • z) = 2 ^ j * g z) :
    iteratedFDeriv ℂ k g 0 = 0 := by
  have hne : (2 : ℂ) ^ j ≠ 2 ^ k := by
    intro e
    have e' : ((2 ^ j : ℕ) : ℂ) = ((2 ^ k : ℕ) : ℂ) := by
      push_cast
      exact e
    exact hjk (Nat.pow_right_injective (le_refl 2) (Nat.cast_injective e')).symm
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℂ] E, ∀ z, L z = (2 : ℂ) • z :=
    ⟨(2 : ℂ) • ContinuousLinearMap.id ℂ E, fun z => rfl⟩
  have h1 := L.iteratedFDeriv_comp_right hg 0 (i := k) le_rfl
  have h2 : g ∘ L = fun z => (2 : ℂ) ^ j • g z := by
    funext z
    rw [Function.comp_apply, hL, h z, smul_eq_mul]
  have h3 : iteratedFDeriv ℂ k (fun z => (2 : ℂ) ^ j • g z) 0 =
      (2 : ℂ) ^ j • iteratedFDeriv ℂ k g 0 :=
    iteratedFDeriv_const_smul_apply' hg.contDiffAt
  rw [h2, h3, hL, smul_zero] at h1
  ext v
  have h4 : (2 : ℂ) ^ j • iteratedFDeriv ℂ k g 0 v =
      iteratedFDeriv ℂ k g 0 (fun i => (2 : ℂ) • v i) := by
    have h5 := congrArg (fun T => T v) h1
    simpa only [ContinuousMultilinearMap.smul_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, hL] using h5
  have h7 : iteratedFDeriv ℂ k g 0 (fun i => (2 : ℂ) • v i) =
      (∏ _i : Fin k, (2 : ℂ)) • iteratedFDeriv ℂ k g 0 v :=
    (iteratedFDeriv ℂ k g 0).map_smul_univ (fun _ => (2 : ℂ)) v
  rw [h7, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at h4
  have h8 : ((2 : ℂ) ^ j - 2 ^ k) * iteratedFDeriv ℂ k g 0 v = 0 := by
    rw [sub_mul, h4, sub_self]
  rcases mul_eq_zero.mp h8 with h9 | h9
  · exact absurd (sub_eq_zero.mp h9) hne
  · simpa using h9

/-- The `k`-th derivative on the diagonal is a one-variable iterated derivative. -/
theorem diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (h : E → ℂ) (k : ℕ)
    (hh : ContDiff ℂ k h) (v : E) :
    iteratedDeriv k (fun t : ℂ => h (t • v)) 0 = iteratedFDeriv ℂ k h 0 (fun _ => v) := by
  have key := (ContinuousLinearMap.toSpanSingleton ℂ v).iteratedFDeriv_comp_right hh 0
    (i := k) le_rfl
  have e : (fun t : ℂ => h (t • v)) = h ∘ (ContinuousLinearMap.toSpanSingleton ℂ v) := by
    funext t
    rw [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
  rw [e, iteratedDeriv_eq_iteratedFDeriv, key,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, zero_smul, one_smul]

theorem deriv_mono (a : ℂ) (e k : ℕ) :
    iteratedDeriv k (fun t : ℂ => a * t ^ e) 0 =
      if k = e then a * (e.factorial : ℂ) else 0 := by
  have h1 : iteratedDeriv k (fun t : ℂ => a * t ^ e) 0 =
      a * iteratedDeriv k (fun t : ℂ => t ^ e) 0 :=
    iteratedDeriv_const_mul_field a (fun t : ℂ => t ^ e)
  rw [h1, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

theorem partA {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (k : ℕ)
    (h : ∀ d ∈ P.support, ∑ i, d i ≠ k) :
    iteratedFDeriv ℂ k (fun z : Fin n → ℂ => MvPolynomial.eval z P) 0 = 0 := by
  have e : (fun z : Fin n → ℂ => MvPolynomial.eval z P) =
      fun z => ∑ d ∈ P.support,
        MvPolynomial.eval z (MvPolynomial.monomial d (MvPolynomial.coeff d P)) := by
    funext z
    exact eval_expand P z
  have hs : iteratedFDeriv ℂ k (fun z : Fin n → ℂ => ∑ d ∈ P.support,
        MvPolynomial.eval z (MvPolynomial.monomial d (MvPolynomial.coeff d P))) =
      ∑ d ∈ P.support, iteratedFDeriv ℂ k (fun z : Fin n → ℂ =>
        MvPolynomial.eval z (MvPolynomial.monomial d (MvPolynomial.coeff d P))) :=
    iteratedFDeriv_sum (fun d _ => smooth _ _)
  rw [e, hs, Finset.sum_apply]
  refine Finset.sum_eq_zero fun d hd => ?_
  exact scale _ (∑ i, d i) k (smooth _ _) (fun hk => h d hd hk.symm)
    (fun z => mono_scale d _ 2 z)

theorem partB {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (k : ℕ) (m₀ : Fin n →₀ ℕ)
    (hm₀ : m₀ ∈ P.support) (hdeg : ∑ i, m₀ i = k) :
    iteratedFDeriv ℂ k (fun z : Fin n → ℂ => MvPolynomial.eval z P) 0 ≠ 0 := by
  classical
  obtain ⟨Q, hQdef⟩ : ∃ Q : MvPolynomial (Fin n) ℂ,
      Q = ∑ d ∈ P.support.filter (fun d => ∑ i, d i = k),
        MvPolynomial.monomial d (MvPolynomial.coeff d P) := ⟨_, rfl⟩
  have hQ : Q ≠ 0 := by
    intro h0
    have hc : MvPolynomial.coeff m₀ Q = MvPolynomial.coeff m₀ P := by
      rw [hQdef, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_filter.mpr ⟨hm₀, hdeg⟩)]
    rw [h0, MvPolynomial.coeff_zero] at hc
    exact (MvPolynomial.mem_support_iff.mp hm₀) hc.symm
  obtain ⟨v, hv⟩ : ∃ v : Fin n → ℂ, MvPolynomial.eval v Q ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hQ (MvPolynomial.funext fun x => by rw [hall x, map_zero])
  intro hD
  have h1 : iteratedDeriv k (fun t : ℂ => MvPolynomial.eval (t • v) P) 0 = 0 := by
    have h := diag (fun z : Fin n → ℂ => MvPolynomial.eval z P) k (smooth P k) v
    rw [hD] at h
    simpa using h
  have hu : (fun t : ℂ => MvPolynomial.eval (t • v) P) =
      fun t : ℂ => ∑ d ∈ P.support,
        MvPolynomial.eval v (MvPolynomial.monomial d (MvPolynomial.coeff d P)) *
          t ^ (∑ i, d i) := by
    funext t
    rw [eval_expand P (t • v)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mono_scale, mul_comm]
  have hs : iteratedDeriv k (fun t : ℂ => ∑ d ∈ P.support,
        MvPolynomial.eval v (MvPolynomial.monomial d (MvPolynomial.coeff d P)) *
          t ^ (∑ i, d i)) 0 =
      ∑ d ∈ P.support, iteratedDeriv k (fun t : ℂ =>
        MvPolynomial.eval v (MvPolynomial.monomial d (MvPolynomial.coeff d P)) *
          t ^ (∑ i, d i)) 0 :=
    iteratedDeriv_fun_sum (fun d _ => contDiffAt_const.mul (contDiffAt_id.pow _))
  have hQe : MvPolynomial.eval v Q = ∑ d ∈ P.support,
      if ∑ i, d i = k then
        MvPolynomial.eval v (MvPolynomial.monomial d (MvPolynomial.coeff d P)) else 0 := by
    rw [hQdef, map_sum, Finset.sum_filter]
  have h2 : iteratedDeriv k (fun t : ℂ => MvPolynomial.eval (t • v) P) 0 =
      (k.factorial : ℂ) * MvPolynomial.eval v Q := by
    rw [hu, hs, hQe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [deriv_mono]
    by_cases hd : ∑ i, d i = k
    · rw [if_pos hd.symm, if_pos hd, hd, mul_comm]
    · rw [if_neg (fun h => hd h.symm), if_neg hd, mul_zero]
  rw [h1] at h2
  rcases mul_eq_zero.mp h2.symm with h3 | h3
  · exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) h3
  · exact hv h3

end OMA.WpVarMult

theorem OMA.solution : OMA.R_wp_varieties_R3.H2 := by
  intro n P
  unfold OMA.S_wp_varieties.multiplicity
  congr 1
  ext k
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hD
    by_contra hno
    exact hD (OMA.WpVarMult.partA P k fun d hd hk =>
      hno ⟨d, hd, (OMA.WpVarMult.deg_eq d).trans hk⟩)
  · rintro ⟨m₀, hm₀, hdeg⟩
    exact OMA.WpVarMult.partB P k m₀ hm₀ ((OMA.WpVarMult.deg_eq m₀).symm.trans hdeg)
