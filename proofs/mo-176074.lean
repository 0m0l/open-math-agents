import OMAStatements.S_mo_176074
import Mathlib

/-!
Proof for MathOverflow 176074 ("Density of rational functions in open Stein").
Source: https://mathoverflow.net/questions/176074

We refute the universal claim in dimension `n = 2` using the open Stein domain
`U = {(z, w) ∈ ℂ² | w ≠ exp z}` and the holomorphic function
`f(z, w) = (w - exp z)⁻¹`, which cannot be uniformly approximated within `1` on
`K = {(0, w) | ‖w - 1‖ = 1/2} ⊂ U` by any rational function extending holomorphically to `U`.
-/

namespace OMA.P_mo_176074

open Complex Metric Set Filter Topology

/-- The complement `U = {(z, w) ∈ ℂ² | w ≠ exp z}` of the exponential graph. -/
private def Uexp : Set (Fin 2 → ℂ) :=
  {x | x 1 ≠ Complex.exp (x 0)}

private lemma isOpen_Uexp : IsOpen Uexp := by
  have hc : Continuous (fun x : Fin 2 → ℂ => x 1 - Complex.exp (x 0)) :=
    (continuous_apply 1).sub (Complex.continuous_exp.comp (continuous_apply 0))
  have heq : Uexp = (fun x : Fin 2 → ℂ => x 1 - Complex.exp (x 0)) ⁻¹' {0}ᶜ := by
    ext x; simp [Uexp, sub_eq_zero]
  rw [heq]
  exact isOpen_compl_singleton.preimage hc

private lemma differentiableOn_inv_exp :
    DifferentiableOn ℂ (fun x : Fin 2 → ℂ => (x 1 - Complex.exp (x 0))⁻¹) Uexp := by
  intro x hx
  have h1 : DifferentiableAt ℂ (fun y : Fin 2 → ℂ => y 1) x :=
    (differentiableAt_pi.mp differentiableAt_id) 1
  have h0 : DifferentiableAt ℂ (fun y : Fin 2 → ℂ => y 0) x :=
    (differentiableAt_pi.mp differentiableAt_id) 0
  have hd : DifferentiableAt ℂ (fun y : Fin 2 → ℂ => y 1 - Complex.exp (y 0)) x :=
    h1.sub (Complex.differentiableAt_exp.comp x h0)
  exact (hd.inv (sub_ne_zero.mpr hx)).differentiableWithinAt

/-- `Uexp` is holomorphically convex (hence open Stein in `ℂ²`). -/
private lemma holoConvex_Uexp :
    ∀ (K : Set (Fin 2 → ℂ)), IsCompact K → K ⊆ Uexp →
      IsCompact {x ∈ Uexp | ∀ (f : (Fin 2 → ℂ) → ℂ), DifferentiableOn ℂ f Uexp →
        ∀ M : ℝ, (∀ y ∈ K, ‖f y‖ ≤ M) → ‖f x‖ ≤ M} := by
  intro K hK hKU
  set S : Set (Fin 2 → ℂ) :=
    {x ∈ Uexp | ∀ (f : (Fin 2 → ℂ) → ℂ), DifferentiableOn ℂ f Uexp →
      ∀ M : ℝ, (∀ y ∈ K, ‖f y‖ ≤ M) → ‖f x‖ ≤ M}
  by_cases hKne : K.Nonempty
  · have hc0 : ContinuousOn (fun y : Fin 2 → ℂ => ‖y 0‖) K :=
      (continuous_norm.comp (continuous_apply 0)).continuousOn
    have hc1 : ContinuousOn (fun y : Fin 2 → ℂ => ‖y 1‖) K :=
      (continuous_norm.comp (continuous_apply 1)).continuousOn
    have hcont01 : Continuous (fun y : Fin 2 → ℂ => y 1 - Complex.exp (y 0)) :=
      (continuous_apply 1).sub (Complex.continuous_exp.comp (continuous_apply 0))
    have hc2 : ContinuousOn (fun y : Fin 2 → ℂ => ‖(y 1 - Complex.exp (y 0))⁻¹‖) K :=
      continuous_norm.comp_continuousOn
        (hcont01.continuousOn.inv₀ (fun y hy => sub_ne_zero.mpr (hKU hy)))
    obtain ⟨y₀, _, hy₀⟩ := hK.exists_isMaxOn hKne hc0
    obtain ⟨y₁, _, hy₁⟩ := hK.exists_isMaxOn hKne hc1
    obtain ⟨y₂, _, hy₂⟩ := hK.exists_isMaxOn hKne hc2
    let M₀ : ℝ := ‖y₀ 0‖
    let M₁ : ℝ := ‖y₁ 1‖
    let M₂ : ℝ := max 1 ‖(y₂ 1 - Complex.exp (y₂ 0))⁻¹‖
    have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hS0 : ∀ x ∈ S, ‖x 0‖ ≤ M₀ := fun x hx =>
      hx.2 (fun y => y 0) ((differentiable_apply 0).differentiableOn) M₀ (fun y hy => hy₀ hy)
    have hS1 : ∀ x ∈ S, ‖x 1‖ ≤ M₁ := fun x hx =>
      hx.2 (fun y => y 1) ((differentiable_apply 1).differentiableOn) M₁ (fun y hy => hy₁ hy)
    have hS2 : ∀ x ∈ S, ‖(x 1 - Complex.exp (x 0))⁻¹‖ ≤ M₂ := fun x hx =>
      hx.2 _ differentiableOn_inv_exp M₂ (fun y hy => le_trans (hy₂ hy) (le_max_right _ _))
    have hS_sub : S ⊆ closedBall (0 : Fin 2 → ℂ) (max M₀ M₁) := by
      intro x hx
      rw [mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _)
        (le_trans (hS0 x hx) (le_max_left _ _)))).mpr fun i => ?_
      fin_cases i
      · exact le_trans (hS0 x hx) (le_max_left _ _)
      · exact le_trans (hS1 x hx) (le_max_right _ _)
    have hSclosed : IsClosed S := by
      rw [← closure_subset_iff_isClosed]
      intro x hx
      have hB : IsClosed {y : Fin 2 → ℂ | M₂⁻¹ ≤ ‖y 1 - Complex.exp (y 0)‖} :=
        isClosed_Ici.preimage (continuous_norm.comp
          ((continuous_apply 1).sub (Complex.continuous_exp.comp (continuous_apply 0))))
      have hxB : M₂⁻¹ ≤ ‖x 1 - Complex.exp (x 0)‖ := by
        refine hB.closure_subset (closure_mono (fun y hy => ?_) hx)
        have hpos : 0 < ‖y 1 - Complex.exp (y 0)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.1)
        have hle := hS2 y hy
        rw [norm_inv] at hle
        exact inv_le_of_inv_le₀ hpos hle
      have hxU : x ∈ Uexp := by
        change x 1 ≠ Complex.exp (x 0)
        rw [← sub_ne_zero, ← norm_pos_iff]
        exact lt_of_lt_of_le (inv_pos.mpr hM₂_pos) hxB
      refine ⟨hxU, fun f hf M hM => ?_⟩
      have hcf : ContinuousAt (fun y => ‖f y‖) x :=
        (hf.continuousOn.continuousAt (isOpen_Uexp.mem_nhds hxU)).norm
      have : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
      exact le_of_tendsto (hcf.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun y (hy : y ∈ S) => hy.2 f hf M hM)
    exact (isCompact_closedBall (0 : Fin 2 → ℂ) (max M₀ M₁)).of_isClosed_subset hSclosed hS_sub
  · rw [not_nonempty_iff_eq_empty] at hKne
    subst hKne
    have hS_empty : S = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hx
      have h1 : ‖(1 : ℂ)‖ ≤ (-1 : ℝ) :=
        hx.2 (fun _ => 1) (differentiableOn_const 1) (-1) (fun _ h => False.elim h)
      norm_num at h1
    rw [hS_empty]
    exact isCompact_empty

/-- Explicit ring isomorphism between `ℂ[z, w]` and `(Polynomial ℂ)[W]`. -/
private noncomputable def toPoly₂ : MvPolynomial (Fin 2) ℂ ≃+* Polynomial (Polynomial ℂ) where
  toFun := MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C Polynomial.X, Polynomial.X]
  invFun := Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)
  left_inv P := by
    change (RingHom.comp
      (Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1))
      (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        ![Polynomial.C Polynomial.X, Polynomial.X])) P = RingHom.id _ P
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; fin_cases i <;> simp
  right_inv p := by
    change (RingHom.comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        ![Polynomial.C Polynomial.X, Polynomial.X])
      (Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1))) p =
      RingHom.id _ p
    congr 1
    apply Polynomial.ringHom_ext
    · intro a
      have hC :
          RingHom.comp
            (MvPolynomial.eval₂Hom
              ((Polynomial.C : Polynomial ℂ →+* Polynomial (Polynomial ℂ)).comp
                (Polynomial.C : ℂ →+* Polynomial ℂ))
              ![Polynomial.C Polynomial.X, Polynomial.X])
            (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) =
          (Polynomial.C : Polynomial ℂ →+* Polynomial (Polynomial ℂ)) := by
        apply Polynomial.ringHom_ext
        · intro c; simp
        · simp
      simpa using RingHom.congr_fun hC a
    · simp
  map_mul' p q := map_mul _ p q
  map_add' p q := map_add _ p q

private lemma toPoly₂_eval (P : MvPolynomial (Fin 2) ℂ) (z w : ℂ) :
    ((toPoly₂ P).map (Polynomial.evalRingHom z)).eval w = MvPolynomial.eval ![z, w] P := by
  have h :
      ((Polynomial.evalRingHom w).comp
        ((Polynomial.mapRingHom (Polynomial.evalRingHom z)).comp
          (toPoly₂ : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ)))) =
      MvPolynomial.eval ![z, w] := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [toPoly₂]
    · intro i; fin_cases i <;> simp [toPoly₂]
  exact RingHom.congr_fun h P

private lemma toPoly₂_symm_eval (p : Polynomial (Polynomial ℂ)) (z w : ℂ) :
    MvPolynomial.eval ![z, w] (toPoly₂.symm p) = (p.map (Polynomial.evalRingHom z)).eval w := by
  have := toPoly₂_eval (toPoly₂.symm p) z w
  simpa using this.symm

private lemma ball_infinite (c : ℂ) {δ : ℝ} (hδ : 0 < δ) : (ball c δ).Infinite := by
  let φ : ℕ → ℂ := fun k => c + ((δ / (k + 2 : ℝ) : ℝ) : ℂ)
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ h
    have h1 : ((δ / (k₁ + 2 : ℝ) : ℝ) : ℂ) = ((δ / (k₂ + 2 : ℝ) : ℝ) : ℂ) :=
      add_left_cancel (show c + ((δ / (k₁ + 2 : ℝ) : ℝ) : ℂ) =
        c + ((δ / (k₂ + 2 : ℝ) : ℝ) : ℂ) from h)
    have h2 : δ / (k₁ + 2 : ℝ) = δ / (k₂ + 2 : ℝ) := Complex.ofReal_injective h1
    have h3 : (k₁ + 2 : ℝ) = (k₂ + 2 : ℝ) := by
      have hk1 : (k₁ + 2 : ℝ) ≠ 0 := by positivity
      have hk2 : (k₂ + 2 : ℝ) ≠ 0 := by positivity
      field_simp at h2
      linarith
    exact Nat.cast_injective (add_right_cancel h3)
  refine (Set.infinite_range_of_injective hφ_inj).mono ?_
  rintro _ ⟨k, rfl⟩
  rw [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact div_lt_self hδ (by norm_cast; omega)

private lemma poly_eq_zero_of_ball {p : Polynomial ℂ} {c : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ z ∈ ball c δ, p.eval z = 0) : p = 0 := by
  by_contra hne
  have hinf : (ball c δ).Infinite := ball_infinite c hδ
  exact hinf (p.roots.toFinset.finite_toSet.subset fun z hz =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hp z hz)))

private lemma coeff_pred_X_sub_C_pow (w₀ : ℂ) :
    ∀ d : ℕ, 0 < d → ((Polynomial.X - Polynomial.C w₀) ^ d).coeff (d - 1) = -(d : ℂ) * w₀
  | 0, h => by omega
  | 1, _ => by simp
  | d + 2, _ => by
    have ih := coeff_pred_X_sub_C_pow w₀ (d + 1) (Nat.succ_pos d)
    have hmon : ((Polynomial.X - Polynomial.C w₀) ^ (d + 1)).Monic :=
      (Polynomial.monic_X_sub_C w₀).pow (d + 1)
    have hdeg : ((Polynomial.X - Polynomial.C w₀) ^ (d + 1)).natDegree = d + 1 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hc_top : ((Polynomial.X - Polynomial.C w₀) ^ (d + 1)).coeff (d + 1) = 1 := by
      have hc := hmon.leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg] at hc
    rw [Nat.add_sub_cancel] at ih
    rw [show d + 2 - 1 = d + 1 by rfl, pow_succ, mul_sub, Polynomial.coeff_sub,
      Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih, hc_top]
    push_cast
    ring

/-- If a polynomial `Q' ∈ ℂ[z, w]` vanishes only on `{w = exp z}`, then `Q'` is a nonzero constant. -/
private lemma poly_zero_subset_exp_const (Q' : MvPolynomial (Fin 2) ℂ)
    (hQ' : ∀ z w : ℂ, MvPolynomial.eval ![z, w] Q' = 0 → w = Complex.exp z) :
    ∃ c : ℂ, c ≠ 0 ∧ Q' = MvPolynomial.C c := by
  let q := toPoly₂ Q'
  by_cases hdeg : q.natDegree = 0
  · obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hdeg
    by_cases hadeg : a.natDegree = 0
    · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hadeg
      have hqc : q = Polynomial.C (Polynomial.C c) := by rw [← ha, ← hc]
      have hQ'c : Q' = MvPolynomial.C c := by
        apply toPoly₂.injective
        simpa [q, toPoly₂] using hqc
      refine ⟨c, ?_, hQ'c⟩
      intro hc0
      subst hc0
      have h0 := hQ' 0 0 (by simp [hQ'c])
      simp at h0
    · have ha_ne_const : 0 < a.degree := by
        rw [Polynomial.degree_eq_natDegree (fun h => hadeg (by rw [h, Polynomial.natDegree_zero]))]
        exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hadeg)
      obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root a (ne_of_gt ha_ne_const)
      have h0 : MvPolynomial.eval ![z₀, 0] Q' = 0 := by
        rw [← toPoly₂_eval]
        change ((q.map (Polynomial.evalRingHom z₀)).eval 0) = 0
        rw [← ha, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom]
        exact hz₀
      have h1 : MvPolynomial.eval ![z₀, 1] Q' = 0 := by
        rw [← toPoly₂_eval]
        change ((q.map (Polynomial.evalRingHom z₀)).eval 1) = 0
        rw [← ha, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom]
        exact hz₀
      have e0 := hQ' z₀ 0 h0
      have e1 := hQ' z₀ 1 h1
      exact False.elim (zero_ne_one (e0.trans e1.symm))
  · exfalso
    set d := q.natDegree
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hdeg
    have hq0 : q ≠ 0 := fun h => hdeg (by simp [d, h])
    set a_d := q.coeff d
    set a_p := q.coeff (d - 1)
    have ha_d_ne : a_d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    have hrel : ∀ z : ℂ, a_d.eval z ≠ 0 →
        a_p.eval z = -(d : ℂ) * a_d.eval z * Complex.exp z := by
      intro z hz
      set fz := q.map (Polynomial.evalRingHom z)
      have hfz_deg : fz.natDegree = d := by
        apply le_antisymm (Polynomial.natDegree_map_le)
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
        exact hz
      have hfz_ne : fz ≠ 0 := fun h => hdeg (by rw [← hfz_deg, h, Polynomial.natDegree_zero])
      have hfz_lc : fz.leadingCoeff = a_d.eval z := by
        rw [Polynomial.leadingCoeff, hfz_deg, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      have hsplits := IsAlgClosed.splits fz
      have hroots : fz.roots = Multiset.replicate d (Complex.exp z) := by
        rw [Multiset.eq_replicate]
        refine ⟨?_, fun w hw => ?_⟩
        · rw [Polynomial.splits_iff_card_roots.mp hsplits, hfz_deg]
        · exact hQ' z w ((toPoly₂_eval Q' z w).symm.trans ((Polynomial.mem_roots hfz_ne).mp hw))
      have hform := hsplits.eq_prod_roots
      rw [hroots, Multiset.map_replicate, Multiset.prod_replicate, hfz_lc] at hform
      have hc := congrArg (fun p => p.coeff (d - 1)) hform
      rw [Polynomial.coeff_C_mul, coeff_pred_X_sub_C_pow (Complex.exp z) d hd_pos,
        Polynomial.coeff_map, Polynomial.coe_evalRingHom] at hc
      rw [hc]
      ring
    have hvanish : ∀ w : ℂ, a_p + Polynomial.C ((d : ℂ) * Complex.exp w) * a_d = 0 := by
      intro w
      by_contra hne
      let S : Finset ℂ :=
        (a_d * (a_p + Polynomial.C ((d : ℂ) * Complex.exp w) * a_d)).roots.toFinset
      let φ : ℕ → ℂ := fun k => w + 2 * Real.pi * Complex.I * k
      have hφ_inj : Function.Injective φ := by
        intro k₁ k₂ h
        have h1 : (2 * (Real.pi : ℂ) * Complex.I) * k₁ =
            (2 * (Real.pi : ℂ) * Complex.I) * k₂ := add_left_cancel h
        have hc_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        exact Nat.cast_injective (mul_left_cancel₀ hc_ne h1)
      have hnot : ∃ k : ℕ, φ k ∉ S := by
        by_contra hall
        push Not at hall
        exact (Set.infinite_range_of_injective hφ_inj)
          (S.finite_toSet.subset (Set.range_subset_iff.mpr hall))
      obtain ⟨k, hk⟩ := hnot
      have hprod_ne : a_d * (a_p + Polynomial.C ((d : ℂ) * Complex.exp w) * a_d) ≠ 0 :=
        mul_ne_zero ha_d_ne hne
      have heval_ne : (a_d * (a_p + Polynomial.C ((d : ℂ) * Complex.exp w) * a_d)).eval (φ k) ≠ 0 :=
        fun h0 => hk (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hprod_ne).mpr h0))
      rw [Polynomial.eval_mul, mul_ne_zero_iff] at heval_ne
      have hexp : Complex.exp (φ k) = Complex.exp w := by
        simp only [φ, Complex.exp_add]
        have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * k) = 1 := by
          rw [mul_comm _ (k : ℂ), Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
        rw [h1, mul_one]
      have h0 := hrel (φ k) heval_ne.1
      rw [hexp] at h0
      apply heval_ne.2
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, h0]
      ring
    have h0 := hvanish 0
    have h1 := hvanish 1
    have hsub : Polynomial.C ((d : ℂ) * (Complex.exp 1 - Complex.exp 0)) * a_d = 0 := by
      have hsub' := congrArg₂ (· - ·) h1 h0
      simp only [sub_self] at hsub'
      calc Polynomial.C ((d : ℂ) * (Complex.exp 1 - Complex.exp 0)) * a_d
          = (a_p + Polynomial.C ((d : ℂ) * Complex.exp 1) * a_d) -
              (a_p + Polynomial.C ((d : ℂ) * Complex.exp 0) * a_d) := by
            simp only [map_mul, map_sub]
            ring
        _ = 0 := hsub'
    have hcoeff_ne : (d : ℂ) * (Complex.exp 1 - Complex.exp 0) ≠ 0 := by
      refine mul_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne') ?_
      rw [sub_ne_zero, Complex.exp_zero]
      intro hexp1
      have hre := congrArg Complex.re hexp1
      rw [← Complex.ofReal_one, Complex.exp_ofReal_re, Complex.ofReal_re] at hre
      have hlt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      linarith
    have hC_ne : Polynomial.C ((d : ℂ) * (Complex.exp 1 - Complex.exp 0)) ≠ 0 :=
      Polynomial.C_ne_zero.mpr hcoeff_ne
    exact absurd ((mul_eq_zero.mp hsub).resolve_left hC_ne) ha_d_ne

private lemma clearDenom (f : Polynomial (FractionRing (Polynomial ℂ))) :
    ∃ (s : Polynomial ℂ) (fR : Polynomial (Polynomial ℂ)), s ≠ 0 ∧
      fR.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))) =
        Polynomial.C (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) s) * f := by
  obtain ⟨⟨s, hs⟩, hmul⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (Polynomial ℂ)) f.support f.coeff
  have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
  let c : ℕ → Polynomial ℂ := fun i => if hi : i ∈ f.support then (hmul i hi).choose else 0
  let fR : Polynomial (Polynomial ℂ) := ∑ i ∈ f.support, Polynomial.monomial i (c i)
  refine ⟨s, fR, hs0, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  simp only [fR, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  by_cases hi : i ∈ f.support
  · simp only [hi, ↓reduceIte, c, dif_pos hi]
    exact (hmul i hi).choose_spec.trans
      (Algebra.smul_def s (f.coeff i))
  · simp only [hi, ↓reduceIte, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]

private lemma poly_field_bezout {K : Type*} [Field K] [DecidableEq K]
    (p q : Polynomial K) (hq0 : q ≠ 0) :
    ∃ p' q' a b : Polynomial K, p * q' = q * p' ∧ q' ≠ 0 ∧ a * p' + b * q' = 1 := by
  have hbez := EuclideanDomain.gcd_eq_gcd_ab p q
  have hd_p : EuclideanDomain.gcd p q ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hd_q : EuclideanDomain.gcd p q ∣ q := EuclideanDomain.gcd_dvd_right p q
  generalize EuclideanDomain.gcd p q = d at hbez hd_p hd_q
  generalize EuclideanDomain.gcdA p q = a at hbez
  generalize EuclideanDomain.gcdB p q = b at hbez
  have hd0 : d ≠ 0 := fun h => hq0 (eq_zero_of_zero_dvd (h ▸ hd_q))
  obtain ⟨p', hp'⟩ := hd_p
  obtain ⟨q', hq'⟩ := hd_q
  refine ⟨p', q', a, b, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hd0
    calc d * (p * q') = p * (d * q') := by ring
      _ = p * q := by rw [← hq']
      _ = q * p := mul_comm p q
      _ = q * (d * p') := by rw [hp']
      _ = d * (q * p') := by ring
  · intro h0
    rw [h0, mul_zero] at hq'
    exact hq0 hq'
  · apply mul_left_cancel₀ hd0
    calc d * (a * p' + b * q') = (d * p') * a + (d * q') * b := by ring
      _ = p * a + q * b := by rw [← hp', ← hq']
      _ = d := hbez.symm
      _ = d * 1 := (mul_one d).symm

private lemma ring_cross_identity {R : Type*} [CommRing R]
    (s₁ s₂ p q p' q' : R) (hc : p * q' = q * p') :
    p * (s₁ * (s₂ * q')) = q * (s₂ * (s₁ * p')) := by
  calc p * (s₁ * (s₂ * q')) = (s₁ * s₂) * (p * q') := by ring
    _ = (s₁ * s₂) * (q * p') := by rw [hc]
    _ = q * (s₂ * (s₁ * p')) := by ring

private lemma ring_clear_identity {R : Type*} [CommRing R]
    (s₁ s₂ s₃ s₄ a b p' q' : R) (hab : a * p' + b * q' = 1) :
    (s₄ * (s₃ * a)) * (s₂ * (s₁ * p')) + (s₃ * (s₄ * b)) * (s₁ * (s₂ * q')) =
      s₁ * s₂ * (s₃ * s₄) := by
  calc (s₄ * (s₃ * a)) * (s₂ * (s₁ * p')) + (s₃ * (s₄ * b)) * (s₁ * (s₂ * q'))
      = (s₁ * s₂ * (s₃ * s₄)) * (a * p' + b * q') := by ring
    _ = s₁ * s₂ * (s₃ * s₄) := by rw [hab, mul_one]

private lemma bezout_over_poly (p q : Polynomial (Polynomial ℂ)) (hq0 : q ≠ 0) :
    ∃ (p₁ q₁ A B : Polynomial (Polynomial ℂ)) (r : Polynomial ℂ),
      p * q₁ = q * p₁ ∧ q₁ ≠ 0 ∧ r ≠ 0 ∧ A * p₁ + B * q₁ = Polynomial.C r := by
  classical
  let ι := algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))
  have hι : Function.Injective ι := IsFractionRing.injective (Polynomial ℂ) _
  have hmap_inj : Function.Injective (Polynomial.map ι) := Polynomial.map_injective ι hι
  have hqK0 : q.map ι ≠ 0 := fun h => hq0 (hmap_inj (by simpa using h))
  obtain ⟨p'K, q'K, a₀, b₀, hcross, hq'0, hbezK⟩ :=
    poly_field_bezout (p.map ι) (q.map ι) hqK0
  obtain ⟨s₁, p₁, hs₁, hp₁⟩ := clearDenom p'K
  obtain ⟨s₂, q₁, hs₂, hq₁⟩ := clearDenom q'K
  obtain ⟨s₃, a₁, hs₃, ha₁⟩ := clearDenom a₀
  obtain ⟨s₄, b₁, hs₄, hb₁⟩ := clearDenom b₀
  refine ⟨Polynomial.C s₂ * p₁, Polynomial.C s₁ * q₁, Polynomial.C s₄ * a₁,
    Polynomial.C s₃ * b₁, (s₁ * s₂) * (s₃ * s₄), ?_, ?_, ?_, ?_⟩
  · apply hmap_inj
    simp only [Polynomial.map_mul, Polynomial.map_C]
    rw [hp₁, hq₁]
    exact ring_cross_identity (Polynomial.C (ι s₁)) (Polynomial.C (ι s₂))
      (p.map ι) (q.map ι) p'K q'K hcross
  · intro h
    apply hq'0
    have hm : (Polynomial.C s₁ * q₁).map ι = 0 := by simp [h]
    rw [Polynomial.map_mul, Polynomial.map_C, hq₁, ← mul_assoc] at hm
    have hC_ne : Polynomial.C (ι s₁) * Polynomial.C (ι s₂) ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr (fun e => hs₁ (hι (by simpa using e))))
        (Polynomial.C_ne_zero.mpr (fun e => hs₂ (hι (by simpa using e))))
    exact (mul_eq_zero.mp hm).resolve_left hC_ne
  · exact mul_ne_zero (mul_ne_zero hs₁ hs₂) (mul_ne_zero hs₃ hs₄)
  · apply hmap_inj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul]
    rw [ha₁, hb₁, hp₁, hq₁]
    exact ring_clear_identity (Polynomial.C (ι s₁)) (Polynomial.C (ι s₂))
      (Polynomial.C (ι s₃)) (Polynomial.C (ι s₄)) a₀ b₀ p'K q'K hbezK

/-- Helper: extract a minimal-degree Bezout reduction `(p₁, q₁, A, B, r)` from `(p, q)`. -/
private lemma bezout_minimal_reduction (p q : Polynomial (Polynomial ℂ)) (hq0 : q ≠ 0) :
    ∃ (p₁ q₁ A B : Polynomial (Polynomial ℂ)) (r : Polynomial ℂ),
      p * q₁ = q * p₁ ∧ q₁ ≠ 0 ∧ r ≠ 0 ∧ A * p₁ + B * q₁ = Polynomial.C r ∧
      ∀ (p₂ q₂ A' B' : Polynomial (Polynomial ℂ)) (r₂ : Polynomial ℂ),
        p * q₂ = q * p₂ → q₂ ≠ 0 → r₂ ≠ 0 → A' * p₂ + B' * q₂ = Polynomial.C r₂ →
          r.natDegree ≤ r₂.natDegree := by
  obtain ⟨p₁', q₁', A₀, B₀, r₀, hpq_rel, hq₁'0, hr₀, hbezR⟩ := bezout_over_poly p q hq0
  let Cond : ℕ → Prop := fun n =>
    ∃ (p₁ q₁ A B : Polynomial (Polynomial ℂ)) (r : Polynomial ℂ),
      r.natDegree = n ∧ p * q₁ = q * p₁ ∧ q₁ ≠ 0 ∧ r ≠ 0 ∧ A * p₁ + B * q₁ = Polynomial.C r
  have hex : ∃ n, Cond n := ⟨r₀.natDegree, p₁', q₁', A₀, B₀, r₀, rfl, hpq_rel, hq₁'0, hr₀, hbezR⟩
  classical
  obtain ⟨p₁, q₁, A, B, r, hr_deg, hpq_min, hq₁_ne, hr_ne, hbez_min⟩ := Nat.find_spec hex
  refine ⟨p₁, q₁, A, B, r, hpq_min, hq₁_ne, hr_ne, hbez_min, ?_⟩
  intro p₂ q₂ A' B' r₂ hpq₂ hq₂ hr₂ hbez₂
  rw [hr_deg]
  exact Nat.find_min' hex ⟨p₂, q₂, A', B', r₂, rfl, hpq₂, hq₂, hr₂, hbez₂⟩

/-- Any rational function `P / Q` (`Q ≠ 0`) extending holomorphically to `Uexp` is a polynomial. -/
private lemma rational_holomorphic_on_Uexp_is_poly
    (P Q : MvPolynomial (Fin 2) ℂ) (hQ : Q ≠ 0)
    (g : (Fin 2 → ℂ) → ℂ) (hg : DifferentiableOn ℂ g Uexp)
    (hPQ : ∀ x ∈ Uexp, MvPolynomial.eval x Q * g x = MvPolynomial.eval x P) :
    ∃ R : MvPolynomial (Fin 2) ℂ, ∀ x ∈ Uexp, g x = MvPolynomial.eval x R := by
  let p := toPoly₂ P
  let q := toPoly₂ Q
  have hq0 : q ≠ 0 := fun h => hQ (by apply toPoly₂.injective; simpa [q] using h)
  obtain ⟨p₁, q₁, A, B, r, hpq_min, hq₁_ne, hr_ne, hbez_min, hmin⟩ :=
    bezout_minimal_reduction p q hq0
  let P₁ := toPoly₂.symm p₁
  let Q₁ := toPoly₂.symm q₁
  have hPQ_poly : P * Q₁ = Q * P₁ := by
    apply toPoly₂.injective
    simpa [P₁, Q₁, p, q, map_mul] using hpq_min
  have hPQ₁ : ∀ x ∈ Uexp, MvPolynomial.eval x Q₁ * g x = MvPolynomial.eval x P₁ := by
    intro x hxU
    by_contra hne
    have hcont : ContinuousAt (fun y => MvPolynomial.eval y Q₁ * g y - MvPolynomial.eval y P₁) x :=
      ((Q₁.continuous_eval.continuousAt.mul (hg.continuousOn.continuousAt
        (isOpen_Uexp.mem_nhds hxU))).sub P₁.continuous_eval.continuousAt)
    have hsub_ne : MvPolynomial.eval x Q₁ * g x - MvPolynomial.eval x P₁ ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ne⟩ :=
      Metric.continuousAt_iff.mp hcont _ (norm_pos_iff.mpr hsub_ne)
    obtain ⟨δ₂, hδ₂_pos, hδ₂_U⟩ := Metric.isOpen_iff.mp isOpen_Uexp x hxU
    let δ : ℝ := min δ₁ δ₂ / 2
    have hδ_pos : 0 < δ := by positivity
    have hQ_zero_on : ∀ z ∈ ball (x 0) δ, ∀ w ∈ ball (x 1) δ,
        MvPolynomial.eval ![z, w] Q = 0 := by
      intro z hz w hw
      have hdist : dist ![z, w] x < min δ₁ δ₂ := by
        rw [dist_pi_lt_iff (lt_min hδ₁_pos hδ₂_pos)]
        intro i
        fin_cases i
        · exact lt_trans hz (half_lt_self (lt_min hδ₁_pos hδ₂_pos))
        · exact lt_trans hw (half_lt_self (lt_min hδ₁_pos hδ₂_pos))
      have hyU : ![z, w] ∈ Uexp := hδ₂_U (lt_of_lt_of_le hdist (min_le_right _ _))
      have hy_diff : MvPolynomial.eval ![z, w] Q₁ * g ![z, w] - MvPolynomial.eval ![z, w] P₁ ≠ 0 := by
        have hlt := hδ₁_ne (lt_of_lt_of_le hdist (min_le_left _ _))
        intro h0
        rw [h0, dist_zero_left] at hlt
        exact lt_irrefl _ hlt
      have hmul0 : MvPolynomial.eval ![z, w] Q *
          (MvPolynomial.eval ![z, w] Q₁ * g ![z, w] - MvPolynomial.eval ![z, w] P₁) = 0 := by
        calc MvPolynomial.eval ![z, w] Q *
              (MvPolynomial.eval ![z, w] Q₁ * g ![z, w] - MvPolynomial.eval ![z, w] P₁)
            = MvPolynomial.eval ![z, w] Q₁ * (MvPolynomial.eval ![z, w] Q * g ![z, w]) -
                MvPolynomial.eval ![z, w] Q * MvPolynomial.eval ![z, w] P₁ := by ring
          _ = MvPolynomial.eval ![z, w] Q₁ * MvPolynomial.eval ![z, w] P -
                MvPolynomial.eval ![z, w] Q * MvPolynomial.eval ![z, w] P₁ := by
              rw [hPQ _ hyU]
          _ = MvPolynomial.eval ![z, w] (P * Q₁) - MvPolynomial.eval ![z, w] (Q * P₁) := by
              simp [map_mul, mul_comm]
          _ = 0 := by rw [hPQ_poly, sub_self]
      exact (mul_eq_zero.mp hmul0).resolve_right hy_diff
    have hq_zero_coeff : ∀ i : ℕ, (q.coeff i) = 0 := by
      intro i
      refine poly_eq_zero_of_ball (c := x 0) hδ_pos fun z hz => ?_
      have hzw : q.map (Polynomial.evalRingHom z) = 0 := by
        refine poly_eq_zero_of_ball (c := x 1) hδ_pos fun w hw => ?_
        rw [toPoly₂_eval]
        exact hQ_zero_on z hz w hw
      have := congrArg (fun f => f.coeff i) hzw
      simpa using this
    exact hq0 (Polynomial.ext fun i => by simp [hq_zero_coeff i])
  have hQ₁_no_zeros : ∀ x ∈ Uexp, MvPolynomial.eval x Q₁ ≠ 0 := by
    rintro x hxU hxQ
    let z₀ := x 0
    let w₀ := x 1
    have hx_eq : x = ![z₀, w₀] := by ext i; fin_cases i <;> rfl
    rw [hx_eq] at hxU hxQ
    set fz₀ := q₁.map (Polynomial.evalRingHom z₀)
    have hfz₀_ne : fz₀ ≠ 0 := by
      intro hfz0
      have hpz0 : p₁.map (Polynomial.evalRingHom z₀) = 0 := by
        by_contra hpne
        have hinf : ({w : ℂ | ![z₀, w] ∈ Uexp}).Infinite := by
          have : {w : ℂ | ![z₀, w] ∈ Uexp} = Set.univ \ {Complex.exp z₀} := by
            ext w; simp [Uexp]
          rw [this]
          exact Set.infinite_univ.sdiff (Set.finite_singleton _)
        exact hinf ((p₁.map (Polynomial.evalRingHom z₀)).roots.toFinset.finite_toSet.subset
          fun w hw => by
            refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr ?_)
            rw [Polynomial.IsRoot, ← toPoly₂_symm_eval]
            have hq_w : MvPolynomial.eval ![z₀, w] Q₁ = 0 := by
              have hfz0' : q₁.map (Polynomial.evalRingHom z₀) = 0 := hfz0
              rw [toPoly₂_symm_eval, hfz0', Polynomial.eval_zero]
            have hrel := hPQ₁ ![z₀, w] hw
            rw [hq_w, zero_mul] at hrel
            exact hrel.symm)
      have hdvd_q : ∀ i : ℕ, (Polynomial.X - Polynomial.C z₀) ∣ q₁.coeff i := fun i => by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        have := congrArg (fun f => f.coeff i) hfz0
        simpa [fz₀] using this
      have hdvd_p : ∀ i : ℕ, (Polynomial.X - Polynomial.C z₀) ∣ p₁.coeff i := fun i => by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        have := congrArg (fun f => f.coeff i) hpz0
        simpa using this
      have hlin_ne : (Polynomial.X - Polynomial.C z₀ : Polynomial ℂ) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero z₀
      have hClin_ne : Polynomial.C (Polynomial.X - Polynomial.C z₀ : Polynomial ℂ) ≠ 0 :=
        Polynomial.C_ne_zero.mpr hlin_ne
      let p₂ : Polynomial (Polynomial ℂ) :=
        ∑ i ∈ p₁.support, Polynomial.monomial i (p₁.coeff i / (Polynomial.X - Polynomial.C z₀))
      let q₂ : Polynomial (Polynomial ℂ) :=
        ∑ i ∈ q₁.support, Polynomial.monomial i (q₁.coeff i / (Polynomial.X - Polynomial.C z₀))
      have hp₂_mul : Polynomial.C (Polynomial.X - Polynomial.C z₀) * p₂ = p₁ := by
        refine Polynomial.ext fun i => ?_
        simp only [p₂, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
          Polynomial.coeff_monomial, Finset.sum_ite_eq']
        split_ifs with hi
        · exact EuclideanDomain.mul_div_cancel' hlin_ne (hdvd_p i)
        · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
      have hq₂_mul : Polynomial.C (Polynomial.X - Polynomial.C z₀) * q₂ = q₁ := by
        refine Polynomial.ext fun i => ?_
        simp only [q₂, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
          Polynomial.coeff_monomial, Finset.sum_ite_eq']
        split_ifs with hi
        · exact EuclideanDomain.mul_div_cancel' hlin_ne (hdvd_q i)
        · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
      have hr_dvd : (Polynomial.X - Polynomial.C z₀) ∣ r := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        have hfz0' : q₁.map (Polynomial.evalRingHom z₀) = 0 := hfz0
        have hm := congrArg (Polynomial.map (Polynomial.evalRingHom z₀)) hbez_min
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hpz0, hfz0',
          mul_zero, add_zero] at hm
        have hc := congrArg (fun f => f.eval 0) hm.symm
        simpa using hc
      let r₂ := r / (Polynomial.X - Polynomial.C z₀)
      have hr₂_mul : (Polynomial.X - Polynomial.C z₀) * r₂ = r :=
        EuclideanDomain.mul_div_cancel' hlin_ne hr_dvd
      have hq₂_ne : q₂ ≠ 0 := fun h => hq₁_ne (by rw [← hq₂_mul, h, mul_zero])
      have hr₂_ne : r₂ ≠ 0 := fun h => hr_ne (by rw [← hr₂_mul, h, mul_zero])
      have hpq₂ : p * q₂ = q * p₂ := by
        apply mul_left_cancel₀ hClin_ne
        calc Polynomial.C (Polynomial.X - Polynomial.C z₀) * (p * q₂)
            = p * (Polynomial.C (Polynomial.X - Polynomial.C z₀) * q₂) := by ring
          _ = p * q₁ := by rw [hq₂_mul]
          _ = q * p₁ := hpq_min
          _ = Polynomial.C (Polynomial.X - Polynomial.C z₀) * (q * p₂) := by
            rw [← hp₂_mul]; ring
      have hbez₂ : A * p₂ + B * q₂ = Polynomial.C r₂ := by
        apply mul_left_cancel₀ hClin_ne
        calc Polynomial.C (Polynomial.X - Polynomial.C z₀) * (A * p₂ + B * q₂)
            = A * (Polynomial.C (Polynomial.X - Polynomial.C z₀) * p₂) +
                B * (Polynomial.C (Polynomial.X - Polynomial.C z₀) * q₂) := by ring
          _ = A * p₁ + B * q₁ := by rw [hp₂_mul, hq₂_mul]
          _ = Polynomial.C r := hbez_min
          _ = Polynomial.C (Polynomial.X - Polynomial.C z₀) * Polynomial.C r₂ := by
            rw [← hr₂_mul, map_mul]
      have hr₂_deg : r₂.natDegree < r.natDegree := by
        rw [← hr₂_mul, Polynomial.natDegree_mul hlin_ne hr₂_ne,
          Polynomial.natDegree_X_sub_C]
        omega
      exact Nat.not_lt_of_ge (hmin p₂ q₂ A B r₂ hpq₂ hq₂_ne hr₂_ne hbez₂) hr₂_deg
    obtain ⟨δ₀, hδ₀_pos, hδ₀_U⟩ := Metric.isOpen_iff.mp isOpen_Uexp ![z₀, w₀] hxU
    let S_roots := fz₀.roots.toFinset.erase w₀
    let rad₀ : ℝ :=
      if hne : S_roots.Nonempty then
        min (δ₀ / 2) ((S_roots.image (fun w => dist w w₀)).min' (hne.image _) / 2)
      else δ₀ / 2
    have hrad₀_pos : 0 < rad₀ := by
      by_cases hne : S_roots.Nonempty
      · simp only [rad₀, hne, ↓reduceDIte, lt_min_iff, half_pos hδ₀_pos, true_and]
        have hm := Finset.min'_mem (S_roots.image (fun w => dist w w₀)) (hne.image _)
        obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hm
        rw [← hw_eq]
        exact half_pos (dist_pos.mpr (Finset.ne_of_mem_erase hw))
      · simp [rad₀, hne, half_pos hδ₀_pos]
    have hrad₀_le : rad₀ ≤ δ₀ / 2 := by
      by_cases hne : S_roots.Nonempty
      · simp [rad₀, hne]
      · simp [rad₀, hne]
    have hsphere_nz : ∀ w ∈ sphere w₀ rad₀, fz₀.eval w ≠ 0 := by
      intro w hw h0
      have hw_dist : dist w w₀ = rad₀ := hw
      have hw_ne : w ≠ w₀ := fun h => by rw [h, dist_self] at hw_dist; linarith
      have hw_mem : w ∈ S_roots :=
        Finset.mem_erase.mpr ⟨hw_ne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfz₀_ne).mpr h0)⟩
      have hne : S_roots.Nonempty := ⟨w, hw_mem⟩
      have hle : (S_roots.image (fun y => dist y w₀)).min' (hne.image _) ≤ dist w w₀ :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw_mem)
      have hrad_le : rad₀ ≤ (S_roots.image (fun y => dist y w₀)).min' (hne.image _) / 2 := by
        simp [rad₀, hne]
      linarith
    have hsph_comp : IsCompact (sphere w₀ rad₀) := isCompact_sphere w₀ rad₀
    have hsph_ne : (sphere w₀ rad₀).Nonempty := ⟨w₀ + rad₀, by simp [abs_of_pos hrad₀_pos]⟩
    obtain ⟨w₁, hw₁, hw₁_min⟩ := hsph_comp.exists_isMinOn hsph_ne
      (fz₀.continuous.norm.continuousOn)
    set m : ℝ := ‖fz₀.eval w₁‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hsphere_nz w₁ hw₁)
    let errFn : ℂ → ℝ :=
      fun z => ∑ i ∈ q₁.support, ‖(q₁.coeff i).eval z - (q₁.coeff i).eval z₀‖ * (‖w₀‖ + rad₀) ^ i
    have herr_cont : ContinuousAt errFn z₀ := by
      refine (continuous_finsetSum q₁.support fun i _ => ?_).continuousAt
      exact (((q₁.coeff i).continuous.sub continuous_const).norm).mul continuous_const
    have herr_zero : errFn z₀ = 0 := by simp [errFn]
    obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.continuousAt_iff.mp herr_cont (m / 2) (half_pos hm_pos)
    let ε := min (δ₀ / 2) ε₀
    have hε_pos : 0 < ε := lt_min (half_pos hδ₀_pos) hε₀_pos
    have herr_bound : ∀ z ∈ ball z₀ ε, ∀ w ∈ closedBall w₀ rad₀,
        ‖MvPolynomial.eval ![z, w] Q₁ - MvPolynomial.eval ![z₀, w] Q₁‖ < m / 2 := by
      intro z hz w hw
      have hzε₀ : dist z z₀ < ε₀ := lt_of_lt_of_le hz (min_le_right _ _)
      have herr_lt : errFn z < m / 2 := by
        have h1 := hε₀ hzε₀
        rw [herr_zero, Real.dist_eq, sub_zero, abs_of_nonneg] at h1
        · exact h1
        · exact Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (by positivity)
      have hw_norm : ‖w‖ ≤ ‖w₀‖ + rad₀ := by
        have hdw : ‖w - w₀‖ ≤ rad₀ := mem_closedBall_iff_norm.mp hw
        calc ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
          _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
          _ ≤ ‖w₀‖ + rad₀ := by linarith
      rw [toPoly₂_symm_eval, toPoly₂_symm_eval, ← Polynomial.eval_sub]
      have hsum_eq :
          (q₁.map (Polynomial.evalRingHom z) - q₁.map (Polynomial.evalRingHom z₀)).eval w =
          ∑ i ∈ q₁.support, ((q₁.coeff i).eval z - (q₁.coeff i).eval z₀) * w ^ i := by
        simp only [Polynomial.eval_sub, Polynomial.eval_map, Polynomial.eval₂_eq_sum]
        simp only [Polynomial.sum_def, Polynomial.coe_evalRingHom]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hsum_eq]
      calc ‖∑ i ∈ q₁.support, ((q₁.coeff i).eval z - (q₁.coeff i).eval z₀) * w ^ i‖
          ≤ ∑ i ∈ q₁.support, ‖((q₁.coeff i).eval z - (q₁.coeff i).eval z₀) * w ^ i‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i ∈ q₁.support, ‖(q₁.coeff i).eval z - (q₁.coeff i).eval z₀‖ * (‖w₀‖ + rad₀) ^ i := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_norm i) (norm_nonneg _)
        _ = errFn z := rfl
        _ < m / 2 := herr_lt
    have hr_ball : ∀ z ∈ ball z₀ ε, r.eval z = 0 := by
      intro z hz
      have hex_root : ∃ w ∈ closedBall w₀ rad₀, MvPolynomial.eval ![z, w] Q₁ = 0 := by
        by_contra hno
        push Not at hno
        let invQz : ℂ → ℂ := fun w => (MvPolynomial.eval ![z, w] Q₁)⁻¹
        have hdiff_inv : DiffContOnCl ℂ invQz (ball w₀ rad₀) := by
          have hpoly_diff : Differentiable ℂ (fun w => MvPolynomial.eval ![z, w] Q₁) := by
            have heq : (fun w => MvPolynomial.eval ![z, w] Q₁) =
                fun w => (q₁.map (Polynomial.evalRingHom z)).eval w := by
              ext w; exact toPoly₂_symm_eval q₁ z w
            rw [heq]
            exact (q₁.map (Polynomial.evalRingHom z)).differentiable
          exact ⟨hpoly_diff.differentiableOn.inv fun w hw =>
            hno w (ball_subset_closedBall hw),
            hpoly_diff.continuous.continuousOn.inv₀ fun w hw =>
              hno w (by rw [closure_ball w₀ hrad₀_pos.ne'] at hw; exact hw)⟩
        have hfront : ∀ w ∈ frontier (ball w₀ rad₀), ‖invQz w‖ ≤ (m / 2)⁻¹ := by
          intro w hw
          have hw_sph : w ∈ sphere w₀ rad₀ := by
            rw [frontier_ball w₀ hrad₀_pos.ne'] at hw; exact hw
          have hw_cl : w ∈ closedBall w₀ rad₀ := sphere_subset_closedBall hw_sph
          have hlow : m / 2 < ‖MvPolynomial.eval ![z, w] Q₁‖ := by
            have hb := herr_bound z hz w hw_cl
            have hfz_m : m ≤ ‖MvPolynomial.eval ![z₀, w] Q₁‖ := by
              rw [toPoly₂_symm_eval]
              exact hw₁_min hw_sph
            have htr : ‖MvPolynomial.eval ![z₀, w] Q₁‖ ≤
                ‖MvPolynomial.eval ![z, w] Q₁‖ +
                  ‖MvPolynomial.eval ![z, w] Q₁ - MvPolynomial.eval ![z₀, w] Q₁‖ := by
              calc ‖MvPolynomial.eval ![z₀, w] Q₁‖
                  = ‖MvPolynomial.eval ![z, w] Q₁ -
                      (MvPolynomial.eval ![z, w] Q₁ - MvPolynomial.eval ![z₀, w] Q₁)‖ := by ring_nf
                _ ≤ _ := norm_sub_le _ _
            linarith
          simp only [invQz, norm_inv]
          exact inv_anti₀ (half_pos hm_pos) hlow.le
        have hmax : ‖invQz w₀‖ ≤ (m / 2)⁻¹ :=
          Complex.norm_le_of_forall_mem_frontier_norm_le
            isBounded_ball hdiff_inv hfront (subset_closure (mem_ball_self hrad₀_pos))
        have h0_lt := herr_bound z hz w₀ (mem_closedBall_self hrad₀_pos.le)
        rw [hxQ, sub_zero] at h0_lt
        have h0_ge : m / 2 ≤ ‖MvPolynomial.eval ![z, w₀] Q₁‖ := by
          have hpos : 0 < ‖MvPolynomial.eval ![z, w₀] Q₁‖ :=
            norm_pos_iff.mpr (hno w₀ (mem_closedBall_self hrad₀_pos.le))
          simp only [invQz, norm_inv] at hmax
          have hle := inv_le_of_inv_le₀ hpos hmax
          rwa [inv_inv] at hle
        linarith
      obtain ⟨w, hw_cl, hw_q0⟩ := hex_root
      have hzwU : ![z, w] ∈ Uexp := by
        refine hδ₀_U ?_
        rw [mem_ball, dist_pi_lt_iff hδ₀_pos]
        intro i
        fin_cases i
        · exact lt_trans (lt_of_lt_of_le hz (min_le_left _ _)) (half_lt_self hδ₀_pos)
        · exact lt_of_le_of_lt (le_trans hw_cl hrad₀_le) (half_lt_self hδ₀_pos)
      have hw_p0 : MvPolynomial.eval ![z, w] P₁ = 0 := by
        have := hPQ₁ ![z, w] hzwU
        rw [hw_q0, zero_mul] at this
        exact this.symm
      have hm := congrArg (fun f => (f.map (Polynomial.evalRingHom z)).eval w) hbez_min
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.coe_evalRingHom] at hm
      rw [← toPoly₂_symm_eval p₁ z w, ← toPoly₂_symm_eval q₁ z w] at hm
      change _ = r.eval z at hm
      rw [hw_p0, hw_q0, mul_zero, mul_zero, add_zero] at hm
      exact hm.symm
    exact hr_ne (poly_eq_zero_of_ball hε_pos hr_ball)
  have hQ₁_const : ∃ c : ℂ, c ≠ 0 ∧ Q₁ = MvPolynomial.C c := by
    refine poly_zero_subset_exp_const Q₁ fun z w h0 => ?_
    by_contra hne
    exact hQ₁_no_zeros ![z, w] hne h0
  obtain ⟨c, hc, hQ₁c⟩ := hQ₁_const
  refine ⟨MvPolynomial.C c⁻¹ * P₁, fun x hx => ?_⟩
  have h1 := hPQ₁ x hx
  rw [hQ₁c, MvPolynomial.eval_C] at h1
  calc g x = c⁻¹ * (c * g x) := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    _ = c⁻¹ * MvPolynomial.eval x P₁ := by rw [h1]
    _ = MvPolynomial.eval x (MvPolynomial.C c⁻¹ * P₁) := by simp

private lemma differentiable_mvPolynomial_eval (P : MvPolynomial (Fin 2) ℂ) :
    Differentiable ℂ (fun x : Fin 2 → ℂ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [differentiable_const]
  | add a b ha hb =>
    intro x
    simp only [map_add]
    exact (ha x).add (hb x)
  | mul_X a i ha =>
    intro x
    simp only [map_mul, MvPolynomial.eval_X]
    exact (ha x).mul (differentiableAt_pi.mp differentiableAt_id i)

private theorem mo_176074_disproof : type_of% @OMA.S_mo_176074.main := by
  intro hall
  let K : Set (Fin 2 → ℂ) := (fun w => ![0, w]) '' sphere (1 : ℂ) (1 / 2)
  have hK_comp : IsCompact K := by
    refine (isCompact_sphere (1 : ℂ) (1 / 2)).image ?_
    exact continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id]
  have hK_sub : K ⊆ Uexp := by
    rintro _ ⟨w, hw, rfl⟩
    change w ≠ Complex.exp 0
    rw [Complex.exp_zero]
    intro h1
    rw [h1, mem_sphere_iff_norm, sub_self, norm_zero] at hw
    norm_num at hw
  obtain ⟨P, Q, g, hQ, hg_diff, hPQ, happrox⟩ :=
    hall 2 (by omega) Uexp isOpen_Uexp holoConvex_Uexp
      (fun x => (x 1 - Complex.exp (x 0))⁻¹) differentiableOn_inv_exp K hK_comp hK_sub 1 zero_lt_one
  obtain ⟨Rpoly, hg_poly⟩ := rational_holomorphic_on_Uexp_is_poly P Q hQ g hg_diff hPQ
  let γ : ℂ → ℂ := fun w => MvPolynomial.eval ![0, w] Rpoly
  have hγ_diff : Differentiable ℂ γ := by
    let φ : ℂ → Fin 2 → ℂ := fun w => ![0, w]
    have hφ : Differentiable ℂ φ :=
      differentiable_pi.mpr fun i => by fin_cases i <;> [exact differentiable_const 0; exact differentiable_id]
    exact (differentiable_mvPolynomial_eval Rpoly).comp hφ
  have hγ_int : (∮ w in C((1 : ℂ), (1 / 2 : ℝ)), γ w) = 0 :=
    hγ_diff.diffContOnCl.circleIntegral_eq_zero (by norm_num)
  have hinv_int : (∮ w in C((1 : ℂ), (1 / 2 : ℝ)), (w - 1)⁻¹) = 2 * Real.pi * Complex.I :=
    circleIntegral.integral_sub_inv_of_mem_ball (by simp)
  have hR_pos : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hci1 : CircleIntegrable (fun w : ℂ => (w - 1)⁻¹) 1 (1 / 2) := by
    refine ContinuousOn.circleIntegrable hR_pos ?_
    exact (continuousOn_id.sub continuousOn_const).inv₀ fun w hw h0 => by
      rw [mem_sphere_iff_norm] at hw
      have h0' : w - 1 = 0 := h0
      rw [h0', norm_zero] at hw
      norm_num at hw
  have hci2 : CircleIntegrable γ 1 (1 / 2) :=
    hγ_diff.continuous.continuousOn.circleIntegrable hR_pos
  have hdiff_int : (∮ w in C((1 : ℂ), (1 / 2 : ℝ)), ((w - 1)⁻¹ - γ w)) = 2 * Real.pi * Complex.I := by
    rw [circleIntegral.integral_sub hci1 hci2, hinv_int, hγ_int, sub_zero]
  have hbound : ∀ w ∈ sphere (1 : ℂ) (1 / 2), ‖(w - 1)⁻¹ - γ w‖ ≤ 1 := by
    intro w hw
    have hwK : ![0, w] ∈ K := ⟨w, hw, rfl⟩
    have hwU : ![0, w] ∈ Uexp := hK_sub hwK
    have hg_val : γ w = g ![0, w] := (hg_poly ![0, w] hwU).symm
    have hf_val : (w - 1)⁻¹ = (![0, w] 1 - Complex.exp (![0, w] 0))⁻¹ := by
      simp [Complex.exp_zero]
    rw [hg_val, hf_val, norm_sub_rev]
    exact (happrox ![0, w] hwK).le
  have hnorm_le := circleIntegral.norm_integral_le_of_norm_le_const hR_pos hbound
  rw [hdiff_int] at hnorm_le
  have hnorm_eq : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one]
  rw [hnorm_eq] at hnorm_le
  linarith [Real.pi_pos]

end OMA.P_mo_176074

open OMA.P_mo_176074

theorem OMA.solution : type_of% @OMA.S_mo_176074.main := mo_176074_disproof
