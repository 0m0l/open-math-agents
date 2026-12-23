/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @MBMMurad (upstream commit b7f992bd12651d1c6e32463b1fa1ef50b9fbb7cf).
Proof from @deepqntm (PR #187230, commit 33cc414409c43c17749baa8dfc905e6d30942189).
Source: https://github.com/deepqntm/open-math-agents/blob/33cc414409c43c17749baa8dfc905e6d30942189/proofs/mo-457683.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_457683

-- Credit: @deepqntm

namespace KuramotoNotes

open Filter Set OMA.S_mo_457683
open scoped Topology

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

noncomputable def energy (x : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, G.adjMatrix ℝ i j * (1 - Real.cos (x i - x j))) / 2

noncomputable def speedSq (x : Fin n → ℝ) : ℝ := ∑ i, (field G x i) ^ 2

theorem energy_nonneg (x : Fin n → ℝ) : 0 ≤ energy G x := by
  refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_) (by norm_num)
  refine mul_nonneg ?_ (sub_nonneg.mpr (Real.cos_le_one _))
  rw [G.adjMatrix_apply]
  split <;> norm_num

theorem speedSq_nonneg (x : Fin n → ℝ) : 0 ≤ speedSq G x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem abs_field_le_speed (x : Fin n → ℝ) (i : Fin n) :
    |field G x i| ≤ Real.sqrt (speedSq G x) := by
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun j => (field G x j) ^ 2)
    (fun j _ => sq_nonneg (field G x j)) (Finset.mem_univ i)

theorem continuous_energy : Continuous (energy G) := by
  unfold energy
  fun_prop

private theorem sum_interaction (x v : Fin n → ℝ) :
    (∑ i, ∑ j, G.adjMatrix ℝ i j * Real.sin (x i - x j) * (v i - v j)) / 2 =
      -(∑ i, field G x i * v i) := by
  let b : Fin n → Fin n → ℝ := fun i j => G.adjMatrix ℝ i j * Real.sin (x i - x j)
  have hskew (i j : Fin n) : b j i = -b i j := by
    have hsymm : G.adjMatrix ℝ j i = G.adjMatrix ℝ i j :=
      G.isSymm_adjMatrix.apply i j
    change G.adjMatrix ℝ j i * Real.sin (x j - x i) =
      -(G.adjMatrix ℝ i j * Real.sin (x i - x j))
    rw [hsymm, show x j - x i = -(x i - x j) by ring, Real.sin_neg, mul_neg]
  change (∑ i, ∑ j, b i j * (v i - v j)) / 2 = -(∑ i, field G x i * v i)
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hswap : (∑ i, ∑ j, b i j * v j) = -(∑ i, ∑ j, b i j * v i) := by
    calc
      _ = ∑ i, ∑ j, b j i * v i := Finset.sum_comm
      _ = ∑ i, ∑ j, -(b i j * v i) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hskew, neg_mul]
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have hfield (i : Fin n) : -(field G x i * v i) = ∑ j, b i j * v i := by
    rw [← Finset.sum_mul]
    simp [field, b]
  have hsum : (∑ i, ∑ j, b i j * v i) = -(∑ i, field G x i * v i) := by
    simp_rw [← hfield, Finset.sum_neg_distrib]
  rw [hswap, hsum]
  ring

theorem hasDerivAt_energy_along {θ : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ v t) :
    HasDerivAt (fun s => energy G (θ s)) (-(∑ i, field G (θ t) i * v i)) t := by
  have hx (i : Fin n) := hasDerivAt_pi.mp hθ i
  have hij (i j : Fin n) : HasDerivAt
      (fun s => G.adjMatrix ℝ i j * (1 - Real.cos (θ s i - θ s j)))
      (G.adjMatrix ℝ i j * Real.sin (θ t i - θ t j) * (v i - v j)) t := by
    have h := ((hasDerivAt_const t (1 : ℝ)).sub ((hx i).sub (hx j)).cos).const_mul
      (G.adjMatrix ℝ i j)
    simpa only [Pi.sub_apply, zero_sub, neg_mul, neg_neg, mul_assoc] using h
  have h := (HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) => hij i j))).div_const 2
  rw [sum_interaction] at h
  exact h

theorem hasDerivAt_energy {θ : ℝ → Fin n → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (field G (θ t)) t) :
    HasDerivAt (fun s => energy G (θ s)) (-speedSq G (θ t)) t := by
  simpa only [speedSq, pow_two] using hasDerivAt_energy_along G hθ

private theorem bounded_with_tail {θ : ℝ → Fin n → ℝ} (hθ : ContinuousOn θ (Ici 0))
    {s B : ℝ} (htail : ∀ t, s ≤ t → ‖θ t‖ ≤ B) :
    ∃ M : ℝ, ∀ t, 0 ≤ t → ‖θ t‖ ≤ M := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.bddAbove_image (f := fun t => ‖θ t‖)
    (hθ.norm.mono (show Icc 0 s ⊆ Ici 0 from fun _ ht => ht.1))
  refine ⟨max B₀ B, fun t ht => ?_⟩
  by_cases hst : s ≤ t
  · exact (htail t hst).trans (le_max_right _ _)
  · exact (hB₀ ⟨t, ⟨ht, le_of_not_ge hst⟩, rfl⟩).trans (le_max_left _ _)

private theorem abs_sub_le_of_antitone {f φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hplus : AntitoneOn (fun t => f t + φ t) (Icc a b))
    (hminus : AntitoneOn (fun t => -f t + φ t) (Icc a b)) :
    |f b - f a| ≤ φ a - φ b := by
  have h₁ := hplus (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have h₂ := hminus (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Boundedness from a gradient inequality on each sufficiently short energy interval. -/
def EnergyGauge : Prop :=
  ∀ L : ℝ, ∃ δ > 0, ∃ B : ℝ, ∃ W w : ℝ → ℝ, ∃ D : Set ℝ, D.Countable ∧
    (∀ e ∈ Ioo L (L + δ), |W e| ≤ B ∧ HasDerivAt W (w e) e) ∧
    ContinuousOn w (Ioo L (L + δ)) ∧
    (∀ x : Fin n → ℝ, energy G x ∈ Ioo L (L + δ) → energy G x ∉ D →
      1 ≤ Real.sqrt (speedSq G x) * w (energy G x))

private theorem bounded_of_tail_gauge {θ : ℝ → Fin n → ℝ}
    (hθ : ContinuousOn θ (Ici 0)) {s : ℝ} (hs : 0 ≤ s)
    (hder : ∀ t, s < t → HasDerivAt θ (field G (θ t)) t)
    (φ φ' : ℝ → ℝ) (B : ℝ) (hc : ContinuousOn φ (Ici s))
    (hd : ∀ t, s < t → HasDerivAt φ (φ' t) t)
    (hB : ∀ t, s ≤ t → |φ t| ≤ B)
    (hspeed : ∀ t, s < t → Real.sqrt (speedSq G (θ t)) ≤ -φ' t) :
    ∃ M : ℝ, ∀ t, 0 ≤ t → ‖θ t‖ ≤ M := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB s le_rfl)
  apply bounded_with_tail hθ (s := s) (B := ‖θ s‖ + 2 * B)
  intro t hst
  have hφct := hc.mono (show Icc s t ⊆ Ici s from fun _ h => h.1)
  have hdist : ‖θ t - θ s‖ ≤ 2 * B := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hsub : Icc s t ⊆ Ici 0 := fun _ h => hs.trans h.1
    have hct := (continuous_apply i).comp_continuousOn (hθ.mono hsub)
    have hu (u : ℝ) (hu : u ∈ interior (Icc s t)) : s < u := by
      rw [interior_Icc] at hu
      exact hu.1
    have hcoord (u : ℝ) (hm : u ∈ interior (Icc s t)) :
        HasDerivAt (fun v => θ v i) (field G (θ u) i) u :=
      hasDerivAt_pi.mp (hder u (hu u hm)) i
    have hplus : AntitoneOn (fun u => θ u i + φ u) (Icc s t) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t) (hct.add hφct)
      · intro u hm
        exact ((hcoord u hm).add (hd u (hu u hm))).hasDerivWithinAt
      · intro u hm
        have hle := (le_abs_self (field G (θ u) i)).trans
          ((abs_field_le_speed G (θ u) i).trans (hspeed u (hu u hm)))
        linarith
    have hminus : AntitoneOn (fun u => -θ u i + φ u) (Icc s t) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t) (hct.neg.add hφct)
      · intro u hm
        exact ((hcoord u hm).neg.add (hd u (hu u hm))).hasDerivWithinAt
      · intro u hm
        have hle := (neg_le_abs (field G (θ u) i)).trans
          ((abs_field_le_speed G (θ u) i).trans (hspeed u (hu u hm)))
        linarith
    change |θ t i - θ s i| ≤ 2 * B
    refine (abs_sub_le_of_antitone hst hplus hminus).trans ?_
    linarith [(abs_le.mp (hB s le_rfl)).2, (abs_le.mp (hB t hst)).1]
  calc
    ‖θ t‖ = ‖θ s + (θ t - θ s)‖ := congrArg norm (by abel)
    _ ≤ ‖θ s‖ + ‖θ t - θ s‖ := norm_add_le _ _
    _ ≤ ‖θ s‖ + 2 * B := by exact add_le_add_right hdist _

theorem bounded_of_energy_gauge (hgauge : EnergyGauge G) (θ : ℝ → Fin n → ℝ)
    (hθ : ∀ t, 0 ≤ t → HasDerivWithinAt θ (field G (θ t)) (Ici 0) t) :
    ∃ M : ℝ, ∀ t, 0 ≤ t → ‖θ t‖ ≤ M := by
  let E := fun t => energy G (θ t)
  let q := fun t => speedSq G (θ t)
  have hθc : ContinuousOn θ (Ici 0) := fun t ht => (hθ t ht).continuousWithinAt
  have hθ' (t : ℝ) (ht : 0 < t) : HasDerivAt θ (field G (θ t)) t :=
    (hθ t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hE (t : ℝ) (ht : 0 < t) : HasDerivAt E (-q t) t := hasDerivAt_energy G (hθ' t ht)
  have hEc : ContinuousOn E (Ici 0) := (continuous_energy G).comp_continuousOn hθc
  have hanti : AntitoneOn E (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hEc
    · intro t ht
      rw [interior_Ici] at ht
      exact (hE t ht).hasDerivWithinAt
    · intro t _
      exact neg_nonpos.mpr (speedSq_nonneg G (θ t))
  let Ebar : ℝ → ℝ := fun t => E (max t 0)
  have hbar : Antitone Ebar := fun a b hab =>
    hanti (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hbelow : BddBelow (range Ebar) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact energy_nonneg G _
  let L : ℝ := ⨅ t, Ebar t
  have hL (t : ℝ) (ht : 0 ≤ t) : L ≤ E t := by
    simpa [Ebar, max_eq_left ht] using ciInf_le hbelow t
  have hlim : Tendsto E atTop (𝓝 L) := by
    apply (tendsto_atTop_ciInf hbar hbelow).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [Ebar, max_eq_left ht]
  by_cases hh : ∃ t, 0 ≤ t ∧ E t = L
  · obtain ⟨s, hs, hsL⟩ := hh
    have hflat (t : ℝ) (hst : s ≤ t) : E t = L :=
      (hsL ▸ hanti hs (hs.trans hst) hst).antisymm (hL t (hs.trans hst))
    apply bounded_of_tail_gauge G hθc hs (fun t ht => hθ' t (hs.trans_lt ht))
      (fun _ => 0) (fun _ => 0) 0 continuousOn_const
      (fun t _ => hasDerivAt_const t 0) (fun _ _ => by simp)
    intro t ht
    have hloc : E =ᶠ[𝓝 t] fun _ => L := (eventually_gt_nhds ht).mono fun u hu => hflat u hu.le
    have hz : q t = 0 := by
      linarith [(hE t (hs.trans_lt ht)).unique ((hasDerivAt_const t L).congr_of_eventuallyEq hloc)]
    change Real.sqrt (q t) ≤ -0
    simp [hz]
  · obtain ⟨δ, hδ, B, W, w, D, hD, hW, hw, hineq⟩ := hgauge L
    have hpos (t : ℝ) (ht : 0 ≤ t) : L < E t :=
      lt_of_le_of_ne (hL t ht) (Ne.symm (fun heq => hh ⟨t, ht, heq⟩))
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp
      (hlim.eventually (gt_mem_nhds (lt_add_of_pos_right L hδ)))
    let s := max s₀ 1
    have hs : 0 < s := zero_lt_one.trans_le (le_max_right _ _)
    have hi (t : ℝ) (ht : s ≤ t) : E t ∈ Ioo L (L + δ) :=
      ⟨hpos t (hs.le.trans ht), hs₀ t ((le_max_left _ _).trans ht)⟩
    let φ := fun t => W (E t)
    let φ' := fun t => -(q t * w (E t))
    have hφ (t : ℝ) (ht : s ≤ t) : HasDerivAt φ (φ' t) t := by
      simpa [φ, φ', mul_comm, Function.comp_def] using ((hW (E t) (hi t ht)).2.comp t (hE t (hs.trans_le ht)))
    refine bounded_of_tail_gauge G hθc hs.le (fun t ht => hθ' t (hs.trans ht)) φ φ' B
      (fun t ht => (hφ t ht).continuousAt.continuousWithinAt) (fun t ht => hφ t ht.le)
      (fun t ht => (hW (E t) (hi t ht)).1) ?_
    intro t ht
    change Real.sqrt (q t) ≤ -φ' t
    rw [show -φ' t = q t * w (E t) by simp [φ']]
    have hgood (u : ℝ) (hu : s ≤ u) (hDu : E u ∉ D) : Real.sqrt (q u) ≤ q u * w (E u) := by
      have hu' : 1 ≤ Real.sqrt (q u) * w (E u) := hineq (θ u) (hi u hu) hDu
      have h := mul_le_mul_of_nonneg_left hu' (Real.sqrt_nonneg (q u))
      simpa only [mul_one, ← mul_assoc, ← pow_two, Real.sq_sqrt (show 0 ≤ q u from speedSq_nonneg G _)] using h
    by_cases hz : q t = 0
    · simp [hz]
    by_contra! hfail
    have hqc : ContinuousAt q t := by
      have hc : Continuous (speedSq G) := by unfold speedSq field; fun_prop
      exact hc.continuousAt.comp (hθ' t (hs.trans ht)).continuousAt
    have hec := (hE t (hs.trans ht)).continuousAt
    have hwc : ContinuousAt (fun u => w (E u)) t :=
      (hw.continuousAt (isOpen_Ioo.mem_nhds (hi t ht.le))).comp hec
    have hqpos : ∀ᶠ u in 𝓝 t, 0 < q u :=
      hqc (lt_mem_nhds (lt_of_le_of_ne (speedSq_nonneg G (θ t)) (Ne.symm hz)))
    have hevt : ∀ᶠ u in 𝓝 t, s < u ∧ 0 < q u ∧ q u * w (E u) < Real.sqrt (q u) :=
      (eventually_gt_nhds ht).and (hqpos.and ((hqc.mul hwc).eventually_lt hqc.sqrt hfail))
    obtain ⟨a, b, htI, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hevt
    have hstrict : StrictAntiOn E (Ioo a b) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioo a b)
      · exact hEc.mono fun u hu => hs.le.trans (hsub hu).1.le
      · intro u hu
        rw [interior_Ioo] at hu
        rw [(hE u (hs.trans (hsub hu).1)).deriv]
        exact neg_neg_of_pos (hsub hu).2.1
    have hcount : (Ioo a b).Countable :=
      (show MapsTo E (Ioo a b) D from fun u hu => by
        by_contra hn
        exact (not_lt_of_ge (hgood u (hsub hu).1.le hn)) (hsub hu).2.2).countable_of_injOn
        hstrict.injOn hD
    have hab' : a < b := htI.1.trans htI.2
    have hvol := hcount.measure_zero (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hvol
    exact (not_le.mpr hab') hvol


end KuramotoNotes

namespace KuramotoAlgebra

open MvPolynomial
open Filter Set
open scoped Topology

/-- Pure powers with smaller-degree right sides make the quotient finite over the coefficients. -/
theorem finite_power_quotient {ι R : Type*} [Finite ι] [CommRing R]
    (D : ℕ) (r : ι → MvPolynomial ι R) (hr : ∀ i, (r i).totalDegree < D) :
    Module.Finite R (MvPolynomial ι R ⧸ Ideal.span (Set.range fun i => X i ^ D - r i)) := by
  classical
  let I : Ideal (MvPolynomial ι R) := Ideal.span (Set.range fun i => X i ^ D - r i)
  let q := Ideal.Quotient.mkₐ R I
  let small : (ι → Fin D) → (ι →₀ ℕ) :=
    fun e => Finsupp.equivFunOnFinite.symm (fun i => (e i).val)
  let S : Set (MvPolynomial ι R ⧸ I) := Set.range fun e => q (monomial (small e) 1)
  let M := Submodule.span R S
  have hrel (i : ι) : q (X i ^ D) = q (r i) := by
    apply sub_eq_zero.mp
    rw [← map_sub, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i, rfl⟩
  let d (s : ι →₀ ℕ) : ℕ := s.sum fun _ k => k
  have dadd (a b : ι →₀ ℕ) : d (a + b) = d a + d b := by
    exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have hscale (s : ι →₀ ℕ) (c : R) : q (monomial s c) = c • q (monomial s 1) := by
    simpa [MvPolynomial.smul_monomial] using (q.toLinearMap.map_smul c (monomial s (1 : R)))
  have hmon (s : ι →₀ ℕ) : q (monomial s 1) ∈ M := by
    induction hs : d s using Nat.strong_induction_on generalizing s with
    | h k ih =>
      by_cases h : ∀ i, s i < D
      · let e : ι → Fin D := fun i => ⟨s i, h i⟩
        have he : small e = s := by ext i; rfl
        exact Submodule.subset_span (show q (monomial s 1) ∈ S from
          ⟨e, congrArg (fun v => q (monomial v 1)) he⟩)
      · push Not at h
        obtain ⟨i, hi⟩ := h
        let b := s - Finsupp.single i D
        have hbs : b + Finsupp.single i D = s :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
        have hdk : d b + D = k := by
          rw [← hs, ← hbs, dadd]
          simp [d, Finsupp.sum_single_index]
        have hm : q (monomial s 1) = q (monomial b 1 * r i) := by
          calc
            _ = q (monomial b 1 * X i ^ D) := by rw [X_pow_eq_monomial, monomial_mul, mul_one, hbs]
            _ = _ := by rw [map_mul, map_mul, hrel]
        rw [hm, (r i).as_sum, Finset.mul_sum, map_sum]
        apply Submodule.sum_mem
        intro v hv
        rw [monomial_mul, one_mul, hscale]
        have he : d v < D :=
          (Finset.le_sup (f := d) hv).trans_lt (hr i)
        have hdb : d (b + v) < k := by rw [dadd, ← hdk]; omega
        exact M.smul_mem _ (ih _ hdb _ rfl)
  have hp (p : MvPolynomial ι R) : q p ∈ M := by
    induction p using MvPolynomial.induction_on' with
    | monomial v c => rw [hscale]; exact M.smul_mem c (hmon v)
    | add f g hf hg => simpa only [map_add] using M.add_mem hf hg
  have ht : M = ⊤ := by
    refine top_unique fun a _ => ?_
    obtain ⟨p, rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mkₐ_surjective R I) a
    exact hp p
  refine ⟨?_⟩
  rw [← ht]
  exact Submodule.fg_span (Set.finite_range _)

/-- A solution of the power equations has every coordinate algebraic over the coefficients. -/
theorem exists_monic_of_power_eq {ι R : Type*} [Finite ι] [CommRing R]
    (D : ℕ) (r : ι → MvPolynomial ι R) (hr : ∀ i, (r i).totalDegree < D) (i : ι) :
    ∃ P : Polynomial R, P.Monic ∧
      ∀ (f : R →+* ℝ) (x : ι → ℝ), (∀ j, x j ^ D = eval₂ f x (r j)) →
        P.eval₂ f (x i) = 0 := by
  let I : Ideal (MvPolynomial ι R) := Ideal.span (Set.range fun i => X i ^ D - r i)
  let : Module.Finite R (MvPolynomial ι R ⧸ I) := finite_power_quotient D r hr
  let q := Ideal.Quotient.mkₐ R I
  obtain ⟨P, hm, hP⟩ := IsIntegral.of_finite R (q (X i))
  refine ⟨P, hm, fun f x hx => ?_⟩
  let ev : MvPolynomial ι R →+* ℝ := eval₂Hom f x
  have hI : I ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change ev (X j ^ D - r j) = 0
    simp [ev, hx j]
  let φ : (MvPolynomial ι R ⧸ I) →+* ℝ := Ideal.Quotient.lift I ev (fun _ ha => hI ha)
  have hφ (a : R) : φ (algebraMap R (MvPolynomial ι R ⧸ I) a) = f a := by
    change φ (Ideal.Quotient.mk I (C a)) = f a
    rw [show φ (Ideal.Quotient.mk I (C a)) = ev (C a) from Ideal.Quotient.lift_mk I ev _]
    simp [ev]
  have hxφ : φ (q (X i)) = x i := by
    change φ (Ideal.Quotient.mk I (X i)) = x i
    rw [show φ (Ideal.Quotient.mk I (X i)) = ev (X i) from Ideal.Quotient.lift_mk I ev _]
    simp [ev]
  have h := congrArg φ hP
  rw [map_zero, Polynomial.hom_eval₂] at h
  have hcomp : φ.comp (algebraMap R (MvPolynomial ι R ⧸ I)) = f := RingHom.ext hφ
  simpa only [hxφ, hcomp] using h

private theorem hasDerivAt_eval_update {ι R : Type*} [DecidableEq ι] [CommRing R]
    (p : MvPolynomial ι R) (f : R →+* ℝ) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => eval₂ f (Function.update x i t) p)
      (eval₂ f x (pderiv i p)) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [pderiv_C] using hasDerivAt_const (x i) (f a)
  | add p q hp hq => simpa [Pi.add_def] using hp.add hq
  | mul_X p j hp =>
    by_cases h : j = i
    · subst j
      simpa [Pi.mul_def, pderiv_mul, add_comm, mul_comm] using hp.mul (hasDerivAt_id' (x i))
    · simpa [pderiv_mul, h, Function.update_of_ne, mul_comm] using hp.mul_const (x j)

private abbrev Parameters := Polynomial (Polynomial ℝ)

private theorem continuous_evalEval_fixed_left (e : ℝ)
    (p : Polynomial (Polynomial (Polynomial ℝ))) :
    Continuous (fun x : ℝ × ℝ => p.eval₂ (Polynomial.evalEvalRingHom e x.1) x.2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval₂_add, Pi.add_def] using hp.add hq
  | monomial n a =>
    have ha : Continuous (Polynomial.evalEval e · a) := by
      rw [← Polynomial.eval₂_evalRingHom]
      exact a.continuous_eval₂ (Polynomial.evalRingHom e)
    simpa only [Polynomial.eval₂_monomial, Polynomial.coe_evalEvalRingHom, Pi.mul_def,
      Pi.pow_def, Function.comp_def] using (ha.comp continuous_fst).mul (continuous_snd.pow n)

private theorem eval₂_swap (P : Polynomial Parameters) (e T x : ℝ) :
    (Polynomial.Bivariate.swap P).eval₂ (Polynomial.evalEvalRingHom e x) T =
      P.eval₂ (Polynomial.evalEvalRingHom e T) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, Polynomial.eval₂_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.Bivariate.swap_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_monomial,
      Polynomial.eval₂_C, Polynomial.eval₂_map]
    have he : (Polynomial.evalEvalRingHom e x).comp Polynomial.C = Polynomial.evalRingHom e :=
      RingHom.ext fun p => Polynomial.evalEval_C e x p
    rw [he, Polynomial.eval₂_evalRingHom, map_pow, Polynomial.coe_evalEvalRingHom,
      Polynomial.evalEval_X, Polynomial.coe_evalEvalRingHom]

private theorem tendsto_leading_relation {P : Polynomial Parameters} {a : ℝ} {T y : ℕ → ℝ}
    {z : ℝ} (hT : Tendsto T atTop atTop) (hy : Tendsto y atTop (𝓝 z))
    (hroot : ∀ᶠ k in atTop, P.eval₂ (Polynomial.evalEvalRingHom a (T k)) (y k) = 0) :
    (Polynomial.Bivariate.swap P).leadingCoeff.evalEval a z = 0 := by
  let S := Polynomial.Bivariate.swap P
  have he : ∀ᶠ k in atTop, S.reverse.eval₂ (Polynomial.evalEvalRingHom a (y k)) (T k)⁻¹ = 0 := by
    filter_upwards [hroot, hT.eventually (eventually_gt_atTop 0)] with k hroot hpos
    let := invertibleOfNonzero hpos.ne'
    rw [← invOf_eq_inv, Polynomial.eval₂_reverse_eq_zero_iff, eval₂_swap]
    exact hroot
  have ht := (continuous_evalEval_fixed_left a S.reverse).continuousAt.tendsto.comp
    (hy.prodMk_nhds (tendsto_inv_atTop_zero.comp hT))
  have hz : S.reverse.eval₂ (Polynomial.evalEvalRingHom a z) 0 = 0 :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))
  simpa only [Polynomial.eval₂_at_zero, Polynomial.coeff_zero_reverse,
    Polynomial.coe_evalEvalRingHom] using hz

def fiber {ι κ : Type*} (F : MvPolynomial ι ℝ) (Cstr : κ → MvPolynomial ι ℝ) (e : ℝ) :
    Set (ι → ℝ) := {x | eval x F = e ∧ ∀ j, eval x (Cstr j) = 0}

/-- A fixed list of bivariate polynomials contains the coordinates of a minimizing point on
every nonempty energy fiber. The coordinate equations come from penalized minima. -/
theorem algebraic_fiber_minimum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F Q : MvPolynomial ι ℝ) (Cstr : κ → MvPolynomial ι ℝ)
    (hQ : ∀ x, 0 ≤ eval x Q)
    (hbox : ∀ e, ∀ x ∈ fiber F Cstr e, ∀ j, x j ∈ Ioo (-2 : ℝ) 2) :
    ∃ B : ι → Parameters, (∀ j, B j ≠ 0) ∧
      ∀ e, (fiber F Cstr e).Nonempty → ∃ z ∈ fiber F Cstr e,
        IsMinOn (fun x => eval x Q) (fiber F Cstr e) z ∧
          ∀ j, (B j).evalEval e (z j) = 0 := by
  classical
  let baseMap : ℝ →+* Parameters := Polynomial.C.comp Polynomial.C
  let liftP : MvPolynomial ι ℝ →+* MvPolynomial ι Parameters := MvPolynomial.map baseMap
  let eVar : MvPolynomial ι Parameters := C (Polynomial.C Polynomial.X)
  let tVar : MvPolynomial ι Parameters := C Polynomial.X
  let U := tVar * liftP Q + tVar ^ 2 *
    ((liftP F - eVar) ^ 2 + ∑ j, (liftP (Cstr j)) ^ 2)
  let d := Finset.univ.sup (fun j => (pderiv j U).totalDegree)
  let D := 2 * d + 1
  let V := U + ∑ j : ι, (X j : MvPolynomial ι Parameters) ^ (D + 1)
  let R (j : ι) := C (baseMap (-((D + 1 : ℕ) : ℝ)⁻¹)) * pderiv j U
  have hD (j : ι) : (R j).totalDegree < D := by
    calc
      _ ≤ (pderiv j U).totalDegree := by
        simpa [R] using totalDegree_mul
          (C (σ := ι) (baseMap (-((D + 1 : ℕ) : ℝ)⁻¹))) (pderiv j U)
      _ ≤ d := Finset.le_sup (f := fun i => (pderiv i U).totalDegree) (Finset.mem_univ j)
      _ < D := by dsimp [D]; omega
  choose P hPmonic hP using fun j => exists_monic_of_power_eq D R hD j
  let B (j : ι) := (Polynomial.Bivariate.swap (P j)).leadingCoeff
  refine ⟨B, fun j => Polynomial.leadingCoeff_ne_zero.mpr ?_, fun e he => ?_⟩
  · intro h
    apply (hPmonic j).ne_zero
    apply (Polynomial.Bivariate.swap (R := Polynomial ℝ)).injective
    simpa using h
  let box : Set (ι → ℝ) := Set.univ.pi (fun _ : ι => Icc (-2 : ℝ) 2)
  obtain ⟨w, hw⟩ := he
  have inBox (x : ι → ℝ) (hx : x ∈ fiber F Cstr e) : x ∈ box :=
    fun j _ => Ioo_subset_Icc_self (hbox e x hx j)
  have hcompact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  let T (k : ℕ) : ℝ := (k : ℝ) + 1
  have hTpos k : 0 < T k := by dsimp [T]; positivity
  have hTge k : 1 ≤ T k := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hT : Tendsto T atTop atTop := by
    simpa [T, Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  let J (x : ι → ℝ) := (eval x F - e) ^ 2 + ∑ j, (eval x (Cstr j)) ^ 2
  let reg (x : ι → ℝ) := ∑ j : ι, x j ^ (D + 1)
  have hJ (x : ι → ℝ) : 0 ≤ J x := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hreg (x : ι → ℝ) : 0 ≤ reg x := by
    refine Finset.sum_nonneg fun j _ => ?_
    rw [show D + 1 = 2 * (d + 1) by dsimp [D]; omega, pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hJzero (x : ι → ℝ) (hx : x ∈ fiber F Cstr e) : J x = 0 := by
    obtain ⟨hx₁, hx₂⟩ := hx
    simp [J, hx₁, hx₂]
  let f (k : ℕ) := Polynomial.evalEvalRingHom e (T k)
  let obj (k : ℕ) (x : ι → ℝ) := eval₂ (f k) x V
  have hf (k : ℕ) : (f k).comp baseMap = RingHom.id ℝ := by
    ext a
    simp [f, baseMap]
  have obj_eq (k : ℕ) (x : ι → ℝ) : obj k x = T k * eval x Q + T k ^ 2 * J x + reg x := by
    simp only [obj, V, U, J, reg, eval₂_add, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_sum, eval₂_X,
      liftP, eval₂_map, hf, eval₂_id, tVar, eVar, eval₂_C]
    simp [f]
  have obj_cont (k : ℕ) : Continuous (obj k) := by
    rw [show obj k = fun x => eval x (MvPolynomial.map (f k) V) from
      funext fun _ => (MvPolynomial.eval_map _ _ _).symm]
    exact MvPolynomial.continuous_eval _
  choose x hxBox hmin using fun k => hcompact.exists_isMinOn ⟨w, inBox w hw⟩ (obj_cont k).continuousOn
  obtain ⟨z, _, ns, hns, hz⟩ := hcompact.tendsto_subseq hxBox
  have hTns := hT.comp hns.tendsto_atTop
  have hJbound (k : ℕ) : J (x k) ≤ (eval w Q + reg w) / T k := by
    have h := hmin k (inBox w hw)
    change obj k (x k) ≤ obj k w at h
    rw [obj_eq, obj_eq, hJzero w hw, mul_zero, add_zero] at h
    have ht := hTpos k
    rw [le_div_iff₀ ht, ← mul_le_mul_iff_right₀ ht]
    nlinarith [hreg (x k), mul_nonneg (hQ (x k)) (le_of_lt ht),
      mul_nonneg (hreg w) (sub_nonneg.mpr (hTge k))]
  have hJcont : Continuous J := by
    apply ((MvPolynomial.continuous_eval (p := F)).sub continuous_const).pow 2 |>.add
    exact continuous_finsetSum _ (fun j _ => (MvPolynomial.continuous_eval (p := Cstr j)).pow 2)
  have hJlim := hJcont.continuousAt.tendsto.comp hz
  have hJ0 : J z = 0 := by
    have hbound := (tendsto_inv_atTop_zero.comp hTns).const_mul (eval w Q + reg w)
    simp only [mul_zero] at hbound
    apply tendsto_nhds_unique hJlim
    exact squeeze_zero (fun k => hJ (x (ns k)))
      (fun k => by simpa [div_eq_mul_inv] using hJbound (ns k)) hbound
  have hzFiber : z ∈ fiber F Cstr e := by
    have hsum : 0 ≤ ∑ j, (eval z (Cstr j)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change (eval z F - e) ^ 2 + ∑ j, (eval z (Cstr j)) ^ 2 = 0 at hJ0
    refine ⟨by nlinarith, fun j => ?_⟩
    have hj := Finset.single_le_sum (f := fun j => (eval z (Cstr j)) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith
  have hzMin : IsMinOn (fun x => eval x Q) (fiber F Cstr e) z := by
    intro u hu
    have hQlim := (MvPolynomial.continuous_eval (p := Q)).continuousAt.tendsto.comp hz
    have hlim := ((tendsto_inv_atTop_zero.comp hTns).const_mul (reg u)).const_add (eval u Q)
    simp only [mul_zero, add_zero] at hlim
    refine le_of_tendsto_of_tendsto hQlim hlim (Eventually.of_forall fun k => ?_)
    have h := hmin (ns k) (inBox u hu)
    change obj (ns k) (x (ns k)) ≤ obj (ns k) u at h
    rw [obj_eq, obj_eq, hJzero u hu, mul_zero, add_zero] at h
    have hQbound : T (ns k) * eval (x (ns k)) Q ≤ T (ns k) * eval u Q + reg u := by
      linarith [mul_nonneg (sq_nonneg (T (ns k))) (hJ (x (ns k))), hreg (x (ns k))]
    have ht := hTpos (ns k)
    change eval (x (ns k)) Q ≤ eval u Q + reg u * (T (ns k))⁻¹
    calc
      _ ≤ (T (ns k) * eval u Q + reg u) / T (ns k) :=
        (le_div_iff₀ ht).mpr (by simpa only [mul_comm _ (T (ns k))] using hQbound)
      _ = _ := by rw [add_div, mul_div_cancel_left₀ _ ht.ne', div_eq_mul_inv]
  have hinterior : ∀ᶠ k in atTop, ∀ j, x (ns k) j ∈ Ioo (-2 : ℝ) 2 := by
    apply eventually_all.mpr
    intro j
    have hj := hbox e z hzFiber j
    exact ((continuous_apply j).continuousAt.tendsto.comp hz).eventually (Ioo_mem_nhds hj.1 hj.2)
  have hstationary : ∀ᶠ k in atTop, ∀ j, (x (ns k) j) ^ D = eval₂ (f (ns k)) (x (ns k)) (R j) := by
    filter_upwards [hinterior] with k hk j
    let y := x (ns k)
    have hloc : IsLocalMin (fun u => eval₂ (f (ns k)) (Function.update y j u) V) (y j) := by
      apply Eventually.mono (Ioo_mem_nhds (hk j).1 (hk j).2)
      intro u hu
      change eval₂ (f (ns k)) (Function.update y j (y j)) V ≤ _
      rw [Function.update_eq_self]
      apply hmin (ns k)
      intro i _
      by_cases hij : i = j
      · subst i; simpa using Ioo_subset_Icc_self hu
      · rw [Function.update_of_ne hij]; exact hxBox (ns k) i (Set.mem_univ i)
    have hder := hloc.hasDerivAt_eq_zero (hasDerivAt_eval_update V (f (ns k)) y j)
    have hv : pderiv j V = pderiv j U + ((D + 1 : ℕ) : MvPolynomial ι Parameters) * X j ^ D := by
      simp only [V, map_add, map_sum]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    rw [hv, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_natCast] at hder
    change y j ^ D = eval₂ (f (ns k)) y (R j)
    have hd : ((D + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [R]
    rw [eval₂_mul, eval₂_C, show (f (ns k)) (baseMap (-((D + 1 : ℕ) : ℝ)⁻¹)) =
        -((D + 1 : ℕ) : ℝ)⁻¹ from RingHom.congr_fun (hf (ns k)) _]
    rw [neg_mul, ← div_eq_inv_mul, ← neg_div, eq_div_iff hd]
    linarith
  refine ⟨z, hzFiber, hzMin, fun j => ?_⟩
  have hroot := hstationary.mono (fun k hk => hP j (f (ns k)) (x (ns k)) hk)
  exact tendsto_leading_relation hTns ((continuous_apply j).continuousAt.tendsto.comp hz) hroot

end KuramotoAlgebra

namespace KuramotoRootCurves

open Filter Set Polynomial
open scoped Topology

private abbrev ParameterPoly := Polynomial ℝ
private abbrev BivariatePoly := Polynomial ParameterPoly
private abbrev K := FractionRing ParameterPoly

private theorem specialize_bezout {P Q : BivariatePoly}
    (h : IsCoprime (P.map (algebraMap ParameterPoly K)) (Q.map (algebraMap ParameterPoly K))) :
    ∃ D : ParameterPoly, D ≠ 0 ∧
      ∀ e x : ℝ, D.eval e ≠ 0 → P.evalEval e x = 0 → Q.evalEval e x ≠ 0 := by
  classical
  obtain ⟨A, B, hAB⟩ := h
  let M := nonZeroDivisors ParameterPoly
  let A' := IsLocalization.integerNormalization M A
  let B' := IsLocalization.integerNormalization M B
  obtain ⟨a, ha, hA⟩ := IsLocalization.integerNormalization_spec M A
  obtain ⟨b, hb, hB⟩ := IsLocalization.integerNormalization_spec M B
  refine ⟨a * b, mul_ne_zero (nonZeroDivisors.ne_zero ha) (nonZeroDivisors.ne_zero hb), ?_⟩
  have hclear : C b * A' * P + C a * B' * Q = C (a * b) := by
    apply (Polynomial.map_injective _ (IsFractionRing.injective ParameterPoly K))
    change A'.map (algebraMap ParameterPoly K) = a • A at hA
    change B'.map (algebraMap ParameterPoly K) = b • B at hB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA, hB,
      Algebra.smul_def, Polynomial.algebraMap_apply]
    rw [← mul_one (C (algebraMap ParameterPoly K (a * b))), ← hAB]
    simp only [map_mul]
    ring
  intro e x hd hp hq
  have hz := congrArg (evalEvalRingHom e x) hclear
  simp only [map_add, map_mul, coe_evalEvalRingHom, evalEval_C, hp, hq, mul_zero, add_zero] at hz
  exact hd (by simpa only [eval_mul] using hz.symm)

private theorem evalEval_swap (P : BivariatePoly) (e x : ℝ) :
    (Bivariate.swap P).evalEval e x = P.evalEval x e := by
  simpa only [coe_aevalAeval_eq_evalEval] using
    Bivariate.aevalAeval_swap (R := ℝ) (A := ℝ) e x P

/-- Away from finitely many parameter values, a nonvertical irreducible plane curve has simple
roots. If its polynomial depends on the parameter, the other partial derivative is also nonzero. -/
theorem regular_irreducible_roots (P : BivariatePoly) (hP : Irreducible P) (hX : P.natDegree ≠ 0) :
    ∃ D : ParameterPoly, D ≠ 0 ∧ ∀ e x : ℝ, D.eval e ≠ 0 → P.evalEval e x = 0 →
      P.derivative.evalEval e x ≠ 0 ∧
        ((Bivariate.swap P).derivative = 0 ∨ (Bivariate.swap P).derivative.evalEval x e ≠ 0) := by
  let f := algebraMap ParameterPoly K
  have hprim := hP.isPrimitive hX
  have hirr : Irreducible (P.map f) := (hprim.irreducible_iff_irreducible_map_fraction_map).mp hP
  have hdx : IsCoprime (P.map f) (P.derivative.map f) := by
    rw [← derivative_map]
    exact hirr.separable
  obtain ⟨D₁, hD₁, h₁⟩ := specialize_bezout hdx
  by_cases ht : (Bivariate.swap P).derivative = 0
  · exact ⟨D₁, hD₁, fun e x he hx => ⟨h₁ e x he hx, Or.inl ht⟩⟩
  let P' := Bivariate.swap ((Bivariate.swap P).derivative)
  have hndvd : ¬ P ∣ P' := by
    intro h
    have h' := map_dvd (Bivariate.swap (R := ℝ)) h
    dsimp [P'] at h'
    rw [Bivariate.swap_swap_apply] at h'
    have hle := degree_le_of_dvd h' ht
    have hlt := degree_derivative_lt (show Bivariate.swap P ≠ 0 from fun hz => ht (by rw [hz, derivative_zero]))
    exact (not_lt_of_ge hle) hlt
  have hde : IsCoprime (P.map f) (P'.map f) :=
    hirr.coprime_iff_not_dvd.mpr fun h => hndvd ((hprim.dvd_iff_fraction_map_dvd_fraction_map K).mpr h)
  obtain ⟨D₂, hD₂, h₂⟩ := specialize_bezout hde
  refine ⟨D₁ * D₂, mul_ne_zero hD₁ hD₂, fun e x he hx => ?_⟩
  rw [eval_mul, mul_ne_zero_iff] at he
  refine ⟨h₁ e x he.1 hx, Or.inr ?_⟩
  have h := h₂ e x he.2 hx
  change (Bivariate.swap (Bivariate.swap P).derivative).evalEval e x ≠ 0 at h
  simpa only [evalEval_swap] using h

private theorem continuous_evalEval (P : BivariatePoly) :
    Continuous (fun v : ℝ × ℝ => P.evalEval v.1 v.2) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa [Pi.add_def] using hp.add hq
  | monomial n a =>
    have h := (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)
    have hm (u v : ℝ) : evalEval u v (monomial n a) = a.eval u * v ^ n :=
      (congrFun (congrFun (eval₂_evalRingHom u).symm v) _).trans (eval₂_monomial _ _)
    simpa only [hm, Pi.mul_def, Pi.pow_def, Function.comp_def] using h

private theorem hasDerivAt_eval_right (P : BivariatePoly) (e x : ℝ) :
    HasDerivAt (fun y => P.evalEval e y) (P.derivative.evalEval e x) x := by
  simpa only [map_evalRingHom_eval, derivative_map] using
    (P.map (evalRingHom e)).hasDerivAt x

private theorem hasDerivAt_eval_left (P : BivariatePoly) (e x : ℝ) :
    HasDerivAt (fun y => P.evalEval y x) ((Bivariate.swap P).derivative.evalEval x e) e := by
  simpa only [evalEval_swap] using hasDerivAt_eval_right (Bivariate.swap P) x e

/-- A simple real root continues as a differentiable and locally unique root. -/
theorem simple_root_curve (P : BivariatePoly) (e x : ℝ) (hx : P.evalEval e x = 0)
    (hDx : P.derivative.evalEval e x ≠ 0) :
    ∃ r : ℝ → ℝ, r e = x ∧
      HasDerivAt r (-((Bivariate.swap P).derivative.evalEval x e) / P.derivative.evalEval e x) e ∧
      (∀ᶠ y in 𝓝 e, P.evalEval y (r y) = 0) ∧
      ∀ᶠ v in 𝓝 (e, x), P.evalEval v.1 v.2 = 0 ↔ r v.1 = v.2 := by
  let DL := fun v : ℝ × ℝ =>
    ContinuousLinearMap.toSpanSingleton ℝ ((Bivariate.swap P).derivative.evalEval v.2 v.1)
  let DR := fun v : ℝ × ℝ => ContinuousLinearMap.toSpanSingleton ℝ (P.derivative.evalEval v.1 v.2)
  have hl : ∀ᶠ v in 𝓝 (e, x), HasFDerivAt (P.evalEval · v.2) (DL (v.1, v.2)) v.1 :=
    Eventually.of_forall fun v => (hasDerivAt_eval_left P v.1 v.2).hasFDerivAt
  have hr : ∀ᶠ v in 𝓝 (e, x), HasFDerivAt (P.evalEval v.1 ·) (DR (v.1, v.2)) v.2 :=
    Eventually.of_forall fun v => (hasDerivAt_eval_right P v.1 v.2).hasFDerivAt
  have hcl : ContinuousAt (Function.uncurry (fun u v => DL (u, v))) (e, x) :=
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp
      ((continuous_evalEval _).comp continuous_swap)).continuousAt
  have hcr : ContinuousAt (Function.uncurry (fun u v => DR (u, v))) (e, x) :=
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp (continuous_evalEval _)).continuousAt
  let c := P.derivative.evalEval e x
  have hInv : (DR (e, x)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hDx), ?_⟩
    ext
    simp [DR, c, ContinuousLinearEquiv.unitsEquivAut_apply]
  let r := implicitFunctionOfBivariate (u := (e, x)) (f := P.evalEval)
    (f₁ := fun u v => DL (u, v)) (f₂ := fun u v => DR (u, v)) hl hr hcl hcr hInv
  have hloc : ∀ᶠ v in 𝓝 (e, x), P.evalEval v.1 v.2 = 0 ↔ r v.1 = v.2 := by
    simpa only [hx] using eventually_apply_eq_iff_implicitFunctionOfBivariate
      (u := (e, x)) (f := P.evalEval) (f₁ := fun u v => DL (u, v)) (f₂ := fun u v => DR (u, v)) hl hr hcl hcr hInv
  refine ⟨r, hloc.self_of_nhds.mp hx, ?_, ?_, hloc⟩
  · have hDiff := (hasStrictFDerivAt_implicitFunctionOfBivariate (u := (e, x)) (f := P.evalEval)
      (f₁ := fun u v => DL (u, v)) (f₂ := fun u v => DR (u, v)) hl hr hcl hcr hInv).hasFDerivAt.hasDerivAt
    have hinv (v : ℝ) : (DR (e, x)).inverse v = v / c := by
      apply hInv.inverse_apply_eq.mpr
      simp [DR, c, div_mul_cancel₀ _ hDx, smul_eq_mul]
    simpa [r, DL, c, hinv, ContinuousLinearMap.comp_apply, neg_apply,
      neg_div] using hDiff
  · simpa only [hx] using eventually_apply_implicitFunctionOfBivariate
      (u := (e, x)) (f := P.evalEval) (f₁ := fun u v => DL (u, v)) (f₂ := fun u v => DR (u, v)) hl hr hcl hcr hInv

noncomputable def clippedRoots (P : BivariatePoly) (R e : ℝ) : Finset ℝ :=
  ((P.map (evalRingHom e)).roots.toFinset).filter (fun x => x ∈ Icc (-R) R)

theorem mem_clippedRoots {P : BivariatePoly} {R e x : ℝ} (hP : P.map (evalRingHom e) ≠ 0) :
    x ∈ clippedRoots P R e ↔ P.evalEval e x = 0 ∧ x ∈ Icc (-R) R := by
  simp [clippedRoots, mem_roots hP, Polynomial.IsRoot, map_evalRingHom_eval]

private theorem no_new_roots (P : BivariatePoly) {C : Set ℝ} (hC : IsCompact C) (e : ℝ)
    (he : ∀ x ∈ C, P.evalEval e x ≠ 0) :
    ∀ᶠ u in 𝓝 e, ∀ x ∈ C, P.evalEval u x ≠ 0 := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let S : Set (ℝ × C) := {v | P.evalEval v.1 v.2 = 0}
  have hS : IsClosed S := isClosed_eq ((continuous_evalEval P).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) continuous_const
  have he' : e ∉ Prod.fst '' S := by
    rintro ⟨⟨u, x⟩, hx, rfl⟩
    exact he x x.property hx
  have hproj := (isClosedMap_fst_of_compactSpace S hS).isOpen_compl.mem_nhds he'
  filter_upwards [hproj] with u hu x hx hroot
  exact hu ⟨(u, ⟨x, hx⟩), hroot, rfl⟩

private theorem specialized_ne_zero (P : BivariatePoly) (e a : ℝ) (h : P.evalEval e a ≠ 0) :
    P.map (evalRingHom e) ≠ 0 := by
  intro hz
  apply h
  rw [← map_evalRingHom_eval, hz, eval_zero]

noncomputable def rootSlope (P : BivariatePoly) (e x : ℝ) : ℝ :=
  -((Bivariate.swap P).derivative.evalEval x e) / P.derivative.evalEval e x

private theorem local_sheets (P : BivariatePoly) (R e : ℝ)
    (hl : P.evalEval e (-R) ≠ 0) (hr : P.evalEval e R ≠ 0)
    (hDx : ∀ x ∈ clippedRoots P R e, P.derivative.evalEval e x ≠ 0) :
    ∃ r : (clippedRoots P R e) → ℝ → ℝ,
      (∀ j, r j e = j) ∧ (∀ j, HasDerivAt (r j) (rootSlope P e j) e) ∧
      ∀ᶠ u in 𝓝 e, (Function.Injective fun j => r j u) ∧
        clippedRoots P R u = Finset.univ.image (fun j => r j u) := by
  classical
  let S := clippedRoots P R e
  have hs (j : S) : P.evalEval e j = 0 ∧ (j : ℝ) ∈ Ioo (-R) R := by
    obtain ⟨hroot, hj⟩ := (mem_clippedRoots (specialized_ne_zero P e R hr)).mp j.property
    refine ⟨hroot, lt_of_le_of_ne hj.1 ?_, lt_of_le_of_ne hj.2 ?_⟩
    · intro he; exact hl (he.symm ▸ hroot)
    · intro he; exact hr (he ▸ hroot)
  choose r he hdiff hroot hlocus using fun j : S => simple_root_curve P e j (hs j).1 (hDx j j.property)
  refine ⟨r, he, hdiff, ?_⟩
  have htendsto (j : S) : Tendsto (r j) (𝓝 e) (𝓝 (j : ℝ)) :=
    he j ▸ (hdiff j).continuousAt.tendsto
  have hleft : ∀ᶠ u in 𝓝 e, P.evalEval u (-R) ≠ 0 :=
    (hasDerivAt_eval_left P e (-R)).continuousAt.eventually_ne hl
  have hregular : ∀ᶠ u in 𝓝 e, ∀ j, r j u ∈ Ioo (-R) R ∧ P.evalEval u (r j u) = 0 := by
    apply eventually_all.mpr
    intro j
    exact ((htendsto j).eventually (Ioo_mem_nhds (hs j).2.1 (hs j).2.2)).and (hroot j)
  have hsep : ∀ᶠ u in 𝓝 e, Function.Injective fun j : S => r j u := by
    have hne (j k : S) : ∀ᶠ u in 𝓝 e, j ≠ k → r j u ≠ r k u := by
      by_cases hj : j = k
      · exact Eventually.of_forall (fun _ h => (h hj).elim)
      · have ht := (htendsto j).sub (htendsto k)
        exact (ht.eventually_ne (sub_ne_zero.mpr (fun h => hj (Subtype.ext h)))).mono
          fun _ h _ => sub_ne_zero.mp h
    have hall := eventually_all.mpr (fun j => eventually_all.mpr (hne j))
    exact hall.mono fun _ h j k hjk => not_not.mp fun hj => h j k hj hjk
  have hex (j : S) : ∃ U V : Set ℝ, U ∈ 𝓝 e ∧ IsOpen V ∧ (j : ℝ) ∈ V ∧
      ∀ u ∈ U, ∀ x ∈ V, P.evalEval u x = 0 ↔ r j u = x := by
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hlocus j)
    obtain ⟨V', hV'V, hV', hjV'⟩ := mem_nhds_iff.mp hV
    refine ⟨U, V', hU, hV', hjV', fun u hu x hx => ?_⟩
    exact hUV (show (u, x) ∈ U ×ˢ V from ⟨hu, hV'V hx⟩)
  choose U V hU hVopen hjV hUV using hex
  let C := Icc (-R) R \ ⋃ j, V j
  have hC : IsCompact C := isCompact_Icc.diff (isOpen_iUnion hVopen)
  have heC (x : ℝ) (hx : x ∈ C) : P.evalEval e x ≠ 0 := by
    intro h
    have hj : x ∈ S := (mem_clippedRoots (specialized_ne_zero P e R hr)).mpr ⟨h, hx.1⟩
    exact hx.2 (mem_iUnion.mpr ⟨⟨x, hj⟩, hjV ⟨x, hj⟩⟩)
  filter_upwards [hleft, hregular, hsep, eventually_all.mpr hU, no_new_roots P hC e heC]
    with u hu hreg hse huU hunew
  refine ⟨hse, Finset.ext fun x => ?_⟩
  rw [mem_clippedRoots (specialized_ne_zero P u (-R) hu), Finset.mem_image]
  constructor
  · intro hx
    have hxV : x ∈ ⋃ j, V j := by
      by_contra hn
      exact hunew x ⟨hx.2, hn⟩ hx.1
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxV
    exact ⟨j, Finset.mem_univ _, (hUV j u (huU j) x hj).mp hx.1⟩
  · rintro ⟨j, _, rfl⟩
    exact ⟨(hreg j).2, Ioo_subset_Icc_self (hreg j).1⟩

private noncomputable def signedRoot (P : BivariatePoly) (e x : ℝ) : ℝ :=
  if rootSlope P e x < 0 then -x else x

noncomputable def rootSum (P : BivariatePoly) (R e : ℝ) : ℝ :=
  ∑ x ∈ clippedRoots P R e, signedRoot P e x

noncomputable def slopeSum (P : BivariatePoly) (R e : ℝ) : ℝ :=
  ∑ x ∈ clippedRoots P R e, |rootSlope P e x|

/-- The derivative of the sum of the signed roots is the sum of their absolute slopes. -/
theorem hasDerivAt_rootSum (P : BivariatePoly) (R e : ℝ)
    (hl : P.evalEval e (-R) ≠ 0) (hr : P.evalEval e R ≠ 0)
    (hDx : ∀ x ∈ clippedRoots P R e, P.derivative.evalEval e x ≠ 0)
    (hDe : (Bivariate.swap P).derivative = 0 ∨
      ∀ x ∈ clippedRoots P R e, (Bivariate.swap P).derivative.evalEval x e ≠ 0) :
    HasDerivAt (rootSum P R) (slopeSum P R e) e ∧ ContinuousAt (slopeSum P R) e := by
  classical
  let S := clippedRoots P R e
  obtain ⟨r, hrId, hrd, hcover⟩ := local_sheets P R e hl hr hDx
  have hrcont (j : S) : ContinuousAt (fun u => rootSlope P u (r j u)) e := by
    let c := continuousAt_id.prodMk (hrd j).continuousAt
    apply ((continuous_evalEval _).continuousAt.comp ((hrd j).continuousAt.prodMk continuousAt_id)).neg.div
      ((continuous_evalEval _).continuousAt.comp c)
    simpa [hrId] using hDx j j.property
  have hterm (j : S) : HasDerivAt (fun u => signedRoot P u (r j u)) |rootSlope P e j| e := by
    rcases hDe with hzero | hne
    · simpa [signedRoot, rootSlope, hzero] using hrd j
    · have hSlope : rootSlope P e j ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr (hne j j.property)) (hDx j j.property)
      rcases lt_or_gt_of_ne hSlope with h | h
      · rw [abs_of_neg h]
        apply (hrd j).neg.congr_of_eventuallyEq
        filter_upwards [hrcont j (gt_mem_nhds (show rootSlope P e (r j e) < 0 by simpa [hrId] using h))]
          with u hu
        change rootSlope P u (r j u) < 0 at hu
        simp [signedRoot, hu]
      · rw [abs_of_pos h]
        apply (hrd j).congr_of_eventuallyEq
        filter_upwards [hrcont j (lt_mem_nhds (show 0 < rootSlope P e (r j e) by simpa [hrId] using h))]
          with u hu
        change 0 < rootSlope P u (r j u) at hu
        simp [signedRoot, not_lt_of_gt hu]
  have hsum : ∑ j : S, |rootSlope P e j| = slopeSum P R e := by
    change (∑ j ∈ S.attach, |rootSlope P e j|) = ∑ x ∈ S, |rootSlope P e x|
    exact Finset.sum_attach S (fun x : ℝ => |rootSlope P e x|)
  constructor
  · rw [← hsum]
    apply (HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset S)) => hterm j).congr_of_eventuallyEq
    filter_upwards [hcover] with u hu
    rw [rootSum, hu.2, Finset.sum_image]
    exact hu.1.injOn
  · have hcont (F : Finset S) : ContinuousAt (fun u => ∑ j ∈ F, |rootSlope P u (r j u)|) e := by
      induction F using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | insert j F hj hF => simpa only [Finset.sum_insert hj, Pi.add_def] using (hrcont j).abs.add hF
    apply (hcont Finset.univ).congr
    filter_upwards [hcover] with u hu
    rw [slopeSum, hu.2, Finset.sum_image]
    exact hu.1.injOn


theorem rootSum_bound (P : BivariatePoly) (R e : ℝ) (hR : 0 ≤ R) :
    |rootSum P R e| ≤ (P.natDegree : ℝ) * R := by
  classical
  have hr : ∀ x ∈ clippedRoots P R e, |signedRoot P e x| ≤ R := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    rw [Set.mem_Icc, ← abs_le] at h
    unfold signedRoot
    split <;> simpa using h
  have hcard : (clippedRoots P R e).card ≤ P.natDegree :=
    (Finset.card_filter_le _ _).trans (((P.map (evalRingHom e)).roots.toFinset_card_le).trans
      (card_roots_map_le_natDegree (f := evalRingHom e) P))
  calc
    _ ≤ ∑ x ∈ clippedRoots P R e, |signedRoot P e x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ clippedRoots P R e, R := Finset.sum_le_sum hr
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hR

private theorem eventually_parameter_nonzero (p : ParameterPoly) (hp : p ≠ 0) (L : ℝ) :
    ∀ᶠ e in 𝓝[>] L, p.eval e ≠ 0 := by
  let Z := {e : ℝ | p.IsRoot e} \ {L}
  have hZ : Z.Finite := (p.finite_setOfPred_isRoot hp).subset sdiff_subset
  have hn : L ∈ Zᶜ := by simp [Z]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hZ.isClosed.isOpen_compl.mem_nhds hn), self_mem_nhdsWithin]
    with e he heL hz
  exact he ⟨hz, (show L < e from heL).ne'⟩

private theorem exists_radius (P : BivariatePoly) (hP : P ≠ 0) :
    ∃ R ∈ Ioo (1 : ℝ) 2,
      (∀ L : ℝ, ∀ᶠ e in 𝓝[>] L, P.evalEval e (-R) ≠ 0 ∧ P.evalEval e R ≠ 0) := by
  let S := Bivariate.swap P
  have hS : S ≠ 0 := by
    intro hz
    apply hP
    exact (Bivariate.swap (R := ℝ)).injective (hz.trans (map_zero _).symm)
  let q := S.leadingCoeff
  have hq : q ≠ 0 := leadingCoeff_ne_zero.mpr hS
  let q' : ParameterPoly := q.comp (-X)
  have hq' : q' ≠ 0 := by
    intro h
    have hh := congrArg (fun p : ParameterPoly => p.comp (-X)) h
    simp [q', comp_assoc] at hh
    exact hq hh
  have hfin := (q.finite_setOfPred_isRoot hq).union (q'.finite_setOfPred_isRoot hq')
  obtain ⟨R, hR, hnot⟩ := (Set.Ioo_infinite (show (1 : ℝ) < 2 by norm_num)).exists_notMem_finite hfin
  have hR₁ : q.eval R ≠ 0 := fun h => hnot (Or.inl h)
  have hR₂ : q.eval (-R) ≠ 0 := by
    intro h
    exact hnot (Or.inr (show q'.IsRoot R by simpa [q', IsRoot, eval_comp] using h))
  have hmap (x : ℝ) (hx : q.eval x ≠ 0) : S.map (evalRingHom x) ≠ 0 := by
    intro hh
    apply hx
    simpa [q, coeff_natDegree] using congrArg (fun p : ParameterPoly => p.coeff S.natDegree) hh
  refine ⟨R, hR, fun L => ?_⟩
  simpa only [map_evalRingHom_eval, S, evalEval_swap, Bivariate.swap_swap_apply] using
    (eventually_parameter_nonzero _ (hmap (-R) hR₂) L).and (eventually_parameter_nonzero _ (hmap R hR₁) L)

open UniqueFactorizationMonoid

/-- A fixed finite family of polynomials covers every bounded root and has regular
specializations on a sufficiently short interval to the right of `L`. -/
theorem bounded_root_cover (P : BivariatePoly) (hP : P ≠ 0) (L : ℝ) :
    ∃ F : Finset BivariatePoly, ∃ R : F → ℝ, (∀ p, R p ∈ Ioo 1 2) ∧
      ∀ᶠ e in 𝓝[>] L,
        (∀ x ∈ Icc (-1 : ℝ) 1, P.evalEval e x = 0 → ∃ p : F, x ∈ clippedRoots p (R p) e) ∧
        (∀ p : F, (∀ x ∈ clippedRoots p (R p) e, p.val.derivative.evalEval e x ≠ 0) ∧
          HasDerivAt (rootSum p (R p)) (slopeSum p (R p) e) e ∧ ContinuousAt (slopeSum p (R p)) e) := by
  classical
  let F := (factors P).toFinset.filter (fun p => p.natDegree ≠ 0)
  have hF (p : F) : Irreducible p.val ∧ p.val.natDegree ≠ 0 := by
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp p.property
    exact ⟨irreducible_of_factor p.val (Multiset.mem_toFinset.mp hm), hd⟩
  choose R hR hends using fun p : F => exists_radius p (hF p).1.ne_zero
  choose D hD hregular using fun p : F => regular_irreducible_roots p (hF p).1 (hF p).2
  refine ⟨F, R, hR, ?_⟩
  have hnonvert (p : (factors P).toFinset) : ∀ᶠ e in 𝓝[>] L,
      p.val.natDegree = 0 → p.val.evalEval e 0 ≠ 0 := by
    by_cases h : p.val.natDegree = 0
    · have hq := eq_C_of_natDegree_eq_zero h
      have hq0 : p.val.coeff 0 ≠ 0 := fun hh => (irreducible_of_factor p.val
        (Multiset.mem_toFinset.mp p.property)).ne_zero (hq.trans (by simp [hh]))
      filter_upwards [eventually_parameter_nonzero _ hq0 L] with e he _
      rw [hq, evalEval_C]
      exact he
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [eventually_all.mpr hnonvert, eventually_all.mpr (fun p => hends p L),
    eventually_all.mpr (fun p => eventually_parameter_nonzero (D p) (hD p) L)] with e hnv he hDe
  have hroot (p : F) (x : ℝ) (hx : x ∈ clippedRoots p (R p) e) :
      p.val.derivative.evalEval e x ≠ 0 ∧
        ((Bivariate.swap p.val).derivative = 0 ∨ (Bivariate.swap p.val).derivative.evalEval x e ≠ 0) :=
    hregular p e x (hDe p) ((mem_clippedRoots (specialized_ne_zero _ _ _ (he p).2)).mp hx).1
  constructor
  · intro x hx hz
    obtain ⟨u, hmul⟩ := factors_prod hP
    have hprod : (evalEvalRingHom e x) ((factors P).prod) = 0 := by
      have h := congrArg (evalEvalRingHom e x) hmul
      simp only [map_mul, coe_evalEvalRingHom, hz] at h
      exact (mul_eq_zero.mp h).resolve_right ((u.isUnit.map (evalEvalRingHom e x)).ne_zero)
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
    obtain ⟨p, hp, hpz⟩ := hprod
    have hpdeg : p.natDegree ≠ 0 := by
      intro hz'
      have he0 := hnv ⟨p, Multiset.mem_toFinset.mpr hp⟩ hz'
      apply he0
      change p.evalEval e 0 = 0
      have hpz' : p.evalEval e x = 0 := hpz
      rw [eq_C_of_natDegree_eq_zero hz', evalEval_C] at hpz' ⊢
      exact hpz'
    let a : F := ⟨p, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hp, hpdeg⟩⟩
    refine ⟨a, (mem_clippedRoots (specialized_ne_zero _ _ _ (he a).2)).mpr ⟨hpz, ?_⟩⟩
    exact ⟨by linarith [(hR a).1, hx.1], by linarith [(hR a).1, hx.2]⟩
  · intro p
    have hDx x hx := (hroot p x hx).1
    have hAlt : (Bivariate.swap p.val).derivative = 0 ∨
        ∀ x ∈ clippedRoots p (R p) e, (Bivariate.swap p.val).derivative.evalEval x e ≠ 0 := by
      by_cases h : (Bivariate.swap p.val).derivative = 0
      · exact Or.inl h
      · exact Or.inr fun x hx => ((hroot p x hx).2).resolve_left h
    exact ⟨hDx, hasDerivAt_rootSum p (R p) e (he p).1 (he p).2 hDx hAlt⟩

end KuramotoRootCurves

namespace KuramotoPhase

open OMA.S_mo_457683 MvPolynomial

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

abbrev PhaseIndex (n : ℕ) := Fin n × Bool

noncomputable def onCircle (x : Fin n → ℝ) : PhaseIndex n → ℝ :=
  fun ij => if ij.2 then Real.sin (x ij.1) else Real.cos (x ij.1)

noncomputable def constraint (i : Fin n) : MvPolynomial (PhaseIndex n) ℝ :=
  X (i, false) ^ 2 + X (i, true) ^ 2 - 1

noncomputable def potential : MvPolynomial (PhaseIndex n) ℝ :=
  C (1 / 2) * ∑ i, ∑ j, C (G.adjMatrix ℝ i j) *
    (1 - X (i, false) * X (j, false) - X (i, true) * X (j, true))

noncomputable def coordinateGradient (i : Fin n) : MvPolynomial (PhaseIndex n) ℝ :=
  ∑ j, C (G.adjMatrix ℝ i j) *
    (X (i, true) * X (j, false) - X (i, false) * X (j, true))

noncomputable def gradientSquared : MvPolynomial (PhaseIndex n) ℝ :=
  ∑ i, coordinateGradient G i ^ 2

theorem eval_constraint (x : Fin n → ℝ) (i : Fin n) : eval (onCircle x) (constraint i) = 0 := by
  simp [constraint, onCircle]

theorem eval_potential (x : Fin n → ℝ) :
    eval (onCircle x) (potential G) =
      (∑ i, ∑ j, G.adjMatrix ℝ i j * (1 - Real.cos (x i - x j))) / 2 := by
  simp only [potential, map_mul, map_sum, eval_C, map_sub, map_add, map_one, eval_X, onCircle,
    Bool.false_eq_true, if_false, if_true, Real.cos_sub, sub_sub]
  ring

theorem eval_gradientSquared (x : Fin n → ℝ) :
    eval (onCircle x) (gradientSquared G) = ∑ i, (field G x i) ^ 2 := by
  simp only [gradientSquared, coordinateGradient, onCircle, field, Real.sin_sub,
    map_pow, map_sum, eval_C, map_mul, map_sub, eval_X, Bool.false_eq_true, if_false, if_true, neg_sq]

theorem eval_gradientSquared_nonneg (z : PhaseIndex n → ℝ) :
    0 ≤ eval z (gradientSquared G) := by
  simp only [gradientSquared, map_sum, map_pow]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem box_of_constraints (z : PhaseIndex n → ℝ)
    (hz : ∀ i, eval z (constraint i) = 0) : ∀ j, z j ∈ Set.Ioo (-2 : ℝ) 2 := by
  intro ⟨i, b⟩
  have hi := hz i
  simp only [constraint, map_sub, map_add, map_one, map_pow, eval_X] at hi
  cases b <;> constructor <;> nlinarith [sq_nonneg (z (i, false)), sq_nonneg (z (i, true))]

theorem hasDerivAt_constraint (z : ℝ → PhaseIndex n → ℝ) (v : PhaseIndex n → ℝ)
    (e : ℝ) (h : HasDerivAt z v e) (i : Fin n) :
    HasDerivAt (fun t => eval (z t) (constraint i))
      (2 * (z e (i, false) * v (i, false) + z e (i, true) * v (i, true))) e := by
  have h₁ := ((hasDerivAt_pi.mp h (i, false)).pow 2)
  have h₂ := ((hasDerivAt_pi.mp h (i, true)).pow 2)
  have hv : (2 : ℝ) * z e (i, false) ^ (2 - 1 : ℕ) * v (i, false) +
      2 * z e (i, true) ^ (2 - 1 : ℕ) * v (i, true) =
      2 * (z e (i, false) * v (i, false) + z e (i, true) * v (i, true)) := by norm_num; ring
  simpa only [constraint, map_sub, map_add, map_pow, map_one, eval_X, Pi.add_def, Pi.pow_def,
    Nat.cast_ofNat, hv] using (h₁.add h₂).sub_const 1

theorem hasDerivAt_potential (z : ℝ → PhaseIndex n → ℝ) (v : PhaseIndex n → ℝ)
    (e : ℝ) (h : HasDerivAt z v e) :
    HasDerivAt (fun t => eval (z t) (potential G))
      (-(∑ i, ∑ j, G.adjMatrix ℝ i j *
        (v (i, false) * z e (j, false) + v (i, true) * z e (j, true)))) e := by
  let a := fun i j : Fin n => G.adjMatrix ℝ i j *
    (v (i, false) * z e (j, false) + v (i, true) * z e (j, true))
  have hsym (i j : Fin n) : G.adjMatrix ℝ i j = G.adjMatrix ℝ j i :=
    G.isSymm_adjMatrix.apply j i
  have hd (i j : Fin n) : HasDerivAt
      (fun t => G.adjMatrix ℝ i j * (1 - z t (i, false) * z t (j, false) - z t (i, true) * z t (j, true)))
      (-a i j - a j i) e := by
    have U := (hasDerivAt_pi.mp h (i, false)).mul (hasDerivAt_pi.mp h (j, false))
    have V := (hasDerivAt_pi.mp h (i, true)).mul (hasDerivAt_pi.mp h (j, true))
    have hv : G.adjMatrix ℝ i j *
        (0 - (v (i, false) * z e (j, false) + z e (i, false) * v (j, false)) -
          (v (i, true) * z e (j, true) + z e (i, true) * v (j, true))) = -a i j - a j i := by
      simp only [a]
      rw [hsym j i]
      ring
    simpa only [Pi.sub_def, Pi.mul_def, hv] using
      (((hasDerivAt_const _ (1 : ℝ)).sub U).sub V).const_mul (G.adjMatrix ℝ i j)
  have hsum := (HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) => hd i j))).const_mul (1 / 2)
  have hva : (1 / 2) * ∑ i, ∑ j, (-a i j - a j i) = -(∑ i, ∑ j, a i j) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [show (∑ i, ∑ j, a j i) = ∑ i, ∑ j, a i j from Finset.sum_comm]
    ring
  simpa only [potential, map_mul, map_sum, eval_C, map_sub, map_one, eval_X, hva, a] using hsum

/-- Bound the derivative of the angular potential along a tangent vector to the circles. -/
theorem abs_potential_deriv_le (z : ℝ → PhaseIndex n → ℝ) (v : PhaseIndex n → ℝ) (e d : ℝ)
    (hz : HasDerivAt z v e) (hc : ∀ i, eval (z e) (constraint i) = 0)
    (ht : ∀ i, HasDerivAt (fun t => eval (z t) (constraint i)) 0 e)
    (hF : HasDerivAt (fun t => eval (z t) (potential G)) d e) :
    |d| ≤ Real.sqrt (eval (z e) (gradientSquared G)) * ∑ j, |v j| := by
  let a (i : Fin n) := z e (i, false)
  let b (i : Fin n) := z e (i, true)
  let c (i : Fin n) := v (i, false)
  let d₁ (i : Fin n) := v (i, true)
  let k (i : Fin n) := a i * d₁ i - b i * c i
  let g (i : Fin n) := eval (z e) (coordinateGradient G i)
  have hnorm (i : Fin n) : a i ^ 2 + b i ^ 2 = 1 := by
    have h := hc i
    simp [constraint] at h
    linarith
  have htan (i : Fin n) : a i * c i + b i * d₁ i = 0 := by
    have h := (hasDerivAt_constraint z v e hz i).unique (ht i)
    change 2 * (a i * c i + b i * d₁ i) = 0 at h
    linarith
  have hc' (i : Fin n) : c i = -b i * k i := by
    dsimp [k]
    linear_combination -(c i) * hnorm i + (a i) * htan i
  have hd' (i : Fin n) : d₁ i = a i * k i := by
    dsimp [k]
    linear_combination -(d₁ i) * hnorm i + (b i) * htan i
  have hg (i : Fin n) : g i = ∑ j, G.adjMatrix ℝ i j * (b i * a j - a i * b j) := by
    simp only [g, coordinateGradient, a, b, map_sum, map_mul, eval_C, map_sub, eval_X]
  have hrewrite (i : Fin n) :
      -(∑ j, G.adjMatrix ℝ i j * (c i * a j + d₁ i * b j)) = g i * k i := by
    rw [hg, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hc', hd']
    ring
  have hder := hF.unique (hasDerivAt_potential G z v e hz)
  change d = -(∑ i, ∑ j, G.adjMatrix ℝ i j * (c i * a j + d₁ i * b j)) at hder
  rw [← Finset.sum_neg_distrib, show (∑ i, -(∑ j, G.adjMatrix ℝ i j * (c i * a j + d₁ i * b j))) =
    ∑ i, g i * k i from Finset.sum_congr rfl fun i _ => hrewrite i] at hder
  have hks (i : Fin n) : |k i| ≤ |c i| + |d₁ i| := by
    have ha : |a i| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hnorm i, sq_nonneg (b i)]
    have hb : |b i| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hnorm i, sq_nonneg (a i)]
    calc
      _ ≤ |a i * d₁ i| + |b i * c i| := by
        simpa [k] using abs_sub_le (a i * d₁ i) 0 (b i * c i)
      _ ≤ _ := by
        rw [abs_mul, abs_mul, add_comm]
        exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hb (abs_nonneg (c i)))
          (by simpa using mul_le_mul_of_nonneg_right ha (abs_nonneg (d₁ i)))
  have hgs (i : Fin n) : |g i| ≤ Real.sqrt (eval (z e) (gradientSquared G)) := by
    apply Real.abs_le_sqrt
    simp only [gradientSquared, map_sum, map_pow]
    exact Finset.single_le_sum (f := fun i => g i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hder]
  calc
    _ ≤ ∑ i, |g i * k i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, Real.sqrt (eval (z e) (gradientSquared G)) * (|c i| + |d₁ i|) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hgs i) (hks i) (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by simp [Finset.mul_sum, Fintype.sum_prod_type, c, d₁, add_comm]

end KuramotoPhase

namespace KuramotoPhase

open Filter Set MvPolynomial KuramotoAlgebra KuramotoRootCurves
open scoped Topology

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

set_option maxHeartbeats 1000000 in
theorem polynomial_energy_gauge : KuramotoNotes.EnergyGauge G := by
  classical
  intro L
  obtain ⟨P, hP, hmins⟩ := algebraic_fiber_minimum (potential G) (gradientSquared G)
    constraint (eval_gradientSquared_nonneg G) (fun _ z hz => box_of_constraints z hz.2)
  choose factors radius hradius hcover using fun j => bounded_root_cover (P j) (hP j) L
  obtain ⟨U, hU, hI⟩ := (nhdsGT_basis L).mem_iff.mp (eventually_all.mpr hcover)
  let δ := U - L
  have hδ : 0 < δ := sub_pos.mpr hU
  have hendpoint : L + δ = U := by dsimp [δ]; ring
  let W (e : ℝ) := ∑ j : PhaseIndex n, ∑ p : factors j, rootSum p (radius j p) e
  let w (e : ℝ) := ∑ j : PhaseIndex n, ∑ p : factors j, slopeSum p (radius j p) e
  let B : ℝ := ∑ j : PhaseIndex n, ∑ p : factors j, ((p.val.natDegree : ℕ) : ℝ) * radius j p
  let Label := ∀ j : PhaseIndex n, factors j
  let X := ℝ × (PhaseIndex n → ℝ)
  let feasible (a : Label) : Set X := {z | z.2 ∈ fiber (potential G) constraint z.1 ∧
    ∀ j, (a j).val.evalEval z.1 (z.2 j) = 0}
  obtain ⟨base, baseCount, _, baseTop⟩ := TopologicalSpace.exists_countable_basis X
  let T (a : Label) (V : Set X) := Prod.fst '' (feasible a ∩ V)
  let bad (a : Label) (V : Set X) : Set ℝ := {e ∈ T a V | 𝓝[T a V ∩ Ioi e] e = ⊥}
  let D : Set ℝ := ⋃ a : Label, ⋃ V ∈ base, bad a V
  have hD : D.Countable := Set.countable_iUnion fun a =>
    baseCount.biUnion fun V _ => countable_setOfPred_isolated_right_within
  refine ⟨δ, hδ, B, W, w, D, hD, ?_, ?_, ?_⟩
  · intro e he
    rw [hendpoint] at he
    constructor
    · calc
        |W e| ≤ ∑ j : PhaseIndex n, |∑ p : factors j, rootSum p (radius j p) e| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ B := Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun p _ => rootSum_bound p (radius j p) e (zero_le_one.trans (hradius j p).1.le))
    · exact HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun p _ => ((hI he j).2 p).2.1
  · rw [hendpoint]
    exact continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun p _ e he =>
      (((hI he j).2 p).2.2).continuousWithinAt
  · intro x hx hxe
    let e := KuramotoNotes.energy G x
    have he : e ∈ Ioo L U := by simpa [e, hendpoint] using hx
    have hxF : onCircle x ∈ fiber (potential G) constraint e :=
      ⟨by simpa [e, KuramotoNotes.energy] using eval_potential G x, eval_constraint x⟩
    obtain ⟨z, hz, hzmin, hzP⟩ := hmins e ⟨onCircle x, hxF⟩
    have hzBox (j : PhaseIndex n) : z j ∈ Icc (-1 : ℝ) 1 := by
      obtain ⟨i, b⟩ := j
      have h := hz.2 i
      simp only [constraint, map_sub, map_add, map_one, map_pow, MvPolynomial.eval_X] at h
      cases b <;> constructor <;> nlinarith [sq_nonneg (z (i, false)), sq_nonneg (z (i, true))]
    choose a ha using fun j => (hI he j).1 (z j) (hzBox j) (hzP j)
    have hroot (j : PhaseIndex n) : (a j).val.evalEval e (z j) = 0 := by
      have h := (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (ha j)).1)
      rw [← Polynomial.map_evalRingHom_eval]
      exact Polynomial.isRoot_of_mem_roots h
    choose r hr0 hrd hre hrchar using fun j => simple_root_curve (a j) e (z j) (hroot j) (((hI he j).2 (a j)).1 _ (ha j))
    let ψ (t : ℝ) (j : PhaseIndex n) := r j t
    let v (j : PhaseIndex n) := rootSlope (a j) e (z j)
    have hψ0 : ψ e = z := funext hr0
    have hψ : HasDerivAt ψ v e := hasDerivAt_pi.mpr hrd
    have hlat : ∀ᶠ zz in 𝓝 ((e, z) : X), ∀ j,
        (a j).val.evalEval zz.1 (zz.2 j) = 0 ↔ r j zz.1 = zz.2 j := by
      apply eventually_all.mpr
      intro j
      have hc : Continuous (fun zz : X => (zz.1, zz.2 j)) :=
        continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)
      have hct : Tendsto (fun zz : X => (zz.1, zz.2 j)) (𝓝 ((e, z) : X)) (𝓝 (e, z j)) :=
        hc.continuousAt.tendsto
      exact hct.eventually (hrchar j)
    obtain ⟨V, hVbase, hzV, hV⟩ := baseTop.mem_nhds_iff.mp hlat
    have heT : e ∈ T a V := ⟨(e, z), ⟨⟨hz, hroot⟩, hzV⟩, rfl⟩
    have hnon : (𝓝[T a V ∩ Ioi e] e).NeBot := by
      apply neBot_iff.mpr
      intro hn
      exact hxe (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨V, mem_iUnion.mpr ⟨hVbase, heT, hn⟩⟩⟩)
    let A := T a V ∩ Ioi e
    have hdA : UniqueDiffWithinAt ℝ A e := by
      rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin]
      convert hnon using 2
      ext u
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, (show e < u from h.2).ne'⟩
    have hfeas (u : ℝ) (hu : u ∈ A) : ψ u ∈ fiber (potential G) constraint u := by
      obtain ⟨⟨t, zz⟩, ⟨hzz, hVz⟩, heq⟩ := hu.1
      change t = u at heq
      subst t
      have hψz : ψ u = zz := funext fun j => ((hV hVz) j).mp (hzz.2 j)
      simpa only [hψz] using hzz.1
    have hC (i : Fin n) : HasDerivAt (fun t => eval (ψ t) (constraint i)) 0 e := by
      have hd := hasDerivAt_constraint ψ v e hψ i
      have hd0 := (hasDerivWithinAt_const e A (0 : ℝ)).congr (fun u hu => (hfeas u hu).2 i)
        (by simpa only [hψ0] using hz.2 i)
      exact (UniqueDiffWithinAt.eq_deriv A hdA hd.hasDerivWithinAt hd0) ▸ hd
    have hF : HasDerivAt (fun t => eval (ψ t) (potential G)) 1 e := by
      have hd := hasDerivAt_potential G ψ v e hψ
      have hd1 := (hasDerivWithinAt_id e A).congr (fun u hu => (hfeas u hu).1)
        (by simpa only [hψ0, id] using hz.1)
      exact (UniqueDiffWithinAt.eq_deriv A hdA hd.hasDerivWithinAt hd1) ▸ hd
    have hvel : (∑ j, |v j|) ≤ w e := by
      apply Finset.sum_le_sum
      intro j _
      have hj₁ : |v j| ≤ slopeSum (a j) (radius j (a j)) e :=
        Finset.single_le_sum (f := fun z => |rootSlope (a j) e z|) (fun _ _ => abs_nonneg _) (ha j)
      exact hj₁.trans (Finset.single_le_sum (f := fun p : factors j => slopeSum p (radius j p) e)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ (a j)))
    have hm : Real.sqrt (eval z (gradientSquared G)) ≤ Real.sqrt (eval (onCircle x) (gradientSquared G)) :=
      Real.sqrt_le_sqrt (hzmin hxF)
    have htang := abs_potential_deriv_le G ψ v e 1 hψ (by simpa only [hψ0] using hz.2) hC hF
    simp only [abs_one, hψ0] at htang
    have hw0 : 0 ≤ w e := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hvel
    change 1 ≤ Real.sqrt (KuramotoNotes.speedSq G x) * w e
    rw [show KuramotoNotes.speedSq G x = eval (onCircle x) (gradientSquared G) by
      simpa [KuramotoNotes.speedSq] using (eval_gradientSquared G x).symm]
    exact htang.trans ((mul_le_mul_of_nonneg_left hvel (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hm hw0))

end KuramotoPhase

theorem OMA.solution : type_of% @OMA.S_mo_457683.main := by
  intro n G _ _ θ hθ
  exact KuramotoNotes.bounded_of_energy_gauge G (KuramotoPhase.polynomial_energy_gauge G) θ hθ
