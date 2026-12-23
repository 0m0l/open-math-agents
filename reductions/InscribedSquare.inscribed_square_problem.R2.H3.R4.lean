import OMAReductions.R_InscribedSquare_inscribed_square_problem_R2

/-!
# Finite polynomial square systems

The first question concerns four linear observations of a four-dimensional
parameter. At any parameter with distinct images, cubic polynomials can
interpolate arbitrary values at the four images. This suggests counting
dimensions of the incidence variety to establish generic finiteness.
The second question asks for a side bound independent of polynomial degree
when the list of noncollapsed squares is finite.

The transfer uses the difference of distances to a domain and its complement.
If the boundary has no square of the required size, the sum of absolute
values of this function at the four corners has a positive lower bound
on the compact set of candidate squares. Coordinate polynomials approximate
the function there. A sufficiently small perturbation keeps both the sign
conditions and the positive lower bound, contradicting the second hypothesis.
No regularity of the boundary is needed for this transfer.
-/
namespace OMA.R_InscribedSquare_inscribed_square_problem_R2_H3_R4

open Set Metric
open scoped EuclideanGeometry

noncomputable section

private lemma approxPoly (K : Set ℝ²) (hK : IsCompact K) (f : ℝ² → ℝ)
    (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ P : MvPolynomial (Fin 2) ℝ, ∀ x ∈ K, |MvPolynomial.eval x.ofLp P - f x| < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let coord : Fin 2 → C(K, ℝ) := fun i =>
    ⟨fun x => x.val i, (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp continuous_subtype_val⟩
  let A : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] C(K, ℝ) := MvPolynomial.aeval coord
  have hsep : A.range.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, x.val i ≠ y.val i := by
      by_contra! h
      exact hxy (Subtype.ext (by ext j; exact h j))
    exact ⟨coord i, ⟨coord i, ⟨MvPolynomial.X i, MvPolynomial.aeval_X coord i⟩, rfl⟩, hi⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    A.range hsep (fun x => f x.val) (hf.comp continuous_subtype_val) ε he
  obtain ⟨P, hP⟩ := g.property
  refine ⟨P, fun x hx => ?_⟩
  let z : K := ⟨x, hx⟩
  have ev : (ContinuousMap.evalAlgHom ℝ ℝ z).comp A = MvPolynomial.aeval x.ofLp := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, A, MvPolynomial.aeval_X]
    rfl
  have h := hg z
  rw [← hP, Real.norm_eq_abs] at h
  have ee := DFunLike.congr_fun ev P
  change (A P) z = MvPolynomial.aeval x.ofLp P at ee
  rw [MvPolynomial.aeval_eq_eval] at ee
  change |(A P) z - f x| < ε at h
  rwa [ee] at h

private def turn : ℝ² →ₗ[ℝ] ℝ² where
  toFun b := !₂[-b 1, b 0]
  map_add' b c := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r b := by ext i; fin_cases i <;> simp

private def corner : Fin 4 → (ℝ² × ℝ²) →ₗ[ℝ] ℝ² :=
  let a := LinearMap.fst ℝ ℝ² ℝ²
  let b := LinearMap.snd ℝ ℝ² ℝ²
  ![a, a + b, a + b + turn.comp b, a + turn.comp b]

private lemma distinct_corners (z : ℝ² × ℝ²) (hz : z.2 ≠ 0) :
    Function.Injective (fun i => corner i z) := by
  intro i j h
  by_contra hij
  apply hz
  have hx := congrArg (fun u : ℝ² => u 0) h
  have hy := congrArg (fun u : ℝ² => u 1) h
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
    (simp [corner, turn] at hx hy; ext k; fin_cases k <;> simp <;> linarith)

private lemma boundary_function (V : Set ℝ²) (ho : IsOpen V)
    (hi : ball (0 : ℝ²) 1 ⊆ V) {R S : ℝ} (hr : 1 < R) (hrs : R < S)
    (hout : V ⊆ ball (0 : ℝ²) R) :
    ∃ f : ℝ² → ℝ, Continuous f ∧ (∀ x, f x = 0 → x ∈ frontier V) ∧
      (∀ x ∈ closedBall (0 : ℝ²) (1/2), f x < 0) ∧
      (∀ x ∈ sphere (0 : ℝ²) S, 0 < f x) := by
  have hne : V.Nonempty := ⟨0, hi (mem_ball_self one_pos)⟩
  have hnc : Vᶜ.Nonempty := by
    refine ⟨!₂[S,0], fun h => ?_⟩
    have hlt := mem_ball.mp (hout h)
    rw [dist_zero_right] at hlt
    have hle : ‖(!₂[S,0] : ℝ²) 0‖ ≤ ‖(!₂[S,0] : ℝ²)‖ := PiLp.norm_apply_le _ _
    change ‖S‖ ≤ _ at hle
    rw [Real.norm_of_nonneg (by linarith)] at hle
    linarith
  have hin (x : ℝ²) (hx : x ∈ V) : infDist x V - infDist x Vᶜ < 0 := by
    have hp := (infDist_pos_iff_notMem_closure hnc).mp
      (show x ∉ closure Vᶜ by rw [ho.isClosed_compl.closure_eq]; exact fun h => h hx)
    rw [infDist_zero_of_mem hx]
    linarith
  have hex (x : ℝ²) (hx : x ∉ closure V) : 0 < infDist x V - infDist x Vᶜ := by
    rw [infDist_zero_of_mem (show x ∈ Vᶜ from fun h => hx (subset_closure h)), sub_zero]
    exact (infDist_pos_iff_notMem_closure hne).mp hx
  refine ⟨_, (continuous_infDist_pt V).sub (continuous_infDist_pt Vᶜ), ?_, ?_, ?_⟩
  · intro x hx
    change infDist x V - infDist x Vᶜ = 0 at hx
    rw [frontier, ho.interior_eq]
    exact ⟨Classical.byContradiction fun h => (hex x h).ne hx.symm, fun h => (hin x h).ne hx⟩
  · exact fun x hx => hin x (hi (closedBall_subset_ball (by norm_num) hx))
  · intro x hx
    apply hex
    intro h
    have hle := mem_closedBall.mp (closure_minimal (hout.trans ball_subset_closedBall)
      isClosed_closedBall h)
    exact hrs.not_ge ((mem_sphere.mp hx) ▸ hle)

/-- Generic finiteness for four linear observations of a common polynomial.
Only configurations with distinct observations count. -/
def H1 : Prop :=
  ∀ (L : Fin 4 → (ℝ² × ℝ²) →ₗ[ℝ] ℝ²) (P : MvPolynomial (Fin 2) ℝ)
    (N : ℕ) (ε : ℝ), 0 < ε →
    ∃ Q : MvPolynomial (Fin 2) ℚ,
      let q := fun x : ℝ² => MvPolynomial.eval x.ofLp (Q.map (algebraMap ℚ ℝ))
      (∀ x ∈ closedBall (0 : ℝ²) N, |q x - MvPolynomial.eval x.ofLp P| < ε) ∧
      {z : ℝ² × ℝ² | Function.Injective (fun i => L i z) ∧ ∀ i, q (L i z) = 0}.Finite

/-- A uniform size estimate for finite real solution sets of rational polynomial systems. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∃ c : ℝ, 0 < c ∧
    ∀ Q : MvPolynomial (Fin 2) ℚ,
      let q := fun x : ℝ² => MvPolynomial.eval x.ofLp (Q.map (algebraMap ℚ ℝ))
      let v := fun z : ℝ² × ℝ² =>
        let a := z.1
        let b := z.2
        let d : ℝ² := !₂[-b 1, b 0]
        ![a, a + b, a + b + d, a + d]
      (∀ x ∈ closedBall (0 : ℝ²) (1/2), q x < 0) →
      (∀ x ∈ sphere (0 : ℝ²) N, 0 < q x) →
      {z : ℝ² × ℝ² | z.2 ≠ 0 ∧ ∀ i, q (v z i) = 0}.Finite →
      ∃ z : ℝ² × ℝ², c ≤ ‖z.2‖ ∧ ∀ i, v z i ∈ closedBall (0 : ℝ²) N ∧ q (v z i) = 0

section Transfer

private lemma testPoly (h : H1) (N : ℕ) (f : ℝ² → ℝ) (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ Q : MvPolynomial (Fin 2) ℚ,
      let q := fun x : ℝ² => MvPolynomial.eval x.ofLp (Q.map (algebraMap ℚ ℝ))
      (∀ x ∈ closedBall (0 : ℝ²) N, |q x - f x| < ε) ∧
      {z : ℝ² × ℝ² | z.2 ≠ 0 ∧ ∀ i, q (corner i z) = 0}.Finite := by
  obtain ⟨P, hp⟩ := approxPoly _ (isCompact_closedBall (0 : ℝ²) N) f hf (half_pos he)
  obtain ⟨Q, hq, hfin⟩ := h corner P N _ (half_pos he)
  refine ⟨Q, ?_, hfin.subset (fun z hz => ⟨distinct_corners z hz.1, hz.2⟩)⟩
  intro x hx
  exact (abs_sub_le _ (MvPolynomial.eval x.ofLp P) _).trans_lt
    ((add_lt_add (hq x hx) (hp x hx)).trans_eq (add_halves ε))

private lemma compact_test (S c : ℝ) :
    IsCompact {z : ℝ² × ℝ² | c ≤ ‖z.2‖ ∧ ∀ i, corner i z ∈ closedBall (0 : ℝ²) S} := by
  have hc : IsClosed {z : ℝ² × ℝ² | c ≤ ‖z.2‖ ∧ ∀ i, corner i z ∈ closedBall (0 : ℝ²) S} := by
    refine (isClosed_le continuous_const continuous_snd.norm).inter ?_
    change IsClosed {z : ℝ² × ℝ² | ∀ i, corner i z ∈ closedBall (0 : ℝ²) S}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_closedBall.preimage (corner i).continuous_of_finiteDimensional
  refine ((isCompact_closedBall (0 : ℝ²) S).prod
    (isCompact_closedBall (0 : ℝ²) (S+S))).of_isClosed_subset hc ?_
  intro z hz
  have ha : z.1 ∈ closedBall (0 : ℝ²) S := hz.2 0
  have hb : z.1 + z.2 ∈ closedBall (0 : ℝ²) S := hz.2 1
  refine ⟨ha, ?_⟩
  rw [mem_closedBall, dist_zero_right] at ha hb ⊢
  simpa only [add_sub_cancel_left] using (norm_sub_le (z.1 + z.2) z.1).trans (add_le_add hb ha)

end Transfer

theorem main : H1 → H2 → OMA.R_InscribedSquare_inscribed_square_problem_R2.H3 := by
  intro h1 h2 R hR
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hn : 2 ≤ N := by exact_mod_cast (show (1 : ℝ) < N by linarith)
  obtain ⟨c, hc, test⟩ := h2 N hn
  refine ⟨c, hc, ?_⟩
  intro α V _ ho _ _ hfront hi hout
  obtain ⟨f, hf, hzero, hneg, hpos⟩ := boundary_function V ho hi hR hN hout
  obtain ⟨u, hu, hu'⟩ := (isCompact_closedBall (0 : ℝ²) (1/2)).exists_forall_le'
    hf.neg.continuousOn (fun x hx => neg_pos.mpr (hneg x hx))
  obtain ⟨w, hw, hw'⟩ := (isCompact_sphere (0 : ℝ²) N).exists_forall_le' hf.continuousOn hpos
  let K := {z : ℝ² × ℝ² | c ≤ ‖z.2‖ ∧ ∀ i, corner i z ∈ closedBall (0 : ℝ²) N}
  let loss (z : ℝ² × ℝ²) := ∑ i : Fin 4, |f (corner i z)|
  have hl : Continuous loss := continuous_finsetSum _ fun i _ =>
    (hf.comp (corner i).continuous_of_finiteDimensional).abs
  by_contra hno
  have gap : ∀ z ∈ K, 0 < loss z := by
    intro z hz
    by_contra! h
    have hit (i : Fin 4) : corner i z ∈ Set.range α := by
      rw [← hfront]
      apply hzero
      exact abs_nonpos_iff.mp ((Finset.single_le_sum
        (f := fun j => |f (corner j z)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans h)
    exact hno ⟨z.1, z.2, hz.1, hit 0, hit 1, hit 2, hit 3⟩
  obtain ⟨δ, hd, hd'⟩ := (compact_test N c).exists_forall_le' hl.continuousOn gap
  let ε := min (min u w) (δ / 4)
  have he : 0 < ε := lt_min (lt_min hu hw) (by positivity)
  obtain ⟨Q, hq, hfin⟩ := testPoly h1 N f hf he
  let q := fun x : ℝ² => MvPolynomial.eval x.ofLp (Q.map (algebraMap ℚ ℝ))
  have qneg : ∀ x ∈ closedBall (0 : ℝ²) (1/2), q x < 0 := by
    intro x hx
    have hx' : x ∈ closedBall (0 : ℝ²) N := closedBall_subset_closedBall (by linarith) hx
    have h : q x - f x < ε := (abs_lt.mp (hq x hx')).2
    have he' : ε ≤ u := (min_le_left _ _).trans (min_le_left _ _)
    have hu'' : u ≤ -f x := hu' x hx
    linarith
  have qpos : ∀ x ∈ sphere (0 : ℝ²) N, 0 < q x := by
    intro x hx
    have h : -ε < q x - f x := (abs_lt.mp (hq x (sphere_subset_closedBall hx))).1
    have he' : ε ≤ w := (min_le_left _ _).trans (min_le_right _ _)
    linarith [hw' x hx]
  let v := fun z : ℝ² × ℝ² =>
    let a := z.1
    let b := z.2
    let d : ℝ² := !₂[-b 1, b 0]
    ![a, a + b, a + b + d, a + d]
  have ev (z : ℝ² × ℝ²) (i : Fin 4) : v z i = corner i z := by fin_cases i <;> rfl
  have finite : {z : ℝ² × ℝ² | z.2 ≠ 0 ∧ ∀ i, q (v z i) = 0}.Finite := by
    simp_rw [ev]
    exact hfin
  obtain ⟨z, hz, hz'⟩ := test Q qneg qpos finite
  change ∀ i, v z i ∈ closedBall (0 : ℝ²) N ∧ q (v z i) = 0 at hz'
  simp_rw [ev] at hz'
  have hlower : δ ≤ loss z := hd' z ⟨hz, fun i => (hz' i).1⟩
  have hupper : loss z < ∑ _i : Fin 4, ε := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    have ht : |q (corner i z) - f (corner i z)| < ε := hq _ (hz' i).1
    rwa [(hz' i).2, zero_sub, abs_neg] at ht
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hupper
  have : ε ≤ δ / 4 := min_le_right _ _
  linarith

end
end OMA.R_InscribedSquare_inscribed_square_problem_R2_H3_R4
