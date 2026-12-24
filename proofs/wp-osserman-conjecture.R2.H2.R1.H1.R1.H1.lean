import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H1_R1
import Mathlib

/-
An even-dimensional sphere has no continuous field of tangent lines.

A line field is lifted to a unit field over each closed hemisphere by transport along great circles.
The two lifts agree up to one sign on the connected equator, so they glue to a continuous unit
tangent field on the sphere. Milnor's volume argument excludes such a field: for small t the map
x + t W(x) sends a spherical shell onto its dilation by the square root of 1 + t^2, so the square of
a real polynomial in t equals a constant times (1 + t^2)^n, which is impossible for odd n.

The argument is generalized from the case of the two-sphere in the merged proof
proofs/wp-caratheodory-conjecture.R1.H1.lean (lemmas hairy_ball_S2 and line_field_lift_S2)
of the open-math-agents repository, found via the LTS Wiki.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H1_R1_H1

open Set MeasureTheory Filter Topology
open scoped Pointwise

variable {n : ℕ}

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev S (n : ℕ) : Set (E n) := Metric.sphere (0 : E n) 1

lemma e3_finrank : Module.finrank ℝ (E n) = n := by
  simp

lemma e3_rank_gt_one (hn : 5 ≤ n) : (1 : Cardinal) < Module.rank ℝ (E n) := by
  rw [← Module.finrank_eq_rank, e3_finrank]
  exact_mod_cast (by omega : 1 < n)

lemma mem_S2_iff {u : E n} : u ∈ S n ↔ ‖u‖ = 1 := by
  simp

lemma isCompact_S2 : IsCompact (S n) := isCompact_sphere (0 : E n) 1

lemma isConnected_S2 (hn : 5 ≤ n) : IsConnected (S n) :=
  isConnected_sphere (e3_rank_gt_one hn) (0 : E n) zero_le_one

lemma e3_basis_det (L : (E n) →L[ℝ] (E n)) :
    L.det = (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap).det := by
  change LinearMap.det L.toLinearMap = _
  exact (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L.toLinearMap).symm


open Polynomial in
/-- The square of a real polynomial is not a constant times an odd power of 1 + t^2. -/
lemma no_poly {P : ℝ[X]} {V ε : ℝ} (hn : Odd n) (hε : 0 < ε) (hV : V ≠ 0)
    (h : ∀ t : ℝ, |t| < ε → (P.eval t) ^ 2 = V ^ 2 * (1 + t ^ 2) ^ n) : False := by
  have hinf : (Set.Ioo (-ε) ε).Infinite := Set.Ioo_infinite (by linarith)
  have hP : P ^ 2 = C (V ^ 2) * (1 + X ^ 2) ^ n := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono fun t ht => ?_)
    have := h t (abs_lt.mpr ht)
    simpa using this
  have h1 := congrArg (Polynomial.map Complex.ofRealHom) hP
  have hI : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by
    rw [← C_mul, Complex.I_mul_I]
    simp
  have hf : (1 + X ^ 2 : ℂ[X]) = (X - C Complex.I) * (X - C (-Complex.I)) := by
    rw [C_neg]
    linear_combination hI
  have hV' : ((V : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hV)
  have h2 : (P.map Complex.ofRealHom) ^ 2 =
      C ((V : ℂ) ^ 2) * ((X - C Complex.I) * (X - C (-Complex.I))) ^ n := by
    rw [← hf]
    simpa using h1
  have hne : (X - C Complex.I) * (X - C (-Complex.I)) ≠ (0 : ℂ[X]) :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have hII : Complex.I ≠ -Complex.I := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  have h3 := congrArg (fun q : ℂ[X] => q.roots.count Complex.I) h2
  simp only [Polynomial.roots_pow, Polynomial.roots_C_mul _ hV', Polynomial.roots_mul hne,
    Polynomial.roots_X_sub_C, Multiset.count_nsmul, Multiset.count_add,
    Multiset.count_singleton_self, Multiset.count_singleton, if_neg hII] at h3
  rcases hn with ⟨m, hm⟩
  omega

open Polynomial in
/-- The determinant of 1 + t M as a polynomial in t, by interpolation at 0, ..., n. -/
lemma det_interp (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (1 + t • M).det = ∑ i : Fin (n + 1), (1 + ((i : ℕ) : ℝ) • M).det *
      (Lagrange.basis Finset.univ (fun i : Fin (n + 1) => ((i : ℕ) : ℝ)) i).eval t := by
  let f : ℝ[X] := ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin n) (Fin n) ℝ).map C).det
  have hf : ∀ s : ℝ, f.eval s = (1 + s • M).det := by
    intro s
    change (Polynomial.evalRingHom s) f = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    have h1 : eval s ((1 : Matrix (Fin n) (Fin n) ℝ[X]) i j) =
        (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    simp [Matrix.map_apply]
    rw [h1]
    ring
  have hdeg : f.natDegree ≤ n := by
    have := Polynomial.natDegree_det_X_add_C_le M 1
    rwa [Fintype.card_fin] at this
  have hinj : Set.InjOn (fun i : Fin (n + 1) => ((i : ℕ) : ℝ))
      ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by
    intro i _ j _ hij
    have h0 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := hij
    exact Fin.ext (Nat.cast_injective h0)
  have hlt : f.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  have hint := Lagrange.eq_interpolate hinj hlt
  rw [← hf t]
  conv_lhs => rw [hint]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, hf]

lemma smooth_tangent_field_of_continuous (hn : 5 ≤ n)
    (v : (E n) → (E n))
    (hv_cont : ContinuousOn v (S n))
    (hv_orth : ∀ u ∈ (S n), inner ℝ u (v u) = 0)
    (hv_norm : ∀ u ∈ (S n), ‖v u‖ = 1) :
    ∃ W : (E n) → (E n),
      (∀ x : (E n), x ≠ 0 → ContDiffAt ℝ 1 W x) ∧
      (∀ x : (E n), x ≠ 0 → inner ℝ x (W x) = 0) ∧
      (∀ x : (E n), x ≠ 0 → ‖W x‖ = ‖x‖) := by
  have : CompactSpace (S n) := isCompact_iff_compactSpace.mp isCompact_S2
  let SmoothSubalg : Subalgebra ℝ C((S n), ℝ) := {
    carrier := {g : C((S n), ℝ) | ∃ F : (E n) → ℝ, ContDiff ℝ ⊤ F ∧ ∀ u : (S n), F u.1 = g u}
    mul_mem' := by
      rintro _ _ ⟨F, hF, rfl_F⟩ ⟨G, hG, rfl_G⟩
      exact ⟨fun x => F x * G x, hF.mul hG, fun u => by simp [rfl_F u, rfl_G u]⟩
    one_mem' := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
    add_mem' := by
      rintro _ _ ⟨F, hF, rfl_F⟩ ⟨G, hG, rfl_G⟩
      exact ⟨fun x => F x + G x, hF.add hG, fun u => by simp [rfl_F u, rfl_G u]⟩
    zero_mem' := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
    algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun _ => rfl⟩
  }
  have hsep : SmoothSubalg.SeparatesPoints := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hex : ∃ i : Fin n, x.1 i ≠ y.1 i := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      exact hall i
    obtain ⟨i, hi⟩ := hex
    let gi : C((S n), ℝ) := ⟨fun u => u.1 i,
      (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).continuous.comp continuous_subtype_val⟩
    refine ⟨gi, ⟨gi, ?_, rfl⟩, hi⟩
    exact ⟨fun z => (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ) z,
      (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).contDiff, fun _ => rfl⟩
  have hdense : SmoothSubalg.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints SmoothSubalg hsep
  have hn0 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ : (0 : ℝ) < 1 / (3 * n) := by positivity
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have happrox : ∀ i : Fin n, ∃ F : (E n) → ℝ, ContDiff ℝ ⊤ F ∧
      ∀ u ∈ (S n), |F u - (v u) i| < 1 / (3 * n) := by
    intro i
    let vi : C((S n), ℝ) := ⟨fun u : (S n) => (v u.1) i,
      (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).continuous.comp hv_cont.domRestrict⟩
    have hmem : vi ∈ closure (SmoothSubalg : Set C((S n), ℝ)) := by
      change vi ∈ (SmoothSubalg.topologicalClosure : Set C((S n), ℝ))
      rw [hdense]
      trivial
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨g, hg, hdist⟩ := hmem (1 / (3 * n)) hδ
    obtain ⟨F, hF, hFg⟩ := hg
    refine ⟨F, hF, fun u hu => ?_⟩
    have h1 : dist (vi ⟨u, hu⟩) (g ⟨u, hu⟩) ≤ dist vi g :=
      ContinuousMap.dist_apply_le_dist (f := vi) (g := g) (⟨u, hu⟩ : (S n))
    have h2 : dist (vi ⟨u, hu⟩) (g ⟨u, hu⟩) < 1 / (3 * n) := lt_of_le_of_lt h1 hdist
    rw [Real.dist_eq, abs_sub_comm] at h2
    have hvi : vi ⟨u, hu⟩ = (v u) i := rfl
    rwa [hvi, ← hFg ⟨u, hu⟩] at h2
  choose F hF_cd hF_close using happrox
  let Fvec : (E n) → (E n) := fun x => ∑ i : Fin n, F i x • EuclideanSpace.single i (1 : ℝ)
  have hFvec_cd : ContDiff ℝ ⊤ Fvec := by
    refine ContDiff.sum fun i _ => (hF_cd i).smul contDiff_const
  have hFvec_coord : ∀ x i, (Fvec x) i = F i x := by
    intro x i
    simp [Fvec, Finset.sum_apply, Pi.single_apply]
  have hFvec_close : ∀ u ∈ (S n), ‖Fvec u - v u‖ < 1 / 3 := by
    intro u hu
    have hsq : ‖Fvec u - v u‖ ^ 2 < (1 / 3 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin n, ‖(Fvec u - v u) i‖ ^ 2 < (1 / (3 * n) : ℝ) ^ 2 := by
        intro i
        rw [Real.norm_eq_abs, PiLp.sub_apply, hFvec_coord u i]
        have hlt := hF_close i u hu
        nlinarith [abs_nonneg (F i u - (v u) i)]
      calc ∑ i : Fin n, ‖(Fvec u - v u) i‖ ^ 2
          < ∑ _i : Fin n, (1 / (3 * n) : ℝ) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hterm i)
        _ = n * (1 / (3 * n) : ℝ) ^ 2 := by simp
        _ = (1 / 9) * (1 / n) := by
          field_simp
          norm_num
        _ < (1 / 3 : ℝ) ^ 2 := by
          have : (1 : ℝ) / n < 1 := by
            rw [div_lt_one (by linarith)]
            linarith
          linarith
    nlinarith [norm_nonneg (Fvec u - v u)]
  let g : (E n) → (E n) := fun x => Fvec (‖x‖⁻¹ • x)
  let W0 : (E n) → (E n) := fun x => g x - (inner ℝ (g x) x / ‖x‖ ^ 2) • x
  let W : (E n) → (E n) := fun x => (‖x‖ / ‖W0 x‖) • W0 x
  have hW0_orth : ∀ x : (E n), x ≠ 0 → inner ℝ x (W0 x) = 0 := by
    intro x hx
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hxx : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
    simp only [W0, inner_sub_right, real_inner_smul_right, hxx]
    rw [real_inner_comm (g x) x]
    field_simp [hnx]
    ring
  have hW0_ge : ∀ x : (E n), x ≠ 0 → 2 / 3 ≤ ‖W0 x‖ := by
    intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : (E n) := ‖x‖⁻¹ • x
    have hu : u ∈ (S n) := by
      rw [mem_S2_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx),
        inv_mul_cancel₀ hnx.ne']
    have hW0_eq : W0 x = Fvec u - inner ℝ (Fvec u) u • u := by
      have hg_u : g x = Fvec u := rfl
      have hx_eq : x = ‖x‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hnx.ne']
      have hcoef : (inner ℝ (Fvec u) x / ‖x‖ ^ 2) • x = inner ℝ (Fvec u) u • u := by
        have h1 : inner ℝ (Fvec u) x = ‖x‖ * inner ℝ (Fvec u) u := by
          conv_lhs => rw [hx_eq]
          rw [real_inner_smul_right]
        calc (inner ℝ (Fvec u) x / ‖x‖ ^ 2) • x
            = (‖x‖ * inner ℝ (Fvec u) u / ‖x‖ ^ 2) • (‖x‖ • u) := by
              rw [h1]; congr 1
          _ = inner ℝ (Fvec u) u • u := by
              rw [smul_smul]
              congr 1
              field_simp [hnx.ne']
      simpa only [W0, hg_u] using congrArg (fun z => Fvec u - z) hcoef
    have hvu : inner ℝ (v u) u = 0 := by rw [real_inner_comm]; exact hv_orth u hu
    have hdiff : W0 x - v u = (Fvec u - v u) - inner ℝ (Fvec u - v u) u • u := by
      rw [hW0_eq, inner_sub_left, hvu, sub_zero]
      abel
    have hnu : ‖u‖ = 1 := mem_S2_iff.mp hu
    have hdiff_le : ‖W0 x - v u‖ ≤ ‖Fvec u - v u‖ := by
      have hsq : ‖W0 x - v u‖ ^ 2 ≤ ‖Fvec u - v u‖ ^ 2 := by
        rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hnu, mul_one,
          sq_abs, real_inner_smul_right]
        nlinarith [sq_nonneg (inner ℝ (Fvec u - v u) u)]
      nlinarith [norm_nonneg (W0 x - v u), norm_nonneg (Fvec u - v u)]
    have hlt : ‖W0 x - v u‖ < 1 / 3 := lt_of_le_of_lt hdiff_le (hFvec_close u hu)
    have htri : ‖v u‖ ≤ ‖W0 x‖ + ‖W0 x - v u‖ := by
      calc ‖v u‖ = ‖W0 x - (W0 x - v u)‖ := by abel_nf
        _ ≤ ‖W0 x‖ + ‖W0 x - v u‖ := norm_sub_le _ _
    rw [hv_norm u hu] at htri
    linarith
  refine ⟨W, ?_, ?_, ?_⟩
  · intro x hx
    have hnorm_cd : ContDiffAt ℝ 1 (fun z : (E n) => ‖z‖) x :=
      contDiffAt_id.norm ℝ hx
    have hg_cd : ContDiffAt ℝ 1 g x := by
      have hinv : ContDiffAt ℝ 1 (fun z : (E n) => ‖z‖⁻¹ • z) x :=
        (hnorm_cd.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
      exact (hFvec_cd.contDiffAt.of_le (by simp)).comp x hinv
    have hW0_cd : ContDiffAt ℝ 1 W0 x := by
      have hden : (‖x‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
      have hcoef : ContDiffAt ℝ 1 (fun z : (E n) => inner ℝ (g z) z / ‖z‖ ^ 2) x :=
        (hg_cd.inner ℝ contDiffAt_id).div (hnorm_cd.pow 2) hden
      exact hg_cd.sub (hcoef.smul contDiffAt_id)
    have hW0_ne : W0 x ≠ 0 := by
      intro h0
      have := hW0_ge x hx
      rw [h0, norm_zero] at this
      linarith
    have hW0_norm_cd : ContDiffAt ℝ 1 (fun z : (E n) => ‖W0 z‖) x :=
      hW0_cd.norm ℝ hW0_ne
    exact (hnorm_cd.div hW0_norm_cd (norm_ne_zero_iff.mpr hW0_ne)).smul hW0_cd
  · intro x hx
    simp only [W, real_inner_smul_right, hW0_orth x hx, mul_zero]
  · intro x hx
    have hW0_pos : 0 < ‖W0 x‖ := lt_of_lt_of_le (by norm_num) (hW0_ge x hx)
    simp only [W, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg x) hW0_pos.le)]
    exact div_mul_cancel₀ ‖x‖ hW0_pos.ne'

lemma isConnected_openShell (hn : 5 ≤ n) :
    IsConnected {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} := by
  let U : Set (E n) := {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
  change IsConnected U
  have hprod : IsConnected (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ (S n)) :=
    (isConnected_Ioo (by norm_num : (1 / 2 : ℝ) < 1)).prod (isConnected_S2 hn)
  have himg : (fun p : ℝ × (E n) => p.1 • p.2) '' (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ (S n)) = U := by
    ext x
    simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioo, mem_S2_iff, U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨r, u⟩, ⟨⟨hr1, hr2⟩, hu⟩, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu, mul_one]
      exact ⟨hr1, hr2⟩
    · rintro ⟨h1, h2⟩
      have hpos : 0 < ‖x‖ := by linarith
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨h1, h2⟩, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      · simp [smul_smul, mul_inv_cancel₀ hpos.ne']
  rw [← himg]
  exact hprod.image _ (continuous_fst.smul continuous_snd).continuousOn

lemma milnor_shell_props (hn : 5 ≤ n)
    {W : (E n) → (E n)}
    (hW_cd : ∀ x : (E n), x ≠ 0 → ContDiffAt ℝ 1 W x)
    (hW_orth : ∀ x : (E n), x ≠ 0 → inner ℝ x (W x) = 0)
    (hW_norm : ∀ x : (E n), x ≠ 0 → ‖W x‖ = ‖x‖) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ t : ℝ, |t| < ε →
        Set.InjOn (fun x => x + t • W x) {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} ∧
        (fun x => x + t • W x) '' {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} =
          Real.sqrt (1 + t ^ 2) • {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} ∧
        ∀ x ∈ {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1},
          0 < (ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ W x).det := by
  let A : Set (E n) := {x : (E n) | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  let A' : Set (E n) := {x : (E n) | (1 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let U : Set (E n) := {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
  have hA'_nz : ∀ x ∈ A', x ≠ 0 := fun x hx h0 => by
    have := hx.1; rw [h0, norm_zero] at this; linarith
  have hA_sub_A' : A ⊆ A' := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hU_sub_A : U ⊆ A := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : (E n)) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun x hx => by simp [Metric.mem_closedBall, hx.2])
  have hA'_comp : IsCompact A' :=
    (isCompact_closedBall (0 : (E n)) 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun x hx => by simp [Metric.mem_closedBall, hx.2])
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hW_cont_A : ContinuousOn W A := fun x hx =>
    (hW_cd x (hA'_nz x (hA_sub_A' hx))).continuousAt.continuousWithinAt
  have hDf_cont_nz : ContinuousOn (fun x => fderiv ℝ W x) {x : (E n) | x ≠ 0} := by
    have hcdOn : ContDiffOn ℝ 1 W {x : (E n) | x ≠ 0} :=
      fun x hx => (hW_cd x hx).contDiffWithinAt
    exact hcdOn.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl
  obtain ⟨M0, hM0⟩ := hA'_comp.exists_bound_of_continuousOn
    (hDf_cont_nz.mono fun x hx => hA'_nz x hx)
  let M : ℝ := max M0 1
  have hDf_le : ∀ x ∈ A', ‖fderiv ℝ W x‖ ≤ M := fun x hx =>
    (hM0 x hx).trans (le_max_left _ _)
  let L : ℝ := max M 8
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hM_le_L : M ≤ L := le_max_left _ _
  have hW_lip : ∀ x ∈ A, ∀ y ∈ A, ‖W x - W y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    by_cases hxy : ‖x - y‖ < 1 / 4
    · have hball_sub : Metric.closedBall x (1 / 4) ⊆ A' := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have h1 : ‖x‖ - ‖z - x‖ ≤ ‖z‖ := by
          have := norm_sub_norm_le x z
          rw [norm_sub_rev] at this
          linarith
        have h2 : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
          have := norm_sub_norm_le z x
          linarith
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hconv : Convex ℝ (Metric.closedBall x (1 / 4)) := convex_closedBall x (1 / 4)
      have hbound := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := W) (f' := fderiv ℝ W) (C := M)
        (fun z hz => ((hW_cd z (hA'_nz z (hball_sub hz))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz => hDf_le z (hball_sub hz))
        (Metric.mem_closedBall_self (by norm_num))
        (by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hxy.le)
      rw [norm_sub_rev, norm_sub_rev y x] at hbound
      exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · push Not at hxy
      have hnx : ‖W x‖ ≤ 1 := by rw [hW_norm x (hA'_nz x (hA_sub_A' hx))]; exact hx.2
      have hny : ‖W y‖ ≤ 1 := by rw [hW_norm y (hA'_nz y (hA_sub_A' hy))]; exact hy.2
      have hle : ‖W x - W y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      have h8 : 2 ≤ 8 * ‖x - y‖ := by linarith
      exact hle.trans (h8.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  let ε : ℝ := 1 / (2 * L)
  have hε_pos : 0 < ε := by positivity
  let f : ℝ → (E n) → (E n) := fun t x => x + t • W x
  let Df : ℝ → (E n) → ((E n) →L[ℝ] (E n)) := fun t x =>
    ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ W x
  have hf_norm : ∀ t (x : (E n)), x ≠ 0 → ‖f t x‖ = Real.sqrt (1 + t ^ 2) * ‖x‖ := by
    intro t x hx
    have hsq : ‖f t x‖ ^ 2 = (Real.sqrt (1 + t ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), norm_add_sq_real, real_inner_smul_right,
        hW_orth x hx, mul_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hW_norm x hx]
      ring
    have hnonneg : 0 ≤ Real.sqrt (1 + t ^ 2) * ‖x‖ := by positivity
    nlinarith [norm_nonneg (f t x)]
  have hf_inj : ∀ t, |t| < ε → Set.InjOn (f t) A := by
    intro t ht x hx y hy heq
    have hsum0 : (x - y) + t • (W x - W y) = 0 := by
      rw [smul_sub]
      calc (x - y) + (t • W x - t • W y) = (x + t • W x) - (y + t • W y) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have hdiff : x - y = -(t • (W x - W y)) := eq_neg_of_add_eq_zero_left hsum0
    have hle : ‖x - y‖ ≤ |t| * L * ‖x - y‖ := by
      calc ‖x - y‖ = ‖-(t • (W x - W y))‖ := congrArg norm hdiff
        _ = |t| * ‖W x - W y‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hW_lip x hx y hy) (abs_nonneg t)
        _ = |t| * L * ‖x - y‖ := by ring
    have htL : |t| * L < 1 / 2 := by
      have : |t| * L < ε * L := mul_lt_mul_of_pos_right ht hL_pos
      have heL : ε * L = 1 / 2 := by dsimp only [ε]; field_simp [hL_pos.ne']
      linarith
    have h0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hf_strict : ∀ t x, x ≠ 0 → HasStrictFDerivAt (f t) (Df t x) x := by
    intro t x hx
    exact (hasStrictFDerivAt_id x).add
      (((hW_cd x hx).hasStrictFDerivAt (by simp)).const_smul t)
  have hDf_inj : ∀ t, |t| < ε → ∀ x ∈ A', Function.Injective (Df t x).toLinearMap := by
    intro t ht x hx
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h0 : w + t • fderiv ℝ W x w = 0 := hw
    have hw_eq : w = -(t • fderiv ℝ W x w) := eq_neg_of_add_eq_zero_left h0
    have hle : ‖w‖ ≤ |t| * M * ‖w‖ := by
      calc ‖w‖ = ‖-(t • fderiv ℝ W x w)‖ := congrArg norm hw_eq
        _ = |t| * ‖fderiv ℝ W x w‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * (‖fderiv ℝ W x‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg t)
        _ ≤ |t| * (M * ‖w‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hDf_le x hx) (norm_nonneg w)) (abs_nonneg t)
        _ = |t| * M * ‖w‖ := by ring
    have htM : |t| * M < 1 / 2 := by
      have h1 : |t| * M ≤ |t| * L := mul_le_mul_of_nonneg_left hM_le_L (abs_nonneg t)
      have h2 : |t| * L < ε * L := mul_lt_mul_of_pos_right ht hL_pos
      have heL : ε * L = 1 / 2 := by dsimp only [ε]; field_simp [hL_pos.ne']
      linarith
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
  have hDf_surj : ∀ t, |t| < ε → ∀ x ∈ A', (Df t x).range = ⊤ := fun t ht x hx =>
    LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (hDf_inj t ht x hx))
  have hDf_det_pos : ∀ t, |t| < ε → ∀ x ∈ A', 0 < (Df t x).det := by
    intro t ht x hx
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let M0mat := LinearMap.toMatrix b b (fderiv ℝ W x).toLinearMap
    have hcont : Continuous (fun s : ℝ => (Df s x).det) := by
      have heq : (fun s : ℝ => (Df s x).det) =
          fun s => (1 + s • M0mat).det := by
        funext s
        rw [e3_basis_det (Df s x)]
        have h1 : LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ (E n)).toLinearMap = 1 :=
          LinearMap.toMatrix_id b
        change (LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ (E n)).toLinearMap +
          s • (fderiv ℝ W x).toLinearMap)).det = (1 + s • M0mat).det
        rw [map_add, map_smul, h1]
      rw [heq]
      refine Continuous.matrix_det ?_
      refine continuous_pi fun i => continuous_pi fun j => ?_
      change Continuous (fun s : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) i j + s * M0mat i j)
      exact continuous_const.add (continuous_id.mul continuous_const)
    have hne : ∀ s, |s| < ε → (Df s x).det ≠ 0 := by
      intro s hs hdet0
      have hinj := hDf_inj s hs x hx
      let e := LinearEquiv.ofBijective (Df s x).toLinearMap
        ⟨hinj, LinearMap.surjective_of_injective hinj⟩
      have h1 : LinearMap.det (e.symm.toLinearMap.comp (Df s x).toLinearMap) = 1 := by
        change LinearMap.det (e.symm.toLinearMap.comp e.toLinearMap) = 1
        rw [e.symm_comp, LinearMap.det_id]
      rw [LinearMap.det_comp] at h1
      change LinearMap.det (Df s x).toLinearMap = 0 at hdet0
      rw [hdet0, mul_zero] at h1
      norm_num at h1
    by_contra hle
    push Not at hle
    have h0 : (Df 0 x).det = 1 := by
      have h1 : (Df 0 x).toLinearMap = LinearMap.id := by simp [Df]
      change LinearMap.det (Df 0 x).toLinearMap = 1
      rw [h1, LinearMap.det_id]
    have hzero : ∃ s ∈ Set.uIcc 0 t, (Df s x).det = 0 := by
      apply intermediate_value_uIcc hcont.continuousOn
      rw [h0]
      exact Set.mem_uIcc.mpr (Or.inr ⟨hle, zero_le_one⟩)
    obtain ⟨s, hs, hdet0⟩ := hzero
    have hs_abs : |s| < ε := by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]; exact lt_of_le_of_lt h2 (lt_of_le_of_lt (le_abs_self t) ht)
      · rw [abs_of_nonpos h2]; have := neg_le_neg h1; linarith [neg_le_abs t]
    exact hne s hs_abs hdet0
  refine ⟨ε, hε_pos, fun t ht => ⟨(hf_inj t ht).mono hU_sub_A, ?_, fun x hx =>
    hDf_det_pos t ht x (hA_sub_A' (hU_sub_A hx))⟩⟩
  set r : ℝ := Real.sqrt (1 + t ^ 2) with hr_def
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrU_eq : r • U = {y : (E n) | r * (1 / 2) < ‖y‖ ∧ ‖y‖ < r * 1} := by
    ext y
    simp only [Set.mem_smul_set, U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact ⟨mul_lt_mul_of_pos_left h1 hr_pos, mul_lt_mul_of_pos_left h2 hr_pos⟩
    · rintro ⟨h1, h2⟩
      refine ⟨r⁻¹ • y, ⟨?_, ?_⟩, smul_inv_smul₀ hr_pos.ne' y⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
        exact (lt_inv_mul_iff₀ hr_pos).mpr (by linarith)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
        exact (inv_mul_lt_iff₀ hr_pos).mpr (by linarith)
  have hsub : f t '' U ⊆ r • U := by
    rintro y ⟨x, hx, rfl⟩
    rw [hrU_eq, Set.mem_ofPred_eq, hf_norm t x (hA'_nz x (hA_sub_A' (hU_sub_A hx)))]
    exact ⟨mul_lt_mul_of_pos_left hx.1 hr_pos, mul_lt_mul_of_pos_left hx.2 hr_pos⟩
  have hopen : IsOpen (f t '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    have hmap := (hf_strict t x (hA'_nz x (hA_sub_A' (hU_sub_A hx)))).map_nhds_eq_of_surj
      (hDf_surj t ht x (hA_sub_A' (hU_sub_A hx)))
    rw [← hmap]
    exact Filter.image_mem_map (hU_open.mem_nhds hx)
  have hclosed_in : f t '' U = (f t '' A) ∩ (r • U) := by
    apply subset_antisymm
    · exact Set.subset_inter (Set.image_mono hU_sub_A) hsub
    · rintro y ⟨⟨x, hxA, rfl⟩, hyrU⟩
      rw [hrU_eq, Set.mem_ofPred_eq, hf_norm t x (hA'_nz x (hA_sub_A' hxA))] at hyrU
      exact ⟨x, ⟨lt_of_mul_lt_mul_left hyrU.1 hr_pos.le,
        lt_of_mul_lt_mul_left hyrU.2 hr_pos.le⟩, rfl⟩
  have hA_img_closed : IsClosed (f t '' A) := by
    have hcont : ContinuousOn (f t) A :=
      continuousOn_id.add (hW_cont_A.const_smul t)
    exact (hA_comp.image_of_continuousOn hcont).isClosed
  have hrU_conn : IsConnected (r • U) :=
    (isConnected_openShell hn).image (fun x => r • x) (continuousOn_id.const_smul r)
  have hne : (f t '' U).Nonempty := by
    let x0 : (E n) := (3 / 4 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
    have hx0 : x0 ∈ U := by
      simp only [U, Set.mem_ofPred_eq, x0, norm_smul, Real.norm_eq_abs,
        PiLp.norm_single]
      norm_num
    exact ⟨f t x0, x0, hx0, rfl⟩
  have hcompl_open : IsOpen ((f t '' A)ᶜ) := hA_img_closed.isOpen_compl
  have hcov : r • U ⊆ (f t '' U) ∪ (f t '' A)ᶜ := by
    intro y hy
    by_cases hmem : y ∈ f t '' A
    · exact Or.inl (hclosed_in ▸ ⟨hmem, hy⟩)
    · exact Or.inr hmem
  have hnot_empty : ((r • U) ∩ (f t '' U)).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, hsub hy, hy⟩
  have hleft : r • U ⊆ f t '' U := by
    intro y hy
    by_contra hy_not
    have hy_compl : y ∈ (f t '' A)ᶜ := (hcov hy).resolve_left hy_not
    obtain ⟨z, _, hzU, hzC⟩ :=
      hrU_conn.isPreconnected (f t '' U) (f t '' A)ᶜ hopen hcompl_open hcov hnot_empty
        ⟨y, hy, hy_compl⟩
    exact hzC (Set.image_mono hU_sub_A hzU)
  exact subset_antisymm hsub hleft

lemma hairy_ball (hn : 5 ≤ n) (ho : Odd n)
    (v : (E n) → (E n))
    (hv_cont : ContinuousOn v (S n))
    (hv_orth : ∀ u ∈ (S n), inner ℝ u (v u) = 0)
    (hv_norm : ∀ u ∈ (S n), ‖v u‖ = 1) :
    False := by
  obtain ⟨W, hW_cd, hW_orth, hW_norm⟩ :=
    smooth_tangent_field_of_continuous hn v hv_cont hv_orth hv_norm
  obtain ⟨ε, hε_pos, hprops⟩ := milnor_shell_props hn hW_cd hW_orth hW_norm
  let A : Set (E n) := {x : (E n) | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  let U : Set (E n) := {x : (E n) | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
  have hA_nz : ∀ x ∈ A, x ≠ 0 := fun x hx h0 => by
    have := hx.1; rw [h0, norm_zero] at this; linarith
  have hU_sub_A : U ⊆ A := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : (E n)) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun x hx => by simp [Metric.mem_closedBall, hx.2])
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hDf_cont_nz : ContinuousOn (fun x => fderiv ℝ W x) {x : (E n) | x ≠ 0} := by
    have hcdOn : ContDiffOn ℝ 1 W {x : (E n) | x ≠ 0} :=
      fun x hx => (hW_cd x hx).contDiffWithinAt
    exact hcdOn.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl
  have hU_vol_pos : 0 < volume U := by
    let x0 : (E n) := (3 / 4 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
    have hx0 : x0 ∈ U := by
      simp only [U, Set.mem_ofPred_eq, x0, norm_smul, Real.norm_eq_abs,
        PiLp.norm_single]
      norm_num
    exact hU_open.measure_pos volume ⟨x0, hx0⟩
  have hU_vol_lt_top : volume U < ⊤ :=
    lt_of_le_of_lt (measure_mono fun x hx => by
      show x ∈ Metric.closedBall (0 : (E n)) 1
      simp [Metric.mem_closedBall, hx.2.le]) measure_closedBall_lt_top
  let V : ℝ := (volume U).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos hU_vol_pos.ne' hU_vol_lt_top.ne
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let Mmat : (E n) → Matrix (Fin n) (Fin n) ℝ := fun x =>
    LinearMap.toMatrix b b (fderiv ℝ W x).toLinearMap
  have hMmat_cont : ContinuousOn Mmat A := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have hproj : Continuous (fun T : (E n) →L[ℝ] (E n) =>
        LinearMap.toMatrix b b T.toLinearMap i j) := by
      have h1 : ∀ T : (E n) →L[ℝ] (E n), LinearMap.toMatrix b b T.toLinearMap i j =
          (T (EuclideanSpace.single j (1 : ℝ))) i := by
        intro T
        simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      simp_rw [h1]
      exact (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).continuous.comp
        (ContinuousLinearMap.apply ℝ (E n) (EuclideanSpace.single j (1 : ℝ))).continuous
    exact hproj.comp_continuousOn (hDf_cont_nz.mono hA_nz)
  let c : Fin (n + 1) → (E n) → ℝ := fun i x => (1 + ((i : ℕ) : ℝ) • Mmat x).det
  let ℓ : Fin (n + 1) → Polynomial ℝ := fun i =>
    Lagrange.basis Finset.univ (fun i : Fin (n + 1) => ((i : ℕ) : ℝ)) i
  let Df : ℝ → (E n) → ((E n) →L[ℝ] (E n)) := fun t x =>
    ContinuousLinearMap.id ℝ (E n) + t • fderiv ℝ W x
  have hdet_poly : ∀ t x, (Df t x).det = ∑ i, c i x * (ℓ i).eval t := by
    intro t x
    rw [e3_basis_det (Df t x)]
    have hmat : LinearMap.toMatrix b b (Df t x).toLinearMap = 1 + t • Mmat x := by
      have h1 : LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ (E n)).toLinearMap = 1 :=
        LinearMap.toMatrix_id b
      change LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ (E n)).toLinearMap +
        t • (fderiv ℝ W x).toLinearMap) = 1 + t • Mmat x
      rw [map_add, map_smul, h1]
    rw [hmat]
    exact det_interp (Mmat x) t
  have hint_c : ∀ g : (E n) → ℝ, ContinuousOn g A → IntegrableOn g U volume := fun g hg =>
    (hg.integrableOn_compact hA_comp).mono_set hU_sub_A
  have hint : ∀ i, IntegrableOn (c i) U volume := by
    intro i
    apply hint_c
    have hs : Continuous fun A : Matrix (Fin n) (Fin n) ℝ => ((i : ℕ) : ℝ) • A :=
      continuous_const_smul _
    have hc : Continuous fun A : Matrix (Fin n) (Fin n) ℝ => (1 + ((i : ℕ) : ℝ) • A).det :=
      (continuous_const.add hs).matrix_det
    exact hc.comp_continuousOn hMmat_cont
  let P : Polynomial ℝ := ∑ i, Polynomial.C (∫ x in U, c i x ∂volume) * ℓ i
  have hP : ∀ t, P.eval t = ∑ i, (∫ x in U, c i x ∂volume) * (ℓ i).eval t := by
    intro t
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  have hpoly_eq : ∀ t : ℝ, |t| < ε →
      (P.eval t) ^ 2 = V ^ 2 * (1 + t ^ 2) ^ n := by
    intro t ht
    obtain ⟨hinj, himg, hdet_pos⟩ := hprops t ht
    set r : ℝ := Real.sqrt (1 + t ^ 2) with hr_def
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hU_meas
      (f := fun x => x + t • W x) (f' := Df t)
      (fun x hx => ((hasStrictFDerivAt_id x).add
        (((hW_cd x (hA_nz x (hU_sub_A hx))).hasStrictFDerivAt (by simp)).const_smul t)).hasFDerivAt.hasFDerivWithinAt)
      hinj
      (fun _ => (1 : ℝ))
    have hLHS : ∫ _ in (fun x => x + t • W x) '' U, (1 : ℝ) ∂volume = r ^ n * V := by
      rw [himg, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        Measure.addHaar_smul_of_nonneg volume hr_pos.le U, e3_finrank,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hRHS : ∫ x in U, |(Df t x).det| • (1 : ℝ) ∂volume =
        P.eval t := by
      have hcongr : Set.EqOn (fun x => |(Df t x).det| • (1 : ℝ))
          (fun x => ∑ i, c i x * (ℓ i).eval t) U := by
        intro x hx
        dsimp only
        rw [smul_eq_mul, mul_one, abs_of_pos (hdet_pos x hx), hdet_poly t x]
      rw [setIntegral_congr_fun hU_meas hcongr, hP,
        integral_finsetSum _ (fun i _ => (hint i).mul_const _)]
      exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
    have heq : P.eval t = r ^ n * V := by
      linarith [hcov, hLHS, hRHS]
    rw [heq, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity)]
    ring
  exact no_poly ho hε_pos hV_pos.ne' hpoly_eq

lemma line_field_lift (hn : 5 ≤ n) (ho : Odd n)
    (Q : (E n) → ((E n) →L[ℝ] (E n)))
    (hQ_cont : ContinuousOn Q (S n))
    (hQ_proj : ∀ u ∈ (S n), ∃ e : (E n), ‖e‖ = 1 ∧ inner ℝ u e = 0 ∧
      ∀ x : (E n), Q u x = inner ℝ e x • e) :
    False := by
  have hQ_idem : ∀ u ∈ (S n), ∀ x : (E n), Q u (Q u x) = Q u x := by
    intro u hu x
    obtain ⟨e, he, _, hQ⟩ := hQ_proj u hu
    rw [hQ, hQ, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    simp
  have hQ_orth : ∀ u ∈ (S n), ∀ x : (E n), inner ℝ u (Q u x) = 0 := by
    intro u hu x
    obtain ⟨e, _, hue, hQ⟩ := hQ_proj u hu
    rw [hQ, real_inner_smul_right, hue, mul_zero]
  have hunif : UniformContinuousOn Q (S n) :=
    isCompact_S2.uniformContinuousOn_of_continuous hQ_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (1 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / δ)
  have hM_pos : 0 < (M : ℝ) := lt_trans (by positivity) hM
  have hM_step : 8 / (M : ℝ) < δ :=
    (div_lt_iff₀ hM_pos).mpr ((div_lt_iff₀ hδ_pos).mp hM |>.trans_eq (mul_comm _ _))
  have hhemi : ∀ (p0 : (E n)), p0 ∈ (S n) →
      ∃ w : (E n) → (E n),
        ContinuousOn w {u ∈ (S n) | 0 ≤ inner ℝ u p0} ∧
        (∀ u ∈ (S n), 0 ≤ inner ℝ u p0 → ‖w u‖ = 1) ∧
        (∀ u ∈ (S n), 0 ≤ inner ℝ u p0 → Q u (w u) = w u) := by
    intro p0 hp0
    let H : Set (E n) := {u ∈ (S n) | 0 ≤ inner ℝ u p0}
    let raw : ℝ → (E n) → (E n) := fun t u => (1 - t) • p0 + t • u
    let γ : ℝ → (E n) → (E n) := fun t u => ‖raw t u‖⁻¹ • raw t u
    have hraw_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ H, 1 / 2 ≤ ‖raw t u‖ := by
      intro t ht u hu
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖raw t u‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1,
          mem_S2_iff.mp hp0, mem_S2_iff.mp hu.1, mul_one, mul_one]
        have hinner : inner ℝ ((1 - t) • p0) (t • u) = (1 - t) * t * inner ℝ u p0 := by
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm p0 u]
          ring
        rw [hinner]
        have h1 : 0 ≤ (1 - t) * t * inner ℝ u p0 := by
          have := hu.2; have := ht.1; have := ht.2; positivity
        nlinarith
      nlinarith [norm_nonneg (raw t u)]
    have hγ_S2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ H, γ t u ∈ (S n) := by
      intro t ht u hu
      have hpos : 0 < ‖raw t u‖ := lt_of_lt_of_le (by norm_num) (hraw_norm t ht u hu)
      rw [mem_S2_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    have hγ_cont : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (γ t) H := by
      intro t ht
      have hrc : ContinuousOn (raw t) H :=
        continuousOn_const.add (continuousOn_id.const_smul t)
      exact ((continuous_norm.comp_continuousOn hrc).inv₀ fun u hu =>
        ne_of_gt (lt_of_lt_of_le (by norm_num) (hraw_norm t ht u hu))).smul hrc
    have hγ_step : ∀ j : ℕ, j < M → ∀ u ∈ H,
        dist (γ (((j + 1 : ℕ) : ℝ) / M) u) (γ ((j : ℝ) / M) u) < δ := by
      intro j hj u hu
      set t1 : ℝ := ((j + 1 : ℕ) : ℝ) / M
      set t0 : ℝ := (j : ℝ) / M
      have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj.le)⟩
      have ht1 : t1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj)⟩
      set a := raw t1 u
      set b := raw t0 u
      have ha : 1 / 2 ≤ ‖a‖ := hraw_norm t1 ht1 u hu
      have hb : 1 / 2 ≤ ‖b‖ := hraw_norm t0 ht0 u hu
      have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le (by norm_num) ha
      have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le (by norm_num) hb
      have hab : ‖a - b‖ ≤ 2 / (M : ℝ) := by
        have hdiff : a - b = (t1 - t0) • (u - p0) := by
          dsimp only [a, b, raw]; module
        have ht_diff : t1 - t0 = 1 / (M : ℝ) := by
          dsimp only [t1, t0]; push_cast; ring
        rw [hdiff, ht_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hM_pos)]
        have hup : ‖u - p0‖ ≤ 2 := (norm_sub_le u p0).trans
          (by rw [mem_S2_iff.mp hu.1, mem_S2_iff.mp hp0]; norm_num)
        calc (1 / (M : ℝ)) * ‖u - p0‖ ≤ (1 / (M : ℝ)) * 2 :=
              mul_le_mul_of_nonneg_left hup (by positivity)
          _ = 2 / (M : ℝ) := by ring
      have hnorm_diff : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 4 * ‖a - b‖ := by
        have hsplit : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
            ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by module
        rw [hsplit]
        have h1 : ‖‖a‖⁻¹ • (a - b)‖ ≤ 2 * ‖a - b‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos)]
          have : ‖a‖⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ ha_pos (by norm_num)]; linarith
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
        have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ ≤ 2 * ‖a - b‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          have hsub : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by
            field_simp [ha_pos.ne', hb_pos.ne']
          rw [hsub, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
          have hcancel : |‖b‖ - ‖a‖| / (‖a‖ * ‖b‖) * ‖b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
            field_simp [ha_pos.ne', hb_pos.ne']
          rw [hcancel]
          have htri : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
            rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
          have hinv : 1 / ‖a‖ ≤ 2 := by
            rw [div_le_iff₀ ha_pos]; linarith
          calc |‖b‖ - ‖a‖| / ‖a‖ = (1 / ‖a‖) * |‖b‖ - ‖a‖| := by ring
            _ ≤ 2 * ‖a - b‖ := mul_le_mul hinv htri (abs_nonneg _) (by norm_num)
        exact (norm_add_le _ _).trans (by linarith)
      rw [dist_eq_norm]
      calc ‖γ t1 u - γ t0 u‖ ≤ 4 * ‖a - b‖ := hnorm_diff
        _ ≤ 4 * (2 / (M : ℝ)) := mul_le_mul_of_nonneg_left hab (by norm_num)
        _ = 8 / (M : ℝ) := by ring
        _ < δ := hM_step
    obtain ⟨e0, he0_norm, _, he0_Q⟩ := hQ_proj p0 hp0
    have hstep : ∀ j : ℕ, j ≤ M →
        ∃ w : (E n) → (E n),
          ContinuousOn w H ∧
          (∀ u ∈ H, ‖w u‖ = 1) ∧
          (∀ u ∈ H, Q (γ ((j : ℝ) / M) u) (w u) = w u) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨fun _ => e0, continuousOn_const, fun _ _ => he0_norm, fun u _ => ?_⟩
        have hγ0 : γ 0 u = p0 := by
          simp [γ, raw, mem_S2_iff.mp hp0]
        rw [Nat.cast_zero, zero_div, hγ0, he0_Q, real_inner_self_eq_norm_sq, he0_norm]
        simp
      | succ j ih =>
        intro hj
        obtain ⟨wj, hwj_cont, hwj_norm, hwj_fix⟩ := ih (Nat.le_of_succ_le hj)
        set t0 : ℝ := (j : ℝ) / M
        set t1 : ℝ := ((j + 1 : ℕ) : ℝ) / M
        have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast (Nat.le_of_succ_le hj))⟩
        have ht1 : t1 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj)⟩
        let raw_w : (E n) → (E n) := fun u => Q (γ t1 u) (wj u)
        have hraw_w_ge : ∀ u ∈ H, 1 / 2 < ‖raw_w u‖ := by
          intro u hu
          have hdist_Q : ‖Q (γ t1 u) - Q (γ t0 u)‖ < 1 / 2 := by
            rw [← dist_eq_norm]
            exact hδ _ (hγ_S2 t1 ht1 u hu) _ (hγ_S2 t0 ht0 u hu) (hγ_step j hj u hu)
          have hsub : ‖raw_w u - wj u‖ < 1 / 2 := by
            have heq : raw_w u - wj u = (Q (γ t1 u) - Q (γ t0 u)) (wj u) := by
              simp [raw_w, hwj_fix u hu]
            rw [heq]
            calc ‖(Q (γ t1 u) - Q (γ t0 u)) (wj u)‖
                ≤ ‖Q (γ t1 u) - Q (γ t0 u)‖ * ‖wj u‖ := ContinuousLinearMap.le_opNorm _ _
              _ = ‖Q (γ t1 u) - Q (γ t0 u)‖ := by rw [hwj_norm u hu, mul_one]
              _ < 1 / 2 := hdist_Q
          have htri : ‖wj u‖ ≤ ‖raw_w u‖ + ‖raw_w u - wj u‖ := by
            calc ‖wj u‖ = ‖raw_w u - (raw_w u - wj u)‖ := by abel_nf
              _ ≤ ‖raw_w u‖ + ‖raw_w u - wj u‖ := norm_sub_le _ _
          rw [hwj_norm u hu] at htri
          linarith
        let wnext : (E n) → (E n) := fun u => ‖raw_w u‖⁻¹ • raw_w u
        have hraw_w_cont : ContinuousOn raw_w H :=
          (hQ_cont.comp (hγ_cont t1 ht1) (fun u hu => hγ_S2 t1 ht1 u hu)).clm_apply hwj_cont
        refine ⟨wnext, ?_, ?_, ?_⟩
        · exact ((continuous_norm.comp_continuousOn hraw_w_cont).inv₀ fun u hu =>
            ne_of_gt (lt_trans (by norm_num) (hraw_w_ge u hu))).smul hraw_w_cont
        · intro u hu
          have hpos : 0 < ‖raw_w u‖ := lt_trans (by norm_num) (hraw_w_ge u hu)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
        · intro u hu
          simp only [wnext, raw_w, map_smul, hQ_idem _ (hγ_S2 t1 ht1 u hu)]
    obtain ⟨wM, hwM_cont, hwM_norm, hwM_fix⟩ := hstep M le_rfl
    have hγ1 : ∀ u ∈ H, γ ((M : ℝ) / M) u = u := by
      intro u hu
      rw [div_self hM_pos.ne']
      simp [γ, raw, mem_S2_iff.mp hu.1]
    refine ⟨wM, hwM_cont, fun u hu1 hu2 => hwM_norm u ⟨hu1, hu2⟩, fun u hu1 hu2 => ?_⟩
    simpa [hγ1 u ⟨hu1, hu2⟩] using hwM_fix u ⟨hu1, hu2⟩
  let e2 : (E n) := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have he2 : e2 ∈ (S n) := by simp [e2]
  have hne2 : -e2 ∈ (S n) := by simp [e2]
  obtain ⟨wp, hwp_cont, hwp_norm, hwp_fix⟩ := hhemi e2 he2
  obtain ⟨wm, hwm_cont, hwm_norm, hwm_fix⟩ := hhemi (-e2) hne2
  let Dp : Set (E n) := {u ∈ (S n) | 0 ≤ inner ℝ u e2}
  let Dm : Set (E n) := {u ∈ (S n) | 0 ≤ inner ℝ u (-e2)}
  let Eq : Set (E n) := {u ∈ (S n) | inner ℝ u e2 = 0}
  have hEq_conn : IsConnected Eq := by
    let K : Submodule ℝ (E n) := (ℝ ∙ e2)ᗮ
    have he0 : e2 ≠ 0 := by
      intro h0
      have := mem_S2_iff.1 he2
      rw [h0, norm_zero] at this
      norm_num at this
    have hfin : 1 < Module.finrank ℝ K := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e2)
      rw [finrank_span_singleton he0, e3_finrank] at h1
      change 1 < Module.finrank ℝ (ℝ ∙ e2)ᗮ
      omega
    have hr : (1 : Cardinal) < Module.rank ℝ K := by
      rw [← Module.finrank_eq_rank]
      exact_mod_cast hfin
    have himg : (Subtype.val : K → (E n)) '' Metric.sphere (0 : K) 1 = Eq := by
      ext u
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨?_, Submodule.mem_orthogonal_singleton_iff_inner_left.1 x.2⟩
        rw [mem_S2_iff]
        simpa using hx
      · rintro ⟨hu1, hu2⟩
        refine ⟨⟨u, Submodule.mem_orthogonal_singleton_iff_inner_left.2 hu2⟩, ?_, rfl⟩
        rw [mem_S2_iff] at hu1
        simpa using hu1
    rw [← himg]
    exact (isConnected_sphere hr (0 : K) zero_le_one).image _ continuous_subtype_val.continuousOn
  let s : (E n) → ℝ := fun u => inner ℝ (wp u) (wm u)
  have hs_pm : ∀ u ∈ Eq, s u = 1 ∨ s u = -1 := by
    intro u hu
    obtain ⟨e, he_norm, _, hQe⟩ := hQ_proj u hu.1
    have h1 : wp u = inner ℝ e (wp u) • e := by
      have := hwp_fix u hu.1 (le_of_eq hu.2.symm)
      rw [hQe] at this; exact this.symm
    have h2 : wm u = inner ℝ e (wm u) • e := by
      have hu_neg : 0 ≤ inner ℝ u (-e2) := by rw [inner_neg_right, hu.2, neg_zero]
      have := hwm_fix u hu.1 hu_neg
      rw [hQe] at this; exact this.symm
    have ha : |inner ℝ e (wp u)| = 1 := by
      have := hwp_norm u hu.1 (le_of_eq hu.2.symm)
      rw [h1, norm_smul, Real.norm_eq_abs, he_norm, mul_one] at this; exact this
    have hb : |inner ℝ e (wm u)| = 1 := by
      have hu_neg : 0 ≤ inner ℝ u (-e2) := by rw [inner_neg_right, hu.2, neg_zero]
      have := hwm_norm u hu.1 hu_neg
      rw [h2, norm_smul, Real.norm_eq_abs, he_norm, mul_one] at this; exact this
    have hs_eq : s u = inner ℝ e (wp u) * inner ℝ e (wm u) := by
      dsimp only [s]
      conv_lhs => rw [h1, h2]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm]
      ring
    rw [hs_eq]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ha with ha1 | ha1 <;>
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hb with hb1 | hb1 <;>
    simp [ha1, hb1]
  have hs_cont : ContinuousOn s Eq :=
    (hwp_cont.mono fun u hu => ⟨hu.1, le_of_eq hu.2.symm⟩).inner
      (hwm_cont.mono fun u hu => ⟨hu.1, by rw [inner_neg_right, hu.2, neg_zero]⟩)
  have hs_const : (∀ u ∈ Eq, s u = 1) ∨ (∀ u ∈ Eq, s u = -1) := by
    have himg_conn := hEq_conn.image s hs_cont
    obtain ⟨u0, hu0⟩ := hEq_conn.nonempty
    rcases hs_pm u0 hu0 with h0 | h0
    · left
      intro u hu
      by_contra hne
      have hm1 : s u = -1 := (hs_pm u hu).resolve_left hne
      have h0mem : (0 : ℝ) ∈ s '' Eq :=
        himg_conn.isPreconnected.Icc_subset ⟨u, hu, rfl⟩ ⟨u0, hu0, rfl⟩
          ⟨by rw [hm1]; norm_num, by rw [h0]; norm_num⟩
      obtain ⟨w, hw, hsw⟩ := h0mem
      rcases hs_pm w hw with h1 | h1 <;> linarith
    · right
      intro u hu
      by_contra hne
      have hp1 : s u = 1 := (hs_pm u hu).resolve_right hne
      have h0mem : (0 : ℝ) ∈ s '' Eq :=
        himg_conn.isPreconnected.Icc_subset ⟨u0, hu0, rfl⟩ ⟨u, hu, rfl⟩
          ⟨by rw [h0]; norm_num, by rw [hp1]; norm_num⟩
      obtain ⟨w, hw, hsw⟩ := h0mem
      rcases hs_pm w hw with h1 | h1 <;> linarith
  obtain ⟨σ, hσ_abs, hagree⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ u ∈ Eq, wp u = σ • wm u := by
    rcases hs_const with hpos | hneg
    · refine ⟨1, by norm_num, fun u hu => ?_⟩
      rw [one_smul]
      have hsq : ‖wp u - wm u‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hwp_norm u hu.1 (le_of_eq hu.2.symm),
          hwm_norm u hu.1 (by rw [inner_neg_right, hu.2, neg_zero]),
          show inner ℝ (wp u) (wm u) = 1 from hpos u hu]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (wp u - wm u)]))
    · refine ⟨-1, by norm_num, fun u hu => ?_⟩
      rw [neg_one_smul]
      have hsq : ‖wp u + wm u‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hwp_norm u hu.1 (le_of_eq hu.2.symm),
          hwm_norm u hu.1 (by rw [inner_neg_right, hu.2, neg_zero]),
          show inner ℝ (wp u) (wm u) = -1 from hneg u hu]
        ring
      exact eq_neg_of_add_eq_zero_left
        (norm_eq_zero.mp (by nlinarith [norm_nonneg (wp u + wm u)]))
  let v : (E n) → (E n) := fun u => if 0 ≤ inner ℝ u e2 then wp u else σ • wm u
  have hv_Dp : Set.EqOn v wp Dp := fun u hu => by simp [v, hu.2]
  have hv_Dm : Set.EqOn v (fun u => σ • wm u) Dm := by
    intro u hu
    by_cases h0 : 0 ≤ inner ℝ u e2
    · have hle : inner ℝ u e2 ≤ 0 := by
        have := hu.2; rw [inner_neg_right] at this; linarith
      have heq : inner ℝ u e2 = 0 := le_antisymm hle h0
      simp only [v, h0, ite_true]
      exact hagree u ⟨hu.1, heq⟩
    · simp [v, h0]
  have hDp_closed : IsClosed Dp := by
    have hc : Continuous (fun u : (E n) => inner ℝ u e2) := by
      have heq : (fun u : (E n) => inner ℝ u e2) = ⇑(innerSL ℝ e2) :=
        funext fun u => (real_inner_comm u e2).symm
      rw [heq]
      exact (innerSL ℝ e2).continuous
    exact isCompact_S2.isClosed.inter (isClosed_le continuous_const hc)
  have hDm_closed : IsClosed Dm := by
    have hc : Continuous (fun u : (E n) => inner ℝ u (-e2)) := by
      have heq : (fun u : (E n) => inner ℝ u (-e2)) = ⇑(innerSL ℝ (-e2)) :=
        funext fun u => (real_inner_comm u (-e2)).symm
      rw [heq]
      exact (innerSL ℝ (-e2)).continuous
    exact isCompact_S2.isClosed.inter (isClosed_le continuous_const hc)
  have hS2_union : Dp ∪ Dm = (S n) := by
    ext u
    simp only [Set.mem_union, Dp, Dm, Set.mem_ofPred_eq, inner_neg_right]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_total 0 (inner ℝ u e2) with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, by linarith⟩
  have hv_cont : ContinuousOn v (S n) := by
    rw [← hS2_union]
    exact ContinuousOn.union_of_isClosed (hwp_cont.congr hv_Dp)
      ((hwm_cont.const_smul σ).congr hv_Dm) hDp_closed hDm_closed
  have hv_orth : ∀ u ∈ (S n), inner ℝ u (v u) = 0 := by
    intro u hu
    by_cases h0 : 0 ≤ inner ℝ u e2
    · simp only [v, h0, ite_true]
      rw [← hwp_fix u hu h0]
      exact hQ_orth u hu _
    · simp only [v, h0, ite_false, real_inner_smul_right]
      have hneg : 0 ≤ inner ℝ u (-e2) := by rw [inner_neg_right]; linarith
      rw [← hwm_fix u hu hneg, hQ_orth u hu _, mul_zero]
  have hv_norm : ∀ u ∈ (S n), ‖v u‖ = 1 := by
    intro u hu
    by_cases h0 : 0 ≤ inner ℝ u e2
    · simp only [v, h0, ite_true]
      exact hwp_norm u hu h0
    · simp only [v, h0, ite_false, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul]
      have hneg : 0 ≤ inner ℝ u (-e2) := by rw [inner_neg_right]; linarith
      exact hwm_norm u hu hneg
  exact hairy_ball hn ho v hv_cont hv_orth hv_norm

lemma trace_sq {F : Matrix (Fin n) (Fin n) ℝ} (h1 : F.transpose = F) (h2 : F * F = F) :
    F.trace = ∑ i, ∑ j, F i j * F i j := by
  conv_lhs => rw [← h2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : F j i = F i j := by
    conv_lhs => rw [← h1]
    rfl
  rw [this]

/-- An orthogonal projection matrix of trace one is a rank-one projection. -/
lemma rank_one {Q : Matrix (Fin n) (Fin n) ℝ} (h1 : Q.transpose = Q) (h2 : Q * Q = Q)
    (h3 : Q.trace = 1) : ∃ e : Fin n → ℝ, dotProduct e e = 1 ∧ Q.mulVec e = e ∧
      Q = Matrix.vecMulVec e e := by
  obtain ⟨x, hx⟩ : ∃ x, Q.mulVec x ≠ 0 := by
    by_contra h
    push Not at h
    have : Q = 0 := Matrix.ext_of_mulVec_single fun i => by rw [h, Matrix.zero_mulVec]
    rw [this] at h3
    simp at h3
  set y := Q.mulVec x with hy
  have hQy : Q.mulVec y = y := by rw [hy, Matrix.mulVec_mulVec, h2]
  have hp : 0 < dotProduct y y := by
    refine lt_of_le_of_ne ?_ fun h0 => hx (dotProduct_self_eq_zero.1 h0.symm)
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  let e : Fin n → ℝ := (Real.sqrt (dotProduct y y))⁻¹ • y
  have he : dotProduct e e = 1 := by
    simp only [e, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le]
    exact inv_mul_cancel₀ hp.ne'
  have hQe : Q.mulVec e = e := by
    simp only [e, Matrix.mulVec_smul, hQy]
  have heQ : Matrix.vecMul e Q = e := by rw [← Matrix.mulVec_transpose, h1, hQe]
  refine ⟨e, he, hQe, ?_⟩
  have f1 : (Q - Matrix.vecMulVec e e).transpose = Q - Matrix.vecMulVec e e := by
    rw [Matrix.transpose_sub, h1]
    congr 1
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  have f2 : (Q - Matrix.vecMulVec e e) * (Q - Matrix.vecMulVec e e) = Q - Matrix.vecMulVec e e := by
    have a1 : Q * Matrix.vecMulVec e e = Matrix.vecMulVec e e := by
      rw [Matrix.mul_vecMulVec, hQe]
    have a2 : Matrix.vecMulVec e e * Q = Matrix.vecMulVec e e := by
      rw [Matrix.vecMulVec_mul, heQ]
    have a3 : Matrix.vecMulVec e e * Matrix.vecMulVec e e = Matrix.vecMulVec e e := by
      rw [Matrix.vecMulVec_mul_vecMulVec, he, one_smul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, h2, a1, a2, a3]
    abel
  have f3 := trace_sq f1 f2
  have f4 : (Matrix.vecMulVec e e).trace = 1 := by
    rw [← he]
    simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]
  rw [Matrix.trace_sub, h3, f4, sub_self] at f3
  refine sub_eq_zero.1 ?_
  ext i j
  have a1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _)).1 f3.symm i (Finset.mem_univ i)
  have a2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_self_nonneg _)).1 a1 j (Finset.mem_univ j)
  exact mul_self_eq_zero.1 a2

lemma sphere_iff (u : E n) : u ∈ S n ↔ ∑ i, u i * u i = 1 := by
  rw [mem_S2_iff]
  have h := EuclideanSpace.norm_sq_eq u
  have h' : ∑ i, u i * u i = ‖u‖ ^ 2 := by
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [h']
  constructor
  · intro h1
    rw [h1, one_pow]
  · intro h1
    nlinarith [norm_nonneg u]

lemma inner_eq (u v : E n) : inner ℝ u v = dotProduct u.ofLp v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H1_R1_H1

open OMA.P_wp_osserman_conjecture_R2_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro n hn ho Q hc h1 h2 h3 h4
  let T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (E n →L[ℝ] E n) :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hTa : ∀ A x, (T A x).ofLp = A.mulVec x.ofLp := fun A x => by
    simp [T]
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  refine line_field_lift hn ho (fun u => T (Q u.ofLp)) ?_ ?_
  · refine hTc.comp_continuousOn (hc.comp (PiLp.continuous_ofLp 2 _).continuousOn ?_)
    intro u hu
    exact (sphere_iff u).1 hu
  · intro u hu
    have hu' := (sphere_iff u).1 hu
    obtain ⟨e, he, hQe, hQ⟩ := rank_one (h1 _ hu') (h2 _ hu') (h4 _ hu')
    refine ⟨WithLp.toLp 2 e, ?_, ?_, ?_⟩
    · rw [← mem_S2_iff, sphere_iff]
      exact he
    · rw [inner_eq]
      change dotProduct u.ofLp e = 0
      rw [← hQe, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h1 _ hu', h3 _ hu',
        zero_dotProduct]
    · intro x
      apply WithLp.ofLp_injective
      rw [hTa, inner_eq, hQ, Matrix.vecMulVec_mulVec]
      funext i
      simp [mul_comm]
