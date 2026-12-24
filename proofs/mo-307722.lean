import OMAStatements.S_mo_307722
import Mathlib

-- Problem: mo-307722
-- Upstream: https://mathoverflow.net/questions/307722
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_307722
open scoped lp InnerProductSpace
open InnerProductSpace Filter Topology OMA.S_mo_307722
noncomputable section
abbrev H := ℓ²(ℕ, ℝ)
abbrev Op := H →L[ℝ] H
def e : HilbertBasis ℕ ℝ H := .ofRepr (LinearIsometryEquiv.refl ℝ H)
lemma en (n : ℕ) : ‖e n‖ = 1 := e.orthonormal.1 n
def w (n : ℕ) : ℝ := (1/2 : ℝ)^(n*n)
lemma wp (n : ℕ) : 0 < w n := by unfold w; positivity
def term (n : ℕ) : Op := w n • rankOne ℝ (e n) (e n)
def j : Op := ∑' n, term n
lemma st : Summable term := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  intro n
  simp only [term, norm_smul, norm_rankOne, en, mul_one, Real.norm_eq_abs, abs_of_pos (wp n)]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_self n)
lemma jc : IsCompactOperator j := by
  apply isCompactOperator_of_tendsto st.hasSum
  filter_upwards with s
  apply (compactOperator (RingHom.id ℝ) H H).sum_mem
  intro i _
  apply (compactOperator (RingHom.id ℝ) H H).smul_mem
  exact (isCompactOperator_of_locallyCompactSpace_rng
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (e i))).comp_clm (innerSL ℝ (e i))
def c (i : ℕ) (x : H) := ⟪e i, x⟫_ℝ
lemma cj (i : ℕ) (x : H) : c i (j x) = w i * c i x := by
  let L : Op →L[ℝ] ℝ := (innerSL ℝ (e i)).comp (ContinuousLinearMap.apply ℝ H x)
  change L (∑' n, term n) = _
  rw [L.map_tsum st, tsum_eq_single i]
  · simp [L, term, c, en]
  · intro k hk
    simp [L, term, orthonormal_iff_ite.mp e.orthonormal, Ne.symm hk]
lemma je (n : ℕ) : j (e n) = w n • e n := by
  change ContinuousLinearMap.apply ℝ H (e n) (∑' i, term i) = _
  rw [ContinuousLinearMap.map_tsum _ st, tsum_eq_single n]
  · simp [term, en]
  · intro k hk
    simp [term, orthonormal_iff_ite.mp e.orthonormal, hk]
lemma ji : Function.Injective j := by
  intro x y h
  apply e.repr.injective
  ext i
  rw [e.repr_apply_apply, e.repr_apply_apply]
  apply mul_left_cancel₀ (wp i).ne'
  change w i * c i x = w i * c i y
  rw [← cj, ← cj, h]
lemma jd : DenseRange j := by
  have h : Submodule.span ℝ (Set.range e) ≤ j.toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨(w i)⁻¹ • e i, by change j _ = _; rw [map_smul, je, inv_smul_smul₀ (wp i).ne']⟩
  intro x
  have hx : x ∈ (Submodule.span ℝ (Set.range e)).topologicalClosure := by rw [e.dense_span]; trivial
  exact closure_mono (show (↑(Submodule.span ℝ (Set.range e)) : Set H) ⊆ Set.range j from h) hx


def q (n : ℕ) := (1/2 : ℝ)^n
lemma gap {a b n : ℕ} (h : a < b) (hn : n ≤ b) : w b ≤ q n * w a := by
  unfold w q
  rw [← pow_add]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  nlinarith
lemma small {a b n : ℕ} (h : a < b) (hn : n ≤ b) {x y : ℝ}
    (he : w a * x = w b * y) : x^2 ≤ q n ^ 2 * y^2 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (wp a))
  rw [← mul_pow, he, mul_pow, ← mul_assoc, ← mul_pow (w a)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [mul_comm (w a)]
  exact pow_le_pow_left₀ (wp b).le (gap h hn) _
lemma ps (x : H) : HasSum (fun i => (c i x)^2) (‖x‖^2) := by
  simpa only [c, real_inner_comm x, pow_two, real_inner_self_eq_norm_sq, sq] using
    e.hasSum_inner_mul_inner x x
abbrev G := RelativeGroup j
def d (g : G) (n : ℕ) := c n (g.val.1 (e n))
-- Parseval bounds the two sides of column n using B and the adjoint of its inverse.
lemma estimate (g : G) (C : Op) (hc : ∀ x, g.val.2 (C x) = x) (n : ℕ) :
    1 ≤ q n ^ 2 * (‖g.val.2‖^2 + ‖C‖^2) + d g n ^ 2 := by
  let A := g.val.1
  let B := g.val.2
  let x := A (e n)
  let y := B (e n)
  let z := ContinuousLinearMap.adjoint C (e n)
  have hn (t : H) : ‖A t‖ = ‖t‖ := by
    simpa [A, dist_zero_right] using g.property.1.dist_eq t 0
  let U : H →ₗᵢ[ℝ] H := ⟨A.toLinearMap, hn⟩
  have comm (t : H) : A (j t) = j (B t) :=
    DFunLike.congr_fun g.property.2.2.2 t
  have bound (i : ℕ) : c i x ^ 2 ≤ q n ^ 2 * (c i y ^ 2 + c i z ^ 2) +
      (if i = n then d g n ^ 2 else 0) := by
    rw [mul_add]
    rcases lt_trichotomy i n with h|h|h
    · have eq : w i * c i x = w n * c i z := by
        have h1 : A (j (C (e i))) = w i • e i := by rw [comm, hc, je]
        have h2 : ⟪A (j (C (e i))), A (e n)⟫_ℝ = ⟪j (C (e i)), e n⟫_ℝ :=
          U.inner_map_map _ _
        rw [h1, real_inner_smul_left, real_inner_comm (e n) (j _)] at h2
        unfold c z x
        rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm (e n) (C _), h2]
        exact cj n _
      rw [if_neg h.ne]
      exact (small h le_rfl eq).trans (by simp only [add_zero]; exact le_add_of_nonneg_left (by positivity))
    · subst i
      rw [if_pos rfl]
      exact le_add_of_nonneg_left (by positivity)
    · have eq : w n * c i x = w i * c i y := by
        rw [← cj]
        unfold y
        rw [← comm, je, map_smul]
        exact (real_inner_smul_right _ _ _).symm
      rw [if_neg h.ne']
      exact (small h h.le eq).trans (by simp only [add_zero]; exact le_add_of_nonneg_right (by positivity))
  have hs := hasSum_le bound (ps x) (((ps y).add (ps z) |>.mul_left (q n ^ 2)).add
    (hasSum_ite_eq n (d g n ^ 2)))
  have hy : ‖y‖ ≤ ‖B‖ := by simpa [en, y] using B.le_opNorm (e n)
  have hz : ‖z‖ ≤ ‖C‖ := by simpa [en, z] using (ContinuousLinearMap.adjoint C).le_opNorm (e n)
  rw [show ‖x‖ = 1 from (hn _).trans (en _), one_pow] at hs
  exact hs.trans (by unfold B at hy; gcongr)


lemma away (g : G) : ∀ᶠ n in atTop, 1/4 < d g n ^ 2 := by
  let B := g.val.2
  let E : H ≃L[ℝ] H := ContinuousLinearEquiv.ofBijective B
    (LinearMap.ker_eq_bot.mpr g.property.2.2.1.1)
    (LinearMap.range_eq_top.mpr g.property.2.2.1.2)
  let C := E.symm.toContinuousLinearMap
  have ht : Tendsto q atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl := (ht.pow 2).mul_const (‖g.val.2‖^2 + ‖C‖^2)
  filter_upwards [hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ)^2 * (‖g.val.2‖^2 + ‖C‖^2) < 1/2))] with n hn
  change q n ^ 2 * _ < _ at hn
  linarith [estimate g C (fun t => E.apply_symm_apply t) n]
-- Eventual positivity is unchanged by small perturbations in operator norm.
def P (g : G) := ∀ᶠ n in atTop, 0 < d g n
lemma loc : IsLocallyConstant P := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have ht : Continuous (fun h : G => h.val.1) := continuous_subtype_val.fst
  filter_upwards [ht.continuousAt.eventually (Metric.ball_mem_nhds g.val.1 (by norm_num : (0:ℝ) < 1/2))] with h hh
  change dist h.val.1 g.val.1 < 1/2 at hh
  rw [dist_eq_norm] at hh
  apply propext
  apply eventually_congr
  filter_upwards [away g] with n hn
  have hd : |d h n - d g n| < 1/2 := by
    unfold d c
    rw [← inner_sub_right, ← sub_apply]
    apply lt_of_le_of_lt (abs_real_inner_le_norm _ _)
    rw [en, one_mul]
    exact ((h.val.1 - g.val.1).le_opNorm _).trans_lt (by rw [en, mul_one]; exact hh)
  obtain ⟨hl,hu⟩ := abs_lt.mp hd
  constructor <;> intro ha <;> by_contra! hb <;> nlinarith
def pos : G := ⟨(ContinuousLinearMap.id ℝ H, ContinuousLinearMap.id ℝ H),
  isometry_id, Function.surjective_id, Function.bijective_id, rfl⟩
def neg : G := ⟨(-ContinuousLinearMap.id ℝ H, -ContinuousLinearMap.id ℝ H),
  isometry_neg, neg_surjective, neg_bijective, by ext x; simp⟩
lemma sep : TopologicalSpace.SeparableSpace H := by
  apply TopologicalSpace.isSeparable_univ_iff.mp
  have hs := ((Set.countable_range e).isSeparable.span (R := ℝ)).closure
  change TopologicalSpace.IsSeparable (↑(Submodule.span ℝ (Set.range e)).topologicalClosure : Set H) at hs
  rwa [e.dense_span, Submodule.top_coe] at hs
lemma bad : ¬ PathConnectedSpace G := by
  intro h
  have hp : P pos := by
    filter_upwards with n
    simp [d, c, pos, en]
  have hm := (loc.apply_eq_of_preconnectedSpace pos neg) ▸ hp
  obtain ⟨n,hn⟩ := (show P neg from hm).exists
  simp [d, c, neg, en] at hn
  norm_num at hn
end
end OMA.Aux_mo_307722

open OMA.Aux_mo_307722 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307722.main) := by
  intro h
  let := sep
  apply bad
  apply h H H _ j ji jd jc
  intro hf
  have := e.orthonormal.linearIndependent.finite
  exact not_finite ℕ

