import OMAStatements.S_mo_476964
import Mathlib

namespace OMA_Helpers
open Filter Topology Metric
open scoped ZeroAtInfty

abbrev T (p : ℕ) [Fact p.Prime] := C₀(ℕ × ℕ, ℚ_[p])

variable {p : ℕ} [Fact p.Prime]

lemma norm_le' (x : T p) {C : ℝ} (hC : 0 ≤ C) (h : ∀ q, ‖x q‖ ≤ C) : ‖x‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 h

lemma coe_le (x : T p) (q : ℕ × ℕ) : ‖x q‖ ≤ ‖x‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact x.toBCF.norm_coe_le_norm q

lemma pow_le (n : ℕ) : ‖(p : ℚ_[p]) ^ n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (Padic.norm_p_lt_one).le

lemma mul_le' (n : ℕ) (a : ℚ_[p]) : ‖(p : ℚ_[p]) ^ n * a‖ ≤ ‖a‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le n)

noncomputable def fn (k : ℕ) (x : T p) : T p where
  toFun q := (p : ℚ_[p]) ^ (k * q.1) * x q
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    refine squeeze_zero_norm (fun q => mul_le' _ _) ?_
    simpa using x.zero_at_infty'.norm

noncomputable def res (k : ℕ) : T p →L[ℚ_[p]] T p :=
  LinearMap.mkContinuous
    { toFun := fn k
      map_add' := fun x y => by
        ext q
        exact mul_add _ _ _
      map_smul' := fun c x => by
        ext q
        exact mul_left_comm _ _ _ } 1 (fun x => by
        rw [one_mul]
        exact norm_le' _ (norm_nonneg _) (fun q => (mul_le' _ _).trans (coe_le x q)))

lemma res_apply (k : ℕ) (x : T p) (q : ℕ × ℕ) :
    res k x q = (p : ℚ_[p]) ^ (k * q.1) * x q := rfl

/-- functions vanishing off a finite set -/
noncomputable def fin (f : ℕ × ℕ → ℚ_[p]) (h : ∀ᶠ q in cofinite, f q = 0) : T p where
  toFun := f
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    exact tendsto_const_nhds.congr' (h.mono fun q hq => hq.symm)

lemma dense (k : ℕ) : DenseRange (res (p := p) k) := by
  classical
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  intro y
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  have h1 : ∀ᶠ q in cofinite, ‖y q‖ < ε / 2 := by
    have := y.zero_at_infty'.norm
    rw [cocompact_eq_cofinite, norm_zero] at this
    exact this.eventually (gt_mem_nhds (half_pos hε))
  refine ⟨fin (fun q => if ‖y q‖ < ε / 2 then 0 else ((p : ℚ_[p]) ^ (k * q.1))⁻¹ * y q)
    (h1.mono fun q hq => if_pos hq), ?_⟩
  rw [dist_eq_norm]
  refine (norm_le' _ (half_pos hε).le fun q => ?_).trans_lt (half_lt_self hε)
  change ‖y q - (p : ℚ_[p]) ^ (k * q.1) *
    (if ‖y q‖ < ε / 2 then 0 else ((p : ℚ_[p]) ^ (k * q.1))⁻¹ * y q)‖ ≤ ε / 2
  split_ifs with h
  · simpa using h.le
  · rw [mul_inv_cancel_left₀ (pow_ne_zero _ hp), sub_self, norm_zero]
    exact (half_pos hε).le

noncomputable def e (j : ℕ) : T p :=
  fin (fun q => if q = (0, j) then 1 else 0) (by
    refine (Set.finite_singleton ((0 : ℕ), j)).subset fun q hq => ?_
    by_contra h
    exact hq (if_neg h))

lemma e_apply (j : ℕ) (q : ℕ × ℕ) : e (p := p) j q = if q = (0, j) then 1 else 0 := rfl

lemma res_e (k j : ℕ) : res k (e (p := p) j) = e j := by
  ext q
  rw [res_apply, e_apply]
  split_ifs with h
  · simp [h]
  · simp

lemma not_compact (k : ℕ) : ¬ IsCompactOperator (res (p := p) k) := by
  intro h
  obtain ⟨K, hK, hs⟩ := h.image_closedBall_subset_compact 1
  have hm : ∀ j, e (p := p) j ∈ K := fun j => hs ⟨e j, by
    rw [mem_closedBall_zero_iff]
    refine norm_le' _ zero_le_one fun q => ?_
    rw [e_apply]
    split_ifs <;> simp, res_e k j⟩
  obtain ⟨a, -, φ, hφ, ht⟩ := hK.tendsto_subseq hm
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ht.cauchySeq 1 one_pos
  have h1 := hN (N + 1) (Nat.le_succ N)
  have hne : φ (N + 1) ≠ φ N := (hφ (Nat.lt_succ_self N)).ne'
  rw [dist_eq_norm] at h1
  have h2 := coe_le (e (p := p) (φ (N + 1)) - e (φ N)) (0, φ (N + 1))
  have h3 : (e (p := p) (φ (N + 1)) - e (φ N) : T p) (0, φ (N + 1)) = 1 := by
    rw [ZeroAtInftyContinuousMap.sub_apply, e_apply, e_apply]
    simp [hne]
  rw [h3, norm_one] at h2
  exact absurd h1 (not_lt.2 h2)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_476964.main := by
  intro p _
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨fun L _ => ⟨?_, ?_, ?_⟩, ?_, OMA_Helpers.res, ?_, ?_, OMA_Helpers.dense, ?_⟩
  · intro m n h z hz
    exact ⟨hz.1.trans (pow_le_pow_right₀ hp1.le h), hz.2⟩
  · ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.2
    · intro h
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖z.1‖ hp1
      exact ⟨n, hn.le, h⟩
  · rintro U hU ⟨C, hC⟩
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hp1
    exact ⟨n, fun z hz => ⟨(hC z hz).trans hn.le, hU hz⟩⟩
  · intro s hs
    have h0 : (((p : ℚ_[p]) ^ (s.sup id + 1))⁻¹, (0 : ℚ_[p])) ∈
        OMA.S_mo_476964.space ℚ_[p] := by
      change ‖(0 : ℚ_[p])‖ ≤ 1
      simp
    have h1 := hs h0
    simp only [Set.mem_iUnion] at h1
    obtain ⟨n, hn, h2, -⟩ := h1
    have h3 : n ≤ s.sup id := Finset.le_sup (f := id) hn
    change ‖((p : ℚ_[p]) ^ (s.sup id + 1))⁻¹‖ ≤ (p : ℝ) ^ n at h2
    rw [norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv] at h2
    exact absurd h2 (not_le.2 (pow_lt_pow_right₀ hp1 (by omega)))
  · intro k x i j
    rfl
  · intro k l x
    ext q
    rw [OMA_Helpers.res_apply, OMA_Helpers.res_apply, OMA_Helpers.res_apply,
      ← mul_assoc, ← pow_add, add_mul]
  · rintro k ⟨V, W, _, _, _, _, a, b, c, hb, h⟩
    apply OMA_Helpers.not_compact (p := p) k
    have h1 := (hb.comp_clm a).clm_comp c
    have h2 : (OMA_Helpers.res (p := p) k : OMA_Helpers.T p → OMA_Helpers.T p) =
      c ∘ (b ∘ a) := funext h
    rw [h2]
    exact h1
