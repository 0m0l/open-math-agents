import OMAStatements.S_mo_209918
import Mathlib

/-!
# Proof for mo-209918: Uniform rank bound for analytic finite-rank operator families

Given an analytic family `W : ℂ → (H →L[ℂ] H)` of finite-rank operators on an open connected
set `U ⊆ ℂ`:
1. On `ℂ` (`BaireSpace`), each set `O_n = {z ∈ U | n < rank (W z)}` is open because a nonvanishing
   `(n + 1) × (n + 1)` Gram determinant `det (⟪W z₀ v_i, W z v_j⟫)` persists on a neighborhood.
2. Since `ℂ = ⋃ n, O_nᶜ`, Baire's theorem gives some `N` and nonempty open `V ⊆ U ∩ O_Nᶜ` on
   which `rank (W z) ≤ N`.
3. If some `z₂ ∈ U` had `rank (W z₂) > N`, the `(N + 1) × (N + 1)` Gram minor `det (⟪W z₂ v_i, W z v_j⟫)`
   would be analytic on `U`, vanish identically on `V`, hence vanish at `z₂` by the identity
   theorem, contradicting `det ≠ 0` at `z₂`.
-/

private lemma analyticAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun x => ∑ i ∈ s, f i x) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analyticAt_const]
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma analyticAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun x => ∏ i ∈ s, f i x) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analyticAt_const]
  | insert a s ha ih =>
    have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      funext x
      exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private noncomputable def gramMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (w v : Fin k → H) (T : H →L[ℂ] H) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => inner ℂ (w i) (T (v j))

private lemma gramDet_analyticAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (w v : Fin k → H) {W : ℂ → (H →L[ℂ] H)} {z : ℂ} (hW : AnalyticAt ℂ W z) :
    AnalyticAt ℂ (fun x => (gramMatrix k w v (W x)).det) z := by
  have heq : (fun x => (gramMatrix k w v (W x)).det) =
      fun x => ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin k, inner ℂ (w (σ j)) (W x (v j)) := by
    funext x
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [gramMatrix]
  rw [heq]
  refine analyticAt_finset_sum Finset.univ _ z fun σ _ => ?_
  refine analyticAt_const.mul (analyticAt_finset_prod Finset.univ _ z fun j _ => ?_)
  let L : (H →L[ℂ] H) →L[ℂ] ℂ :=
    (innerSL ℂ (w (σ j))).comp (ContinuousLinearMap.apply ℂ H (v j))
  exact (L.analyticAt (W z)).comp hW

private lemma gram_mulVec_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (w v : Fin k → H) (T : H →L[ℂ] H) (c : Fin k → ℂ) (i : Fin k) :
    (gramMatrix k w v T).mulVec c i = inner ℂ (w i) (∑ j : Fin k, c j • T (v j)) := by
  simp only [Matrix.mulVec, dotProduct, gramMatrix, inner_sum, inner_smul_right, mul_comm]

private lemma gram_det_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (v : Fin k → H) (T : H →L[ℂ] H)
    (hli : LinearIndependent ℂ (fun j => T (v j))) :
    (gramMatrix k (fun i => T (v i)) v T).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let u : H := ∑ j : Fin k, c j • T (v j)
  have hu_inner : inner ℂ u u = 0 := by
    have h1 : inner ℂ u u = ∑ i : Fin k, (starRingEnd ℂ) (c i) * inner ℂ (T (v i)) u := by
      conv_lhs => rw [show u = ∑ i : Fin k, c i • T (v i) from rfl, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left]
    rw [h1]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : inner ℂ (T (v i)) u = 0 := by
      rw [← gram_mulVec_eq k (fun i => T (v i)) v T c i]
      exact congrFun hmul i
    rw [hi, mul_zero]
  have hu_zero : u = 0 := inner_self_eq_zero.mp hu_inner
  exact hc_ne (funext (Fintype.linearIndependent_iff.mp hli c hu_zero))

private lemma gram_det_eq_zero_of_not_linInd {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (k : ℕ) (w v : Fin k → H) (T : H →L[ℂ] H)
    (hnot : ¬ LinearIndependent ℂ (fun j => T (v j))) :
    (gramMatrix k w v T).det = 0 := by
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨c, hsum, i₀, hi₀⟩ := hnot
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, fun hc => hi₀ (congrFun hc i₀), ?_⟩
  funext i
  rw [gram_mulVec_eq, hsum, inner_zero_right]
  rfl

private lemma finrank_ge_of_gram_det_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (k : ℕ) (w v : Fin k → H) (T : H →L[ℂ] H)
    [FiniteDimensional ℂ (LinearMap.range (T : H →ₗ[ℂ] H))]
    (hdet : (gramMatrix k w v T).det ≠ 0) :
    k ≤ Module.finrank ℂ (LinearMap.range (T : H →ₗ[ℂ] H)) := by
  have hli : LinearIndependent ℂ (fun j => T (v j)) := by
    by_contra hnot
    exact hdet (gram_det_eq_zero_of_not_linInd k w v T hnot)
  let b : Fin k → LinearMap.range (T : H →ₗ[ℂ] H) := fun j => ⟨T (v j), v j, rfl⟩
  have hli_range : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ∑ j : Fin k, c j • T (v j) = 0 := by
      have hval := congrArg Subtype.val hc
      simpa [b] using hval
    exact Fintype.linearIndependent_iff.mp hli c hsum
  simpa using hli_range.fintype_card_le_finrank

private lemma exists_linInd_preimage {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) [FiniteDimensional ℂ (LinearMap.range (T : H →ₗ[ℂ] H))]
    {k : ℕ} (hrank : k ≤ Module.finrank ℂ (LinearMap.range (T : H →ₗ[ℂ] H))) :
    ∃ v : Fin k → H, LinearIndependent ℂ (fun i => T (v i)) := by
  let B := Module.finBasis ℂ (LinearMap.range (T : H →ₗ[ℂ] H))
  let f : Fin k ↪ Fin (Module.finrank ℂ (LinearMap.range (T : H →ₗ[ℂ] H))) :=
    ⟨fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 hrank⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  let v : Fin k → H := fun i => Classical.choose (B (f i)).2
  have hv : ∀ i : Fin k, T (v i) = (B (f i)).1 := fun i => Classical.choose_spec (B (f i)).2
  refine ⟨v, ?_⟩
  have hliB : LinearIndependent ℂ (fun i => B (f i)) := B.linearIndependent.comp f f.injective
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsub : (∑ j : Fin k, c j • B (f j)) = 0 := by
    apply Subtype.ext
    simpa [hv] using hc
  exact Fintype.linearIndependent_iff.mp hliB c hsub

/-- Proof of `OMA.S_mo_209918.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_209918.main := by
  intro H _ _ _ U W hU_open hU_conn hW hfd
  by_cases hU_empty : U = ∅
  · refine ⟨0, fun z hz => ?_⟩
    subst hU_empty
    exact False.elim hz
  have hU_nonempty : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hU_empty
  let O : ℕ → Set ℂ := fun n =>
    {z | z ∈ U ∧ n < Module.finrank ℂ (LinearMap.range (W z : H →ₗ[ℂ] H))}
  have hO_open : ∀ n : ℕ, IsOpen (O n) := by
    intro n
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hrank⟩
    have : FiniteDimensional ℂ (LinearMap.range (W z : H →ₗ[ℂ] H)) := hfd z hzU
    obtain ⟨v, hli⟩ := exists_linInd_preimage (W z) hrank
    let w : Fin (n + 1) → H := fun i => W z (v i)
    have hdet_ne : (gramMatrix (n + 1) w v (W z)).det ≠ 0 :=
      gram_det_ne_zero (n + 1) v (W z) hli
    have hφ_an : AnalyticAt ℂ (fun x => (gramMatrix (n + 1) w v (W x)).det) z :=
      gramDet_analyticAt (n + 1) w v (hW z hzU)
    have hev : ∀ᶠ z' in nhds z, z' ∈ U ∧ (gramMatrix (n + 1) w v (W z')).det ≠ 0 :=
      Filter.Eventually.and (hU_open.mem_nhds hzU) (hφ_an.continuousAt.eventually_ne hdet_ne)
    filter_upwards [hev] with z' ⟨hz'U, hz'det⟩
    have : FiniteDimensional ℂ (LinearMap.range (W z' : H →ₗ[ℂ] H)) := hfd z' hz'U
    exact ⟨hz'U, finrank_ge_of_gram_det_ne_zero (n + 1) w v (W z') hz'det⟩
  let F : ℕ → Set ℂ := fun n => (O n)ᶜ
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n => (hO_open n).isClosed_compl
  have hF_cover : (⋃ n : ℕ, F n) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_univ, iff_true, F, O, Set.mem_ofPred_eq]
    by_cases hz : z ∈ U
    · exact ⟨Module.finrank ℂ (LinearMap.range (W z : H →ₗ[ℂ] H)), fun h => lt_irrefl _ h.2⟩
    · exact ⟨0, fun h => hz h.1⟩
  have hdense : Dense (⋃ n : ℕ, interior (F n)) :=
    dense_iUnion_interior_of_closed hF_closed hF_cover
  obtain ⟨z₁, hz₁U, hz₁_union⟩ := hdense.inter_open_nonempty U hU_open hU_nonempty
  rw [Set.mem_iUnion] at hz₁_union
  obtain ⟨N, hz₁_int⟩ := hz₁_union
  let V : Set ℂ := U ∩ interior (F N)
  have hV_open : IsOpen V := hU_open.inter isOpen_interior
  have hz₁V : z₁ ∈ V := ⟨hz₁U, hz₁_int⟩
  have hV_le : ∀ z ∈ V, Module.finrank ℂ (LinearMap.range (W z : H →ₗ[ℂ] H)) ≤ N := by
    intro z ⟨hzU, hz_int⟩
    have hzF : z ∈ F N := interior_subset hz_int
    by_contra hlt
    push Not at hlt
    exact hzF ⟨hzU, hlt⟩
  refine ⟨N, fun z₂ hz₂U => ?_⟩
  by_contra hgt
  push Not at hgt
  have : FiniteDimensional ℂ (LinearMap.range (W z₂ : H →ₗ[ℂ] H)) := hfd z₂ hz₂U
  obtain ⟨v₂, hli₂⟩ := exists_linInd_preimage (W z₂) hgt
  let w₂ : Fin (N + 1) → H := fun i => W z₂ (v₂ i)
  have hdet₂ : (gramMatrix (N + 1) w₂ v₂ (W z₂)).det ≠ 0 :=
    gram_det_ne_zero (N + 1) v₂ (W z₂) hli₂
  let φ : ℂ → ℂ := fun z => (gramMatrix (N + 1) w₂ v₂ (W z)).det
  have hφ_an : AnalyticOnNhd ℂ φ U := fun z hz =>
    gramDet_analyticAt (N + 1) w₂ v₂ (hW z hz)
  have hev_zero : φ =ᶠ[nhds z₁] 0 := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hz₁V, fun z hzV => ?_⟩
    have : FiniteDimensional ℂ (LinearMap.range (W z : H →ₗ[ℂ] H)) := hfd z hzV.1
    have hnot : ¬ LinearIndependent ℂ (fun j => W z (v₂ j)) := by
      intro hli_z
      have hge := finrank_ge_of_gram_det_ne_zero (N + 1) (fun i => W z (v₂ i)) v₂ (W z)
        (gram_det_ne_zero (N + 1) v₂ (W z) hli_z)
      have hle := hV_le z hzV
      omega
    exact gram_det_eq_zero_of_not_linInd (N + 1) w₂ v₂ (W z) hnot
  have hzero_on := hφ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn hz₁U hev_zero
  exact hdet₂ (hzero_on hz₂U)
