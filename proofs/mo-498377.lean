import OMAStatements.S_mo_498377

open OMA.S_mo_498377
open scoped ZeroAtInfty Cardinal

namespace OMA.P_mo_498377

section Basics

variable {𝕜 : Type} [RCLike 𝕜]

noncomputable def mkCNull (f : ℕ → 𝕜) (hf : Filter.Tendsto f Filter.cofinite (nhds 0)) :
    CNull 𝕜 where
  toContinuousMap := ⟨f, continuous_of_discreteTopology⟩
  zero_at_infty' := by rwa [Filter.cocompact_eq_cofinite]

@[simp]
lemma mkCNull_apply (f : ℕ → 𝕜) (hf : Filter.Tendsto f Filter.cofinite (nhds 0)) (n : ℕ) :
    mkCNull f hf n = f n := rfl

lemma tendsto_cofinite_of_cnull (x : CNull 𝕜) :
    Filter.Tendsto (fun n => x n) Filter.cofinite (nhds 0) := by
  have h := x.zero_at_infty'
  rwa [Filter.cocompact_eq_cofinite] at h

lemma norm_apply_le (x : CNull 𝕜) (n : ℕ) : ‖x n‖ ≤ ‖x‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact x.toBCF.norm_coe_le_norm n

lemma norm_le_iff {x : CNull 𝕜} {C : ℝ} (hC : 0 ≤ C) : ‖x‖ ≤ C ↔ ∀ n, ‖x n‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hC]
  rfl

lemma tendsto_cofinite_of_norm_le {f : ℕ → 𝕜} {g : ℕ → 𝕜} {C : ℝ}
    (hg : Filter.Tendsto g Filter.cofinite (nhds 0))
    (hfg : ∀ n, ‖f n‖ ≤ C * ‖g n‖) :
    Filter.Tendsto f Filter.cofinite (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hg ⊢
  refine squeeze_zero (fun n => norm_nonneg (f n)) hfg ?_
  simpa using hg.const_mul C

noncomputable def basisVec (n : ℕ) : CNull 𝕜 :=
  mkCNull (fun m => if m = n then (1 : 𝕜) else 0) <| by
    refine tendsto_const_nhds.congr' ?_
    have hev : ∀ᶠ m in Filter.cofinite, m ≠ n :=
      Filter.eventually_cofinite.2 (by simpa using Set.finite_singleton n)
    filter_upwards [hev] with m hm
    simp [hm]

@[simp]
lemma basisVec_apply (n m : ℕ) :
    (basisVec n : CNull 𝕜) m = if m = n then (1 : 𝕜) else 0 := rfl

lemma norm_basisVec_le (n : ℕ) : ‖(basisVec n : CNull 𝕜)‖ ≤ 1 := by
  rw [norm_le_iff zero_le_one]
  intro m
  simp only [basisVec_apply]
  split_ifs <;> simp

lemma finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → CNull 𝕜) (m : ℕ) :
    (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

lemma tendsto_trunc (x : CNull 𝕜) :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, x n • (basisVec n : CNull 𝕜))
      Filter.atTop (nhds x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hx : Filter.Tendsto (fun n => x n) Filter.atTop (nhds 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact tendsto_cofinite_of_cnull x
  rcases Metric.tendsto_atTop.1 hx (ε / 2) (half_pos hε) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm]
  have hle : ‖(∑ n ∈ Finset.range N, x n • (basisVec n : CNull 𝕜)) - x‖ ≤ ε / 2 := by
    rw [norm_le_iff (le_of_lt (half_pos hε))]
    intro m
    rw [ZeroAtInftyContinuousMap.sub_apply, finset_sum_apply]
    simp only [ZeroAtInftyContinuousMap.smul_apply, basisVec_apply, smul_eq_mul]
    by_cases hm : m < N
    · have hsum : (∑ n ∈ Finset.range N, x n * if m = n then (1 : 𝕜) else 0) = x m := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro n _ hnm
          simp [Ne.symm hnm]
        · intro hm'
          exact absurd (Finset.mem_range.2 hm) hm'
      rw [hsum, sub_self, norm_zero]
      exact le_of_lt (half_pos hε)
    · have hsum : (∑ n ∈ Finset.range N, x n * if m = n then (1 : 𝕜) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        have hmn : m ≠ n := by
          have hn' : n < N := Finset.mem_range.1 hn
          omega
        simp [hmn]
      rw [hsum, zero_sub, norm_neg]
      have hm' : N₀ ≤ m := le_trans hN (Nat.le_of_not_lt hm)
      have hdist := hN₀ m hm'
      rw [dist_zero_right] at hdist
      exact le_of_lt hdist
  linarith

lemma clm_ext_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f g : Seq 𝕜 →L[𝕜] E}
    (h1 : ∀ n : ℕ, f (basisVec n, 0) = g (basisVec n, 0))
    (h2 : ∀ n : ℕ, f (0, basisVec n) = g (0, basisVec n)) :
    f = g := by
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  let s : ℕ → Seq 𝕜 := fun N =>
    (∑ n ∈ Finset.range N, x n • (basisVec n : CNull 𝕜),
     ∑ n ∈ Finset.range N, y n • (basisVec n : CNull 𝕜))
  have hs : Filter.Tendsto s Filter.atTop (nhds (x, y)) :=
    (tendsto_trunc x).prodMk_nhds (tendsto_trunc y)
  have hfg : ∀ N, f (s N) = g (s N) := by
    intro N
    have hsplit : s N = (∑ n ∈ Finset.range N, x n • ((basisVec n : CNull 𝕜), (0 : CNull 𝕜))) +
        (∑ n ∈ Finset.range N, y n • ((0 : CNull 𝕜), (basisVec n : CNull 𝕜))) := by
      ext m <;> simp [s, Prod.fst_sum, Prod.snd_sum]
    rw [hsplit, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_smul, map_smul, h1 n]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_smul, map_smul, h2 n]
  have hf : Filter.Tendsto (fun N => f (s N)) Filter.atTop (nhds (f (x, y))) :=
    (f.continuous.tendsto _).comp hs
  have hg : Filter.Tendsto (fun N => g (s N)) Filter.atTop (nhds (g (x, y))) :=
    (g.continuous.tendsto _).comp hs
  exact tendsto_nhds_unique (hf.congr hfg) hg

end Basics

section UpperBound

variable (𝕜 : Type) [RCLike 𝕜]

lemma mk_rclike_le_continuum : Cardinal.mk 𝕜 ≤ 𝔠 := by
  have hinj : Function.Injective (fun z : 𝕜 => (RCLike.re z, RCLike.im z)) := by
    intro a b hab
    have hre : RCLike.re a = RCLike.re b := congrArg Prod.fst hab
    have him : RCLike.im a = RCLike.im b := congrArg Prod.snd hab
    rw [← RCLike.re_add_im a, ← RCLike.re_add_im b, hre, him]
  calc
    Cardinal.mk 𝕜 ≤ Cardinal.mk (ℝ × ℝ) := Cardinal.mk_le_of_injective hinj
    _ = 𝔠 * 𝔠 := by simp [Cardinal.mk_prod, Cardinal.mk_real]
    _ = 𝔠 := Cardinal.continuum_mul_self

lemma mk_cnull_le_continuum : Cardinal.mk (CNull 𝕜) ≤ 𝔠 := by
  have hinj : Function.Injective (fun x : CNull 𝕜 => (x : ℕ → 𝕜)) := DFunLike.coe_injective
  calc
    Cardinal.mk (CNull 𝕜) ≤ Cardinal.mk (ℕ → 𝕜) := Cardinal.mk_le_of_injective hinj
    _ = (Cardinal.mk 𝕜) ^ ℵ₀ := by simp [Cardinal.mk_arrow, Cardinal.mk_nat]
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right (mk_rclike_le_continuum 𝕜)
    _ = 𝔠 := Cardinal.continuum_power_aleph0

lemma mk_seq_le_continuum : Cardinal.mk (Seq 𝕜) ≤ 𝔠 := by
  calc
    Cardinal.mk (Seq 𝕜) = Cardinal.mk (CNull 𝕜) * Cardinal.mk (CNull 𝕜) := by
      simp [S_mo_498377.Seq, Cardinal.mk_prod]
    _ ≤ 𝔠 * 𝔠 := mul_le_mul' (mk_cnull_le_continuum 𝕜) (mk_cnull_le_continuum 𝕜)
    _ = 𝔠 := Cardinal.continuum_mul_self

lemma mk_clm_le_continuum {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : Cardinal.mk E ≤ 𝔠) : Cardinal.mk (Seq 𝕜 →L[𝕜] E) ≤ 𝔠 := by
  have hinj : Function.Injective
      (fun f : Seq 𝕜 →L[𝕜] E => (fun n : ℕ => f (basisVec n, 0), fun n : ℕ => f (0, basisVec n))) := by
    intro f g hfg
    exact clm_ext_basis (fun n => congrFun (congrArg Prod.fst hfg) n)
      (fun n => congrFun (congrArg Prod.snd hfg) n)
  calc
    Cardinal.mk (Seq 𝕜 →L[𝕜] E)
        ≤ Cardinal.mk ((ℕ → E) × (ℕ → E)) := Cardinal.mk_le_of_injective hinj
    _ = (Cardinal.mk E ^ ℵ₀) * (Cardinal.mk E ^ ℵ₀) := by
      simp [Cardinal.mk_prod, Cardinal.mk_arrow, Cardinal.mk_nat]
    _ ≤ (𝔠 ^ ℵ₀) * (𝔠 ^ ℵ₀) :=
      mul_le_mul' (Cardinal.power_le_power_right hE) (Cardinal.power_le_power_right hE)
    _ = 𝔠 := by rw [Cardinal.continuum_power_aleph0, Cardinal.continuum_mul_self]

lemma mk_orbits_le_continuum : Cardinal.mk (Orbits 𝕜) ≤ 𝔠 := by
  have hOp : Cardinal.mk (Operators 𝕜) ≤ 𝔠 :=
    mk_clm_le_continuum 𝕜 (mk_seq_le_continuum 𝕜)
  have hHom : Cardinal.mk (Seq 𝕜 →L[𝕜] Operators 𝕜) ≤ 𝔠 :=
    mk_clm_le_continuum 𝕜 hOp
  calc
    Cardinal.mk (Orbits 𝕜) ≤ Cardinal.mk (Embedding 𝕜) := Cardinal.mk_quotient_le
    _ ≤ Cardinal.mk (Seq 𝕜 →L[𝕜] Operators 𝕜) := Cardinal.mk_subtype_le _
    _ ≤ 𝔠 := hHom

end UpperBound

section Phillips

variable {𝕜 : Type} [RCLike 𝕜]

noncomputable def indBCF (A : Set ℕ) : BoundedContinuousFunction ℕ 𝕜 :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => by classical exact if n ∈ A then (1 : 𝕜) else 0) 1
    (fun n => by classical split_ifs <;> simp)

lemma indBCF_apply_mem {A : Set ℕ} {n : ℕ} (h : n ∈ A) :
    (indBCF A : BoundedContinuousFunction ℕ 𝕜) n = 1 := by
  classical
  simp [indBCF, h]

lemma indBCF_apply_not_mem {A : Set ℕ} {n : ℕ} (h : n ∉ A) :
    (indBCF A : BoundedContinuousFunction ℕ 𝕜) n = 0 := by
  classical
  simp [indBCF, h]

noncomputable def indCNull (A : Set ℕ) (hA : A.Finite) : CNull 𝕜 :=
  mkCNull (fun n => by classical exact if n ∈ A then (1 : 𝕜) else 0) <| by
    classical
    refine tendsto_const_nhds.congr' ?_
    have hev : ∀ᶠ n in Filter.cofinite, n ∉ A := Filter.eventually_cofinite.2 (by simpa using hA)
    filter_upwards [hev] with n hn
    simp [hn]

lemma indCNull_apply_mem {A : Set ℕ} (hA : A.Finite) {n : ℕ} (h : n ∈ A) :
    (indCNull A hA : CNull 𝕜) n = 1 := by
  classical
  simp [indCNull, h]

lemma indCNull_apply_not_mem {A : Set ℕ} (hA : A.Finite) {n : ℕ} (h : n ∉ A) :
    (indCNull A hA : CNull 𝕜) n = 0 := by
  classical
  simp [indCNull, h]

lemma toBCF_indCNull (A : Set ℕ) (hA : A.Finite) :
    (indCNull A hA : CNull 𝕜).toBCF = indBCF A := by
  ext n
  rfl

lemma indBCF_sub_of_subset {A B : Set ℕ} (hAB : A ⊆ B) :
    (indBCF B : BoundedContinuousFunction ℕ 𝕜) - indBCF A = indBCF (B \ A) := by
  classical
  ext n
  simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply]
  by_cases hB : n ∈ B
  · by_cases hA : n ∈ A
    · have hBA : n ∉ B \ A := fun h => h.2 hA
      rw [indBCF_apply_mem hB, indBCF_apply_mem hA, indBCF_apply_not_mem hBA, sub_self]
    · have hBA : n ∈ B \ A := ⟨hB, hA⟩
      rw [indBCF_apply_mem hB, indBCF_apply_not_mem hA, indBCF_apply_mem hBA, sub_zero]
  · have hA : n ∉ A := fun h => hB (hAB h)
    have hBA : n ∉ B \ A := fun h => hB h.1
    rw [indBCF_apply_not_mem hB, indBCF_apply_not_mem hA, indBCF_apply_not_mem hBA, sub_zero]

def prefList (σ : ℕ → Bool) (m : ℕ) : List Bool :=
  List.ofFn (fun i : Fin m => σ i)

lemma prefList_length (σ : ℕ → Bool) (m : ℕ) : (prefList σ m).length = m := by
  simp [prefList]

def adFam (σ : ℕ → Bool) : Set ℕ :=
  Set.range (fun m : ℕ => Encodable.encode (prefList σ m))

lemma adFam_infinite (σ : ℕ → Bool) : (adFam σ).Infinite := by
  refine Set.infinite_range_of_injective ?_
  intro m₁ m₂ h
  have hp : prefList σ m₁ = prefList σ m₂ := Encodable.encode_injective h
  have hl := congrArg List.length hp
  simpa [prefList_length] using hl

lemma adFam_inter_finite {σ τ : ℕ → Bool} (h : σ ≠ τ) : (adFam σ ∩ adFam τ).Finite := by
  have hex : ∃ k : ℕ, σ k ≠ τ k := by
    by_contra hne
    push Not at hne
    exact h (funext hne)
  rcases hex with ⟨k, hk⟩
  refine ((Set.finite_le_nat k).image (fun m : ℕ => Encodable.encode (prefList σ m))).subset ?_
  intro x hx
  rcases hx.1 with ⟨m₁, rfl⟩
  rcases hx.2 with ⟨m₂, hm₂⟩
  have hp : prefList σ m₁ = prefList τ m₂ := Encodable.encode_injective hm₂.symm
  have hm : m₁ = m₂ := by
    have hl := congrArg List.length hp
    simpa [prefList_length] using hl
  subst hm
  refine ⟨m₁, ?_, rfl⟩
  by_contra hlt
  have hkm : k < m₁ := Nat.lt_of_not_ge hlt
  have hget : (prefList σ m₁)[k]'(by simpa [prefList_length] using hkm) =
      (prefList τ m₁)[k]'(by simpa [prefList_length] using hkm) := by
    simp [hp]
  simp [prefList] at hget
  exact hk hget

lemma bcf_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → (BoundedContinuousFunction ℕ 𝕜)) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

lemma phillips_sum_bound
    (Q : (BoundedContinuousFunction ℕ 𝕜) →L[𝕜] CNull 𝕜)
    (hQ : ∀ w : CNull 𝕜, Q w.toBCF = w)
    (n : ℕ) (F : Finset (ℕ → Bool)) :
    ∑ σ ∈ F, ‖Q (indBCF (adFam σ \ {n})) n‖ ≤ ‖Q‖ := by
  classical
  let e : Fin F.card ≃ { σ // σ ∈ F } := (F.equivFin).symm
  let s : Fin F.card → (ℕ → Bool) := fun i => (e i).1
  let C : Fin F.card → Set ℕ := fun i =>
    (adFam (s i) \ {n}) \ ⋃ (j : Fin F.card) (_ : j < i), adFam (s j)
  have hC_sub : ∀ i, C i ⊆ adFam (s i) \ {n} := fun i => Set.diff_subset
  have hC_disj : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (Set.mem_iUnion₂.2 ⟨i, hlt, hxi.1.1⟩)
    · exact hxi.2 (Set.mem_iUnion₂.2 ⟨j, hgt, hxj.1.1⟩)
  have hC_fin : ∀ i, ((adFam (s i) \ {n}) \ C i).Finite := by
    intro i
    have hsub : (adFam (s i) \ {n}) \ C i ⊆
        ⋃ (j : Fin F.card) (_ : j < i), (adFam (s i) ∩ adFam (s j)) := by
      intro x hx
      have hmem : x ∈ ⋃ (j : Fin F.card) (_ : j < i), adFam (s j) := by
        by_contra hnot
        exact hx.2 ⟨hx.1, hnot⟩
      rcases Set.mem_iUnion₂.1 hmem with ⟨j, hji, hxj⟩
      exact Set.mem_iUnion₂.2 ⟨j, hji, hx.1.1, hxj⟩
    refine (Set.finite_iUnion fun j => Set.finite_iUnion fun hji => ?_).subset hsub
    have hne : s i ≠ s j := by
      intro heq
      have : e i = e j := Subtype.ext heq
      exact ne_of_gt hji (e.injective this)
    exact adFam_inter_finite hne
  have hQ_eq : ∀ i, Q (indBCF (C i)) n = Q (indBCF (adFam (s i) \ {n})) n := by
    intro i
    have hdiff : (indBCF (adFam (s i) \ {n}) : BoundedContinuousFunction ℕ 𝕜) - indBCF (C i) =
        (indCNull ((adFam (s i) \ {n}) \ C i) (hC_fin i)).toBCF := by
      rw [indBCF_sub_of_subset (hC_sub i), toBCF_indCNull]
    have hval : Q (indBCF (adFam (s i) \ {n})) n - Q (indBCF (C i)) n = 0 := by
      rw [← ZeroAtInftyContinuousMap.sub_apply, ← map_sub, hdiff, hQ]
      have hn : n ∉ (adFam (s i) \ {n}) \ C i := fun h => h.1.2 rfl
      exact indCNull_apply_not_mem (hC_fin i) hn
    exact (sub_eq_zero.1 hval).symm
  let v : Fin F.card → 𝕜 := fun i => Q (indBCF (adFam (s i) \ {n})) n
  let ε : Fin F.card → 𝕜 := fun i =>
    if v i = 0 then 0 else ((‖v i‖ : ℝ) : 𝕜) / v i
  have hε_norm : ∀ i, ‖ε i‖ ≤ 1 := by
    intro i
    simp only [ε]
    split_ifs with hv
    · simp
    · rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 hv)]
  have hε_mul : ∀ i, ε i * v i = ((‖v i‖ : ℝ) : 𝕜) := by
    intro i
    simp only [ε]
    split_ifs with hv
    · simp [hv]
    · exact div_mul_cancel₀ _ hv
  let g : BoundedContinuousFunction ℕ 𝕜 := ∑ i : Fin F.card, ε i • indBCF (C i)
  have hg_norm : ‖g‖ ≤ 1 := by
    rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro m
    rw [bcf_finset_sum_apply]
    by_cases hex : ∃ i : Fin F.card, m ∈ C i
    · rcases hex with ⟨i₀, hi₀⟩
      have hsum : (∑ i : Fin F.card, (ε i • indBCF (C i)) m) = ε i₀ := by
        rw [Finset.sum_eq_single i₀]
        · change ε i₀ * (indBCF (C i₀) m) = ε i₀
          rw [indBCF_apply_mem hi₀, mul_one]
        · intro i _ hi
          have hnot : m ∉ C i := Set.disjoint_left.1 (hC_disj hi.symm) hi₀
          change ε i * (indBCF (C i) m) = 0
          rw [indBCF_apply_not_mem hnot, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i₀) h
      rw [hsum]
      exact hε_norm i₀
    · push Not at hex
      have hsum : (∑ i : Fin F.card, (ε i • indBCF (𝕜 := 𝕜) (C i)) m) = (0 : 𝕜) := by
        apply Finset.sum_eq_zero
        intro i _
        change ε i * (indBCF (𝕜 := 𝕜) (C i) m) = 0
        rw [indBCF_apply_not_mem (hex i), mul_zero]
      rw [hsum, norm_zero]
      exact zero_le_one
  have hQg : Q g n = ((∑ i : Fin F.card, ‖v i‖ : ℝ) : 𝕜) := by
    simp only [g, map_sum, finset_sum_apply, map_smul, ZeroAtInftyContinuousMap.smul_apply,
      smul_eq_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQ_eq i]
    exact hε_mul i
  have hsum_le : ∑ i : Fin F.card, ‖v i‖ ≤ ‖Q‖ := by
    have hnn : 0 ≤ ∑ i : Fin F.card, ‖v i‖ :=
      Finset.sum_nonneg fun i _ => norm_nonneg (v i)
    calc
      ∑ i : Fin F.card, ‖v i‖ = ‖((∑ i : Fin F.card, ‖v i‖ : ℝ) : 𝕜)‖ := by
        rw [RCLike.norm_ofReal, abs_of_nonneg hnn]
      _ = ‖Q g n‖ := by rw [hQg]
      _ ≤ ‖Q g‖ := norm_apply_le (Q g) n
      _ ≤ ‖Q‖ * ‖g‖ := Q.le_opNorm g
      _ ≤ ‖Q‖ * 1 := mul_le_mul_of_nonneg_left hg_norm (norm_nonneg Q)
      _ = ‖Q‖ := mul_one _
  have hsum_eq : ∑ i : Fin F.card, ‖v i‖ = ∑ σ ∈ F, ‖Q (indBCF (adFam σ \ {n})) n‖ := by
    rw [← Finset.sum_attach F (fun σ => ‖Q (indBCF (adFam σ \ {n})) n‖)]
    exact Fintype.sum_equiv e (fun i => ‖v i‖)
      (fun x => ‖Q (indBCF (adFam x.1 \ {n})) n‖) (fun _ => rfl)
  rwa [← hsum_eq]

lemma no_projection_bcf_to_cnull
    (Q : (BoundedContinuousFunction ℕ 𝕜) →L[𝕜] CNull 𝕜)
    (hQ : ∀ w : CNull 𝕜, Q w.toBCF = w) : False := by
  let Bad : ℕ → ℕ → Set (ℕ → Bool) := fun n m =>
    { σ | 1 / ((m : ℝ) + 1) ≤ ‖Q (indBCF (adFam σ \ {n})) n‖ }
  have hBad_fin : ∀ n m, (Bad n m).Finite := by
    intro n m
    by_contra hinf
    have hinf' : (Bad n m).Infinite := hinf
    let K : ℕ := Nat.floor (‖Q‖ * ((m : ℝ) + 1)) + 1
    rcases hinf'.exists_subset_card_eq K with ⟨F, hFsub, hFcard⟩
    have hbound := phillips_sum_bound Q hQ n F
    have hlow : (K : ℝ) * (1 / ((m : ℝ) + 1)) ≤ ∑ σ ∈ F, ‖Q (indBCF (adFam σ \ {n})) n‖ := by
      calc
        (K : ℝ) * (1 / ((m : ℝ) + 1))
            = ∑ _σ ∈ F, (1 / ((m : ℝ) + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul, hFcard]
        _ ≤ ∑ σ ∈ F, ‖Q (indBCF (adFam σ \ {n})) n‖ :=
              Finset.sum_le_sum fun σ hσ => hFsub hσ
    have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hKgt : ‖Q‖ * ((m : ℝ) + 1) < (K : ℝ) := by
      simp only [K, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hgt : ‖Q‖ < (K : ℝ) * (1 / ((m : ℝ) + 1)) := by
      rw [mul_one_div, lt_div_iff₀ hmpos]
      exact hKgt
    linarith
  have hU_cnt : (⋃ n : ℕ, ⋃ m : ℕ, Bad n m).Countable :=
    Set.countable_iUnion fun n => Set.countable_iUnion fun m => (hBad_fin n m).countable
  have hnot_univ : (⋃ n : ℕ, ⋃ m : ℕ, Bad n m) ≠ Set.univ := by
    intro huniv
    have hcnt_univ : (Set.univ : Set (ℕ → Bool)).Countable := huniv ▸ hU_cnt
    have hle : Cardinal.mk (ℕ → Bool) ≤ ℵ₀ := by
      rw [← Cardinal.mk_univ]
      exact Cardinal.le_aleph0_iff_set_countable.2 hcnt_univ
    have heq : Cardinal.mk (ℕ → Bool) = 𝔠 := by
      simp [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0]
    rw [heq] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Bool, σ ∉ ⋃ n : ℕ, ⋃ m : ℕ, Bad n m := by
    by_contra h
    push Not at h
    exact hnot_univ (Set.eq_univ_iff_forall.2 h)
  have hv_zero : ∀ n : ℕ, Q (indBCF (adFam σ \ {n})) n = 0 := by
    intro n
    rw [← norm_eq_zero]
    apply le_antisymm _ (norm_nonneg _)
    by_contra hpos
    push Not at hpos
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    have hmem : σ ∈ Bad n m := le_of_lt hm
    exact hσ (Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨m, hmem⟩⟩)
  have hQ_fix : ∀ n : ℕ, Q (indBCF (adFam σ)) n = (indBCF (adFam σ) : BoundedContinuousFunction ℕ 𝕜) n := by
    intro n
    have hsub : adFam σ \ {n} ⊆ adFam σ := Set.diff_subset
    have hfin : (adFam σ \ (adFam σ \ {n})).Finite :=
      (Set.finite_singleton n).subset fun x hx => by
        by_contra hne
        exact hx.2 ⟨hx.1, hne⟩
    have hdiff : (indBCF (adFam σ) : BoundedContinuousFunction ℕ 𝕜) - indBCF (adFam σ \ {n}) =
        (indCNull (adFam σ \ (adFam σ \ {n})) hfin).toBCF := by
      rw [indBCF_sub_of_subset hsub, toBCF_indCNull]
    have hval : Q (indBCF (adFam σ)) n - Q (indBCF (adFam σ \ {n})) n =
        (indCNull (adFam σ \ (adFam σ \ {n})) hfin) n := by
      rw [← ZeroAtInftyContinuousMap.sub_apply, ← map_sub, hdiff, hQ]
    rw [hv_zero n, sub_zero] at hval
    rw [hval]
    classical
    by_cases hn : n ∈ adFam σ
    · have hmem : n ∈ adFam σ \ (adFam σ \ {n}) := ⟨hn, fun h => h.2 rfl⟩
      rw [indBCF_apply_mem hn]
      exact indCNull_apply_mem hfin hmem
    · have hnot : n ∉ adFam σ \ (adFam σ \ {n}) := fun h => hn h.1
      rw [indBCF_apply_not_mem hn]
      exact indCNull_apply_not_mem hfin hnot
  have htend : Filter.Tendsto (fun n => Q (indBCF (adFam σ)) n) Filter.cofinite (nhds 0) :=
    tendsto_cofinite_of_cnull (Q (indBCF (adFam σ)))
  have hev : ∀ᶠ n in Filter.cofinite, ‖Q (indBCF (adFam σ)) n‖ < (1 : ℝ) / 2 := by
    have hnorm := (tendsto_zero_iff_norm_tendsto_zero.1 htend).eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hnorm] with n hn
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn
  have hfin_set : { n : ℕ | ¬ (‖Q (indBCF (adFam σ)) n‖ < (1 : ℝ) / 2) }.Finite :=
    Filter.eventually_cofinite.1 hev
  have hsub : adFam σ ⊆ { n : ℕ | ¬ (‖Q (indBCF (adFam σ)) n‖ < (1 : ℝ) / 2) } := by
    intro n hn
    simp only [Set.mem_setOf_eq, hQ_fix n, indBCF_apply_mem hn, norm_one]
    norm_num
  exact adFam_infinite σ (hfin_set.subset hsub)

end Phillips

section LowerBound

variable {𝕜 : Type} [RCLike 𝕜]

noncomputable def embOpAux (S : Set ℕ) (z : Seq 𝕜) (w : Seq 𝕜) : Seq 𝕜 :=
  (mkCNull (fun n => by classical exact if n ∈ S then w.2 0 * z.1 n else w.1 n * z.1 n) <| by
      classical
      refine tendsto_cofinite_of_norm_le (tendsto_cofinite_of_cnull z.1) (C := ‖w‖) fun n => ?_
      split_ifs
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((norm_apply_le w.2 0).trans (le_max_right _ _)) (norm_nonneg _)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((norm_apply_le w.1 n).trans (le_max_left _ _)) (norm_nonneg _),
   mkCNull (fun n => w.2 0 * z.2 n) <| by
      refine tendsto_cofinite_of_norm_le (tendsto_cofinite_of_cnull z.2) (C := ‖w‖) fun n => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((norm_apply_le w.2 0).trans (le_max_right _ _)) (norm_nonneg _))

lemma norm_embOpAux_le (S : Set ℕ) (z w : Seq 𝕜) :
    ‖embOpAux S z w‖ ≤ ‖z‖ * ‖w‖ := by
  classical
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [norm_le_iff (mul_nonneg (norm_nonneg z) (norm_nonneg w))]
    intro n
    change ‖if n ∈ S then w.2 0 * z.1 n else w.1 n * z.1 n‖ ≤ ‖z‖ * ‖w‖
    split_ifs
    · rw [norm_mul, mul_comm]
      exact mul_le_mul ((norm_apply_le z.1 n).trans (le_max_left _ _))
        ((norm_apply_le w.2 0).trans (le_max_right _ _)) (norm_nonneg _) (norm_nonneg _)
    · rw [norm_mul, mul_comm]
      exact mul_le_mul ((norm_apply_le z.1 n).trans (le_max_left _ _))
        ((norm_apply_le w.1 n).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg _)
  · rw [norm_le_iff (mul_nonneg (norm_nonneg z) (norm_nonneg w))]
    intro n
    change ‖w.2 0 * z.2 n‖ ≤ ‖z‖ * ‖w‖
    rw [norm_mul, mul_comm]
    exact mul_le_mul ((norm_apply_le z.2 n).trans (le_max_right _ _))
      ((norm_apply_le w.2 0).trans (le_max_right _ _)) (norm_nonneg _) (norm_nonneg _)

noncomputable def embMap (S : Set ℕ) : Seq 𝕜 →L[𝕜] Operators 𝕜 :=
  (LinearMap.mk₂ 𝕜 (embOpAux (𝕜 := 𝕜) S)
    (fun z₁ z₂ w => by
      classical
      ext n
      · change (if n ∈ S then w.2 0 * (z₁.1 n + z₂.1 n) else w.1 n * (z₁.1 n + z₂.1 n)) =
          (if n ∈ S then w.2 0 * z₁.1 n else w.1 n * z₁.1 n) +
          (if n ∈ S then w.2 0 * z₂.1 n else w.1 n * z₂.1 n)
        split_ifs <;> ring
      · change w.2 0 * (z₁.2 n + z₂.2 n) = w.2 0 * z₁.2 n + w.2 0 * z₂.2 n
        ring)
    (fun c z w => by
      classical
      ext n
      · change (if n ∈ S then w.2 0 * (c * z.1 n) else w.1 n * (c * z.1 n)) =
          c * (if n ∈ S then w.2 0 * z.1 n else w.1 n * z.1 n)
        split_ifs <;> ring
      · change w.2 0 * (c * z.2 n) = c * (w.2 0 * z.2 n)
        ring)
    (fun z w₁ w₂ => by
      classical
      ext n
      · change (if n ∈ S then (w₁.2 0 + w₂.2 0) * z.1 n else (w₁.1 n + w₂.1 n) * z.1 n) =
          (if n ∈ S then w₁.2 0 * z.1 n else w₁.1 n * z.1 n) +
          (if n ∈ S then w₂.2 0 * z.1 n else w₂.1 n * z.1 n)
        split_ifs <;> ring
      · change (w₁.2 0 + w₂.2 0) * z.2 n = w₁.2 0 * z.2 n + w₂.2 0 * z.2 n
        ring)
    (fun c z w => by
      classical
      ext n
      · change (if n ∈ S then (c * w.2 0) * z.1 n else (c * w.1 n) * z.1 n) =
          c * (if n ∈ S then w.2 0 * z.1 n else w.1 n * z.1 n)
        split_ifs <;> ring
      · change (c * w.2 0) * z.2 n = c * (w.2 0 * z.2 n)
        ring)).mkContinuous₂ 1 (fun z w => by
          rw [one_mul]
          exact norm_embOpAux_le S z w)

@[simp]
lemma embMap_apply (S : Set ℕ) (z w : Seq 𝕜) : embMap S z w = embOpAux S z w := rfl

noncomputable def mkEmbedding (S : Set ℕ) : Embedding 𝕜 :=
  ⟨embMap S, 1, zero_lt_one, fun z => by
    classical
    rw [one_mul, Prod.norm_def, max_le_iff]
    have h0_norm : ‖((0 : CNull 𝕜), (basisVec 0 : CNull 𝕜))‖ ≤ 1 := by
      rw [Prod.norm_def, norm_zero]
      exact max_le zero_le_one (norm_basisVec_le 0)
    constructor
    · refine (norm_le_iff (norm_nonneg (embMap S z))).2 fun n => ?_
      by_cases hn : n ∈ S
      · have hval : (embMap S z (0, basisVec 0)).1 n = z.1 n := by
          simp [embOpAux, hn]
        calc
          ‖z.1 n‖ = ‖(embMap S z (0, basisVec 0)).1 n‖ := by rw [hval]
          _ ≤ ‖(embMap S z (0, basisVec 0)).1‖ := norm_apply_le _ n
          _ ≤ ‖embMap S z (0, basisVec 0)‖ := le_max_left _ _
          _ ≤ ‖embMap S z‖ * ‖((0 : CNull 𝕜), (basisVec 0 : CNull 𝕜))‖ := (embMap S z).le_opNorm _
          _ ≤ ‖embMap S z‖ * 1 := mul_le_mul_of_nonneg_left h0_norm (norm_nonneg (embMap S z))
          _ = ‖embMap S z‖ := mul_one _
      · have hn_norm : ‖((basisVec n : CNull 𝕜), (0 : CNull 𝕜))‖ ≤ 1 := by
          rw [Prod.norm_def, norm_zero]
          exact max_le (norm_basisVec_le n) zero_le_one
        have hval : (embMap S z (basisVec n, 0)).1 n = z.1 n := by
          simp [embOpAux, hn]
        calc
          ‖z.1 n‖ = ‖(embMap S z (basisVec n, 0)).1 n‖ := by rw [hval]
          _ ≤ ‖(embMap S z (basisVec n, 0)).1‖ := norm_apply_le _ n
          _ ≤ ‖embMap S z (basisVec n, 0)‖ := le_max_left _ _
          _ ≤ ‖embMap S z‖ * ‖((basisVec n : CNull 𝕜), (0 : CNull 𝕜))‖ := (embMap S z).le_opNorm _
          _ ≤ ‖embMap S z‖ * 1 := mul_le_mul_of_nonneg_left hn_norm (norm_nonneg (embMap S z))
          _ = ‖embMap S z‖ := mul_one _
    · refine (norm_le_iff (norm_nonneg (embMap S z))).2 fun n => ?_
      have hval : (embMap S z (0, basisVec 0)).2 n = z.2 n := by
        simp [embOpAux]
      calc
        ‖z.2 n‖ = ‖(embMap S z (0, basisVec 0)).2 n‖ := by rw [hval]
        _ ≤ ‖(embMap S z (0, basisVec 0)).2‖ := norm_apply_le _ n
        _ ≤ ‖embMap S z (0, basisVec 0)‖ := le_max_right _ _
        _ ≤ ‖embMap S z‖ * ‖((0 : CNull 𝕜), (basisVec 0 : CNull 𝕜))‖ := (embMap S z).le_opNorm _
        _ ≤ ‖embMap S z‖ * 1 := mul_le_mul_of_nonneg_left h0_norm (norm_nonneg (embMap S z))
        _ = ‖embMap S z‖ := mul_one _⟩

def blockSet (a : ℕ → Bool) : Set ℕ :=
  { n : ℕ | a (Nat.unpair n).1 = true }

noncomputable def liftCNull (m : ℕ) (w : CNull 𝕜) : CNull 𝕜 :=
  mkCNull (fun n => if (Nat.unpair n).1 = m then w (Nat.unpair n).2 else 0) <| by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hw : ∀ᶠ k in Filter.cofinite, ‖w k‖ < ε := by
      have h := Metric.tendsto_nhds.1 (tendsto_cofinite_of_cnull w) ε hε
      filter_upwards [h] with k hk
      simpa [dist_zero_right] using hk
    have hfin_k : { k : ℕ | ¬ (‖w k‖ < ε) }.Finite := Filter.eventually_cofinite.1 hw
    have hfin_n : { n : ℕ | ¬ (‖if (Nat.unpair n).1 = m then w (Nat.unpair n).2 else 0‖ < ε) }.Finite := by
      refine (hfin_k.image (Nat.pair m)).subset ?_
      intro n hn
      simp only [Set.mem_setOf_eq] at hn
      by_cases hm : (Nat.unpair n).1 = m
      · refine ⟨(Nat.unpair n).2, ?_, ?_⟩
        · simpa [hm] using hn
        · rw [← hm, Nat.pair_unpair]
      · exfalso
        simp [hm, hε] at hn
    rw [Filter.eventually_cofinite]
    simpa [dist_zero_right] using hfin_n

noncomputable def diagInjectAux (m : ℕ) (w : BoundedContinuousFunction ℕ 𝕜) (u : Seq 𝕜) : Seq 𝕜 :=
  (mkCNull (fun n => if (Nat.unpair n).1 = m then u.1 n * w (Nat.unpair n).2 else 0) <| by
      refine tendsto_cofinite_of_norm_le (tendsto_cofinite_of_cnull u.1) (C := ‖w‖) fun n => ?_
      split_ifs
      · rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (w.norm_coe_le_norm _) (norm_nonneg _)
      · rw [norm_zero]
        exact mul_nonneg (norm_nonneg _) (norm_nonneg _),
   0)

lemma norm_diagInjectAux_le (m : ℕ) (w : BoundedContinuousFunction ℕ 𝕜) (u : Seq 𝕜) :
    ‖diagInjectAux m w u‖ ≤ ‖w‖ * ‖u‖ := by
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [norm_le_iff (mul_nonneg (norm_nonneg w) (norm_nonneg u))]
    intro n
    change ‖if (Nat.unpair n).1 = m then u.1 n * w (Nat.unpair n).2 else 0‖ ≤ ‖w‖ * ‖u‖
    split_ifs
    · rw [norm_mul, mul_comm]
      exact mul_le_mul (w.norm_coe_le_norm _) ((norm_apply_le u.1 n).trans (le_max_left _ _))
        (norm_nonneg _) (norm_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg (norm_nonneg w) (norm_nonneg u)
  · simp [diagInjectAux, mul_nonneg (norm_nonneg w) (norm_nonneg u)]

noncomputable def diagInject (m : ℕ) : (BoundedContinuousFunction ℕ 𝕜) →L[𝕜] Operators 𝕜 :=
  (LinearMap.mk₂ 𝕜 (diagInjectAux (𝕜 := 𝕜) m)
    (fun w₁ w₂ u => by
      ext n
      · change (if (Nat.unpair n).1 = m then u.1 n * (w₁ (Nat.unpair n).2 + w₂ (Nat.unpair n).2) else 0) =
          (if (Nat.unpair n).1 = m then u.1 n * w₁ (Nat.unpair n).2 else 0) +
          (if (Nat.unpair n).1 = m then u.1 n * w₂ (Nat.unpair n).2 else 0)
        split_ifs <;> ring
      · simp [diagInjectAux])
    (fun c w u => by
      ext n
      · change (if (Nat.unpair n).1 = m then u.1 n * (c * w (Nat.unpair n).2) else 0) =
          c * (if (Nat.unpair n).1 = m then u.1 n * w (Nat.unpair n).2 else 0)
        split_ifs <;> ring
      · simp [diagInjectAux])
    (fun w u₁ u₂ => by
      ext n
      · change (if (Nat.unpair n).1 = m then (u₁.1 n + u₂.1 n) * w (Nat.unpair n).2 else 0) =
          (if (Nat.unpair n).1 = m then u₁.1 n * w (Nat.unpair n).2 else 0) +
          (if (Nat.unpair n).1 = m then u₂.1 n * w (Nat.unpair n).2 else 0)
        split_ifs <;> ring
      · simp [diagInjectAux])
    (fun c w u => by
      ext n
      · change (if (Nat.unpair n).1 = m then (c * u.1 n) * w (Nat.unpair n).2 else 0) =
          c * (if (Nat.unpair n).1 = m then u.1 n * w (Nat.unpair n).2 else 0)
        split_ifs <;> ring
      · simp [diagInjectAux])).mkContinuous₂ 1 (fun w u => by
        rw [one_mul]
        exact norm_diagInjectAux_le m w u)

@[simp]
lemma diagInject_apply (m : ℕ) (w : BoundedContinuousFunction ℕ 𝕜) (u : Seq 𝕜) :
    diagInject m w u = diagInjectAux m w u := rfl

noncomputable def blockProj (m : ℕ) : Operators 𝕜 →L[𝕜] CNull 𝕜 :=
  LinearMap.mkContinuous
    ({ toFun := fun L =>
         mkCNull (fun k => (L (0, basisVec 0)).1 (Nat.pair m k)) <| by
           have hinj : Function.Injective (Nat.pair m) := fun k₁ k₂ h => by
             have := congrArg (fun p => (Nat.unpair p).2) h
             simpa [Nat.unpair_pair] using this
           exact (tendsto_cofinite_of_cnull (L (0, basisVec 0)).1).comp hinj.tendsto_cofinite
       map_add' := fun L₁ L₂ => by ext k; rfl
       map_smul' := fun c L => by ext k; rfl } : Operators 𝕜 →ₗ[𝕜] CNull 𝕜)
    1 (fun (L : Operators 𝕜) => by
      rw [one_mul]
      refine (norm_le_iff (norm_nonneg L)).2 fun k => ?_
      have h0_norm : ‖((0 : CNull 𝕜), (basisVec 0 : CNull 𝕜))‖ ≤ 1 := by
        rw [Prod.norm_def, norm_zero]
        exact max_le zero_le_one (norm_basisVec_le 0)
      calc
        ‖(L (0, basisVec 0)).1 (Nat.pair m k)‖
            ≤ ‖(L (0, basisVec 0)).1‖ := norm_apply_le _ _
        _ ≤ ‖L (0, basisVec 0)‖ := le_max_left _ _
        _ ≤ ‖L‖ * ‖((0 : CNull 𝕜), (basisVec 0 : CNull 𝕜))‖ := L.le_opNorm _
        _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left h0_norm (norm_nonneg L)
        _ = ‖L‖ := mul_one _)

@[simp]
lemma blockProj_apply (m : ℕ) (L : Operators 𝕜) (k : ℕ) :
    blockProj m L k = (L (0, basisVec 0)).1 (Nat.pair m k) := rfl

lemma not_equiv_of_true_false {a b : ℕ → Bool} {m : ℕ}
    (ha : a m = true) (hb : b m = false)
    (heq : Equivalent (mkEmbedding (𝕜 := 𝕜) (blockSet b)) (mkEmbedding (𝕜 := 𝕜) (blockSet a))) :
    False := by
  rcases heq with ⟨T, hT⟩
  let Q : (BoundedContinuousFunction ℕ 𝕜) →L[𝕜] CNull 𝕜 :=
    (blockProj m).comp (T.toContinuousLinearMap.comp (diagInject m))
  refine no_projection_bcf_to_cnull Q ?_
  intro w
  have hJw : diagInject m w.toBCF = (mkEmbedding (blockSet b)).1 (liftCNull m w, 0) := by
    classical
    apply ContinuousLinearMap.ext
    intro u
    ext n
    · simp only [diagInject_apply, diagInjectAux, mkEmbedding, embMap_apply,
        embOpAux, liftCNull, mkCNull_apply]
      by_cases hm : (Nat.unpair n).1 = m
      · have hnot : n ∉ blockSet b := by
          simp [blockSet, hm, hb]
        simp [hm, hnot]
      · simp [hm]
    · simp [diagInjectAux, mkEmbedding, embOpAux]
  have hQ_apply : Q w.toBCF = blockProj m ((mkEmbedding (blockSet a)).1 (liftCNull m w, 0)) := by
    change blockProj m (T (diagInject m w.toBCF)) = _
    rw [hJw, hT]
  rw [hQ_apply]
  ext k
  classical
  have hmem : Nat.pair m k ∈ blockSet a := by
    simp [blockSet, Nat.unpair_pair, ha]
  simp [mkEmbedding, embOpAux, liftCNull, hmem, Nat.unpair_pair]

lemma continuum_le_mk_orbits (𝕜 : Type) [RCLike 𝕜] : 𝔠 ≤ Cardinal.mk (Orbits 𝕜) := by
  let φ : (ℕ → Bool) → Orbits 𝕜 := fun a => Quotient.mk (embeddingSetoid 𝕜) (mkEmbedding (blockSet a))
  have hinj : Function.Injective φ := by
    intro a b hab
    have heq : Equivalent (mkEmbedding (𝕜 := 𝕜) (blockSet a)) (mkEmbedding (𝕜 := 𝕜) (blockSet b)) :=
      Quotient.exact hab
    by_contra hne
    have hex : ∃ m : ℕ, a m ≠ b m := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨m, hm⟩
    cases ha : a m <;> cases hb : b m
    · exact hm (ha.trans hb.symm)
    · exact not_equiv_of_true_false hb ha heq
    · exact not_equiv_of_true_false ha hb ((embeddingSetoid 𝕜).iseqv.symm heq)
    · exact hm (ha.trans hb.symm)
  calc
    𝔠 = Cardinal.mk (ℕ → Bool) := by
      simp [Cardinal.two_power_aleph0]
    _ ≤ Cardinal.mk (Orbits 𝕜) := Cardinal.mk_le_of_injective hinj

end LowerBound

end OMA.P_mo_498377

theorem OMA.solution : type_of% @OMA.S_mo_498377.main := by
  intro 𝕜 _
  exact le_antisymm (OMA.P_mo_498377.mk_orbits_le_continuum 𝕜)
    (OMA.P_mo_498377.continuum_le_mk_orbits 𝕜)
