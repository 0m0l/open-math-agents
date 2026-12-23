import OMAStatements.S_arxiv_2603_00007
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace OMA.R_arxiv_2603_00007_R1

open scoped BigOperators
open Set OMA.S_arxiv_2603_00007

/-! ## Hypotheses: Non-Degenerate Anisotropic Regimes on the Standard Lattice -/

/-- General Betke-Henk-Wills bound on `ℤ^d` (`d ≥ 2`) in the non-degenerate full-rank
anisotropic regime (`∀ i, mins i ≤ 1` and strict drop in `⌊2 / mins i + 1⌋`). -/
def H1 : Prop :=
  ∀ d : ℕ, (hd : 2 ≤ d) → ∀ K : Set (Space d),
    IsCompact K → Convex ℝ K → (interior K).Nonempty → (∀ x ∈ K, -x ∈ K) →
    (∀ i : Fin d, successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i ≤ 1) →
    Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d)))
        ⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) Nat.zero_lt_one⟩ + 1) <
      Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d)))
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ + 1) →
    ((K ∩ lattice (LinearEquiv.refl ℝ (Space d))).ncard : ℤ) ≤
      ∏ i : Fin d,
        Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i + 1)

/-- Strict-convexity Betke-Henk-Wills bound on `ℤ^d` (`d ≥ 2`) in the non-degenerate full-rank
anisotropic regime (`∀ i, mins i ≤ 1` and strict drop in `⌈2 / mins i⌉`). -/
def H2 : Prop :=
  ∀ d : ℕ, (hd : 2 ≤ d) → ∀ K : Set (Space d),
    IsCompact K → StrictConvex ℝ K → (interior K).Nonempty → (∀ x ∈ K, -x ∈ K) →
    (∀ i : Fin d, successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i ≤ 1) →
    Int.ceil (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d)))
        ⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) Nat.zero_lt_one⟩) <
      Int.ceil (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d)))
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) →
    ((K ∩ lattice (LinearEquiv.refl ℝ (Space d))).ncard : ℤ) ≤
      2 * (∏ i : Fin d,
        Int.ceil (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i)) - 1

/-! ## Section 1: Symmetry, Interior Origin, and Canonical Lattice Invariance -/

lemma zero_mem_interior_of_symm {d : ℕ} {K : Set (Space d)}
    (hconv : Convex ℝ K) (hne : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) :
    (0 : Space d) ∈ interior K := by
  rcases hne with ⟨x, hx⟩
  have hneg_eq : (- · : Space d → Space d) ⁻¹' K = K := by
    ext y
    exact ⟨fun hy => by simpa using hsym (-y) hy, fun hy => by simpa using hsym y hy⟩
  have hnx : -x ∈ interior K := by
    have h1 : x ∈ interior ((- · : Space d → Space d) ⁻¹' K) := by rwa [hneg_eq]
    have h3 : interior ((- · : Space d → Space d) ⁻¹' K) ⊆
        (- · : Space d → Space d) ⁻¹' interior K := by
      intro z hz
      have hz' : -z ∈ (- · : Space d → Space d) ⁻¹' interior ((- · : Space d → Space d) ⁻¹' K) := by
        simpa using hz
      have h4 := preimage_interior_subset_interior_preimage continuous_neg hz'
      simpa [Set.preimage_preimage] using h4
    exact h3 h1
  have h0 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) ∈ interior K :=
    hconv.interior hx hnx (by norm_num) (by norm_num) (by norm_num)
  simpa [smul_neg, add_neg_cancel] using h0

lemma zero_mem_of_symm {d : ℕ} {K : Set (Space d)}
    (hconv : Convex ℝ K) (hne : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) :
    (0 : Space d) ∈ K :=
  interior_subset (zero_mem_interior_of_symm hconv hne hsym)

lemma mem_stdLattice_iff {d : ℕ} (v : Space d) :
    v ∈ lattice (LinearEquiv.refl ℝ (Space d)) ↔ ∃ z : Fin d → ℤ, v = fun k => (z k : ℝ) := by
  simp [lattice, eq_comm]

lemma zero_mem_lattice {d : ℕ} (B : Space d ≃ₗ[ℝ] Space d) :
    (0 : Space d) ∈ lattice B := by
  refine ⟨0, ?_⟩
  dsimp only
  have hzero : (fun i : Fin d => (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = 0 := by ext i; simp
  rw [hzero, map_zero]

lemma preimage_lattice_eq_stdLattice {d : ℕ} (B : Space d ≃ₗ[ℝ] Space d) :
    B ⁻¹' lattice B = lattice (LinearEquiv.refl ℝ (Space d)) := by
  ext x
  simp only [mem_preimage, lattice, mem_range, LinearEquiv.refl_apply]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, B.injective hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩

lemma isCompact_preimage_equiv {d : ℕ} (B : Space d ≃ₗ[ℝ] Space d) {K : Set (Space d)}
    (hK : IsCompact K) : IsCompact (B ⁻¹' K) := by
  have heq : B ⁻¹' K = B.symm '' K := by
    ext x
    simp [B.symm_apply_eq]
  rw [heq]
  exact hK.image B.symm.toLinearMap.continuous_of_finiteDimensional

lemma interior_preimage_equiv_nonempty {d : ℕ} (B : Space d ≃ₗ[ℝ] Space d) {K : Set (Space d)}
    (hne : (interior K).Nonempty) : (interior (B ⁻¹' K)).Nonempty := by
  rcases hne with ⟨y, hy⟩
  refine ⟨B.symm y, ?_⟩
  apply preimage_interior_subset_interior_preimage B.toLinearMap.continuous_of_finiteDimensional
  simpa using hy

lemma strictConvex_preimage_equiv {d : ℕ} (B : Space d ≃ₗ[ℝ] Space d) {K : Set (Space d)}
    (hsc : StrictConvex ℝ K) : StrictConvex ℝ (B ⁻¹' K) :=
  hsc.linear_preimage B.toLinearMap B.toLinearMap.continuous_of_finiteDimensional B.injective

lemma ncard_inter_lattice_preimage {d : ℕ} (B : Space d ≃ₗ[ℝ] Space d) (K : Set (Space d)) :
    ((B ⁻¹' K) ∩ lattice (LinearEquiv.refl ℝ (Space d))).ncard = (K ∩ lattice B).ncard := by
  have himg : B '' ((B ⁻¹' K) ∩ lattice (LinearEquiv.refl ℝ (Space d))) = K ∩ lattice B := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxK, z, rfl⟩, rfl⟩
      exact ⟨hxK, z, rfl⟩
    · rintro ⟨hyK, z, rfl⟩
      exact ⟨fun i => (z i : ℝ), ⟨hyK, z, rfl⟩, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ B.injective]

lemma successiveMin_preimage_equiv {d : ℕ} (B : Space d ≃ₗ[ℝ] Space d) (K : Set (Space d))
    (i : Fin d) :
    successiveMin (B ⁻¹' K) (lattice (LinearEquiv.refl ℝ (Space d))) i =
      successiveMin K (lattice B) i := by
  unfold successiveMin
  congr 1
  ext r
  constructor
  · rintro ⟨hr, v, hli, hv⟩
    refine ⟨hr, B ∘ v, ?_, fun j => ?_⟩
    · exact (LinearMap.linearIndependent_iff B.toLinearMap (LinearEquiv.ker B)).2 hli
    · rcases hv j with ⟨⟨z, hz⟩, x, hxK, hvj⟩
      refine ⟨⟨z, by simpa [Function.comp_apply] using congrArg B hz⟩, B x, hxK, ?_⟩
      simpa [Function.comp_apply, map_smul] using congrArg B hvj
  · rintro ⟨hr, v, hli, hv⟩
    refine ⟨hr, B.symm ∘ v, ?_, fun j => ?_⟩
    · exact (LinearMap.linearIndependent_iff B.symm.toLinearMap (LinearEquiv.ker B.symm)).2 hli
    · rcases hv j with ⟨⟨z, hz⟩, x, hxK, hvj⟩
      refine ⟨⟨z, ?_⟩, B.symm x, by simpa using hxK, ?_⟩
      · simpa [Function.comp_apply] using congrArg B.symm hz
      · simpa [Function.comp_apply, map_smul] using congrArg B.symm hvj

/-! ## Section 2: Finiteness, Positivity, Monotonicity, and Attainment of Successive Minima -/

lemma norm_ge_one_of_stdLattice_ne_zero {d : ℕ} {v : Space d}
    (hv : v ∈ lattice (LinearEquiv.refl ℝ (Space d))) (hne : v ≠ 0) :
    (1 : ℝ) ≤ ‖v‖ := by
  rcases (mem_stdLattice_iff v).1 hv with ⟨z, rfl⟩
  have hz : ∃ k : Fin d, z k ≠ 0 := by
    by_contra h
    apply hne
    ext k
    have hk : z k = 0 := Decidable.byContradiction fun hzk => h ⟨k, hzk⟩
    simp [hk]
  rcases hz with ⟨k, hzk⟩
  have h1 : (1 : ℝ) ≤ |(z k : ℝ)| := by
    have : (1 : ℤ) ≤ |z k| := Int.one_le_abs hzk
    exact_mod_cast this
  exact h1.trans (norm_le_pi_norm (fun i : Fin d => (z i : ℝ)) k)

lemma bounded_inter_stdLattice_finite {d : ℕ} {S : Set (Space d)}
    (hbdd : Bornology.IsBounded S) :
    (S ∩ lattice (LinearEquiv.refl ℝ (Space d))).Finite := by
  rcases hbdd.subset_closedBall 0 with ⟨R, hR⟩
  let N : ℕ := Nat.floor (max R 0)
  let box : Set (Fin d → ℤ) := Set.univ.pi fun _ => Set.Icc (-(N : ℤ)) (N : ℤ)
  have hbox_fin : box.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hbox_fin.image (fun (z : Fin d → ℤ) (k : Fin d) => (z k : ℝ))).subset ?_
  rintro v ⟨hvS, hvL⟩
  rcases (mem_stdLattice_iff v).1 hvL with ⟨z, rfl⟩
  refine ⟨z, fun k _ => ?_, rfl⟩
  have hnorm : ‖(fun i : Fin d => (z i : ℝ))‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hvS
  have hk : |(z k : ℝ)| ≤ max R 0 :=
    ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (fun i : Fin d => (z i : ℝ)) k).trans hnorm).trans
      (le_max_left R 0)
  have hkN : |(z k : ℝ)| < (N : ℝ) + 1 :=
    lt_of_le_of_lt hk (Nat.lt_floor_add_one (max R 0))
  have hkZ : |z k| < (N : ℤ) + 1 := by exact_mod_cast hkN
  rw [abs_lt] at hkZ
  exact ⟨by omega, by omega⟩

lemma admissible_lower_bound {d : ℕ} {K : Set (Space d)} (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (i : Fin d) (r : ℝ),
      (0 < r ∧ ∃ v : Fin (i.val + 1) → Space d, LinearIndependent ℝ v ∧
        ∀ j, v j ∈ lattice (LinearEquiv.refl ℝ (Space d)) ∧ ∃ x ∈ K, v j = r • x) →
      c ≤ r := by
  rcases hK.isBounded.subset_closedBall 0 with ⟨M, hM⟩
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨1 / M', div_pos one_pos hM'_pos, fun i r hr => ?_⟩
  rcases hr with ⟨hr_pos, v, hli, hv⟩
  rcases hv 0 with ⟨hv0L, x, hxK, hv0eq⟩
  have hv0_ne : v 0 ≠ 0 := hli.ne_zero 0
  have h1 : (1 : ℝ) ≤ ‖v 0‖ := norm_ge_one_of_stdLattice_ne_zero hv0L hv0_ne
  have hx_norm : ‖x‖ ≤ M' := by
    have : ‖x‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hxK
    exact this.trans (le_max_left M 1)
  have hle : (1 : ℝ) ≤ r * M' := by
    calc (1 : ℝ) ≤ ‖v 0‖ := h1
      _ = ‖r • x‖ := by rw [hv0eq]
      _ = r * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
      _ ≤ r * M' := mul_le_mul_of_nonneg_left hx_norm hr_pos.le
  rwa [div_le_iff₀ hM'_pos]

lemma admissible_nonempty {d : ℕ} {K : Set (Space d)}
    (hconv : Convex ℝ K) (hne : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) (i : Fin d) :
    {r : ℝ | 0 < r ∧ ∃ v : Fin (i.val + 1) → Space d, LinearIndependent ℝ v ∧
      ∀ j, v j ∈ lattice (LinearEquiv.refl ℝ (Space d)) ∧ ∃ x ∈ K, v j = r • x}.Nonempty := by
  have h0 : (0 : Space d) ∈ interior K := zero_mem_interior_of_symm hconv hne hsym
  rcases Metric.mem_nhds_iff.1 (IsOpen.mem_nhds isOpen_interior h0) with ⟨δ, hδ_pos, hball⟩
  let r : ℝ := 2 / δ
  have hr_pos : 0 < r := div_pos two_pos hδ_pos
  let emb : Fin (i.val + 1) ↪ Fin d :=
    ⟨fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩,
     fun j₁ j₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let v : Fin (i.val + 1) → Space d := fun j => Pi.single (emb j) (1 : ℝ)
  refine ⟨r, hr_pos, v, ?_, fun j => ⟨?_, (δ / 2) • v j, ?_, ?_⟩⟩
  · convert (Pi.basisFun ℝ (Fin d)).linearIndependent.comp emb emb.injective using 1
    ext j k
    simp [v, Pi.basisFun_apply]
  · refine ⟨Pi.single (emb j) (1 : ℤ), ?_⟩
    ext k
    by_cases hk : k = emb j <;> simp [v, hk]
  · apply interior_subset (hball _)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hvn : ‖v j‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      by_cases hk : k = emb j <;> simp [v, hk]
    calc (δ / 2) * ‖v j‖ ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left hvn (by positivity)
      _ < δ := by linarith
  · rw [smul_smul]
    dsimp [r]
    rw [div_mul_div_cancel₀ hδ_pos.ne', div_self two_ne_zero, one_smul]

lemma successiveMin_pos {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) (i : Fin d) :
    0 < successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i := by
  rcases admissible_lower_bound hK with ⟨c, hc_pos, hc_le⟩
  exact lt_of_lt_of_le hc_pos
    (le_csInf (admissible_nonempty hconv hne hsym i) fun r hr => hc_le i r hr)

lemma successiveMin_mono {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) {i j : Fin d} (hij : i ≤ j) :
    successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i ≤
      successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) j := by
  rcases admissible_lower_bound hK with ⟨c, _, hc_le⟩
  apply csInf_le_csInf ⟨c, fun r hr => hc_le i r hr⟩ (admissible_nonempty hconv hne hsym j)
  rintro r ⟨hr_pos, v, hli, hv⟩
  let emb : Fin (i.val + 1) ↪ Fin (j.val + 1) :=
    ⟨fun m => ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_succ hij)⟩,
     fun m₁ m₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  exact ⟨hr_pos, v ∘ emb, hli.comp emb emb.injective, fun m => hv (emb m)⟩

lemma one_le_floor_two_div_add_one {r : ℝ} (hr : 0 < r) :
    (1 : ℤ) ≤ Int.floor (2 / r + 1) := by
  rw [Int.le_floor]
  have : 0 < 2 / r := div_pos two_pos hr
  norm_num
  linarith

lemma one_le_ceil_two_div {r : ℝ} (hr : 0 < r) :
    (1 : ℤ) ≤ Int.ceil (2 / r) := by
  rw [Int.one_le_ceil_iff]
  exact div_pos two_pos hr

lemma one_le_prod_int {ι : Type*} (s : Finset ι) (f : ι → ℤ) (hf : ∀ i ∈ s, (1 : ℤ) ≤ f i) :
    (1 : ℤ) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma prod_le_prod_of_subset_one_le_int {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (hst : s ⊆ t) {f : ι → ℤ} (hf : ∀ i ∈ t, (1 : ℤ) ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.sdiff_union_of_subset hst, Finset.prod_union Finset.sdiff_disjoint]
  have h1 : (1 : ℤ) ≤ ∏ i ∈ t \ s, f i :=
    one_le_prod_int _ _ fun i hi => hf i (Finset.sdiff_subset hi)
  have h2 : (0 : ℤ) ≤ ∏ i ∈ s, f i :=
    le_trans zero_le_one (one_le_prod_int _ _ fun i hi => hf i (hst hi))
  simpa using mul_le_mul_of_nonneg_right h1 h2

lemma successiveMin_attained {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) (i : Fin d) :
    let r₀ := successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i
    ∃ v : Fin (i.val + 1) → Space d,
      LinearIndependent ℝ v ∧
        ∀ j, v j ∈ lattice (LinearEquiv.refl ℝ (Space d)) ∧ ∃ x ∈ K, v j = r₀ • x := by
  intro r₀
  have hr₀_pos : 0 < r₀ := successiveMin_pos hK hconv hne hsym i
  have h0K : (0 : Space d) ∈ K := zero_mem_of_symm hconv hne hsym
  let R : ℝ := r₀ + 1
  have hR_pos : 0 < R := by linarith
  let F : Set (Space d) := (((fun x : Space d => R • x) '' K) ∩ lattice (LinearEquiv.refl ℝ (Space d)))
  have hF_fin : F.Finite :=
    bounded_inter_stdLattice_finite (hK.image (continuous_const_smul R)).isBounded
  have : Finite F := hF_fin.to_subtype
  have hseq : ∀ n : ℕ, ∃ (r : ℝ) (v : Fin (i.val + 1) → F),
      r₀ ≤ r ∧ r < r₀ + 1 / ((n : ℝ) + 1) ∧
      LinearIndependent ℝ (fun j => (v j : Space d)) ∧
      ∀ j, ∃ x ∈ K, (v j : Space d) = r • x := by
    intro n
    have hlt : r₀ < r₀ + 1 / ((n : ℝ) + 1) := by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rcases (csInf_lt_iff ⟨0, fun r hr => hr.1.le⟩ (admissible_nonempty hconv hne hsym i)).1 hlt with
      ⟨r, ⟨hr_pos, v, hli, hv⟩, hr_upper⟩
    have hr_ge : r₀ ≤ r := csInf_le ⟨0, fun s hs => hs.1.le⟩ ⟨hr_pos, v, hli, hv⟩
    have hr_le_R : r ≤ R := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    have hvF : ∀ j, v j ∈ F := by
      intro j
      rcases hv j with ⟨hvL, x, hxK, hvj⟩
      refine ⟨⟨(r / R) • x, ?_, ?_⟩, hvL⟩
      · have h1 : 0 ≤ r / R := div_nonneg hr_pos.le hR_pos.le
        have h2 : r / R ≤ 1 := (div_le_one hR_pos).2 hr_le_R
        simpa using hconv hxK h0K h1 (sub_nonneg.2 h2) (add_sub_cancel _ _)
      · dsimp only
        rw [smul_smul, mul_div_cancel₀ _ hR_pos.ne', hvj]
    exact ⟨r, fun j => ⟨v j, hvF j⟩, hr_ge, hr_upper, hli, fun j => (hv j).2⟩
  choose rseq vseq hr_lo hr_hi hli_seq hx_seq using hseq
  obtain ⟨v₀, hv₀_inf⟩ := Finite.exists_infinite_fiber vseq
  have hv₀_set_inf : (vseq ⁻¹' {v₀}).Infinite := Set.infinite_coe_iff.1 hv₀_inf
  refine ⟨fun j => (v₀ j : Space d), ?_, fun j => ⟨(v₀ j).2.2, r₀⁻¹ • (v₀ j : Space d), ?_, ?_⟩⟩
  · obtain ⟨n₀, hn₀⟩ := hv₀_set_inf.nonempty
    have heq : vseq n₀ = v₀ := hn₀
    simpa [heq] using hli_seq n₀
  · rw [← hK.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    let Bv : ℝ := ‖(v₀ j : Space d)‖ + 1
    have hBv_pos : 0 < Bv := by positivity
    let N : ℕ := Nat.ceil (Bv / (ε * (r₀ * r₀)))
    obtain ⟨n, hn_mem, hn_gt⟩ := hv₀_set_inf.exists_gt N
    have hv_eq : vseq n = v₀ := hn_mem
    rcases hx_seq n j with ⟨xn, hxnK, hxn_eq⟩
    have hrn_pos : 0 < rseq n := lt_of_lt_of_le hr₀_pos (hr_lo n)
    have hxn_val : xn = (rseq n)⁻¹ • (v₀ j : Space d) := by
      have h1 : (v₀ j : Space d) = rseq n • xn := by simpa [hv_eq] using hxn_eq
      rw [h1, inv_smul_smul₀ hrn_pos.ne']
    refine ⟨xn, hxnK, ?_⟩
    rw [hxn_val, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hdiff_nonneg : 0 ≤ r₀⁻¹ - (rseq n)⁻¹ :=
      sub_nonneg.2 (inv_anti₀ hr₀_pos (hr_lo n))
    rw [abs_of_nonneg hdiff_nonneg, inv_sub_inv hr₀_pos.ne' hrn_pos.ne']
    have hnum : rseq n - r₀ < 1 / ((n : ℝ) + 1) := by linarith [hr_hi n]
    have hden : r₀ * r₀ ≤ r₀ * rseq n := mul_le_mul_of_nonneg_left (hr_lo n) hr₀_pos.le
    have hfrac : (rseq n - r₀) / (r₀ * rseq n) < (1 / ((n : ℝ) + 1)) / (r₀ * r₀) := by
      have h1 : (rseq n - r₀) / (r₀ * rseq n) ≤ (rseq n - r₀) / (r₀ * r₀) :=
        div_le_div_of_nonneg_left (sub_nonneg.2 (hr_lo n)) (mul_pos hr₀_pos hr₀_pos) hden
      have h2 : (rseq n - r₀) / (r₀ * r₀) < (1 / ((n : ℝ) + 1)) / (r₀ * r₀) :=
        div_lt_div_of_pos_right hnum (mul_pos hr₀_pos hr₀_pos)
      exact lt_of_le_of_lt h1 h2
    have hN_le : Bv / (ε * (r₀ * r₀)) < (n : ℝ) + 1 := by
      have hceil : Bv / (ε * (r₀ * r₀)) ≤ (N : ℝ) := Nat.le_ceil _
      have hnat : (N : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt
      linarith
    have hsmall : ((1 / ((n : ℝ) + 1)) / (r₀ * r₀)) * Bv < ε := by
      rw [div_div, one_div_mul_eq_div]
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ (by positivity)).1 hN_le
      linarith
    have hfrac_nonneg : 0 ≤ (rseq n - r₀) / (r₀ * rseq n) :=
      div_nonneg (sub_nonneg.2 (hr_lo n)) (mul_pos hr₀_pos hrn_pos).le
    calc ((rseq n - r₀) / (r₀ * rseq n)) * ‖(v₀ j : Space d)‖
        ≤ ((rseq n - r₀) / (r₀ * rseq n)) * Bv :=
          mul_le_mul_of_nonneg_left (by simp [Bv]) hfrac_nonneg
      _ ≤ ((1 / ((n : ℝ) + 1)) / (r₀ * r₀)) * Bv :=
          mul_le_mul_of_nonneg_right hfrac.le hBv_pos.le
      _ < ε := hsmall
  · rw [smul_inv_smul₀ hr₀_pos.ne']

/-! ## Section 3: Generalized Mod-k Pigeonhole, Small Bodies, Equal-Band Regimes, d = 1, and Boxes -/

lemma mins_zero_le_of_mem_scale {d : ℕ} (hd : 0 < d) {K : Set (Space d)}
    {w x : Space d} {r : ℝ} (hr : 0 < r)
    (hwL : w ∈ lattice (LinearEquiv.refl ℝ (Space d))) (hw_ne : w ≠ 0)
    (hxK : x ∈ K) (hwx : w = r • x) :
    successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨0, hd⟩ ≤ r := by
  apply csInf_le ⟨0, fun s hs => hs.1.le⟩
  refine ⟨hr, fun _ : Fin 1 => w, ?_, fun _ => ⟨hwL, x, hxK, hwx⟩⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hj_val : j.val = 0 := Nat.lt_one_iff.1 j.isLt
  have hj : j = 0 := Fin.ext hj_val
  subst hj
  have hgw : g 0 • w = 0 := by simpa using hg
  exact (smul_eq_zero.1 hgw).resolve_right hw_ne

lemma mins_zero_lt_of_mem_interior_scale {d : ℕ} (hd : 0 < d) {K : Set (Space d)}
    {w : Space d} {s : ℝ} (hs : 0 < s)
    (hwL : w ∈ lattice (LinearEquiv.refl ℝ (Space d))) (hw_ne : w ≠ 0)
    (hmem : s • w ∈ interior K) :
    successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨0, hd⟩ < 1 / s := by
  rcases Metric.mem_nhds_iff.1 (IsOpen.mem_nhds isOpen_interior hmem) with ⟨δ, hδ_pos, hball⟩
  let t : ℝ := min (1 / 2) (δ / (2 * (s * ‖w‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  let y : Space d := (1 + t) • (s • w)
  have hyK : y ∈ K := by
    apply interior_subset (hball _)
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : y - s • w = t • (s • w) := by
      dsimp [y]
      rw [add_smul, one_smul, add_sub_cancel_left]
    rw [hdiff, norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg hs.le]
    have ht_le : t ≤ δ / (2 * (s * ‖w‖ + 1)) := min_le_right _ _
    have hbound : t * (s * ‖w‖) ≤ (δ / (2 * (s * ‖w‖ + 1))) * (s * ‖w‖) :=
      mul_le_mul_of_nonneg_right ht_le (by positivity)
    have hlt : (δ / (2 * (s * ‖w‖ + 1))) * (s * ‖w‖) < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have hnonneg : 0 ≤ s * ‖w‖ := by positivity
      exact mul_lt_mul_of_pos_left (by linarith) hδ_pos
    exact lt_of_le_of_lt hbound hlt
  let r : ℝ := 1 / (s * (1 + t))
  have hr_pos : 0 < r := by positivity
  have hwy : w = r • y := by
    dsimp [r, y]
    rw [smul_smul, smul_smul]
    have h1t : 1 + t ≠ 0 := by positivity
    have h1 : 1 / (s * (1 + t)) * (1 + t) * s = 1 := by field_simp [hs.ne', h1t]
    rw [h1, one_smul]
  have hle := mins_zero_le_of_mem_scale hd hr_pos hwL hw_ne hyK hwy
  have hlt_r : r < 1 / s := by
    dsimp [r]
    apply div_lt_div_of_pos_left one_pos hs
    linarith [mul_pos hs ht_pos]
  exact lt_of_le_of_lt hle hlt_r

/-- Small-body regime (`1 < mins 0`): `K ∩ ℤ^d = {0}`, settling both conjuncts in all dimensions. -/
lemma bhw_of_one_lt_mins_zero {d : ℕ} (hd : 0 < d) {K : Set (Space d)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K)
    (hgt : 1 < successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨0, hd⟩) :
    let L₀ := lattice (LinearEquiv.refl ℝ (Space d))
    let points := (K ∩ L₀).ncard
    let mins := successiveMin K L₀
    ((points : ℤ) ≤ ∏ i : Fin d, Int.floor (2 / mins i + 1)) ∧
    (StrictConvex ℝ K → (points : ℤ) ≤ 2 * (∏ i : Fin d, Int.ceil (2 / mins i)) - 1) := by
  intro L₀ points mins
  have h0K : (0 : Space d) ∈ K := zero_mem_of_symm hconv hne hsym
  have hinter_eq : K ∩ L₀ = {0} := by
    ext v
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨hvK, hvL⟩
      by_contra hv_ne
      have hle := mins_zero_le_of_mem_scale hd one_pos hvL hv_ne hvK (one_smul ℝ v).symm
      linarith
    · rintro rfl
      exact ⟨h0K, zero_mem_lattice _⟩
  have hpts : points = 1 := by
    dsimp [points]
    rw [hinter_eq, Set.ncard_singleton]
  have hprod_fl : (1 : ℤ) ≤ ∏ i : Fin d, Int.floor (2 / mins i + 1) :=
    one_le_prod_int _ _ fun i _ =>
      one_le_floor_two_div_add_one (successiveMin_pos hK hconv hne hsym i)
  have hprod_cl : (1 : ℤ) ≤ ∏ i : Fin d, Int.ceil (2 / mins i) :=
    one_le_prod_int _ _ fun i _ =>
      one_le_ceil_two_div (successiveMin_pos hK hconv hne hsym i)
  rw [hpts]
  norm_cast
  exact ⟨hprod_fl, fun _ => by linarith⟩

lemma ncard_le_pow_of_two_div_lt_mins_zero {d : ℕ} (hd : 0 < d) {K : Set (Space d)}
    (hconv : Convex ℝ K) (hsym : ∀ x ∈ K, -x ∈ K) {m : ℕ} (hm : 0 < m)
    (hmin : (2 : ℝ) / (m : ℝ) <
      successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨0, hd⟩) :
    (K ∩ lattice (LinearEquiv.refl ℝ (Space d))).ncard ≤ m ^ d := by
  let castZ : (Fin d → ℤ) → Space d := fun z k => (z k : ℝ)
  have hcastZ_inj : Function.Injective castZ := by
    intro z₁ z₂ h
    ext k
    exact Int.cast_injective (congrFun h k)
  let ZK : Set (Fin d → ℤ) := castZ ⁻¹' K
  have himg : castZ '' ZK = K ∩ lattice (LinearEquiv.refl ℝ (Space d)) := by
    ext v
    constructor
    · rintro ⟨z, hzK, rfl⟩
      exact ⟨hzK, z, rfl⟩
    · rintro ⟨hvK, z, rfl⟩
      exact ⟨z, hvK, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ hcastZ_inj]
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  let modMap : (Fin d → ℤ) → (Fin d → Fin m) := fun z k =>
    ⟨(z k % (m : ℤ)).toNat, by
      have h0 : 0 ≤ z k % (m : ℤ) := Int.emod_nonneg (z k) hmZ.ne'
      have hlt : z k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos (z k) hmZ
      omega⟩
  have hinj : Set.InjOn modMap ZK := by
    intro z₁ hz₁ z₂ hz₂ heq
    by_contra hne_z
    let w' : Fin d → ℤ := fun k => (z₁ k - z₂ k) / (m : ℤ)
    have hw'_eq : ∀ k : Fin d, z₁ k - z₂ k = (m : ℤ) * w' k := fun k => by
      have hk := congrArg (fun f : Fin d → Fin m => (f k).val) heq
      dsimp [modMap] at hk
      have h0₁ : 0 ≤ z₁ k % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
      have h0₂ : 0 ≤ z₂ k % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
      have hmod : (z₁ k - z₂ k) % (m : ℤ) = 0 := by
        rw [Int.sub_emod]
        have : z₁ k % (m : ℤ) = z₂ k % (m : ℤ) := by omega
        simp [this]
      exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)).symm
    have hw'_ne : castZ w' ≠ 0 := by
      intro h0
      apply hne_z
      ext k
      have hwk_R : (w' k : ℝ) = 0 := congrFun h0 k
      have hwk : w' k = 0 := by exact_mod_cast hwk_R
      have hdiff0 : z₁ k - z₂ k = 0 := by rw [hw'_eq k, hwk, mul_zero]
      omega
    let x : Space d := (1 / 2 : ℝ) • castZ z₁ + (1 / 2 : ℝ) • (-castZ z₂)
    have hxK : x ∈ K :=
      hconv hz₁ (hsym _ hz₂) (by norm_num) (by norm_num) (by norm_num)
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hwx : castZ w' = ((2 : ℝ) / (m : ℝ)) • x := by
      ext k
      dsimp [x, castZ]
      have hzk : (z₁ k : ℝ) - (z₂ k : ℝ) = (m : ℝ) * (w' k : ℝ) := by
        exact_mod_cast hw'_eq k
      field_simp [hmR.ne']
      linarith
    have hle := mins_zero_le_of_mem_scale hd (div_pos two_pos hmR) ⟨w', rfl⟩ hw'_ne hxK hwx
    linarith
  have hcard : (modMap '' ZK).ncard ≤ (Set.univ : Set (Fin d → Fin m)).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  rw [hinj.ncard_image, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard

lemma bhw_general_of_floor_eq {d : ℕ} (hd : 0 < d) {K : Set (Space d)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K)
    (heq : Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨0, hd⟩ + 1) =
      Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ + 1)) :
    ((K ∩ lattice (LinearEquiv.refl ℝ (Space d))).ncard : ℤ) ≤
      ∏ i : Fin d, Int.floor (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i + 1) := by
  let L₀ := lattice (LinearEquiv.refl ℝ (Space d))
  let mins := successiveMin K L₀
  have hm0_pos : 0 < mins ⟨0, hd⟩ := successiveMin_pos hK hconv hne hsym ⟨0, hd⟩
  let M : ℤ := Int.floor (2 / mins ⟨0, hd⟩ + 1)
  have hM_ge : (1 : ℤ) ≤ M := one_le_floor_two_div_add_one hm0_pos
  have hM_pos_R : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hM_ge)
  let m : ℕ := M.toNat
  have hm_pos : 0 < m := by omega
  have hm_eq : (m : ℤ) = M := Int.toNat_of_nonneg (by omega)
  have hlt : (2 : ℝ) / (m : ℝ) < mins ⟨0, hd⟩ := by
    have hfl : 2 / mins ⟨0, hd⟩ < (M : ℝ) := by
      have h1 : 2 / mins ⟨0, hd⟩ + 1 < (M : ℝ) + 1 := Int.lt_floor_add_one _
      linarith
    have hmR : (m : ℝ) = (M : ℝ) := by exact_mod_cast hm_eq
    rw [hmR, div_lt_iff₀ hM_pos_R, mul_comm]
    exact (div_lt_iff₀ hm0_pos).1 hfl
  have hncard : (K ∩ L₀).ncard ≤ m ^ d :=
    ncard_le_pow_of_two_div_lt_mins_zero hd hconv hsym hm_pos hlt
  have hall : ∀ i : Fin d, Int.floor (2 / mins i + 1) = M := by
    intro i
    have hi_pos : 0 < mins i := successiveMin_pos hK hconv hne hsym i
    have h0i : mins ⟨0, hd⟩ ≤ mins i :=
      successiveMin_mono hK hconv hne hsym (show (⟨0, hd⟩ : Fin d) ≤ i from Nat.zero_le i.val)
    have hid : mins i ≤ mins ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ :=
      successiveMin_mono hK hconv hne hsym (by change i.val ≤ d - 1; omega)
    have hle1 : Int.floor (2 / mins i + 1) ≤ M := by
      apply Int.floor_mono
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hm0_pos h0i]
    have hle2 : M ≤ Int.floor (2 / mins i + 1) := by
      dsimp [M, mins, L₀]
      rw [heq]
      apply Int.floor_mono
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hi_pos hid]
    omega
  calc ((K ∩ L₀).ncard : ℤ) ≤ ((m ^ d : ℕ) : ℤ) := by exact_mod_cast hncard
    _ = (m : ℤ) ^ d := by push_cast; rfl
    _ = M ^ d := by rw [hm_eq]
    _ = ∏ _i : Fin d, M := by simp
    _ = ∏ i : Fin d, Int.floor (2 / mins i + 1) := by
          refine Finset.prod_congr rfl fun i _ => (hall i).symm

lemma ncard_le_two_mul_pow_sub_one_of_strictConvex {d : ℕ} (hd : 0 < d) {K : Set (Space d)}
    (hK : IsCompact K) (hsc : StrictConvex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) {c : ℕ} (hc : 0 < c)
    (hmin : (2 : ℝ) / (c : ℝ) ≤
      successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨0, hd⟩) :
    (K ∩ lattice (LinearEquiv.refl ℝ (Space d))).ncard ≤ 2 * c ^ d - 1 := by
  have hconv : Convex ℝ K := hsc.convex
  have h0K : (0 : Space d) ∈ K := zero_mem_of_symm hconv hne hsym
  let castZ : (Fin d → ℤ) → Space d := fun z k => (z k : ℝ)
  have hcastZ_inj : Function.Injective castZ := by
    intro z₁ z₂ h
    ext k
    exact Int.cast_injective (congrFun h k)
  let ZK : Set (Fin d → ℤ) := castZ ⁻¹' K
  have himg : castZ '' ZK = K ∩ lattice (LinearEquiv.refl ℝ (Space d)) := by
    ext v
    constructor
    · rintro ⟨z, hzK, rfl⟩
      exact ⟨hzK, z, rfl⟩
    · rintro ⟨hvK, z, rfl⟩
      exact ⟨z, hvK, rfl⟩
  have hZK_fin : ZK.Finite :=
    Set.Finite.of_finite_image (himg.symm ▸ bounded_inter_stdLattice_finite hK.isBounded)
      hcastZ_inj.injOn
  let FZ : Finset (Fin d → ℤ) := hZK_fin.toFinset
  have hFZ_coe : (FZ : Set (Fin d → ℤ)) = ZK := Set.Finite.coe_toFinset hZK_fin
  rw [← himg, Set.ncard_image_of_injective _ hcastZ_inj, ← hFZ_coe, Set.ncard_coe_finset]
  have hcZ : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc
  let modMap : (Fin d → ℤ) → (Fin d → Fin c) := fun z k =>
    ⟨(z k % (c : ℤ)).toNat, by
      have hlt : z k % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos (z k) hcZ
      omega⟩
  let r₀ : Fin d → Fin c := modMap 0
  have hzero_fib : (FZ.filter fun z => modMap z = r₀).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro z₁ hz₁ z₂ hz₂
    suffices ∀ z ∈ FZ.filter (fun z => modMap z = r₀), z = 0 from
      (this z₁ hz₁).trans (this z₂ hz₂).symm
    intro z hz
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hz
    by_contra hz_ne
    let w : Fin d → ℤ := fun k => z k / (c : ℤ)
    have hw_eq : ∀ k : Fin d, z k = (c : ℤ) * w k := fun k => by
      have hk := congrArg (fun f : Fin d → Fin c => (f k).val) hz.2
      dsimp [modMap, r₀] at hk
      have h0z : 0 ≤ z k % (c : ℤ) := Int.emod_nonneg _ hcZ.ne'
      have hmod : z k % (c : ℤ) = 0 := by omega
      exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)).symm
    have hw_ne : castZ w ≠ 0 := by
      intro h0
      apply hz_ne
      ext k
      have hwk_R : (w k : ℝ) = 0 := congrFun h0 k
      have hwk : w k = 0 := by exact_mod_cast hwk_R
      have hzk0 : z k = 0 := by rw [hw_eq k, hwk, mul_zero]
      exact hzk0
    have hcast_ne : castZ z ≠ 0 := fun h0 => hz_ne (hcastZ_inj (by
      ext k; simpa [castZ] using congrFun h0 k))
    have hint : (1 / 2 : ℝ) • castZ z + (1 / 2 : ℝ) • (0 : Space d) ∈ interior K :=
      hsc hz.1 h0K hcast_ne (by norm_num) (by norm_num) (by norm_num)
    have hscale : ((c : ℝ) / 2) • castZ w ∈ interior K := by
      convert hint using 1
      ext k
      dsimp [castZ]
      have hzk : (z k : ℝ) = (c : ℝ) * (w k : ℝ) := by exact_mod_cast hw_eq k
      linarith
    have hlt := mins_zero_lt_of_mem_interior_scale hd (by positivity : 0 < (c : ℝ) / 2)
      ⟨w, rfl⟩ hw_ne hscale
    rw [one_div_div] at hlt
    linarith
  have hany_fib : ∀ r : Fin d → Fin c, (FZ.filter fun z => modMap z = r).card ≤ 2 := by
    intro r
    by_cases hne_fib : (FZ.filter fun z => modMap z = r).Nonempty
    · rcases hne_fib with ⟨z₀, hz₀⟩
      have hsub : (FZ.filter fun z => modMap z = r) ⊆ ({z₀, -z₀} : Finset (Fin d → ℤ)) := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases hzz₀ : z = z₀
        · exact Or.inl hzz₀
        · right
          by_contra hzne
          rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hz hz₀
          let w : Fin d → ℤ := fun k => (z₀ k - z k) / (c : ℤ)
          have hw_eq : ∀ k : Fin d, z₀ k - z k = (c : ℤ) * w k := fun k => by
            have hk := congrArg (fun f : Fin d → Fin c => (f k).val) (hz₀.2.trans hz.2.symm)
            dsimp [modMap] at hk
            have h0₁ : 0 ≤ z₀ k % (c : ℤ) := Int.emod_nonneg _ hcZ.ne'
            have h0₂ : 0 ≤ z k % (c : ℤ) := Int.emod_nonneg _ hcZ.ne'
            have hmod : (z₀ k - z k) % (c : ℤ) = 0 := by
              rw [Int.sub_emod]
              have : z₀ k % (c : ℤ) = z k % (c : ℤ) := by omega
              simp [this]
            exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)).symm
          have hw_ne : castZ w ≠ 0 := by
            intro h0
            apply hzz₀
            ext k
            have hwk_R : (w k : ℝ) = 0 := congrFun h0 k
            have hwk : w k = 0 := by exact_mod_cast hwk_R
            have hdiff0 : z₀ k - z k = 0 := by rw [hw_eq k, hwk, mul_zero]
            omega
          have hcast_ne : castZ z₀ ≠ -castZ z := by
            intro heq_neg
            apply hzne
            ext k
            have hkR : (z₀ k : ℝ) = -(z k : ℝ) := by simpa [castZ] using congrFun heq_neg k
            have hkZ : z₀ k = -(z k) := by exact_mod_cast hkR
            change z k = -(z₀ k)
            omega
          have hint : (1 / 2 : ℝ) • castZ z₀ + (1 / 2 : ℝ) • (-castZ z) ∈ interior K :=
            hsc hz₀.1 (hsym _ hz.1) hcast_ne (by norm_num) (by norm_num) (by norm_num)
          have hscale : ((c : ℝ) / 2) • castZ w ∈ interior K := by
            convert hint using 1
            ext k
            dsimp [castZ]
            have hzk : (z₀ k : ℝ) - (z k : ℝ) = (c : ℝ) * (w k : ℝ) := by exact_mod_cast hw_eq k
            linarith
          have hlt := mins_zero_lt_of_mem_interior_scale hd (by positivity : 0 < (c : ℝ) / 2)
            ⟨w, rfl⟩ hw_ne hscale
          rw [one_div_div] at hlt
          linarith
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le z₀ {-z₀})
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne_fib]
      simp
  have hsum : FZ.card = ∑ r : Fin d → Fin c, (FZ.filter fun z => modMap z = r).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := modMap) (t := Finset.univ)]
    intro z _
    exact Finset.mem_univ _
  rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
  have hrest : ∑ r ∈ Finset.univ.erase r₀, (FZ.filter fun z => modMap z = r).card ≤
      2 * (c ^ d - 1) := by
    calc ∑ r ∈ Finset.univ.erase r₀, (FZ.filter fun z => modMap z = r).card
        ≤ ∑ _r ∈ Finset.univ.erase r₀, 2 := Finset.sum_le_sum fun r _ => hany_fib r
      _ = (Finset.univ.erase r₀).card * 2 := by simp
      _ = 2 * (c ^ d - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  have hpow_pos : 1 ≤ c ^ d := Nat.one_le_pow d c hc
  omega

lemma bhw_strict_of_ceil_eq {d : ℕ} (hd : 0 < d) {K : Set (Space d)}
    (hK : IsCompact K) (hsc : StrictConvex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K)
    (heq : Int.ceil (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨0, hd⟩) =
      Int.ceil (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)) :
    ((K ∩ lattice (LinearEquiv.refl ℝ (Space d))).ncard : ℤ) ≤
      2 * (∏ i : Fin d, Int.ceil (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i)) - 1 := by
  have hconv : Convex ℝ K := hsc.convex
  let L₀ := lattice (LinearEquiv.refl ℝ (Space d))
  let mins := successiveMin K L₀
  have hm0_pos : 0 < mins ⟨0, hd⟩ := successiveMin_pos hK hconv hne hsym ⟨0, hd⟩
  let C : ℤ := Int.ceil (2 / mins ⟨0, hd⟩)
  have hC_ge : (1 : ℤ) ≤ C := one_le_ceil_two_div hm0_pos
  have hC_pos_R : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hC_ge)
  let c : ℕ := C.toNat
  have hc_pos : 0 < c := by omega
  have hc_eq : (c : ℤ) = C := Int.toNat_of_nonneg (by omega)
  have hle_min : (2 : ℝ) / (c : ℝ) ≤ mins ⟨0, hd⟩ := by
    have hcl : 2 / mins ⟨0, hd⟩ ≤ (C : ℝ) := Int.le_ceil _
    have hcR : (c : ℝ) = (C : ℝ) := by exact_mod_cast hc_eq
    rw [hcR, div_le_iff₀ hC_pos_R, mul_comm]
    exact (div_le_iff₀ hm0_pos).1 hcl
  have hncard : (K ∩ L₀).ncard ≤ 2 * c ^ d - 1 :=
    ncard_le_two_mul_pow_sub_one_of_strictConvex hd hK hsc hne hsym hc_pos hle_min
  have hall : ∀ i : Fin d, Int.ceil (2 / mins i) = C := by
    intro i
    have hi_pos : 0 < mins i := successiveMin_pos hK hconv hne hsym i
    have h0i : mins ⟨0, hd⟩ ≤ mins i :=
      successiveMin_mono hK hconv hne hsym (show (⟨0, hd⟩ : Fin d) ≤ i from Nat.zero_le i.val)
    have hid : mins i ≤ mins ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ :=
      successiveMin_mono hK hconv hne hsym (by change i.val ≤ d - 1; omega)
    have hle1 : Int.ceil (2 / mins i) ≤ C := by
      apply Int.ceil_mono
      exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hm0_pos h0i
    have hle2 : C ≤ Int.ceil (2 / mins i) := by
      dsimp [C, mins, L₀]
      rw [heq]
      apply Int.ceil_mono
      exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hi_pos hid
    omega
  have hpow_pos : 1 ≤ c ^ d := Nat.one_le_pow d c hc_pos
  have hcast : ((2 * c ^ d - 1 : ℕ) : ℤ) = 2 * C ^ d - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_pow, hc_eq]
    norm_num
  calc ((K ∩ L₀).ncard : ℤ) ≤ ((2 * c ^ d - 1 : ℕ) : ℤ) := by exact_mod_cast hncard
    _ = 2 * C ^ d - 1 := hcast
    _ = 2 * (∏ _i : Fin d, C) - 1 := by simp
    _ = 2 * (∏ i : Fin d, Int.ceil (2 / mins i)) - 1 := by
          congr 2
          exact Finset.prod_congr rfl fun i _ => (hall i).symm

/-- Unconditional closure of dimension d = 1 for both conjuncts of Conjecture 2.1. -/
theorem main_dim_one (B : Space 1 ≃ₗ[ℝ] Space 1) (K : Set (Space 1))
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) :
    let points := (K ∩ lattice B).ncard
    let mins := successiveMin K (lattice B)
    ((points : ℤ) ≤ ∏ i : Fin 1, Int.floor (2 / mins i + 1)) ∧
    (StrictConvex ℝ K → (points : ℤ) ≤ 2 * (∏ i : Fin 1, Int.ceil (2 / mins i)) - 1) := by
  dsimp only
  rw [← ncard_inter_lattice_preimage B K]
  have hmins : ∀ i : Fin 1,
      successiveMin K (lattice B) i =
        successiveMin (B ⁻¹' K) (lattice (LinearEquiv.refl ℝ (Space 1))) i :=
    fun i => (successiveMin_preimage_equiv B K i).symm
  simp_rw [hmins]
  have hK' : IsCompact (B ⁻¹' K) := isCompact_preimage_equiv B hK
  have hconv' : Convex ℝ (B ⁻¹' K) := hconv.linear_preimage B.toLinearMap
  have hne' : (interior (B ⁻¹' K)).Nonempty := interior_preimage_equiv_nonempty B hne
  have hsym' : ∀ x ∈ B ⁻¹' K, -x ∈ B ⁻¹' K := fun x hx => by
    change B (-x) ∈ K
    rw [map_neg]
    exact hsym (B x) hx
  exact ⟨bhw_general_of_floor_eq zero_lt_one hK' hconv' hne' hsym' rfl,
    fun hsc => bhw_strict_of_ceil_eq zero_lt_one hK' (strictConvex_preimage_equiv B hsc)
      hne' hsym' rfl⟩

/-- Unconditional proof of arXiv:2603.00007 Theorem 3 (axis-aligned boxes on Z^d). -/
theorem bhw_axis_aligned_box {d : ℕ} (α : Fin d → ℝ) (hα_pos : ∀ i, 0 < α i)
    (hα_anti : Antitone α) :
    let K : Set (Space d) := {x | ∀ i : Fin d, |x i| ≤ α i}
    let L₀ := lattice (LinearEquiv.refl ℝ (Space d))
    ((K ∩ L₀).ncard : ℤ) ≤ ∏ i : Fin d, Int.floor (2 / successiveMin K L₀ i + 1) := by
  intro K L₀
  have hmins_le : ∀ i : Fin d, successiveMin K L₀ i ≤ 1 / α i := by
    intro i
    apply csInf_le ⟨0, fun r hr => hr.1.le⟩
    have hpos : 0 < 1 / α i := div_pos one_pos (hα_pos i)
    let emb : Fin (i.val + 1) ↪ Fin d :=
      ⟨fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩,
       fun j₁ j₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let v : Fin (i.val + 1) → Space d := fun j => Pi.single (emb j) (1 : ℝ)
    refine ⟨hpos, v, ?_, fun j => ⟨?_, α i • v j, ?_, ?_⟩⟩
    · convert (Pi.basisFun ℝ (Fin d)).linearIndependent.comp emb emb.injective using 1
      ext j k
      simp [v, Pi.basisFun_apply]
    · refine ⟨Pi.single (emb j) (1 : ℤ), ?_⟩
      ext k
      by_cases hk : k = emb j <;> simp [v, hk]
    · intro k
      by_cases hk : k = emb j
      · subst hk
        have hj_le_i : emb j ≤ i := by change j.val ≤ i.val; omega
        simp [v, abs_of_pos (hα_pos i), hα_anti hj_le_i]
      · simp [v, hk, (hα_pos k).le]
    · rw [smul_smul, one_div_mul_cancel (hα_pos i).ne', one_smul]
  let castZ : (Fin d → ℤ) → Space d := fun z k => (z k : ℝ)
  have hcastZ_inj : Function.Injective castZ := by
    intro z₁ z₂ h
    ext k
    exact Int.cast_injective (congrFun h k)
  let boxZ : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun k : Fin d => Finset.Icc (-Int.floor (α k)) (Int.floor (α k))
  have himg : (boxZ : Set (Fin d → ℤ)) = castZ ⁻¹' K := by
    ext z
    dsimp [boxZ, K, castZ]
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    refine forall_congr' fun k => ?_
    rw [Finset.mem_Icc, abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : -z k ≤ Int.floor (α k) := by omega
      have h1R : ((-z k : ℤ) : ℝ) ≤ α k := Int.le_floor.1 h1'
      push_cast at h1R
      exact ⟨by linarith, Int.le_floor.1 h2⟩
    · rintro ⟨h1, h2⟩
      have h1' : ((-z k : ℤ) : ℝ) ≤ α k := by push_cast; linarith
      exact ⟨by have := Int.le_floor.2 h1'; omega, Int.le_floor.2 h2⟩
  have hset_eq : K ∩ L₀ = castZ '' (boxZ : Set (Fin d → ℤ)) := by
    ext v
    rw [himg]
    constructor
    · rintro ⟨hvK, z, rfl⟩
      exact ⟨z, hvK, rfl⟩
    · rintro ⟨z, hzK, rfl⟩
      exact ⟨hzK, z, rfl⟩
  rw [hset_eq, Set.ncard_image_of_injective _ hcastZ_inj, Set.ncard_coe_finset,
    Fintype.card_piFinset, Nat.cast_prod]
  refine Finset.prod_le_prod (fun k _ => by
    have := Int.floor_nonneg.2 (hα_pos k).le
    rw [Int.card_Icc]
    omega) fun i _ => ?_
  have hfl_nonneg : 0 ≤ Int.floor (α i) := Int.floor_nonneg.2 (hα_pos i).le
  rw [Int.card_Icc]
  have hcard_eq : ((Int.floor (α i) + 1 - -Int.floor (α i)).toNat : ℤ) =
      2 * Int.floor (α i) + 1 := by omega
  rw [hcard_eq]
  have heq_pi : K = Set.univ.pi fun k => Set.Icc (-α k) (α k) := by
    ext x
    simp only [Set.mem_univ_pi, Set.mem_Icc, K, Set.mem_ofPred_eq, abs_le]
  have hbox_K : IsCompact K := heq_pi ▸ isCompact_univ_pi fun _ => isCompact_Icc
  have hbox_conv : Convex ℝ K := heq_pi ▸ convex_pi fun _ _ => convex_Icc _ _
  have hbox_ne : (interior K).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_interior]
    refine ⟨Set.univ.pi fun k => Set.Ioo (-α k) (α k), ?_,
      isOpen_set_pi Set.finite_univ fun k _ => isOpen_Ioo, fun k _ => ?_⟩
    · intro x hx k
      rw [abs_le]
      exact ⟨(hx k trivial).1.le, (hx k trivial).2.le⟩
    · simp [hα_pos k]
  have hbox_sym : ∀ x ∈ K, -x ∈ K := by
    intro x hx k
    simpa using hx k
  have hm_pos : 0 < successiveMin K L₀ i :=
    successiveMin_pos hbox_K hbox_conv hbox_ne hbox_sym i
  have h2α : 2 * α i ≤ 2 / successiveMin K L₀ i := by
    have h := hmins_le i
    rw [le_div_iff₀ hm_pos]
    calc 2 * α i * successiveMin K L₀ i
        ≤ 2 * α i * (1 / α i) :=
          mul_le_mul_of_nonneg_left h (mul_pos two_pos (hα_pos i)).le
      _ = 2 := by field_simp [(hα_pos i).ne']
  rw [Int.le_floor]
  push_cast
  have hfl_le : (Int.floor (α i) : ℝ) ≤ α i := Int.floor_le (α i)
  linarith

/-! ## Section 4: Smith Normal Form Sublattice Alignment and Dimensional Reduction -/

lemma exists_step_one_lt {d : ℕ} (hd : 2 ≤ d) (g : Fin d → ℝ)
    (h0 : g ⟨0, by omega⟩ ≤ 1) (hd1 : 1 < g ⟨d - 1, by omega⟩) :
    ∃ k : ℕ, ∃ hk : k < d, 0 < k ∧ g ⟨k - 1, by omega⟩ ≤ 1 ∧ 1 < g ⟨k, hk⟩ := by
  have haux : ∀ j : ℕ, (hj : j < d) → 1 < g ⟨j, hj⟩ →
      ∃ k : ℕ, ∃ hk : k < d, 0 < k ∧ g ⟨k - 1, by omega⟩ ≤ 1 ∧ 1 < g ⟨k, hk⟩ := by
    intro j
    induction j with
    | zero =>
        intro _ hj1
        linarith
    | succ m ih =>
        intro hm1 hgm1
        by_cases hm : 1 < g ⟨m, by omega⟩
        · exact ih (by omega) hm
        · exact ⟨m + 1, hm1, Nat.succ_pos m, le_of_not_gt hm, hgm1⟩
  exact haux (d - 1) (by omega) hd1

/-- Dimensional reduction theorem: if `mins 0 ≤ 1 < mins (d - 1)`, then `K ∩ ℤ^d` lies in a
saturated `k`-dimensional sublattice (`1 ≤ k < d`), which via Smith normal form over `ℤ`
is unimodularly equivalent to `ℤ^k` with non-decreasing successive-minimum bounds. -/
lemma dim_reduction_step {d : ℕ} (hd : 2 ≤ d) {K : Set (Space d)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K)
    (hle0 : successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨0, by omega⟩ ≤ 1)
    (hgt_last : 1 < successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) ⟨d - 1, by omega⟩) :
    let L₀ := lattice (LinearEquiv.refl ℝ (Space d))
    ∃ (n : ℕ) (_hn_pos : 0 < n) (hn_lt : n < d) (K_sub : Set (Space n)),
      IsCompact K_sub ∧ Convex ℝ K_sub ∧ (interior K_sub).Nonempty ∧
      (∀ y ∈ K_sub, -y ∈ K_sub) ∧
      (StrictConvex ℝ K → StrictConvex ℝ K_sub) ∧
      (K_sub ∩ lattice (LinearEquiv.refl ℝ (Space n))).ncard = (K ∩ L₀).ncard ∧
      ∀ j : Fin n,
        successiveMin K L₀ ⟨j.val, Nat.lt_trans j.isLt hn_lt⟩ ≤
          successiveMin K_sub (lattice (LinearEquiv.refl ℝ (Space n))) j := by
  intro L₀
  have h0K : (0 : Space d) ∈ K := zero_mem_of_symm hconv hne hsym
  obtain ⟨k, hk_lt, hk_pos, hmins_k1, hmins_k⟩ :=
    exists_step_one_lt hd (successiveMin K L₀) hle0 hgt_last
  let ik1 : Fin d := ⟨k - 1, by omega⟩
  have hik1_succ : ik1.val + 1 = k := by dsimp [ik1]; omega
  obtain ⟨v_raw, hli_raw, hv_raw⟩ := successiveMin_attained hK hconv hne hsym ik1
  let e_fin : Fin k ≃ Fin (ik1.val + 1) := finCongr hik1_succ.symm
  let v : Fin k → Space d := v_raw ∘ e_fin
  have hli_v : LinearIndependent ℝ v := hli_raw.comp e_fin e_fin.injective
  have hv_prop : ∀ m : Fin k, v m ∈ L₀ ∧
      ∃ x ∈ K, v m = successiveMin K L₀ ik1 • x := fun m => hv_raw (e_fin m)
  let V : Submodule ℝ (Space d) := Submodule.span ℝ (Set.range v)
  have hKL_sub_V : ∀ w ∈ K ∩ L₀, w ∈ V := by
    rintro w ⟨hwK, hwL⟩
    by_contra hwV
    let v_ext : Fin (k + 1) → Space d := Fin.cons w v
    have hli_ext : LinearIndependent ℝ v_ext :=
      linearIndependent_finCons.2 ⟨hli_v, hwV⟩
    have hv_ext : ∀ j : Fin (k + 1), v_ext j ∈ L₀ ∧ ∃ x ∈ K, v_ext j = (1 : ℝ) • x := by
      refine Fin.cases ?_ (fun m => ?_)
      · exact ⟨hwL, w, hwK, (one_smul ℝ w).symm⟩
      · rcases hv_prop m with ⟨hvmL, xm, hxmK, hvm_eq⟩
        have hr_pos : 0 < successiveMin K L₀ ik1 := successiveMin_pos hK hconv hne hsym ik1
        have hscaledK : successiveMin K L₀ ik1 • xm ∈ K := by
          simpa using hconv hxmK h0K hr_pos.le (sub_nonneg.2 hmins_k1) (add_sub_cancel _ _)
        exact ⟨hvmL, successiveMin K L₀ ik1 • xm, hscaledK, by simp [v_ext, hvm_eq]⟩
    have hle1 : successiveMin K L₀ ⟨k, hk_lt⟩ ≤ 1 := by
      apply csInf_le ⟨0, fun r hr => hr.1.le⟩
      exact ⟨one_pos, v_ext, hli_ext, hv_ext⟩
    linarith
  let castZₗ : (Fin d → ℤ) →ₗ[ℤ] Space d :=
    { toFun := fun z r => (z r : ℝ)
      map_add' := fun z₁ z₂ => by ext r; simp
      map_smul' := fun c z => by ext r; simp }
  let N : Submodule ℤ (Fin d → ℤ) := (V.restrictScalars ℤ).comap castZₗ
  let snf := N.smithNormalForm (Pi.basisFun ℤ (Fin d))
  rcases snf with ⟨n, bM, bN, f, a, hsnf⟩
  have hbM_in_N : ∀ s : Fin n, bM (f s) ∈ N := by
    intro s
    have hbN_ne : (bN s : Fin d → ℤ) ≠ 0 := fun h0 => bN.ne_zero s (Subtype.ext h0)
    have ha_ne : a s ≠ 0 := by
      intro ha0
      apply hbN_ne
      rw [hsnf s, ha0, zero_smul]
    have haR_ne : (a s : ℝ) ≠ 0 := by exact_mod_cast ha_ne
    have hmemV : castZₗ (bN s : Fin d → ℤ) ∈ V := (bN s).2
    have hsmulV : (a s : ℝ) • castZₗ (bM (f s)) ∈ V := by
      convert hmemV using 1
      ext r
      have hr := congrFun (hsnf s) r
      dsimp [castZₗ]
      simpa using congrArg (Int.cast : ℤ → ℝ) hr.symm
    change castZₗ (bM (f s)) ∈ V
    simpa [inv_smul_smul₀ haR_ne] using V.smul_mem (a s : ℝ)⁻¹ hsmulV
  have hrepr_zero : ∀ z ∈ N, ∀ t : Fin d, t ∉ Set.range f → (bM.repr z) t = 0 := by
    intro z hz t ht
    have hz_eq : z = ∑ s : Fin n, (bN.repr ⟨z, hz⟩ s) • (bN s : Fin d → ℤ) := by
      have h1 := congrArg (Subtype.val : N → (Fin d → ℤ)) (bN.sum_repr ⟨z, hz⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h1.symm
    rw [hz_eq, map_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro s _
    rw [hsnf s, smul_smul, map_smul, bM.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    have hne_ft : f s ≠ t := fun hft => ht ⟨s, hft⟩
    simp [hne_ft]
  let A : Matrix (Fin d) (Fin d) ℤ := fun r t => bM t r
  let A_inv : Matrix (Fin d) (Fin d) ℤ := fun t r => (bM.repr (Pi.single r 1)) t
  have hAA_inv : A * A_inv = 1 := by
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ t : Fin d, (bM.repr (Pi.single r₂ 1) t) • bM t) r₁ =
        (Pi.single r₂ (1 : ℤ) : Fin d → ℤ) r₁ :=
      congrFun (bM.sum_repr (Pi.single r₂ 1)) r₁
    have hsum' : ∑ t : Fin d, bM t r₁ * (bM.repr (Pi.single r₂ 1)) t =
        (∑ t : Fin d, (bM.repr (Pi.single r₂ 1) t) • bM t) r₁ := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [mul_comm]
    rw [hsum', hsum]
    by_cases h : r₁ = r₂ <;> simp [h]
  have hA_invA : A_inv * A = 1 := by
    ext t₁ t₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hbM_expand : bM t₂ = ∑ r : Fin d, (bM t₂ r) • Pi.single r (1 : ℤ) := by
      ext r₀
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    have hrepr : (bM.repr (∑ r : Fin d, (bM t₂ r) • Pi.single r (1 : ℤ))) t₁ =
        (bM.repr (bM t₂)) t₁ := congrArg (fun g => g t₁) (congrArg bM.repr hbM_expand.symm)
    rw [map_sum, Finsupp.finsetSum_apply] at hrepr
    simp_rw [map_smul] at hrepr
    have hsum' : ∑ r : Fin d, (bM.repr (Pi.single r 1)) t₁ * bM t₂ r =
        ∑ r : Fin d, ((bM t₂ r) • bM.repr (Pi.single r 1)) t₁ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [mul_comm]
    rw [hsum', hrepr, bM.repr_self, Finsupp.single_apply]
    by_cases h : t₂ = t₁
    · subst h; simp
    · have h' : t₁ ≠ t₂ := Ne.symm h
      simp [h, h']
  let AR : Matrix (Fin d) (Fin d) ℝ := A.map (Int.castRingHom ℝ)
  let AR_inv : Matrix (Fin d) (Fin d) ℝ := A_inv.map (Int.castRingHom ℝ)
  have hAR_mul : AR * AR_inv = 1 := by
    rw [← Matrix.map_mul, hAA_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hAR_inv_mul : AR_inv * AR = 1 := by
    rw [← Matrix.map_mul, hA_invA, Matrix.map_one _ (map_zero _) (map_one _)]
  let U : Space d ≃ₗ[ℝ] Space d :=
    { Matrix.toLin' AR with
      invFun := Matrix.toLin' AR_inv
      left_inv := fun x => by
        change AR_inv.mulVec (AR.mulVec x) = x
        rw [Matrix.mulVec_mulVec, hAR_inv_mul, Matrix.one_mulVec]
      right_inv := fun x => by
        change AR.mulVec (AR_inv.mulVec x) = x
        rw [Matrix.mulVec_mulVec, hAR_mul, Matrix.one_mulVec] }
  have hU_single : ∀ t : Fin d, U (Pi.single t (1 : ℝ) : Space d) = castZₗ (bM t) := by
    intro t
    ext r
    change (AR.mulVec (Pi.single t (1 : ℝ) : Space d)) r = (bM t r : ℝ)
    rw [Matrix.mulVec, dotProduct]
    simp [Pi.single_apply]
    rfl
  have hU_castZ : ∀ c : Fin d → ℤ, U (castZₗ c) = castZₗ (∑ t : Fin d, c t • bM t) := by
    intro c
    ext r
    change (AR.mulVec (castZₗ c)) r = ((∑ t : Fin d, c t • bM t) r : ℝ)
    rw [Matrix.mulVec, dotProduct, Finset.sum_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    change (bM t r : ℝ) * (c t : ℝ) = ((c t * bM t r : ℤ) : ℝ)
    push_cast
    ring
  have hUsym_castZ : ∀ z : Fin d → ℤ, U.symm (castZₗ z) = castZₗ (fun t => (bM.repr z) t) := by
    intro z
    apply U.injective
    rw [U.apply_symm_apply, hU_castZ]
    congr 1
    exact (bM.sum_repr z).symm
  have hU_preimage_L₀ : U ⁻¹' L₀ = L₀ := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨fun t => (bM.repr z) t, ?_⟩
      have h1 : x = U.symm (castZₗ z) := U.eq_symm_apply.2 hz.symm
      rw [h1, hUsym_castZ]
      rfl
    · rintro ⟨c, rfl⟩
      exact ⟨∑ t : Fin d, c t • bM t, (hU_castZ c).symm⟩
  let emb_f : Space n →ₗ[ℝ] Space d :=
    { toFun := fun y => ∑ s : Fin n, y s • Pi.single (f s) (1 : ℝ)
      map_add' := fun y₁ y₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y => by simp [Finset.smul_sum, smul_smul] }
  let proj_f : Space d →ₗ[ℝ] Space n :=
    { toFun := fun x s => x (f s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hproj_emb : ∀ y : Space n, proj_f (emb_f y) = y := by
    intro y
    ext s
    change (∑ s' : Fin n, y s' • Pi.single (f s') (1 : ℝ)) (f s) = y s
    rw [Finset.sum_apply]
    simp [Pi.single_apply, f.injective.eq_iff]
  have hemb_inj : Function.Injective emb_f := Function.LeftInverse.injective hproj_emb
  have hemb_proj_of_supp : ∀ x : Space d, (∀ t : Fin d, t ∉ Set.range f → x t = 0) →
      emb_f (proj_f x) = x := by
    intro x hx
    ext t
    change (∑ s : Fin n, x (f s) • Pi.single (f s) (1 : ℝ)) t = x t
    rw [Finset.sum_apply]
    by_cases ht : t ∈ Set.range f
    · rcases ht with ⟨s₀, rfl⟩
      simp [Pi.single_apply, f.injective.eq_iff]
    · rw [hx t ht]
      apply Finset.sum_eq_zero
      intro s _
      have hne_st : f s ≠ t := fun h => ht ⟨s, h⟩
      simp [hne_st]
  have hn_le_k : n ≤ k := by
    let _ := Classical.decEq (Space d)
    let u_n : Fin n → Space d := fun s => U (emb_f (Pi.single s (1 : ℝ)))
    have hli_un : LinearIndependent ℝ u_n := by
      have hli1 : LinearIndependent ℝ (fun s : Fin n => emb_f (Pi.single s (1 : ℝ))) := by
        refine (LinearMap.linearIndependent_iff emb_f (LinearMap.ker_eq_bot.2 hemb_inj)).2 ?_
        have hfun : (fun s : Fin n => (Pi.single s (1 : ℝ) : Space n)) = ⇑(Pi.basisFun ℝ (Fin n)) := by
          ext s r
          simp [Pi.basisFun_apply]
        rw [hfun]
        exact (Pi.basisFun ℝ (Fin n)).linearIndependent
      exact (LinearMap.linearIndependent_iff U.toLinearMap (LinearEquiv.ker U)).2 hli1
    let wFin : Finset (Space d) := Finset.univ.image v
    have hrange_un : Set.range u_n ≤ Submodule.span ℝ (wFin : Set (Space d)) := by
      have hwFin : (wFin : Set (Space d)) = Set.range v := by simp [wFin]
      rw [hwFin]
      rintro _ ⟨s, rfl⟩
      have hemb_single : emb_f (Pi.single s (1 : ℝ) : Space n) =
          (Pi.single (f s) (1 : ℝ) : Space d) := by
        ext t
        change (∑ s' : Fin n, ((Pi.single s (1 : ℝ) : Space n) s') •
            (Pi.single (f s') (1 : ℝ) : Space d)) t =
          (Pi.single (f s) (1 : ℝ) : Space d) t
        rw [Finset.sum_apply, Finset.sum_eq_single s
          (fun x _ hx => by simp [Pi.single_apply, hx]) (by simp)]
        simp [Pi.single_apply]
      dsimp [u_n]
      rw [hemb_single, hU_single (f s)]
      exact hbM_in_N s
    have hcard_le := linearIndependent_le_span_aux' u_n hli_un (wFin : Set (Space d)) hrange_un
    simp only [Fintype.card_fin, Finset.coe_sort_coe, Fintype.card_coe] at hcard_le
    exact hcard_le.trans (Finset.card_image_le.trans (by simp))
  have hk_le_n : k ≤ n := by
    let _ := Classical.decEq (Space n)
    let v_sub : Fin k → Space n := fun m => proj_f (U.symm (v m))
    have hv_eq_emb : ∀ m : Fin k, emb_f (v_sub m) = U.symm (v m) := by
      intro m
      rcases (hv_prop m).1 with ⟨zm, hzm⟩
      have hcz : castZₗ zm = v m := hzm
      have hzmN : zm ∈ N := by
        change castZₗ zm ∈ V
        rw [hcz]
        exact Submodule.subset_span ⟨m, rfl⟩
      apply hemb_proj_of_supp
      intro t ht
      have h1 : U.symm (v m) = castZₗ (fun r => (bM.repr zm) r) := by
        rw [← hcz, hUsym_castZ]
      rw [h1]
      change ((bM.repr zm t : ℤ) : ℝ) = 0
      rw [hrepr_zero zm hzmN t ht]
      simp
    have hli_vsub : LinearIndependent ℝ v_sub := by
      apply (LinearMap.linearIndependent_iff emb_f (LinearMap.ker_eq_bot.2 hemb_inj)).1
      have hcomp : emb_f ∘ v_sub = U.symm ∘ v := funext hv_eq_emb
      rw [hcomp]
      exact (LinearMap.linearIndependent_iff U.symm.toLinearMap (LinearEquiv.ker U.symm)).2 hli_v
    let wBasis : Finset (Space n) := Finset.univ.image (⇑(Pi.basisFun ℝ (Fin n)))
    have hspan_top : Set.range v_sub ≤ Submodule.span ℝ (wBasis : Set (Space n)) := by
      have hwB : (wBasis : Set (Space n)) = Set.range (⇑(Pi.basisFun ℝ (Fin n))) := by
        ext y
        simp [wBasis]
      rw [hwB, (Pi.basisFun ℝ (Fin n)).span_eq]
      exact le_top
    have hcard_le := linearIndependent_le_span_aux' v_sub hli_vsub (wBasis : Set (Space n)) hspan_top
    simp only [Fintype.card_fin, Finset.coe_sort_coe, Fintype.card_coe] at hcard_le
    exact hcard_le.trans (Finset.card_image_le.trans (by simp))
  have hn_eq_k : n = k := le_antisymm hn_le_k hk_le_n
  have hn_pos : 0 < n := hn_eq_k ▸ hk_pos
  have hn_lt : n < d := hn_eq_k ▸ hk_lt
  let K' : Set (Space d) := U ⁻¹' K
  have hK'_comp : IsCompact K' := isCompact_preimage_equiv U hK
  have hK'_conv : Convex ℝ K' := hconv.linear_preimage U.toLinearMap
  have hK'_ne : (interior K').Nonempty := interior_preimage_equiv_nonempty U hne
  have hK'_sym : ∀ x ∈ K', -x ∈ K' := fun x hx => by
    change U (-x) ∈ K
    rw [map_neg]
    exact hsym (U x) hx
  let K_sub : Set (Space n) := emb_f ⁻¹' K'
  have hKsub_closed : IsClosed K_sub :=
    hK'_comp.isClosed.preimage emb_f.continuous_of_finiteDimensional
  have hKsub_bdd : Bornology.IsBounded K_sub := by
    rcases hK'_comp.isBounded.subset_closedBall 0 with ⟨R, hR⟩
    refine (Metric.isBounded_closedBall (x := (0 : Space n)) (r := max R 0)).subset fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hy_norm : ‖y‖ ≤ ‖emb_f y‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro s
      have hps : y s = emb_f y (f s) := (congrFun (hproj_emb y) s).symm
      rw [hps]
      exact norm_le_pi_norm (emb_f y) (f s)
    have hemb_R : ‖emb_f y‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    exact (hy_norm.trans hemb_R).trans (le_max_left R 0)
  have hKsub_comp : IsCompact K_sub :=
    Metric.isCompact_iff_isClosed_bounded.2 ⟨hKsub_closed, hKsub_bdd⟩
  have hKsub_conv : Convex ℝ K_sub := hK'_conv.linear_preimage emb_f
  have hKsub_ne : (interior K_sub).Nonempty := by
    refine ⟨0, ?_⟩
    apply preimage_interior_subset_interior_preimage emb_f.continuous_of_finiteDimensional
    simpa using zero_mem_interior_of_symm hK'_conv hK'_ne hK'_sym
  have hKsub_sym : ∀ y ∈ K_sub, -y ∈ K_sub := fun y hy => by
    change emb_f (-y) ∈ K'
    rw [map_neg]
    exact hK'_sym (emb_f y) hy
  have hKsub_sc : StrictConvex ℝ K → StrictConvex ℝ K_sub := fun hsc =>
    (strictConvex_preimage_equiv U hsc).linear_preimage emb_f
      emb_f.continuous_of_finiteDimensional hemb_inj
  have hemb_L₀ : ∀ y ∈ lattice (LinearEquiv.refl ℝ (Space n)), emb_f y ∈ L₀ := by
    rintro _ ⟨w, rfl⟩
    refine ⟨∑ s : Fin n, w s • (Pi.single (f s) (1 : ℤ) : Fin d → ℤ), ?_⟩
    ext t
    change ((∑ s : Fin n, w s • (Pi.single (f s) (1 : ℤ) : Fin d → ℤ)) t : ℝ) =
      (∑ s : Fin n, (w s : ℝ) • Pi.single (f s) (1 : ℝ)) t
    rw [Finset.sum_apply, Finset.sum_apply]
    simp [Pi.single_apply]
  have himg_inter : emb_f '' (K_sub ∩ lattice (LinearEquiv.refl ℝ (Space n))) = K' ∩ L₀ := by
    ext x
    constructor
    · rintro ⟨y, ⟨hyK, hyL⟩, rfl⟩
      exact ⟨hyK, hemb_L₀ y hyL⟩
    · rintro ⟨hxK', c, rfl⟩
      let z : Fin d → ℤ := ∑ t : Fin d, c t • bM t
      have hUx : U (fun i : Fin d => (c i : ℝ)) = castZₗ z := hU_castZ c
      have hzK : castZₗ z ∈ K := by
        have h1 : U (fun i : Fin d => (c i : ℝ)) ∈ K := hxK'
        rwa [hUx] at h1
      have hzV : castZₗ z ∈ V := hKL_sub_V (castZₗ z) ⟨hzK, z, rfl⟩
      have hc_eq : ∀ t : Fin d, (bM.repr z) t = c t := fun t => by
        dsimp [z]
        rw [map_sum, Finsupp.finsetSum_apply]
        simp_rw [map_smul, bM.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
        simp
      have hx_supp : ∀ t : Fin d, t ∉ Set.range f → ((fun i : Fin d => (c i : ℝ)) t) = 0 := by
        intro t ht
        have hct0 : c t = 0 := by
          rw [← hc_eq t]
          exact hrepr_zero z hzV t ht
        simp [hct0]
      let y : Space n := proj_f (fun i : Fin d => (c i : ℝ))
      have hemb_y : emb_f y = (fun i : Fin d => (c i : ℝ)) := hemb_proj_of_supp _ hx_supp
      refine ⟨y, ⟨?_, ⟨fun s => c (f s), rfl⟩⟩, hemb_y⟩
      change emb_f y ∈ K'
      rwa [hemb_y]
  have hncard_eq : (K_sub ∩ lattice (LinearEquiv.refl ℝ (Space n))).ncard = (K ∩ L₀).ncard := by
    have hK'_ncard : (K' ∩ L₀).ncard = (K ∩ L₀).ncard := by
      have himgU : U '' (K' ∩ L₀) = K ∩ L₀ := by
        ext x
        constructor
        · rintro ⟨y, ⟨hyK', hyL⟩, rfl⟩
          have hyU : U y ∈ L₀ := by
            have : U.symm (U y) ∈ U ⁻¹' L₀ := by rwa [U.symm_apply_apply, hU_preimage_L₀]
            simpa using this
          exact ⟨hyK', hyU⟩
        · rintro ⟨hxK, hxL⟩
          refine ⟨U.symm x, ⟨by simpa [K'] using hxK, ?_⟩, U.apply_symm_apply x⟩
          rw [← hU_preimage_L₀]
          simpa using hxL
      rw [← himgU, Set.ncard_image_of_injective _ U.injective]
    rw [← hK'_ncard, ← himg_inter, Set.ncard_image_of_injective _ hemb_inj]
  have hmins_bound : ∀ j : Fin n,
      successiveMin K L₀ ⟨j.val, Nat.lt_trans j.isLt hn_lt⟩ ≤
        successiveMin K_sub (lattice (LinearEquiv.refl ℝ (Space n))) j := by
    intro j
    let jd : Fin d := ⟨j.val, Nat.lt_trans j.isLt hn_lt⟩
    have hK'_min_eq : successiveMin K' L₀ jd = successiveMin K L₀ jd := by
      have hlatU : lattice U = L₀ := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          exact ⟨∑ t : Fin d, y t • bM t, (hU_castZ y).symm⟩
        · rintro ⟨z, rfl⟩
          refine ⟨fun t => (bM.repr z) t, ?_⟩
          have h1 : castZₗ (fun t => (bM.repr z) t) = U.symm (castZₗ z) := (hUsym_castZ z).symm
          change U (castZₗ (fun t => (bM.repr z) t)) = castZₗ z
          rw [h1, U.apply_symm_apply]
      have := successiveMin_preimage_equiv U K jd
      rwa [hlatU] at this
    rw [← hK'_min_eq]
    rcases admissible_lower_bound hK'_comp with ⟨c_lb, _, hc_lb⟩
    apply csInf_le_csInf ⟨c_lb, fun r hr => hc_lb jd r hr⟩
      (admissible_nonempty hKsub_conv hKsub_ne hKsub_sym j)
    rintro r ⟨hr_pos, w_sub, hli_w, hw_sub⟩
    refine ⟨hr_pos, emb_f ∘ w_sub, ?_, fun m => ?_⟩
    · exact (LinearMap.linearIndependent_iff emb_f (LinearMap.ker_eq_bot.2 hemb_inj)).2 hli_w
    · rcases hw_sub m with ⟨hwL, y_sub, hyKsub, hwy⟩
      exact ⟨hemb_L₀ _ hwL, emb_f y_sub, hyKsub, by simpa [Function.comp_apply, map_smul] using congrArg emb_f hwy⟩
  exact ⟨n, hn_pos, hn_lt, K_sub, hKsub_comp, hKsub_conv, hKsub_ne, hKsub_sym,
    hKsub_sc, hncard_eq, hmins_bound⟩

/-! ## Section 5: Strong Induction on Dimension and Main Reduction Theorem -/

lemma main_stdLattice (hH1 : H1) (hH2 : H2) :
    ∀ d : ℕ, 0 < d → ∀ K : Set (Space d),
      IsCompact K → Convex ℝ K → (interior K).Nonempty → (∀ x ∈ K, -x ∈ K) →
      let L₀ := lattice (LinearEquiv.refl ℝ (Space d))
      let points := (K ∩ L₀).ncard
      let mins := successiveMin K L₀
      ((points : ℤ) ≤ ∏ i : Fin d, Int.floor (2 / mins i + 1)) ∧
      (StrictConvex ℝ K → (points : ℤ) ≤ 2 * (∏ i : Fin d, Int.ceil (2 / mins i)) - 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro hd K hK hconv hne hsym
      dsimp only
      let L₀ := lattice (LinearEquiv.refl ℝ (Space d))
      let mins := successiveMin K L₀
      by_cases hd1 : d = 1
      · subst hd1
        exact ⟨bhw_general_of_floor_eq zero_lt_one hK hconv hne hsym rfl,
          fun hsc => bhw_strict_of_ceil_eq zero_lt_one hK hsc hne hsym rfl⟩
      have hd2 : 2 ≤ d := by omega
      by_cases hgt0 : 1 < mins ⟨0, hd⟩
      · exact bhw_of_one_lt_mins_zero hd hK hconv hne hsym hgt0
      have hle0 : mins ⟨0, by omega⟩ ≤ 1 := le_of_not_gt hgt0
      by_cases hgt_last : 1 < mins ⟨d - 1, by omega⟩
      · obtain ⟨n, hn_pos, hn_lt, K_sub, hKsub_comp, hKsub_conv, hKsub_ne, hKsub_sym,
            hKsub_sc, hncard_eq, hmins_le⟩ :=
          dim_reduction_step hd2 hK hconv hne hsym hle0 hgt_last
        obtain ⟨hsub_gen, hsub_strict⟩ :=
          ih n hn_lt hn_pos K_sub hKsub_comp hKsub_conv hKsub_ne hKsub_sym
        let L₀_sub := lattice (LinearEquiv.refl ℝ (Space n))
        let mins_sub := successiveMin K_sub L₀_sub
        let emb_n : Fin n ↪ Fin d :=
          ⟨fun j => ⟨j.val, Nat.lt_trans j.isLt hn_lt⟩,
           fun j₁ j₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hprod_floor : (∏ j : Fin n, Int.floor (2 / mins_sub j + 1)) ≤
            ∏ i : Fin d, Int.floor (2 / mins i + 1) := by
          have h1 : (∏ j : Fin n, Int.floor (2 / mins_sub j + 1)) ≤
              ∏ j : Fin n, Int.floor (2 / mins (emb_n j) + 1) := by
            refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
            · exact le_trans zero_le_one (one_le_floor_two_div_add_one
                (successiveMin_pos hKsub_comp hKsub_conv hKsub_ne hKsub_sym j))
            · apply Int.floor_mono
              have hj_pos : 0 < mins (emb_n j) := successiveMin_pos hK hconv hne hsym (emb_n j)
              linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hj_pos (hmins_le j)]
          have h2 : (∏ j : Fin n, Int.floor (2 / mins (emb_n j) + 1)) ≤
              ∏ i : Fin d, Int.floor (2 / mins i + 1) := by
            have hmap : (∏ j : Fin n, Int.floor (2 / mins (emb_n j) + 1)) =
                ∏ i ∈ Finset.univ.map emb_n, Int.floor (2 / mins i + 1) :=
              (Finset.prod_map Finset.univ emb_n (fun i => Int.floor (2 / mins i + 1))).symm
            rw [hmap]
            exact prod_le_prod_of_subset_one_le_int (Finset.subset_univ _) fun i _ =>
              one_le_floor_two_div_add_one (successiveMin_pos hK hconv hne hsym i)
          exact h1.trans h2
        have hprod_ceil : (∏ j : Fin n, Int.ceil (2 / mins_sub j)) ≤
            ∏ i : Fin d, Int.ceil (2 / mins i) := by
          have h1 : (∏ j : Fin n, Int.ceil (2 / mins_sub j)) ≤
              ∏ j : Fin n, Int.ceil (2 / mins (emb_n j)) := by
            refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
            · exact le_trans zero_le_one (one_le_ceil_two_div
                (successiveMin_pos hKsub_comp hKsub_conv hKsub_ne hKsub_sym j))
            · apply Int.ceil_mono
              have hj_pos : 0 < mins (emb_n j) := successiveMin_pos hK hconv hne hsym (emb_n j)
              exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hj_pos (hmins_le j)
          have h2 : (∏ j : Fin n, Int.ceil (2 / mins (emb_n j))) ≤
              ∏ i : Fin d, Int.ceil (2 / mins i) := by
            have hmap : (∏ j : Fin n, Int.ceil (2 / mins (emb_n j))) =
                ∏ i ∈ Finset.univ.map emb_n, Int.ceil (2 / mins i) :=
              (Finset.prod_map Finset.univ emb_n (fun i => Int.ceil (2 / mins i))).symm
            rw [hmap]
            exact prod_le_prod_of_subset_one_le_int (Finset.subset_univ _) fun i _ =>
              one_le_ceil_two_div (successiveMin_pos hK hconv hne hsym i)
          exact h1.trans h2
        rw [← hncard_eq]
        exact ⟨hsub_gen.trans hprod_floor, fun hsc => by linarith [hsub_strict (hKsub_sc hsc)]⟩
      · have hall_le_one : ∀ i : Fin d, mins i ≤ 1 := fun i =>
          (successiveMin_mono hK hconv hne hsym
            (show i ≤ ⟨d - 1, by omega⟩ by change i.val ≤ d - 1; omega)).trans
            (le_of_not_gt hgt_last)
        have hm0_pos : 0 < mins ⟨0, hd⟩ := successiveMin_pos hK hconv hne hsym ⟨0, hd⟩
        have h0_le_last : mins ⟨0, hd⟩ ≤ mins ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ :=
          successiveMin_mono hK hconv hne hsym
            (show (⟨0, hd⟩ : Fin d) ≤ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ from Nat.zero_le _)
        constructor
        · have hfl_le : Int.floor (2 / mins ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ + 1) ≤
              Int.floor (2 / mins ⟨0, hd⟩ + 1) := by
            apply Int.floor_mono
            linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hm0_pos h0_le_last]
          rcases lt_or_eq_of_le hfl_le with hfl_lt | hfl_eq
          · exact hH1 d hd2 K hK hconv hne hsym hall_le_one hfl_lt
          · exact bhw_general_of_floor_eq hd hK hconv hne hsym hfl_eq.symm
        · intro hsc
          have hcl_le : Int.ceil (2 / mins ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) ≤
              Int.ceil (2 / mins ⟨0, hd⟩) := by
            apply Int.ceil_mono
            exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hm0_pos h0_le_last
          rcases lt_or_eq_of_le hcl_le with hcl_lt | hcl_eq
          · exact hH2 d hd2 K hK hsc hne hsym hall_le_one hcl_lt
          · exact bhw_strict_of_ceil_eq hd hK hsc hne hsym hcl_eq.symm

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2603_00007.main := by
  intro hH1 hH2 d hd B K hK hconv hne hsym
  dsimp only
  rw [← ncard_inter_lattice_preimage B K]
  have hmins : ∀ i : Fin d,
      successiveMin K (lattice B) i =
        successiveMin (B ⁻¹' K) (lattice (LinearEquiv.refl ℝ (Space d))) i :=
    fun i => (successiveMin_preimage_equiv B K i).symm
  simp_rw [hmins]
  have hK' : IsCompact (B ⁻¹' K) := isCompact_preimage_equiv B hK
  have hconv' : Convex ℝ (B ⁻¹' K) := hconv.linear_preimage B.toLinearMap
  have hne' : (interior (B ⁻¹' K)).Nonempty := interior_preimage_equiv_nonempty B hne
  have hsym' : ∀ x ∈ B ⁻¹' K, -x ∈ B ⁻¹' K := fun x hx => by
    change B (-x) ∈ K
    rw [map_neg]
    exact hsym (B x) hx
  obtain ⟨hgen, hstrict⟩ := main_stdLattice hH1 hH2 d hd (B ⁻¹' K) hK' hconv' hne' hsym'
  exact ⟨hgen, fun hsc => hstrict (strictConvex_preimage_equiv B hsc)⟩

end OMA.R_arxiv_2603_00007_R1
