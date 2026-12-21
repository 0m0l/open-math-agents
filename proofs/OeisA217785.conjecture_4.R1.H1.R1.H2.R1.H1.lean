import OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1_H2_R1

/-!
Weak Chebotarev Density Theorem over `ℚ` (CFT-free cyclotomic crossing proof, Chebotarev 1922 /
Stevenhagen-Lenstra 1996): for any finite Galois number field `L / ℚ`, automorphism `σ : L ≃ₐ[ℚ] L`,
and finite set `bad : Finset ℕ`, there exists a prime `p ∉ bad` and a ring homomorphism
`r : 𝓞 L →+* AlgebraicClosure (ZMod p)` with `∀ a : 𝓞 L, r (σ • a) = r a ^ p`.

Architecture:
1. Quantitative ideal-class counting via Lipschitz-frontier lattice counting and coprime-to-`m`
   inclusion-exclusion, yielding a finite limit as `s → 1⁺` for nontrivial class-group L-series.
2. Cyclotomic crossing tower `ℚ ⊆ K = L^{⟨σ⟩} ⊆ E ⊆ M ⊆ M' = CyclotomicField m L` for an
   auxiliary unramified prime `m ≡ 1 (mod 2n)`, block-triangular determinant norm-in-`n`-th-powers
   lemma, and class-group factoring of Dirichlet characters on `(ZMod m)ˣ / H`.
3. Absolute log-Euler product factorization, connectedness-of-log boundedness, Frobenius splitting
   in `M' / E`, nontriviality and non-vanishing at `s = 1`, and degree-1 prime extraction.
-/

namespace Cheb66

section Part1

open Filter MeasureTheory Topology Bornology Complex NumberField Ideal
open NumberField.InfinitePlace NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped Pointwise nonZeroDivisors NNReal ENNReal Real

/- ### Section 1: Lattice point counting in `ι → ℝ` with Lipschitz frontier -/

section LatticeCounting

variable {ι : Type*}

/-- Standard integer lattice inclusion `ℤ^ι → ℝ^ι`. -/
def zCast (z : ι → ℤ) : ι → ℝ := fun i => (z i : ℝ)

lemma zCast_injective : Function.Injective (zCast (ι := ι)) := by
  intro z₁ z₂ h
  ext i
  exact Int.cast_injective (congrFun h i)

/-- Half-open unit cube `[z, z + 1)^ι`. -/
def unitCube (z : ι → ℤ) : Set (ι → ℝ) :=
  Set.univ.pi fun i => Set.Ico (z i : ℝ) ((z i : ℝ) + 1)

lemma mem_unitCube_iff {z : ι → ℤ} {x : ι → ℝ} :
    x ∈ unitCube z ↔ ∀ i, (z i : ℝ) ≤ x i ∧ x i < (z i : ℝ) + 1 := by
  simp [unitCube]

lemma zCast_mem_unitCube (z : ι → ℤ) : zCast z ∈ unitCube z := by
  rw [mem_unitCube_iff]
  intro i
  exact ⟨le_rfl, lt_add_one _⟩

lemma mem_unitCube_floor (x : ι → ℝ) : x ∈ unitCube (fun i => ⌊x i⌋) := by
  rw [mem_unitCube_iff]
  intro i
  exact ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩

lemma floor_eq_of_mem_unitCube {z : ι → ℤ} {x : ι → ℝ} (hx : x ∈ unitCube z) (i : ι) :
    ⌊x i⌋ = z i := by
  rw [mem_unitCube_iff] at hx
  exact Int.floor_eq_iff.mpr (hx i)

lemma unitCube_pairwiseDisjoint : Set.PairwiseDisjoint Set.univ (unitCube (ι := ι)) := by
  intro z₁ _ z₂ _ hne
  change Disjoint (unitCube z₁) (unitCube z₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  rw [← floor_eq_of_mem_unitCube hx₁ i, floor_eq_of_mem_unitCube hx₂ i]

lemma measurableSet_unitCube [Countable ι] (z : ι → ℤ) : MeasurableSet (unitCube z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma volume_unitCube [Fintype ι] (z : ι → ℤ) : volume (unitCube z) = 1 := by
  rw [unitCube, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]

lemma isConnected_unitCube (z : ι → ℤ) : IsConnected (unitCube z) := by
  refine ⟨⟨zCast z, zCast_mem_unitCube z⟩, ?_⟩
  exact (convex_pi fun _ _ => convex_Ico _ _).isPreconnected

lemma inter_frontier_nonempty_of_hit_not_subset {z : ι → ℤ} {A : Set (ι → ℝ)}
    (hhit : (unitCube z ∩ A).Nonempty) (hnot : ¬ unitCube z ⊆ A) :
    (unitCube z ∩ frontier A).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hcov : unitCube z ⊆ interior A ∪ interior Aᶜ := by
    intro x hx
    by_cases hi : x ∈ interior A
    · exact Or.inl hi
    · right
      rw [interior_compl]
      intro hcl
      have hxfr : x ∈ unitCube z ∩ frontier A := ⟨hx, hcl, hi⟩
      rw [h] at hxfr
      exact hxfr
  have hne₁ : (unitCube z ∩ interior A).Nonempty := by
    obtain ⟨x, hxz, hxA⟩ := hhit
    refine ⟨x, hxz, ?_⟩
    by_contra hi
    have hxfr : x ∈ unitCube z ∩ frontier A := ⟨hxz, subset_closure hxA, hi⟩
    rw [h] at hxfr
    exact hxfr
  have hne₂ : (unitCube z ∩ interior Aᶜ).Nonempty := by
    obtain ⟨y, hyz, hyA⟩ := Set.not_subset.mp hnot
    refine ⟨y, hyz, ?_⟩
    rw [interior_compl]
    intro hcl
    have hi : y ∉ interior A := fun hi => hyA (interior_subset hi)
    have hyfr : y ∈ unitCube z ∩ frontier A := ⟨hyz, hcl, hi⟩
    rw [h] at hyfr
    exact hyfr
  obtain ⟨w, _, hw₁, hw₂⟩ := (isConnected_unitCube z).isPreconnected (interior A) (interior Aᶜ)
    isOpen_interior isOpen_interior hcov hne₁ hne₂
  exact interior_subset hw₂ (interior_subset hw₁)

/-- Unit cube `[0, 1]^k` in `Fin k → ℝ`. -/
def stdCube (k : ℕ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1

lemma isCompact_stdCube (k : ℕ) : IsCompact (stdCube k) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma convex_stdCube (k : ℕ) : Convex ℝ (stdCube k) :=
  convex_pi fun _ _ => convex_Icc _ _

/-- Quantitative lattice-point counting error for a bounded measurable set `S ⊆ ℝ^ι`
whose frontier is covered by finitely many Lipschitz images of `[0, 1]^{d-1}`. -/
theorem lattice_count_error_of_lipschitz_frontier [Fintype ι] [Nonempty ι]
    {S : Set (ι → ℝ)} (hSb : IsBounded S) (_hSm : MeasurableSet S)
    {α : Type*} [Fintype α]
    (f : α → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)) (L : α → ℝ≥0)
    (hLip : ∀ a, LipschitzOnWith (L a) (f a) (stdCube (Fintype.card ι - 1)))
    (hCov : frontier S ⊆ ⋃ a, f a '' stdCube (Fintype.card ι - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      |(Nat.card ((t • S) ∩ Set.range (zCast (ι := ι)) : Set (ι → ℝ)) : ℝ) -
        t ^ Fintype.card ι * volume.real S| ≤ C * t ^ (Fintype.card ι - 1) := by
  classical
  let d := Fintype.card ι
  let M : α → ℝ := fun a => max (L a : ℝ) 1
  have hM1 : ∀ a, 1 ≤ M a := fun a => le_max_right _ _
  have hML : ∀ a, (L a : ℝ) ≤ M a := fun a => le_max_left _ _
  refine ⟨∑ a : α, (4 : ℝ) ^ d * (M a + 1) ^ (d - 1),
    Finset.sum_nonneg fun a _ => by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  -- Boundedness of t • S yields finiteness of all hitting cubes.
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hSb
  let R' := max R 0
  have hR' : ∀ x ∈ S, ‖x‖ ≤ R' := fun x hx => (hR x hx).trans (le_max_left _ _)
  let box : Finset (ι → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc ⌊-(t * R') - 1⌋ ⌈t * R'⌉
  have hhit_box : ∀ z : ι → ℤ, (unitCube z ∩ t • S).Nonempty → z ∈ box := by
    rintro z ⟨x, hxz, y, hyS, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hyi : |y i| ≤ R' := by
      have := norm_le_pi_norm y i
      simpa [Real.norm_eq_abs] using this.trans (hR' y hyS)
    have hty : -(t * R') ≤ t * y i ∧ t * y i ≤ t * R' := by
      have h1 := abs_le.mp hyi
      exact ⟨by nlinarith, by nlinarith⟩
    have hzi := mem_unitCube_iff.mp hxz i
    simp only [Pi.smul_apply, smul_eq_mul] at hzi
    constructor
    · exact Int.floor_le_iff.mpr (by linarith)
    · exact Int.le_ceil_iff.mpr (by linarith)
  let F_hit : Finset (ι → ℤ) := box.filter fun z => (unitCube z ∩ t • S).Nonempty
  let F_in : Finset (ι → ℤ) := F_hit.filter fun z => unitCube z ⊆ t • S
  let F_bd : Finset (ι → ℤ) := F_hit.filter fun z => ¬ unitCube z ⊆ t • S
  let F_pts : Finset (ι → ℤ) := F_hit.filter fun z => zCast z ∈ t • S
  have hFin_sub_Fpts : F_in ⊆ F_pts := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2 (zCast_mem_unitCube z)⟩
  have hFpts_sub_Fhit : F_pts ⊆ F_hit := Finset.filter_subset _ _
  have hcard_split : F_hit.card = F_in.card + F_bd.card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1
    ext z
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  -- Identify Nat.card ((t • S) ∩ Set.range zCast) = F_pts.card.
  have hcard_pts : Nat.card ((t • S) ∩ Set.range (zCast (ι := ι)) : Set (ι → ℝ)) = F_pts.card := by
    have heq : ((t • S) ∩ Set.range (zCast (ι := ι)) : Set (ι → ℝ)) = zCast '' (F_pts : Set (ι → ℤ)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Finset.mem_coe, F_pts,
        F_hit, Finset.mem_filter]
      constructor
      · rintro ⟨hx, z, rfl⟩
        refine ⟨z, ⟨⟨hhit_box z ⟨zCast z, zCast_mem_unitCube z, hx⟩,
          ⟨zCast z, zCast_mem_unitCube z, hx⟩⟩, hx⟩, rfl⟩
      · rintro ⟨z, ⟨_, hz⟩, rfl⟩
        exact ⟨hz, z, rfl⟩
    rw [heq, Nat.card_image_of_injective zCast_injective, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  -- Volume inequalities: F_in.card ≤ volume.real (t • S) ≤ F_hit.card.
  have htS_fin : volume (t • S) ≠ ⊤ := by
    have htb : IsBounded (t • S) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨t * R', ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [_root_.norm_smul, Real.norm_of_nonneg ht0.le]
      exact mul_le_mul_of_nonneg_left (hR' y hy) ht0.le
    exact htb.measure_lt_top.ne
  have hvol_tS : volume.real (t • S) = t ^ d * volume.real S := by
    rw [Measure.real, Measure.addHaar_smul, Module.finrank_fintype_fun_eq_card,
      abs_pow, abs_of_nonneg ht0.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht0.le _)]
    rfl
  have hvol_in : (F_in.card : ℝ) ≤ volume.real (t • S) := by
    have hsub : (⋃ z ∈ F_in, unitCube z) ⊆ t • S := by
      rintro x ⟨_, ⟨z, rfl⟩, _, ⟨hz, rfl⟩, hx⟩
      exact (Finset.mem_filter.mp hz).2 hx
    have hmeas : volume (⋃ z ∈ F_in, unitCube z) = (F_in.card : ℝ≥0∞) := by
      rw [measure_biUnion_finset (fun z₁ _ z₂ _ hne => unitCube_pairwiseDisjoint trivial trivial hne)
        (fun z _ => measurableSet_unitCube z)]
      simp [volume_unitCube]
    have hle := measure_mono (μ := volume) hsub
    rw [hmeas] at hle
    have := ENNReal.toReal_mono htS_fin hle
    simpa [Measure.real] using this
  have hvol_hit : volume.real (t • S) ≤ (F_hit.card : ℝ) := by
    have hsub : t • S ⊆ ⋃ z ∈ F_hit, unitCube z := by
      intro x hx
      refine Set.mem_biUnion ?_ (mem_unitCube_floor x)
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨hhit_box _ ⟨x, mem_unitCube_floor x, hx⟩, ⟨x, mem_unitCube_floor x, hx⟩⟩
    have hmeas : volume (⋃ z ∈ F_hit, unitCube z) = (F_hit.card : ℝ≥0∞) := by
      rw [measure_biUnion_finset (fun z₁ _ z₂ _ hne => unitCube_pairwiseDisjoint trivial trivial hne)
        (fun z _ => measurableSet_unitCube z)]
      simp [volume_unitCube]
    have hle := measure_mono (μ := volume) hsub
    rw [hmeas] at hle
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top F_hit.card) hle
    simpa [Measure.real] using this
  -- Combine count & volume bounds to reduce to F_bd.card.
  have herr_le_bd :
      |(Nat.card ((t • S) ∩ Set.range (zCast (ι := ι)) : Set (ι → ℝ)) : ℝ) -
        t ^ d * volume.real S| ≤ (F_bd.card : ℝ) := by
    rw [hcard_pts, ← hvol_tS]
    have h1 : (F_in.card : ℝ) ≤ (F_pts.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hFin_sub_Fpts)
    have h2 : (F_pts.card : ℝ) ≤ (F_hit.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hFpts_sub_Fhit)
    have h3 : (F_hit.card : ℝ) = (F_in.card : ℝ) + (F_bd.card : ℝ) := by exact_mod_cast hcard_split
    rw [abs_le]
    constructor <;> linarith
  -- Bound F_bd.card using the Lipschitz cover of frontier S.
  refine herr_le_bd.trans ?_
  let N : α → ℕ := fun a => ⌈t * M a⌉₊
  have hN_pos : ∀ a, 0 < N a := fun a => Nat.ceil_pos.mpr (mul_pos ht0 (zero_lt_one.trans_le (hM1 a)))
  have hN_ge : ∀ a, t * M a ≤ (N a : ℝ) := fun a => Nat.le_ceil _
  have hN_le : ∀ a, (N a : ℝ) ≤ (M a + 1) * t := fun a => by
    have h1 : (N a : ℝ) < t * M a + 1 := Nat.ceil_lt_add_one (mul_nonneg ht0.le (zero_le_one.trans (hM1 a)))
    nlinarith
  let gridPt : ∀ (a : α), (Fin (d - 1) → Fin (N a)) → (Fin (d - 1) → ℝ) :=
    fun a k j => (k j : ℝ) / (N a : ℝ)
  let localBox : ∀ (a : α), (Fin (d - 1) → Fin (N a)) → Finset (ι → ℤ) :=
    fun a k => Fintype.piFinset fun i =>
      Finset.Icc (⌊t * f a (gridPt a k) i⌋ - 2) (⌊t * f a (gridPt a k) i⌋ + 1)
  have hFbd_sub : F_bd ⊆ Finset.univ.biUnion fun a : α => Finset.univ.biUnion (localBox a) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    have hhit : (unitCube z ∩ t • S).Nonempty := (Finset.mem_filter.mp hz.1).2
    obtain ⟨x, hxz, hxfr⟩ := inter_frontier_nonempty_of_hit_not_subset hhit hz.2
    have hfr_eq : frontier (t • S) = t • frontier S := by
      have hsm : ∀ A : Set (ι → ℝ), Homeomorph.smulOfNeZero t ht0.ne' '' A = t • A := fun A => by
        ext v; simp [Homeomorph.smulOfNeZero, Set.mem_smul_set]
      rw [← hsm S, ← hsm (frontier S), (Homeomorph.smulOfNeZero t ht0.ne').image_frontier S]
    rw [hfr_eq] at hxfr
    obtain ⟨y, hyfr, rfl⟩ := hxfr
    obtain ⟨a, u, hu_cube, rfl⟩ := Set.mem_iUnion.mp (hCov hyfr)
    -- Construct the grid index k for u ∈ stdCube (d - 1).
    let k : Fin (d - 1) → Fin (N a) := fun j =>
      ⟨min ⌊u j * (N a : ℝ)⌋₊ (N a - 1), by
        have hpos := hN_pos a
        omega⟩
    rw [Finset.mem_biUnion]
    refine ⟨a, Finset.mem_univ a, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_univ k, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hNa0 : (0 : ℝ) < (N a : ℝ) := Nat.cast_pos.mpr (hN_pos a)
    have huk_cube : gridPt a k ∈ stdCube (d - 1) := by
      intro j _
      refine ⟨div_nonneg (Nat.cast_nonneg _) hNa0.le, ?_⟩
      rw [div_le_one hNa0]
      exact Nat.cast_le.mpr (le_of_lt (k j).2)
    have hdist_u : dist u (gridPt a k) ≤ 1 / (N a : ℝ) := by
      rw [dist_pi_le_iff (div_nonneg zero_le_one hNa0.le)]
      intro j
      have huj := hu_cube j (Set.mem_univ j)
      rw [Real.dist_eq, abs_le]
      change -(1 / (N a : ℝ)) ≤ u j - (k j : ℝ) / (N a : ℝ) ∧
        u j - (k j : ℝ) / (N a : ℝ) ≤ 1 / (N a : ℝ)
      have hkj_val : (k j : ℕ) = min ⌊u j * (N a : ℝ)⌋₊ (N a - 1) := rfl
      by_cases hlt : ⌊u j * (N a : ℝ)⌋₊ < N a
      · have hkj : (k j : ℕ) = ⌊u j * (N a : ℝ)⌋₊ := by
          rw [hkj_val, min_eq_left]; omega
        rw [hkj]
        have hfl₁ : ((⌊u j * (N a : ℝ)⌋₊ : ℕ) : ℝ) ≤ u j * (N a : ℝ) :=
          Nat.floor_le (mul_nonneg huj.1 hNa0.le)
        have hfl₂ : u j * (N a : ℝ) < ((⌊u j * (N a : ℝ)⌋₊ : ℕ) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        constructor
        · have : ((⌊u j * (N a : ℝ)⌋₊ : ℕ) : ℝ) / (N a : ℝ) ≤ u j := (div_le_iff₀ hNa0).mpr hfl₁
          linarith [div_nonneg zero_le_one hNa0.le]
        · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNa0]
          linarith
      · have hkj : (k j : ℕ) = N a - 1 := by
          rw [hkj_val, min_eq_right]; omega
        have hge : (N a : ℝ) ≤ u j * (N a : ℝ) := by
          have : N a ≤ ⌊u j * (N a : ℝ)⌋₊ := not_lt.mp hlt
          exact (Nat.cast_le.mpr this).trans (Nat.floor_le (mul_nonneg huj.1 hNa0.le))
        have huj1 : u j = 1 := le_antisymm huj.2 (by nlinarith)
        rw [hkj, huj1]
        have hsub : ((N a - 1 : ℕ) : ℝ) = (N a : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.succ_le_of_lt (hN_pos a)), Nat.cast_one]
        rw [hsub]
        have heq1 : 1 - ((N a : ℝ) - 1) / (N a : ℝ) = 1 / (N a : ℝ) := by
          field_simp [hNa0.ne']; ring
        rw [heq1]
        exact ⟨by linarith [div_nonneg zero_le_one hNa0.le], le_rfl⟩
    have hdist_f : dist (f a u) (f a (gridPt a k)) ≤ (L a : ℝ) * (1 / (N a : ℝ)) := by
      have := (hLip a).dist_le_mul u hu_cube (gridPt a k) huk_cube
      exact this.trans (mul_le_mul_of_nonneg_left hdist_u (NNReal.coe_nonneg _))
    have hcoord : |t * f a u i - t * f a (gridPt a k) i| ≤ 1 := by
      have h1 : |f a u i - f a (gridPt a k) i| ≤ dist (f a u) (f a (gridPt a k)) := by
        simpa [Real.dist_eq] using dist_le_pi_dist (f a u) (f a (gridPt a k)) i
      have h2 : |t * f a u i - t * f a (gridPt a k) i| = t * |f a u i - f a (gridPt a k) i| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg ht0.le]
      rw [h2]
      calc t * |f a u i - f a (gridPt a k) i|
          ≤ t * ((L a : ℝ) * (1 / (N a : ℝ))) := mul_le_mul_of_nonneg_left (h1.trans hdist_f) ht0.le
        _ ≤ t * (M a * (1 / (N a : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hML a) (by positivity)) ht0.le
        _ = (t * M a) / (N a : ℝ) := by ring
        _ ≤ 1 := (div_le_one hNa0).mpr (hN_ge a)
    have hzi := mem_unitCube_iff.mp hxz i
    simp only [Pi.smul_apply, smul_eq_mul] at hzi
    have habs := abs_le.mp hcoord
    have hfl₁ : (⌊t * f a (gridPt a k) i⌋ : ℝ) ≤ t * f a (gridPt a k) i := Int.floor_le _
    have hfl₂ : t * f a (gridPt a k) i < (⌊t * f a (gridPt a k) i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    constructor
    · have : ((⌊t * f a (gridPt a k) i⌋ - 2 : ℤ) : ℝ) < (z i : ℝ) + 1 := by
        push_cast; linarith
      have : (⌊t * f a (gridPt a k) i⌋ - 2 : ℤ) < z i + 1 := by exact_mod_cast this
      omega
    · have : (z i : ℝ) < ((⌊t * f a (gridPt a k) i⌋ + 1 : ℤ) : ℝ) + 1 := by
        push_cast; linarith
      have : z i < ⌊t * f a (gridPt a k) i⌋ + 1 + 1 := by exact_mod_cast this
      omega
  have hcard_local : ∀ a k, (localBox a k).card = 4 ^ d := by
    intro a k
    simp only [localBox, Fintype.card_piFinset, Int.card_Icc]
    have h4 : ∀ i : ι, (⌊t * f a (gridPt a k) i⌋ + 1 + 1 - (⌊t * f a (gridPt a k) i⌋ - 2)).toNat = 4 := by
      intro i; omega
    simp [h4, d]
  have hcard_bd_le : F_bd.card ≤ ∑ a : α, (N a) ^ (d - 1) * 4 ^ d := by
    calc F_bd.card
        ≤ (Finset.univ.biUnion fun a : α => Finset.univ.biUnion (localBox a)).card :=
          Finset.card_le_card hFbd_sub
      _ ≤ ∑ a : α, (Finset.univ.biUnion (localBox a)).card := Finset.card_biUnion_le
      _ ≤ ∑ a : α, ∑ k : Fin (d - 1) → Fin (N a), (localBox a k).card :=
          Finset.sum_le_sum fun a _ => Finset.card_biUnion_le
      _ = ∑ a : α, (N a) ^ (d - 1) * 4 ^ d := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [hcard_local]
  calc (F_bd.card : ℝ)
      ≤ ∑ a : α, ((N a : ℝ) ^ (d - 1) * (4 : ℝ) ^ d) := by exact_mod_cast hcard_bd_le
    _ ≤ ∑ a : α, (((M a + 1) * t) ^ (d - 1) * (4 : ℝ) ^ d) := by
        refine Finset.sum_le_sum fun a _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hN_le a) _
    _ = (∑ a : α, (4 : ℝ) ^ d * (M a + 1) ^ (d - 1)) * t ^ (d - 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_pow]; ring

end LatticeCounting

/- ### Section 2: Lipschitz parametrization of `frontier (normLeOne K)` -/

section NormLeOneFrontier

open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

abbrev ParamIdx :=
  Unit ⊕ {w : InfinitePlace K // w ≠ w₀} ⊕ {w : InfinitePlace K // IsComplex w}

lemma card_param_eq_finrank :
    Fintype.card (ParamIdx K) = Module.finrank ℚ K := by
  have h1 : Fintype.card (ParamIdx K) =
      1 + Fintype.card {w : InfinitePlace K // w ≠ w₀} + nrComplexPlaces K := by
    simp [ParamIdx, Fintype.card_sum, nrComplexPlaces, add_assoc]
  have h2 : 1 + Fintype.card {w : InfinitePlace K // w ≠ w₀} = Fintype.card (InfinitePlace K) := by
    have hcompl : Fintype.card {w : InfinitePlace K // w ≠ w₀} =
        Fintype.card (InfinitePlace K) - Fintype.card {w : InfinitePlace K // w = w₀} :=
      Fintype.card_subtype_compl (fun w : InfinitePlace K => w = w₀)
    have hsing : Fintype.card {w : InfinitePlace K // w = w₀} = 1 := Fintype.card_unique
    have hpos : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos_iff.mpr ⟨w₀⟩
    omega
  have h3 : Fintype.card (InfinitePlace K) = nrRealPlaces K + nrComplexPlaces K := by
    rw [nrRealPlaces, nrComplexPlaces]
    have hcompl := Fintype.card_subtype_compl (fun w : InfinitePlace K => IsReal w)
    have hle : Fintype.card {w : InfinitePlace K // IsReal w} ≤ Fintype.card (InfinitePlace K) :=
      Fintype.card_subtype_le _
    have hiff : Fintype.card {w : InfinitePlace K // ¬ IsReal w} =
        Fintype.card {w : InfinitePlace K // IsComplex w} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun w => not_isReal_iff_isComplex)
    omega
  have h4 : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K := by
    have hsum := NumberField.InfinitePlace.sum_mult_eq (K := K)
    rw [← hsum]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (InfinitePlace K))
      (fun w => IsReal w) (fun w => w.mult)
    rw [← hsplit]
    have hr : ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace K => IsReal w), w.mult =
        nrRealPlaces K := by
      have hcongr : ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace K => IsReal w), w.mult =
          ∑ _w ∈ Finset.univ.filter (fun w : InfinitePlace K => IsReal w), 1 :=
        Finset.sum_congr rfl fun w hw => mult_isReal ⟨w, (Finset.mem_filter.mp hw).2⟩
      rw [hcongr]
      simp [nrRealPlaces, Fintype.card_subtype]
    have hc : ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace K => ¬ IsReal w), w.mult =
        2 * nrComplexPlaces K := by
      have hconv : Finset.univ.filter (fun w : InfinitePlace K => ¬ IsReal w) =
          Finset.univ.filter (fun w : InfinitePlace K => IsComplex w) := by
        ext w; simp [not_isReal_iff_isComplex]
      rw [hconv]
      have hcongr : ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace K => IsComplex w), w.mult =
          ∑ _w ∈ Finset.univ.filter (fun w : InfinitePlace K => IsComplex w), 2 :=
        Finset.sum_congr rfl fun w hw => mult_isComplex ⟨w, (Finset.mem_filter.mp hw).2⟩
      rw [hcongr]
      simp [nrComplexPlaces, Fintype.card_subtype, mul_comm]
    rw [hr, hc]
  omega

/-- Bijection between `Fin (finrank ℚ K)` and the polar-unit parameter indices. -/
noncomputable def paramEquiv : Fin (Module.finrank ℚ K) ≃ ParamIdx K :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_param_eq_finrank])

/-- Linear map lifting `{w ≠ w₀} → ℝ` into `realSpace K` with `0` at `w₀`. -/
noncomputable def liftToRealSpace :
    (Fin (Module.finrank ℚ K) → ℝ) →L[ℝ] realSpace K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p w => if h : w = w₀ then 0 else p ((paramEquiv K).symm (Sum.inr (Sum.inl ⟨w, h⟩)))
      map_add' := fun p q => by ext w; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c p => by ext w; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }

/-- Smooth polar parametrization of `mixedSpace K` for a fixed sign choice `ε` at real places. -/
noncomputable def polarParam (ε : {w : InfinitePlace K // IsReal w} → Bool)
    (p : Fin (Module.finrank ℚ K) → ℝ) : mixedSpace K :=
  let c : ℝ := p ((paramEquiv K).symm (Sum.inl () : ParamIdx K))
  let r : realSpace K := expMapBasis (liftToRealSpace K p)
  (fun w => (if ε w then (1 : ℝ) else -1) * (c * r w.1),
   fun w => ((c * r w.1 : ℝ) : ℂ) *
     Complex.exp (((2 * Real.pi * p ((paramEquiv K).symm (Sum.inr (Sum.inr w) : ParamIdx K)) - Real.pi : ℝ) : ℂ) * Complex.I))

lemma contDiff_expMapBasis_coord (w : InfinitePlace K) :
    ContDiff ℝ 1 (fun x : realSpace K => expMapBasis x w) := by
  have hlin : ContDiff ℝ 1 (fun x : realSpace K => ((w.mult : ℝ)⁻¹ * (completeBasis K).equivFunL.symm x w)) := by
    have h1 : ContDiff ℝ 1 (fun x : realSpace K => (completeBasis K).equivFunL.symm x) :=
      (completeBasis K).equivFunL.symm.contDiff
    have h2 : ContDiff ℝ 1 (fun x : realSpace K => (completeBasis K).equivFunL.symm x w) :=
      (contDiff_apply ℝ ℝ w).comp h1
    exact contDiff_const.mul h2
  exact Real.contDiff_exp.comp hlin

lemma contDiff_polarParam (ε : {w : InfinitePlace K // IsReal w} → Bool) :
    ContDiff ℝ 1 (polarParam K ε) := by
  have hc : ContDiff ℝ 1 (fun p : Fin (Module.finrank ℚ K) → ℝ =>
      p ((paramEquiv K).symm (Sum.inl () : ParamIdx K))) :=
    contDiff_apply ℝ ℝ _
  have hr : ∀ w : InfinitePlace K, ContDiff ℝ 1 (fun p : Fin (Module.finrank ℚ K) → ℝ =>
      expMapBasis (liftToRealSpace K p) w) :=
    fun w => (contDiff_expMapBasis_coord K w).comp (liftToRealSpace K).contDiff
  refine ContDiff.prodMk ?_ ?_
  · rw [contDiff_pi]
    intro w
    exact contDiff_const.mul (hc.mul (hr w.1))
  · rw [contDiff_pi]
    intro w
    have h1 : ContDiff ℝ 1 (fun p : Fin (Module.finrank ℚ K) → ℝ =>
        ((p ((paramEquiv K).symm (Sum.inl () : ParamIdx K)) * expMapBasis (liftToRealSpace K p) w.1 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hc.mul (hr w.1))
    have hθ : ContDiff ℝ 1 (fun p : Fin (Module.finrank ℚ K) → ℝ =>
        p ((paramEquiv K).symm (Sum.inr (Sum.inr w) : ParamIdx K))) :=
      contDiff_apply ℝ ℝ _
    have harg : ContDiff ℝ 1 (fun p : Fin (Module.finrank ℚ K) → ℝ =>
        ((2 * Real.pi * p ((paramEquiv K).symm (Sum.inr (Sum.inr w) : ParamIdx K)) - Real.pi : ℝ) : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul hθ).sub contDiff_const)).mul contDiff_const
    exact h1.mul (Complex.contDiff_exp.comp harg)

lemma lipschitzOnWith_polarParam (ε : {w : InfinitePlace K // IsReal w} → Bool) :
    ∃ C : ℝ≥0, LipschitzOnWith C (polarParam K ε) (stdCube (Module.finrank ℚ K)) := by
  have hcd := contDiff_polarParam K ε
  have hcont : Continuous (fun p => ‖fderiv ℝ (polarParam K ε) p‖) :=
    (hcd.continuous_fderiv one_ne_zero).norm
  obtain ⟨M, hM⟩ := (isCompact_stdCube (Module.finrank ℚ K)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨⟨max M 0, le_max_right _ _⟩, ?_⟩
  refine (convex_stdCube (Module.finrank ℚ K)).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun p _ => hcd.differentiable one_ne_zero p) (fun p hp => ?_)
  change ‖fderiv ℝ (polarParam K ε) p‖ ≤ max M 0
  have hle := hM p hp
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
  exact hle.trans (le_max_left _ _)

/-- Embedding of the `(d - 1)`-cube into the boundary face `p i₀ = b` of `[0, 1]^d`. -/
def faceMap {d : ℕ} (hd : 0 < d) (i₀ : Fin d) (b : Bool)
    (u : Fin (d - 1) → ℝ) : Fin d → ℝ :=
  fun i => Fin.insertNth (α := fun _ => ℝ) (i₀.cast (Nat.sub_add_cancel hd).symm)
    (if b then (1 : ℝ) else 0) u (i.cast (Nat.sub_add_cancel hd).symm)

lemma fin_eq_or_succAbove {n : ℕ} (j₀ k : Fin (n + 1)) :
    k = j₀ ∨ ∃ j : Fin n, k = j₀.succAbove j := by
  by_cases h : k = j₀
  · exact Or.inl h
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h
    exact Or.inr ⟨j, hj.symm⟩

lemma faceMap_mapsTo {d : ℕ} (hd : 0 < d) (i₀ : Fin d) (b : Bool) :
    Set.MapsTo (faceMap hd i₀ b) (stdCube (d - 1)) (stdCube d) := by
  intro u hu i _
  simp only [faceMap]
  rcases fin_eq_or_succAbove (i₀.cast (Nat.sub_add_cancel hd).symm)
      (i.cast (Nat.sub_add_cancel hd).symm) with h | ⟨j, h⟩
  · rw [h, Fin.insertNth_apply_same]
    cases b <;> simp
  · rw [h, Fin.insertNth_apply_succAbove]
    exact hu j (Set.mem_univ j)

lemma lipschitzWith_faceMap {d : ℕ} (hd : 0 < d) (i₀ : Fin d) (b : Bool) :
    LipschitzWith 1 (faceMap hd i₀ b) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simp only [NNReal.coe_one, one_mul]
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  simp only [faceMap]
  rcases fin_eq_or_succAbove (i₀.cast (Nat.sub_add_cancel hd).symm)
      (i.cast (Nat.sub_add_cancel hd).symm) with h | ⟨j, h⟩
  · rw [h, Fin.insertNth_apply_same, Fin.insertNth_apply_same, dist_self]
    exact dist_nonneg
  · rw [h, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    exact dist_le_pi_dist u v j

lemma mem_faceMap_image_of_eq_zero_or_one {d : ℕ} (hd : 0 < d) {p : Fin d → ℝ}
    (hp : p ∈ stdCube d) {i₀ : Fin d} (hb : p i₀ = 0 ∨ p i₀ = 1) :
    ∃ b : Bool, p ∈ faceMap hd i₀ b '' stdCube (d - 1) := by
  let j₀ : Fin ((d - 1) + 1) := i₀.cast (Nat.sub_add_cancel hd).symm
  let u : Fin (d - 1) → ℝ := fun j => p ((j₀.succAbove j).cast (Nat.sub_add_cancel hd))
  have hu : u ∈ stdCube (d - 1) := fun j _ => hp _ (Set.mem_univ _)
  have hcast_id : ∀ i : Fin d, (i.cast (Nat.sub_add_cancel hd).symm).cast (Nat.sub_add_cancel hd) = i :=
    fun i => by ext; rfl
  rcases hb with h0 | h1
  · refine ⟨false, u, hu, ?_⟩
    ext i
    simp only [faceMap, Bool.false_eq_true, ↓reduceIte]
    rcases fin_eq_or_succAbove j₀ (i.cast (Nat.sub_add_cancel hd).symm) with h | ⟨j, h⟩
    · have hi : i = i₀ := by
        have := congrArg (Fin.cast (Nat.sub_add_cancel hd)) h
        simpa [j₀, hcast_id] using this
      rw [show i₀.cast (Nat.sub_add_cancel hd).symm = j₀ from rfl, h, Fin.insertNth_apply_same, hi, h0]
    · rw [show i₀.cast (Nat.sub_add_cancel hd).symm = j₀ from rfl, h, Fin.insertNth_apply_succAbove]
      have hi : (j₀.succAbove j).cast (Nat.sub_add_cancel hd) = i := by
        have := congrArg (Fin.cast (Nat.sub_add_cancel hd)) h.symm
        simpa [hcast_id] using this
      simp [u, hi]
  · refine ⟨true, u, hu, ?_⟩
    ext i
    simp only [faceMap, ↓reduceIte]
    rcases fin_eq_or_succAbove j₀ (i.cast (Nat.sub_add_cancel hd).symm) with h | ⟨j, h⟩
    · have hi : i = i₀ := by
        have := congrArg (Fin.cast (Nat.sub_add_cancel hd)) h
        simpa [j₀, hcast_id] using this
      rw [show i₀.cast (Nat.sub_add_cancel hd).symm = j₀ from rfl, h, Fin.insertNth_apply_same, hi, h1]
    · rw [show i₀.cast (Nat.sub_add_cancel hd).symm = j₀ from rfl, h, Fin.insertNth_apply_succAbove]
      have hi : (j₀.succAbove j).cast (Nat.sub_add_cancel hd) = i := by
        have := congrArg (Fin.cast (Nat.sub_add_cancel hd)) h.symm
        simpa [hcast_id] using this
      simp [u, hi]

/-- Every point of `frontier (normLeOne K)` lies in the image of a boundary face of `[0, 1]^d`
under `polarParam K ε`. -/
theorem frontier_normLeOne_subset_iUnion :
    frontier (normLeOne K) ⊆
      ⋃ t : ({w : InfinitePlace K // IsReal w} → Bool) × Fin (Module.finrank ℚ K) × Bool,
        (polarParam K t.1 ∘ faceMap (Module.finrank_pos (R := ℚ) (M := K)) t.2.1 t.2.2) ''
          stdCube (Module.finrank ℚ K - 1) := by
  intro x hx
  have hxcl : normAtAllPlaces x ∈ compactSet K := closure_normLeOne_subset K hx.1
  have hxint : normAtAllPlaces x ∉ expMapBasis '' interior (paramSet K) :=
    fun h => hx.2 (subset_interior_normLeOne K h)
  obtain ⟨c, hc, _, ⟨y, hy, rfl⟩, hnorm⟩ := hxcl
  -- At least one of `c ∈ {0, 1}` or `∃ w ≠ w₀, y w ∈ {0, 1}` must hold.
  have hbd : (c = 0 ∨ c = 1) ∨ ∃ w : {w : InfinitePlace K // w ≠ w₀}, y w.1 = 0 ∨ y w.1 = 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨hc0, hc1⟩, hy_ne⟩ := hnot
    have hc_pos : 0 < c := lt_of_le_of_ne hc.1 (Ne.symm hc0)
    have hc_lt : c < 1 := lt_of_le_of_ne hc.2 hc1
    let y' : realSpace K := fun w => if w = w₀ then Real.log c else y w
    have hy' : y' ∈ interior (paramSet K) := by
      rw [interior_paramSet, Set.mem_univ_pi]
      intro w
      split_ifs with hw
      · simp only [y', hw, ↓reduceIte, Set.mem_Iio]
        exact Real.log_neg hc_pos hc_lt
      · simp only [y', hw, ↓reduceIte, Set.mem_Ioo]
        have hyw := hy w (Set.mem_univ w)
        simp only [hw, ↓reduceIte] at hyw
        exact ⟨lt_of_le_of_ne hyw.1 (Ne.symm (hy_ne ⟨w, hw⟩).1),
          lt_of_le_of_ne hyw.2 (hy_ne ⟨w, hw⟩).2⟩
    apply hxint
    refine ⟨y', hy', ?_⟩
    rw [← hnorm, expMapBasis_apply'' y']
    simp only [y', ↓reduceIte, Real.exp_log hc_pos]
    apply congrArg (c • ·)
    apply congrArg expMapBasis
    ext w
    split_ifs with hw
    · have hyw₀ := hy w₀ (Set.mem_univ w₀)
      simp only [↓reduceIte, Set.mem_singleton_iff] at hyw₀
      rw [hw, hyw₀]
    · rfl
  -- Build the sign choice ε and full parameter p ∈ stdCube d.
  let ε : {w : InfinitePlace K // IsReal w} → Bool := fun w => decide (0 ≤ x.1 w)
  let p : Fin (Module.finrank ℚ K) → ℝ := fun i =>
    match paramEquiv K i with
    | Sum.inl () => c
    | Sum.inr (Sum.inl w) => y w.1
    | Sum.inr (Sum.inr w) => (Complex.arg (x.2 w) + Real.pi) / (2 * Real.pi)
  have hp_cube : p ∈ stdCube (Module.finrank ℚ K) := by
    intro i _
    simp only [p]
    cases h : paramEquiv K i with
    | inl u => cases u; exact hc
    | inr s =>
      cases s with
      | inl w =>
        have hyw := hy w.1 (Set.mem_univ w.1)
        simpa [w.2] using hyw
      | inr w =>
        have h1 : -Real.pi < Complex.arg (x.2 w) := Complex.neg_pi_lt_arg (x.2 w)
        have h2 : Complex.arg (x.2 w) ≤ Real.pi := Complex.arg_le_pi (x.2 w)
        have h2pi : 0 < 2 * Real.pi := by positivity
        exact ⟨div_nonneg (by linarith) h2pi.le, (div_le_one h2pi).mpr (by linarith)⟩
  have hlift : liftToRealSpace K p = y := by
    ext w
    change (if h : w = w₀ then (0 : ℝ) else p ((paramEquiv K).symm (Sum.inr (Sum.inl ⟨w, h⟩) : ParamIdx K))) = y w
    split_ifs with hw
    · have hyw₀ := hy w₀ (Set.mem_univ w₀)
      simp only [↓reduceIte, Set.mem_singleton_iff] at hyw₀
      rw [hw, hyw₀]
    · simp [p]
  have hpolar : polarParam K ε p = x := by
    have hnorm_w : ∀ w : InfinitePlace K, normAtPlace w x = c * expMapBasis y w := by
      intro w
      have := congrFun hnorm w
      simpa [normAtAllPlaces_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    refine Prod.ext ?_ ?_
    · ext w
      have hreal : |x.1 w| = c * expMapBasis y w.1 := by
        have := hnorm_w w.1
        rwa [normAtPlace_apply_of_isReal w.2] at this
      simp only [polarParam, hlift, p, Equiv.apply_symm_apply, ε]
      by_cases hx0 : 0 ≤ x.1 w
      · simp only [decide_eq_true_eq.mpr hx0, ↓reduceIte, one_mul]
        rw [← hreal, abs_of_nonneg hx0]
      · push Not at hx0
        simp only [decide_eq_false (not_le.mpr hx0), Bool.false_eq_true, ↓reduceIte, neg_one_mul]
        rw [← hreal, abs_of_neg hx0, neg_neg]
    · ext w
      have hcomp : ‖x.2 w‖ = c * expMapBasis y w.1 := by
        have := hnorm_w w.1
        rwa [normAtPlace_apply_of_isComplex w.2] at this
      simp only [polarParam, hlift, p, Equiv.apply_symm_apply]
      rw [← hcomp]
      have harg_eq : 2 * Real.pi * ((Complex.arg (x.2 w) + Real.pi) / (2 * Real.pi)) - Real.pi =
          Complex.arg (x.2 w) := by
        have hpi : (2 * Real.pi) ≠ 0 := by positivity
        field_simp [hpi]
        ring
      rw [harg_eq]
      exact Complex.norm_mul_exp_arg_mul_I (x.2 w)
  -- Pick the boundary index `i₀ : Fin d` where `p i₀ ∈ {0, 1}`.
  have hex_i₀ : ∃ i₀ : Fin (Module.finrank ℚ K), p i₀ = 0 ∨ p i₀ = 1 := by
    rcases hbd with hc01 | ⟨w, hw01⟩
    · refine ⟨(paramEquiv K).symm (Sum.inl () : ParamIdx K), ?_⟩
      simpa [p] using hc01
    · refine ⟨(paramEquiv K).symm (Sum.inr (Sum.inl w) : ParamIdx K), ?_⟩
      simpa [p] using hw01
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  obtain ⟨b, u, hu, hfu⟩ := mem_faceMap_image_of_eq_zero_or_one
    (Module.finrank_pos (R := ℚ) (M := K)) hp_cube hi₀
  refine Set.mem_iUnion.mpr ⟨(ε, i₀, b), u, hu, ?_⟩
  simp only [Function.comp_apply, hfu, hpolar]

end NormLeOneFrontier

/- ### Section 3: Quantitative ideal-class counting & coprime-to-`m` inclusion-exclusion -/

section IdealClassCounting

variable (K : Type*) [Field K] [NumberField K]

/-- Ideal-class asymptotic density constant `κ_K`. -/
noncomputable def idealClassDensity : ℝ :=
  (2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K) /
    (torsionOrder K * Real.sqrt |discr K|)

lemma idealClassDensity_pos : 0 < idealClassDensity K := by
  refine div_pos ?_ ?_
  · exact mul_pos (by positivity) (regulator_pos K)
  · exact mul_pos (Nat.cast_pos.mpr (torsionOrder_pos K)) <|
      Real.sqrt_pos_of_pos <| abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))

private lemma card_ideal_class_eq_principal_dvd {C : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}
    (hJ : ClassGroup.mk0 J = C⁻¹) (s : ℝ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ s ∧ ClassGroup.mk0 I = C} =
      Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal (I : Ideal (𝓞 K)) ∧
        absNorm (I : Ideal (𝓞 K)) ≤ s * absNorm (J : Ideal (𝓞 K))} := by
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  refine Nat.card_congr ?_
  refine ((Equiv.dvd J).subtypeEquiv fun I => ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : (Ideal (𝓞 K))⁰ => J ∣ I) _)
  rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
  simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, ← Submonoid.mul_def, _root_.map_mul, hJ,
    inv_mul_eq_one, Nat.cast_mul, mul_comm s, eq_comm, and_comm, and_congr_left_iff]
  exact fun _ =>
    (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J))).symm

open scoped Classical in
private noncomputable def equiv_lattice_idealSet (J : (Ideal (𝓞 K))⁰) (s : ℝ) :
    ↑({x | x ∈ (euclidean.toMixed K) ⁻¹' fundamentalCone K ∧
        mixedEmbedding.norm ((euclidean.toMixed K) x) ≤ s} ∩
      (ZLattice.comap ℝ (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))
        (euclidean.toMixed K).toLinearMap))
      ≃ {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ s} := by
  classical
  rw [ZLattice.coe_comap]
  refine (((euclidean.toMixed K).toEquiv.image _).trans (Equiv.subtypeEquivProp ?_)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ (mixedEmbedding.norm · ≤ s)).symm
  ext
  simp_rw [mem_idealSet, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe,
    mem_idealLattice, FractionalIdeal.coe_mk0]
  constructor
  · rintro ⟨_, ⟨⟨hx₁, hx₂⟩, _, ⟨x, hx₃, rfl⟩, h⟩, rfl⟩
    exact ⟨⟨hx₁, x, hx₃, h⟩, hx₂⟩
  · rintro ⟨⟨hx₁, ⟨x, hx₂, rfl⟩⟩, hx₃⟩
    exact ⟨(euclidean.toMixed K).symm (mixedEmbedding K x),
      ⟨⟨hx₁, hx₃⟩, ⟨(x : K), by simp [hx₂], rfl⟩⟩, rfl⟩

open scoped Classical in
private lemma volume_real_idealLattice_normLeOne (J : (Ideal (𝓞 K))⁰) :
    let Λ : Submodule ℤ (euclidean.mixedSpace K) :=
      ZLattice.comap ℝ (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))
        (euclidean.toMixed K).toLinearMap
    let b := Module.Free.chooseBasis ℤ Λ
    volume.real (((euclidean.toMixed K).symm.trans (b.ofZLatticeBasis ℝ Λ).equivFunL) '' normLeOne K) =
      (idealClassDensity K * (torsionOrder K : ℝ)) / (absNorm (J : Ideal (𝓞 K)) : ℝ) := by
  intro Λ b
  have hS_eq :
      (((euclidean.toMixed K).symm.trans (b.ofZLatticeBasis ℝ Λ).equivFunL) '' normLeOne K) =
        (b.ofZLatticeBasis ℝ Λ).equivFun '' ((euclidean.toMixed K) ⁻¹' normLeOne K) := by
    ext y
    simp only [Set.mem_image, ContinuousLinearEquiv.trans_apply, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(euclidean.toMixed K).symm x, by simpa using hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨euclidean.toMixed K x, hx, by rw [ContinuousLinearEquiv.symm_apply_apply]; rfl⟩
  rw [hS_eq, Measure.real,
    ZLattice.volume_image_eq_volume_div_covolume' Λ b
      ((euclidean.toMixed K).continuous.measurable (measurableSet_normLeOne K)).nullMeasurableSet,
    (euclidean.volumePreserving_toMixed K).measure_preimage (measurableSet_normLeOne K).nullMeasurableSet,
    volume_normLeOne, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (ZLattice.covolume_pos Λ volume).le,
    ZLattice.covolume_comap _ _ _ (euclidean.volumePreserving_toMixed K),
    covolume_idealLattice, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm,
    Rat.cast_natCast, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.coe_toReal,
    NNReal.coe_real_pi, ENNReal.toReal_ofReal (regulator_pos K).le, idealClassDensity]
  have htors : (torsionOrder K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have hJ0 : (absNorm (J : Ideal (𝓞 K)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (absNorm_ne_zero_of_nonZeroDivisors J)
  have hdisc : Real.sqrt |discr K| ≠ 0 :=
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
  field_simp [htors, hJ0, hdisc]
  rw [mul_pow]
  have hhalf : (1 / 2 : ℝ) ^ nrComplexPlaces K * 2 ^ nrComplexPlaces K = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination -(Real.pi ^ nrComplexPlaces K * regulator K) * hhalf

/-- Quantitative counting error for nonzero integral ideals of norm `≤ X` in a fixed class `C`. -/
theorem ideal_class_count_error_fixed (C : ClassGroup (𝓞 K)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ X : ℝ, 1 ≤ X →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ X ∧ ClassGroup.mk0 I = C} : ℝ) -
        idealClassDensity K * X| ≤ A * X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  let d := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let E := euclidean.mixedSpace K
  let Λ : Submodule ℤ E :=
    ZLattice.comap ℝ (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))
      (euclidean.toMixed K).toLinearMap
  let b := Module.Free.chooseBasis ℤ Λ
  let ι := Module.Free.ChooseBasisIndex ℤ Λ
  have hcard_ι : Fintype.card ι = d := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ Λ, euclidean.finrank]
  have : Nonempty ι := Fintype.card_pos_iff.mp (hcard_ι.symm ▸ hd_pos)
  let e_ι : Fin (Fintype.card ι - 1) ≃ Fin (d - 1) := finCongr (by omega)
  -- Transport `normLeOne K` to `ι → ℝ` via `T`.
  let T : mixedSpace K ≃L[ℝ] (ι → ℝ) :=
    (euclidean.toMixed K).symm.trans (b.ofZLatticeBasis ℝ Λ).equivFunL
  let S : Set (ι → ℝ) := T '' normLeOne K
  have hSb : IsBounded S := by
    rw [← NormedSpace.isVonNBounded_iff ℝ]
    exact Bornology.IsVonNBounded.image
      ((NormedSpace.isVonNBounded_iff ℝ).mpr (isBounded_normLeOne K)) (T : mixedSpace K →L[ℝ] (ι → ℝ))
  have hSm : MeasurableSet S :=
    T.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr (measurableSet_normLeOne K)
  -- Transfer the Lipschitz cover of `frontier (normLeOne K)` to `frontier S`.
  let α := ({w : InfinitePlace K // IsReal w} → Bool) × Fin d × Bool
  let f : α → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ) :=
    fun t u => T (polarParam K t.1 (faceMap hd_pos t.2.1 t.2.2 (u ∘ e_ι.symm)))
  have hf_lip : ∀ t : α, ∃ L : ℝ≥0, LipschitzOnWith L (f t) (stdCube (Fintype.card ι - 1)) := by
    intro t
    obtain ⟨C_p, hC_p⟩ := lipschitzOnWith_polarParam K t.1
    have he_lip : LipschitzWith 1 (fun u : Fin (Fintype.card ι - 1) → ℝ => u ∘ e_ι.symm) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro u v
      simp only [NNReal.coe_one, one_mul]
      rw [dist_pi_le_iff dist_nonneg]
      intro j
      exact dist_le_pi_dist u v (e_ι.symm j)
    have hcomp1 : LipschitzOnWith (1 * 1)
        (fun u : Fin (Fintype.card ι - 1) → ℝ => faceMap hd_pos t.2.1 t.2.2 (u ∘ e_ι.symm))
        (stdCube (Fintype.card ι - 1)) :=
      ((lipschitzWith_faceMap hd_pos t.2.1 t.2.2).comp he_lip).lipschitzOnWith
    have hmaps : Set.MapsTo
        (fun u : Fin (Fintype.card ι - 1) → ℝ => faceMap hd_pos t.2.1 t.2.2 (u ∘ e_ι.symm))
        (stdCube (Fintype.card ι - 1)) (stdCube d) := by
      intro u hu
      exact faceMap_mapsTo hd_pos t.2.1 t.2.2 (fun j _ => hu (e_ι.symm j) (Set.mem_univ _))
    have hcomp2 : LipschitzOnWith (C_p * (1 * 1))
        (fun u : Fin (Fintype.card ι - 1) → ℝ => polarParam K t.1 (faceMap hd_pos t.2.1 t.2.2 (u ∘ e_ι.symm)))
        (stdCube (Fintype.card ι - 1)) :=
      hC_p.comp hcomp1 hmaps
    refine ⟨‖(T : mixedSpace K →L[ℝ] (ι → ℝ))‖₊ * (C_p * (1 * 1)), ?_⟩
    exact (T : mixedSpace K →L[ℝ] (ι → ℝ)).lipschitz.comp_lipschitzOnWith hcomp2
  choose L hL using hf_lip
  have hCov : frontier S ⊆ ⋃ t : α, f t '' stdCube (Fintype.card ι - 1) := by
    rw [show frontier S = T '' frontier (normLeOne K) from (T.toHomeomorph.image_frontier (normLeOne K)).symm]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, u, hu, rfl⟩ := frontier_normLeOne_subset_iUnion K hx
    refine Set.mem_iUnion.mpr ⟨t, u ∘ e_ι, fun j _ => hu (e_ι j) (Set.mem_univ _), ?_⟩
    simp [f, Function.comp_assoc]
  obtain ⟨C_lat, hC_lat0, hC_lat⟩ := lattice_count_error_of_lipschitz_frontier hSb hSm f L hL hCov
  -- Compute volume.real S = (idealClassDensity K * torsionOrder K) / absNorm J.
  have hvol_S : volume.real S =
      (idealClassDensity K * (torsionOrder K : ℝ)) / (absNorm (J : Ideal (𝓞 K)) : ℝ) :=
    volume_real_idealLattice_normLeOne K J
  -- Assemble the bound for X ≥ 1 by setting t = (X * absNorm J) ^ (1 / d).
  have hJ_pos : (0 : ℝ) < (absNorm (J : Ideal (𝓞 K)) : ℝ) :=
    Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J)
  have hJ_ge1 : (1 : ℝ) ≤ (absNorm (J : Ideal (𝓞 K)) : ℝ) := by
    exact_mod_cast (absNorm_pos_of_nonZeroDivisors J)
  have htors_pos : (0 : ℝ) < (torsionOrder K : ℝ) := Nat.cast_pos.mpr (torsionOrder_pos K)
  refine ⟨C_lat * (absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (1 - (d : ℝ)⁻¹) / (torsionOrder K : ℝ),
    by positivity, fun X hX => ?_⟩
  have hXJ_ge1 : 1 ≤ X * (absNorm (J : Ideal (𝓞 K)) : ℝ) := by nlinarith
  have hXJ_pos : 0 < X * (absNorm (J : Ideal (𝓞 K)) : ℝ) := zero_lt_one.trans_le hXJ_ge1
  let t : ℝ := (X * (absNorm (J : Ideal (𝓞 K)) : ℝ)) ^ (d : ℝ)⁻¹
  have ht_ge1 : 1 ≤ t := Real.one_le_rpow hXJ_ge1 (by positivity)
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge1
  have ht_pow : t ^ d = X * (absNorm (J : Ideal (𝓞 K)) : ℝ) := by
    rw [← Real.rpow_natCast, Real.rpow_inv_rpow hXJ_pos.le hd_ne]
  have ht_err : t ^ (d - 1) = (absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (1 - (d : ℝ)⁻¹) * X ^ (1 - (d : ℝ)⁻¹) := by
    have hexp : ((d - 1 : ℕ) : ℝ) * (d : ℝ)⁻¹ = 1 - (d : ℝ)⁻¹ := by
      rw [Nat.cast_sub hd_pos, Nat.cast_one]
      field_simp [hd_ne]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXJ_pos.le, mul_comm (d : ℝ)⁻¹, hexp,
      Real.mul_rpow (zero_le_one.trans hX) hJ_pos.le, mul_comm]
  -- Match the lattice point count to the ideal count * torsionOrder K.
  have hcount_eq :
      Nat.card ((t • S) ∩ Set.range (zCast (ι := ι)) : Set (ι → ℝ)) =
        Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ X ∧ ClassGroup.mk0 I = C} *
          torsionOrder K := by
    rw [card_ideal_class_eq_principal_dvd K hJ X, card_isPrincipal_dvd_norm_le K J,
      ← Nat.card_congr (equiv_lattice_idealSet K J (X * absNorm (J : Ideal (𝓞 K))))]
    have hsmul_eq :
        t • ((euclidean.toMixed K) ⁻¹' normLeOne K) =
          {x | x ∈ (euclidean.toMixed K) ⁻¹' fundamentalCone K ∧
            mixedEmbedding.norm ((euclidean.toMixed K) x) ≤ X * absNorm (J : Ideal (𝓞 K))} := by
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne', Set.mem_preimage, mem_normLeOne,
        map_smul, Set.mem_ofPred_eq, Set.mem_preimage, mixedEmbedding.norm_smul,
        abs_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_pow,
        inv_mul_le_iff₀ (pow_pos ht_pos _), mul_one, ht_pow]
      exact and_congr_left fun _ =>
        ⟨fun h => by simpa [smul_inv_smul₀ ht_pos.ne'] using fundamentalCone.smul_mem_iff_mem ht_pos.ne' |>.mpr h,
         fun h => (fundamentalCone.smul_mem_iff_mem (inv_ne_zero ht_pos.ne')).mpr h⟩
    refine Nat.card_congr ?_
    refine (Equiv.subtypeEquiv (b.ofZLatticeBasis ℝ Λ).equivFun.toEquiv fun x => ?_).symm
    simp only [Set.mem_inter_iff, LinearEquiv.coe_toEquiv, Set.mem_range, S, T]
    constructor
    · rintro ⟨hx1, hx2⟩
      rw [← hsmul_eq] at hx1
      obtain ⟨y, hy, rfl⟩ := hx1
      refine ⟨⟨((euclidean.toMixed K).symm.trans (b.ofZLatticeBasis ℝ Λ).equivFunL) ((euclidean.toMixed K) y),
          ⟨(euclidean.toMixed K) y, hy, rfl⟩, ?_⟩, ?_⟩
      · simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply, map_smul]
        rfl
      · refine ⟨fun i => b.repr ⟨t • y, hx2⟩ i, ?_⟩
        ext i
        simpa [zCast, Module.Basis.equivFun_apply] using
          (b.ofZLatticeBasis_repr_apply ℝ Λ ⟨t • y, hx2⟩ i).symm
    · rintro ⟨⟨_, ⟨y, hy, rfl⟩, hxy⟩, z, hz⟩
      have hxs : x ∈ t • ((euclidean.toMixed K) ⁻¹' normLeOne K) := by
        have h1 : (b.ofZLatticeBasis ℝ Λ).equivFun x =
            (b.ofZLatticeBasis ℝ Λ).equivFun (t • (euclidean.toMixed K).symm y) := by
          rw [map_smul]
          exact hxy.symm
        have h2 := (b.ofZLatticeBasis ℝ Λ).equivFun.injective h1
        rw [h2]
        exact ⟨(euclidean.toMixed K).symm y, by simpa using hy, rfl⟩
      have hxΛ : x ∈ Λ := by
        rw [← (b.ofZLatticeBasis ℝ Λ).sum_repr x]
        refine Submodule.sum_mem Λ fun i _ => ?_
        have hi : (b.ofZLatticeBasis ℝ Λ).repr x i = (z i : ℝ) := (congrFun hz i).symm
        rw [hi, Int.cast_smul_eq_zsmul ℝ, Module.Basis.ofZLatticeBasis_apply]
        exact Submodule.smul_mem Λ (z i) (b i).2
      exact ⟨hsmul_eq ▸ hxs, hxΛ⟩
  -- Plug into hC_lat and divide by torsionOrder K.
  have hmain := hC_lat t ht_ge1
  rw [hcard_ι, hcount_eq, Nat.cast_mul, ht_pow, hvol_S, ht_err] at hmain
  have hsimp : X * (absNorm (J : Ideal (𝓞 K)) : ℝ) *
      (idealClassDensity K * (torsionOrder K : ℝ) / (absNorm (J : Ideal (𝓞 K)) : ℝ)) =
      idealClassDensity K * X * (torsionOrder K : ℝ) := by
    field_simp [hJ_pos.ne']
  rw [hsimp, ← sub_mul, abs_mul, abs_of_pos htors_pos] at hmain
  have := (le_div_iff₀ htors_pos).mpr hmain
  calc |(Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ X ∧ ClassGroup.mk0 I = C} : ℝ) -
        idealClassDensity K * X|
      ≤ C_lat * ((absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (1 - (d : ℝ)⁻¹) * X ^ (1 - (d : ℝ)⁻¹)) /
          (torsionOrder K : ℝ) := this
    _ = (C_lat * (absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (1 - (d : ℝ)⁻¹) / (torsionOrder K : ℝ)) *
          X ^ (1 - (d : ℝ)⁻¹) := by ring

/-- Uniform quantitative counting error across all classes `C : ClassGroup (𝓞 K)`. -/
theorem ideal_class_count_error :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (C : ClassGroup (𝓞 K)) (X : ℝ), 0 ≤ X →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ X ∧ ClassGroup.mk0 I = C} : ℝ) -
        idealClassDensity K * X| ≤ A * max X 1 ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  choose A_fn hA0 hA using ideal_class_count_error_fixed K
  let A_max : ℝ := ∑ C : ClassGroup (𝓞 K), A_fn C
  refine ⟨A_max + idealClassDensity K, by
    have : 0 ≤ A_max := Finset.sum_nonneg fun C _ => hA0 C
    linarith [idealClassDensity_pos K], fun C X hX => ?_⟩
  have hAC : A_fn C ≤ A_max :=
    Finset.single_le_sum (fun C' _ => hA0 C') (Finset.mem_univ C)
  have hexp_nn : 0 ≤ 1 - (Module.finrank ℚ K : ℝ)⁻¹ := by
    have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
    have : (Module.finrank ℚ K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
    linarith
  by_cases hX1 : 1 ≤ X
  · rw [max_eq_left hX1]
    have h1 := hA C X hX1
    have hrpow : 0 ≤ X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := Real.rpow_nonneg hX _
    have hκ : 0 ≤ idealClassDensity K := (idealClassDensity_pos K).le
    nlinarith
  · push Not at hX1
    rw [max_eq_right hX1.le, Real.one_rpow, mul_one]
    have hcard0 : Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ X ∧ ClassGroup.mk0 I = C} = 0 := by
      have : IsEmpty {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ X ∧ ClassGroup.mk0 I = C} :=
        ⟨fun ⟨I, hI, _⟩ => by
          have hpos : (1 : ℝ) ≤ (absNorm (I : Ideal (𝓞 K)) : ℝ) := by
            exact_mod_cast absNorm_pos_of_nonZeroDivisors I
          linarith⟩
      exact Nat.card_of_isEmpty
    rw [hcard0, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg (idealClassDensity_pos K).le hX)]
    have hAmax0 : 0 ≤ A_max := Finset.sum_nonneg fun C' _ => hA0 C'
    nlinarith [idealClassDensity_pos K]

/- ### Section 4: Coprime-to-`m` inclusion-exclusion & character L-series limit -/

lemma span_nat_ne_bot {m : ℕ} (hm : m ≠ 0) :
    Ideal.span {(m : 𝓞 K)} ≠ ⊥ := by
  intro h
  rw [Ideal.span_singleton_eq_bot] at h
  exact hm (Nat.cast_eq_zero.mp h)

/-- Prime ideals of `𝓞 K` dividing `(m)`. -/
noncomputable def primesAboveNat (m : ℕ) : Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(m : 𝓞 K)})).toFinset

lemma mem_primesAboveNat_iff {m : ℕ} (hm : m ≠ 0) {P : Ideal (𝓞 K)} :
    P ∈ primesAboveNat K m ↔ P.IsPrime ∧ P ≠ ⊥ ∧ P ∣ Ideal.span {(m : 𝓞 K)} := by
  rw [primesAboveNat, Multiset.mem_toFinset]
  have hbot := span_nat_ne_bot K hm
  constructor
  · intro hP
    have hprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    have hdvd : P ∣ Ideal.span {(m : 𝓞 K)} := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
    exact ⟨Ideal.isPrime_of_prime hprime, hprime.ne_zero, hdvd⟩
  · rintro ⟨hPp, hP0, hdvd⟩
    have hPprime : Prime P := Ideal.prime_of_isPrime hP0 hPp
    obtain ⟨q, hq_mem, hq_ass⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hbot hPprime.irreducible hdvd
    have hqeq : q = P := by
      rcases hq_ass with ⟨u, hu⟩
      have hu1 : (u : Ideal (𝓞 K)) = 1 :=
        (Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm
      simpa [hu1] using hu.symm
    rwa [hqeq] at hq_mem

lemma coprime_absNorm_prime_iff {m : ℕ} (hm : m.Prime) (I : (Ideal (𝓞 K))⁰) :
    Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m ↔
      ∀ P ∈ primesAboveNat K m, ¬ (P ∣ (I : Ideal (𝓞 K))) := by
  have hI0 : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.ne_zero I.2
  have hm0 : m ≠ 0 := hm.ne_zero
  rw [Nat.coprime_comm, hm.coprime_iff_not_dvd]
  constructor
  · intro hndvd P hP hPI
    rw [mem_primesAboveNat_iff K hm0] at hP
    have hmP : (m : 𝓞 K) ∈ P := (Ideal.le_of_dvd hP.2.2) (Ideal.subset_span rfl)
    have hPI_le : (I : Ideal (𝓞 K)) ≤ P := Ideal.le_of_dvd hPI
    have h1 : absNorm P ∣ absNorm (I : Ideal (𝓞 K)) := Ideal.absNorm_dvd_absNorm_of_le hPI_le
    -- Since `(m : 𝓞 K) ∈ P`, `P` is maximal and `𝓞 K ⧸ P` has characteristic `m`, so `m ∣ absNorm P`.
    have : P.IsMaximal := hP.1.isMaximal hP.2.1
    have hchar : (m : 𝓞 K ⧸ P) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
      exact hmP
    have hcard_dvd : m ∣ Nat.card (𝓞 K ⧸ P) := by
      let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
      have : Finite (𝓞 K ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (by
        rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hP.2.1)
      let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
      have hcp : CharP (𝓞 K ⧸ P) m := by
        obtain ⟨q, hq⟩ := CharP.exists (𝓞 K ⧸ P)
        have hqm : q ∣ m := (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) q m).mp hchar
        have hq0 : q ≠ 0 := by
          intro hq0'
          have : CharP (𝓞 K ⧸ P) 0 := hq0' ▸ hq
          have : CharZero (𝓞 K ⧸ P) := CharP.charP_to_charZero (𝓞 K ⧸ P)
          exact hm0 (Nat.cast_eq_zero.mp hchar)
        have hq1 : q ≠ 1 := by
          intro hq1'
          have h10 : ((1 : ℕ) : 𝓞 K ⧸ P) = 0 :=
            (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) q 1).mpr (by rw [hq1'])
          rw [Nat.cast_one] at h10
          exact one_ne_zero h10
        have hqeq : q = m := (hm.eq_one_or_self_of_dvd q hqm).resolve_left hq1
        exact hqeq ▸ hq
      have : Fact m.Prime := ⟨hm⟩
      obtain ⟨k, _, hcard⟩ := FiniteField.card (𝓞 K ⧸ P) m
      rw [Nat.card_eq_fintype_card, hcard]
      exact dvd_pow_self m k.ne_zero
    exact hndvd (hcard_dvd.trans h1)
  · intro hndvd hmdvd
    -- Factor I as a product of normalizedFactors; some factor P has `m ∣ absNorm P`.
    have hprod : (UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))).prod = I :=
      Ideal.prod_normalizedFactors_eq_self hI0
    have hnorm_prod : absNorm (I : Ideal (𝓞 K)) =
        ((UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))).map absNorm).prod := by
      conv_lhs => rw [← hprod]
      rw [map_multiset_prod]
    rw [hnorm_prod] at hmdvd
    have hex_dvd : ∀ s : Multiset ℕ, m ∣ s.prod → ∃ n ∈ s, m ∣ n := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro h1
        rw [Multiset.prod_zero] at h1
        exact absurd (Nat.le_of_dvd one_pos h1) (not_le.mpr hm.one_lt)
      | cons a t ih =>
        intro h
        rw [Multiset.prod_cons] at h
        rcases hm.dvd_mul.mp h with ha | ht
        · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
        · obtain ⟨n, hn, hmn⟩ := ih ht
          exact ⟨n, Multiset.mem_cons_of_mem hn, hmn⟩
    obtain ⟨n, hn_mem, hmn⟩ := hex_dvd _ hmdvd
    obtain ⟨P, hP_mem, rfl⟩ := Multiset.mem_map.mp hn_mem
    have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP_mem
    have hPI : P ∣ (I : Ideal (𝓞 K)) := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP_mem
    have hPp : P.IsPrime := Ideal.isPrime_of_prime hPprime
    have hmP : (m : 𝓞 K) ∈ P := by
      have : P.IsMaximal := hPp.isMaximal hPprime.ne_zero
      let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
      have : Finite (𝓞 K ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (by
        rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hPprime.ne_zero)
      let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
      obtain ⟨p, hp⟩ := CharP.exists (𝓞 K ⧸ P)
      have hp_prime : p.Prime := by
        rcases CharP.char_is_prime_or_zero (𝓞 K ⧸ P) p with hp' | hp0
        · exact hp'
        · exfalso
          have : CharP (𝓞 K ⧸ P) 0 := hp0 ▸ hp
          have : CharZero (𝓞 K ⧸ P) := CharP.charP_to_charZero (𝓞 K ⧸ P)
          exact not_finite (𝓞 K ⧸ P)
      have : Fact p.Prime := ⟨hp_prime⟩
      obtain ⟨r, _, hcard⟩ := FiniteField.card (𝓞 K ⧸ P) p
      have hmp : m ∣ p ^ (r : ℕ) := by
        rw [← hcard, ← Nat.card_eq_fintype_card]
        exact hmn
      have hmeqp : m = p := (Nat.prime_dvd_prime_iff_eq hm hp_prime).mp (hm.dvd_of_dvd_pow hmp)
      rw [hmeqp, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) p p).mpr (dvd_refl p)
    have hP_in : P ∈ primesAboveNat K m :=
      (mem_primesAboveNat_iff K hm0).mpr ⟨hPp, hPprime.ne_zero,
        Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmP))⟩
    exact hndvd P hP_in hPI

lemma prod_dvd_iff_forall_dvd_of_primes {T : Finset (Ideal (𝓞 K))}
    (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥) {I : Ideal (𝓞 K)} :
    (∏ P ∈ T, P) ∣ I ↔ ∀ P ∈ T, P ∣ I := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert P s hPs ih =>
    rw [Finset.prod_insert hPs]
    have hP : P.IsPrime ∧ P ≠ ⊥ := hT P (Finset.mem_insert_self P s)
    have hs : ∀ Q ∈ s, Q.IsPrime ∧ Q ≠ ⊥ := fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ)
    have hcop : IsCoprime P (∏ Q ∈ s, Q) := by
      refine IsCoprime.prod_right fun Q hQ => ?_
      have hQ' := hs Q hQ
      have hne : P ≠ Q := fun h => hPs (h ▸ hQ)
      exact Ideal.isCoprime_iff_sup_eq.mpr ((hP.1.isMaximal hP.2).coprime_of_ne (hQ'.1.isMaximal hQ'.2) hne)
    constructor
    · intro h Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQs
      · exact Ideal.dvd_iff_le.mpr ((Ideal.dvd_iff_le.mp h).trans Ideal.mul_le_left)
      · exact (ih hs).mp (Ideal.dvd_iff_le.mpr ((Ideal.dvd_iff_le.mp h).trans Ideal.mul_le_right)) Q hQs
    · intro h
      have h1 : P ∣ I := h P (Finset.mem_insert_self P s)
      have h2 : (∏ Q ∈ s, Q) ∣ I := (ih hs).mpr fun Q hQ => h Q (Finset.mem_insert_of_mem hQ)
      exact hcop.mul_dvd h1 h2

/-- Quantitative counting error for coprime-to-`m` ideals of norm `≤ X` in class `C`,
with main-term coefficient `κ_m` independent of `C`. -/
theorem ideal_class_coprime_count_error {m : ℕ} (hm : m.Prime) :
    ∃ (κ_m A_m : ℝ), 0 ≤ A_m ∧ ∀ (C : ClassGroup (𝓞 K)) (X : ℝ), 1 ≤ X →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ X ∧
          Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m ∧ ClassGroup.mk0 I = C} : ℝ) -
        κ_m * X| ≤ A_m * X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  obtain ⟨A, hA0, hA⟩ := ideal_class_count_error K
  let Pm := primesAboveNat K m
  have hPm_prime : ∀ P ∈ Pm, P.IsPrime ∧ P ≠ ⊥ := fun P hP =>
    let h := (mem_primesAboveNat_iff K hm.ne_zero).mp hP; ⟨h.1, h.2.1⟩
  let D : Finset (Ideal (𝓞 K)) → (Ideal (𝓞 K))⁰ := fun T =>
    if hT : T ⊆ Pm then
      ⟨∏ P ∈ T, P, mem_nonZeroDivisors_of_ne_zero (by
        rw [Ideal.zero_eq_bot]
        intro hbot
        -- In a domain (Ideal (𝓞 K) is a domain wrt multiplication of nonzero ideals)
        have : ∀ s : Finset (Ideal (𝓞 K)), s ⊆ Pm → (∏ P ∈ s, P) ≠ ⊥ := by
          intro s hs
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.prod_empty, Ideal.one_eq_top]
            exact top_ne_bot
          | insert P s' hPs ih =>
            rw [Finset.prod_insert hPs]
            intro hm0
            rcases Ideal.mul_eq_bot.mp hm0 with h1 | h2
            · exact (hPm_prime P (hs (Finset.mem_insert_self P s'))).2 h1
            · exact ih (Finset.Subset.trans (Finset.subset_insert P s') hs) h2
        exact this T hT hbot)⟩
    else 1
  have hD_val : ∀ T ∈ Pm.powerset, ((D T : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = ∏ P ∈ T, P := by
    intro T hT
    simp [D, Finset.mem_powerset.mp hT]
  let κ_m : ℝ := idealClassDensity K *
    ∑ T ∈ Pm.powerset, (-1 : ℝ) ^ T.card / (absNorm ((D T : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ)
  refine ⟨κ_m, ∑ _T ∈ Pm.powerset, A, Finset.sum_nonneg fun _ _ => hA0, fun C X hX => ?_⟩
  -- Express the coprime count as an alternating sum over T ∈ Pm.powerset.
  have hfin_all : Finite {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ X ∧ ClassGroup.mk0 I = C} := by
    have : Finite {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ ⌊X⌋₊} :=
      finite_setOfPred_absNorm_le₀ ⌊X⌋₊
    let hle : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ X ∧ ClassGroup.mk0 I = C} →
        {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ ⌊X⌋₊} :=
      fun ⟨I, h1, _⟩ => ⟨I, (Nat.le_floor_iff (zero_le_one.trans hX)).mpr h1⟩
    have hinj : Function.Injective hle := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h =>
      Subtype.ext (by simpa [hle] using congrArg Subtype.val h)
    exact Finite.of_injective hle hinj
  let _ : Fintype {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ X ∧ ClassGroup.mk0 I = C} :=
    Fintype.ofFinite _
  -- Inclusion-exclusion identity on this finite set.
  have hie :
      (Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ X ∧
          Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m ∧ ClassGroup.mk0 I = C} : ℝ) =
      ∑ T ∈ Pm.powerset, (-1 : ℝ) ^ T.card *
        (Nat.card {I' : (Ideal (𝓞 K))⁰ //
          absNorm (I' : Ideal (𝓞 K)) ≤ X / (absNorm ((D T : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) ∧
          ClassGroup.mk0 I' = C * (ClassGroup.mk0 (D T))⁻¹} : ℝ) := by
    -- First rewrite LHS as sum of indicator over all I with norm ≤ X and class C.
    have hlhs :
        (Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ X ∧
            Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m ∧ ClassGroup.mk0 I = C} : ℝ) =
        ∑ I : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ X ∧ ClassGroup.mk0 I = C},
          if Nat.Coprime (absNorm (I.1 : Ideal (𝓞 K))) m then (1 : ℝ) else 0 := by
      have heq :
          {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ X ∧
            Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m ∧ ClassGroup.mk0 I = C} ≃
          {I : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ X ∧ ClassGroup.mk0 I = C} //
            Nat.Coprime (absNorm (I.1 : Ideal (𝓞 K))) m} :=
        { toFun := fun ⟨I, h1, h2, h3⟩ => ⟨⟨I, h1, h3⟩, h2⟩
          invFun := fun ⟨⟨I, h1, h3⟩, h2⟩ => ⟨I, h1, h2, h3⟩
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp [Finset.sum_boole]
    rw [hlhs]
    -- Expand each indicator via powerset alternating sum over P ∈ Pm dividing I.
    have hind : ∀ I : (Ideal (𝓞 K))⁰,
        (if Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m then (1 : ℝ) else 0) =
        ∑ T ∈ Pm.powerset, (-1 : ℝ) ^ T.card *
          if ((D T : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)) then (1 : ℝ) else 0 := by
      intro I
      let S_I := Pm.filter fun P => P ∣ (I : Ideal (𝓞 K))
      have hsum_eq :
          ∑ T ∈ Pm.powerset, (-1 : ℝ) ^ T.card *
            (if ((D T : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)) then (1 : ℝ) else 0) =
          ∑ T ∈ S_I.powerset, (-1 : ℝ) ^ T.card := by
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, S_I]
        constructor
        · rintro ⟨hTPm, hTI⟩
          rw [hD_val T (Finset.mem_powerset.mpr hTPm),
            prod_dvd_iff_forall_dvd_of_primes K (fun P hP => hPm_prime P (hTPm hP))] at hTI
          intro P hPT
          exact Finset.mem_filter.mpr ⟨hTPm hPT, hTI P hPT⟩
        · intro hTS
          have hTPm : T ⊆ Pm := fun P hP => (Finset.mem_filter.mp (hTS hP)).1
          refine ⟨hTPm, ?_⟩
          rw [hD_val T (Finset.mem_powerset.mpr hTPm),
            prod_dvd_iff_forall_dvd_of_primes K (fun P hP => hPm_prime P (hTPm hP))]
          exact fun P hP => (Finset.mem_filter.mp (hTS hP)).2
      rw [hsum_eq]
      have hpow : ∀ s : Finset (Ideal (𝓞 K)),
          ∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card = if s = ∅ then 1 else 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s' ha _ =>
          rw [if_neg (Finset.insert_ne_empty a s'), Finset.powerset_insert, Finset.sum_union]
          · rw [Finset.sum_image]
            · rw [← Finset.sum_add_distrib]
              refine Finset.sum_eq_zero fun T hT => ?_
              have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
              rw [Finset.card_insert_of_notMem haT, pow_succ]
              ring
            · intro T₁ hT₁ T₂ hT₂ heq
              have ha1 : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
              have ha2 : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
              have := congrArg (fun u => u.erase a) heq
              simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
          · rw [Finset.disjoint_left]
            intro T hT1 hT2
            rw [Finset.mem_image] at hT2
            obtain ⟨U, _, rfl⟩ := hT2
            exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a U))
      rw [hpow S_I]
      have hiff : Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m ↔ S_I = ∅ := by
        rw [coprime_absNorm_prime_iff K hm, Finset.eq_empty_iff_forall_notMem]
        constructor
        · intro h P hP
          have hP' := Finset.mem_filter.mp hP
          exact h P hP'.1 hP'.2
        · intro h P hPm hPI
          exact h P (Finset.mem_filter.mpr ⟨hPm, hPI⟩)
      by_cases hc : Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m
      · rw [if_pos hc, if_pos (hiff.mp hc)]
      · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
    simp_rw [hind]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [← Finset.mul_sum]
    congr 1
    -- Bijection between `{I | N(I) ≤ X, [I] = C, D_T ∣ I}` and `{I' | N(I') ≤ X / N(D_T), [I'] = C * [D_T]⁻¹}`.
    have hD_pos : (0 : ℝ) < (absNorm ((D T : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) :=
      Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors (D T))
    have heq_T :
        {I : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ X ∧ ClassGroup.mk0 I = C} //
          ((D T : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ∣ (I.1 : Ideal (𝓞 K))} ≃
        {I' : (Ideal (𝓞 K))⁰ //
          absNorm (I' : Ideal (𝓞 K)) ≤ X / (absNorm ((D T : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) ∧
          ClassGroup.mk0 I' = C * (ClassGroup.mk0 (D T))⁻¹} := by
      refine
        { toFun := fun ⟨⟨I, h1, h2⟩, h3⟩ =>
            let I' := (Equiv.dvd (D T)).symm ⟨I, nonZeroDivisors_dvd_iff_dvd_coe.mpr h3⟩
            ⟨I', ?_, ?_⟩
          invFun := fun ⟨I', h1, h2⟩ =>
            ⟨⟨D T * I', ?_, ?_⟩, dvd_mul_right _ _⟩
          left_inv := fun ⟨⟨I, h1, h2⟩, h3⟩ => by
            refine Subtype.ext (Subtype.ext ?_)
            exact (Equiv.dvd_apply (D T) _).symm.trans
              (congrArg Subtype.val ((Equiv.dvd (D T)).apply_symm_apply
                ⟨I, nonZeroDivisors_dvd_iff_dvd_coe.mpr h3⟩))
          right_inv := fun ⟨I', h1, h2⟩ => by
            refine Subtype.ext ?_
            exact (Equiv.dvd (D T)).symm_apply_apply I' }
      · have hmul : (D T : (Ideal (𝓞 K))⁰) *
            (Equiv.dvd (D T)).symm ⟨I, nonZeroDivisors_dvd_iff_dvd_coe.mpr h3⟩ = I :=
          (Equiv.dvd_apply (D T) _).symm.trans
            (congrArg Subtype.val ((Equiv.dvd (D T)).apply_symm_apply
              ⟨I, nonZeroDivisors_dvd_iff_dvd_coe.mpr h3⟩))
        rw [le_div_iff₀ hD_pos, ← Nat.cast_mul, mul_comm (absNorm _), ← map_mul,
          ← Submonoid.coe_mul, hmul]
        exact h1
      · have hmul : (D T : (Ideal (𝓞 K))⁰) *
            (Equiv.dvd (D T)).symm ⟨I, nonZeroDivisors_dvd_iff_dvd_coe.mpr h3⟩ = I :=
          (Equiv.dvd_apply (D T) _).symm.trans
            (congrArg Subtype.val ((Equiv.dvd (D T)).apply_symm_apply
              ⟨I, nonZeroDivisors_dvd_iff_dvd_coe.mpr h3⟩))
        have hmk := congrArg ClassGroup.mk0 hmul
        rw [_root_.map_mul, h2] at hmk
        rw [eq_mul_inv_iff_mul_eq, mul_comm, hmk]
      · rw [Submonoid.coe_mul, map_mul, Nat.cast_mul]
        exact (le_div_iff₀ hD_pos).mp h1 |> fun h => by linarith
      · rw [_root_.map_mul, h2, mul_comm (ClassGroup.mk0 (D T)), mul_assoc,
          inv_mul_cancel, mul_one]
    rw [← Nat.card_congr heq_T, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [Finset.sum_boole]
  -- Apply `hA` term by term in the alternating sum!
  rw [hie]
  have hκX : κ_m * X = ∑ T ∈ Pm.powerset, (-1 : ℝ) ^ T.card *
      (idealClassDensity K * (X / (absNorm ((D T : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ))) := by
    simp only [κ_m, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hκX, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hD_ge1 : (1 : ℝ) ≤ (absNorm ((D T : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) := by
    exact_mod_cast absNorm_pos_of_nonZeroDivisors (D T)
  have hD_pos : (0 : ℝ) < (absNorm ((D T : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) :=
    zero_lt_one.trans_le hD_ge1
  have hXD_nn : 0 ≤ X / (absNorm ((D T : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) :=
    div_nonneg (zero_le_one.trans hX) hD_pos.le
  have hXD_le : max (X / (absNorm ((D T : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ)) 1 ≤ X :=
    max_le (div_le_self (zero_le_one.trans hX) hD_ge1) hX
  have hexp_nn : 0 ≤ 1 - (Module.finrank ℚ K : ℝ)⁻¹ := by
    have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
    linarith [inv_le_one_of_one_le₀ hd1]
  calc |(Nat.card {I' : (Ideal (𝓞 K))⁰ //
            absNorm (I' : Ideal (𝓞 K)) ≤ X / (absNorm ((D T : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) ∧
            ClassGroup.mk0 I' = C * (ClassGroup.mk0 (D T))⁻¹} : ℝ) -
          idealClassDensity K * (X / (absNorm ((D T : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ))|
      ≤ A * max (X / (absNorm ((D T : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ)) 1 ^
          (1 - (Module.finrank ℚ K : ℝ)⁻¹) := hA _ _ hXD_nn
    _ ≤ A * X ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hXD_le hexp_nn) hA0

/-- Reusable `Fintype` instance for nonzero integral ideals of fixed norm `n`. -/
noncomputable abbrev fintypeNormEq (n : ℕ) :
    Fintype {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n} :=
  have : Finite {I : Ideal (𝓞 K) // absNorm I = n} := finite_setOfPred_absNorm_eq n
  have : Finite {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n} :=
    Finite.of_injective
      (fun I : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n} =>
        (⟨I.1.1, I.2⟩ : {I : Ideal (𝓞 K) // absNorm I = n}))
      (fun a b h => by
        cases a; cases b; simp only [Subtype.mk.injEq] at h ⊢; exact Subtype.ext h)
  Fintype.ofFinite _

/-- Coefficients of the coprime-to-`m` class-group L-series `L_K^{(m)}(s, ψ)`. -/
noncomputable def coprimeClassCoeff (m : ℕ) (ψ : ClassGroup (𝓞 K) →* ℂˣ) (n : ℕ) : ℂ :=
  if n = 0 ∨ ¬ Nat.Coprime n m then 0
  else
    letI := fintypeNormEq K n
    ∑ I : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n},
      (ψ (ClassGroup.mk0 I.1) : ℂ)

/-- The coprime-to-`m` class-group L-series `L_K^{(m)}(s, ψ)`. -/
noncomputable def coprimeClassLSeries (m : ℕ) (ψ : ClassGroup (𝓞 K) →* ℂˣ) (s : ℂ) : ℂ :=
  LSeries (coprimeClassCoeff K m ψ) s

lemma norm_classGroup_char_eq_one (ψ : ClassGroup (𝓞 K) →* ℂˣ) (C : ClassGroup (𝓞 K)) :
    ‖(ψ C : ℂ)‖ = 1 := by
  have hpow : ((ψ C : ℂ) ^ Fintype.card (ClassGroup (𝓞 K))) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  have h1 : ‖(ψ C : ℂ)‖ ^ Fintype.card (ClassGroup (𝓞 K)) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp h1

lemma sum_classGroup_char_eq_zero {ψ : ClassGroup (𝓞 K) →* ℂˣ} (hψ : ψ ≠ 1) :
    ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) = 0 := by
  have hex : ∃ c₀ : ClassGroup (𝓞 K), ψ c₀ ≠ 1 := by
    by_contra h
    push Not at h
    exact hψ (MonoidHom.ext h)
  obtain ⟨c₀, hc₀⟩ := hex
  have hmul : (ψ c₀ : ℂ) * ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) =
      ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft c₀) _ _ fun C => ?_
    simp [map_mul]
  have hsub : ((ψ c₀ : ℂ) - 1) * ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) = 0 := by
    linear_combination hmul
  refine (mul_eq_zero.mp hsub).resolve_left ?_
  intro h
  exact hc₀ (Units.ext (sub_eq_zero.mp h))

lemma norm_coprimeClassCoeff_le (m : ℕ) (ψ : ClassGroup (𝓞 K) →* ℂˣ) (n : ℕ) :
    ‖coprimeClassCoeff K m ψ n‖ ≤ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) := by
  classical
  let _ := fintypeNormEq K n
  simp only [coprimeClassCoeff]
  split_ifs with h
  · simp
  · refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_classGroup_char_eq_one]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
    have : Finite {I : Ideal (𝓞 K) // absNorm I = n} := finite_setOfPred_absNorm_eq n
    exact_mod_cast Nat.card_le_card_of_injective
      (fun I : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n} =>
        (⟨I.1.1, I.2⟩ : {I : Ideal (𝓞 K) // absNorm I = n}))
      (fun a b h => by
        cases a; cases b; simp only [Subtype.mk.injEq] at h ⊢; exact Subtype.ext h)

lemma lSeriesSummable_coprimeClassCoeff (m : ℕ) (ψ : ClassGroup (𝓞 K) →* ℂˣ) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (coprimeClassCoeff K m ψ) s := by
  refine LSeriesSummable_of_sum_norm_bigO (r := 1) ?_ zero_le_one hs
  have hlim : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) / (n : ℝ))
      atTop (𝓝 (dedekindZeta_residue K)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr 2
    rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hO_zeta : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
      (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have hbd := hlim.isBoundedUnder_le
    rw [Asymptotics.isBigO_iff]
    obtain ⟨C, hC⟩ := (Metric.tendsto_atTop.mp hlim 1 zero_lt_one)
    refine ⟨|dedekindZeta_residue K| + 1, ?_⟩
    filter_upwards [eventually_ge_atTop (max C 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnC : C ≤ n := le_trans (le_max_left _ _) hn
    have hdist := hC n hnC
    rw [Real.dist_eq] at hdist
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hsum_nn, Real.rpow_one, Real.norm_of_nonneg hpos.le]
    have hle : (∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) / (n : ℝ) ≤
        |dedekindZeta_residue K| + 1 := by
      have := (abs_lt.mp hdist).2
      linarith [le_abs_self (dedekindZeta_residue K)]
    exact (div_le_iff₀ hpos).mp hle
  refine Asymptotics.IsBigO.trans ?_ hO_zeta
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards with n
  rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
  exact Finset.sum_le_sum fun k _ => norm_coprimeClassCoeff_le K m ψ k

/-- Partial sums of `coprimeClassCoeff K m ψ` for nontrivial `ψ ≠ 1` are `O(N^{1 - 1/d})`. -/
theorem partial_sum_coprimeClassCoeff_isBigO {m : ℕ} (hm : m.Prime)
    {ψ : ClassGroup (𝓞 K) →* ℂˣ} (hψ : ψ ≠ 1) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, coprimeClassCoeff K m ψ k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  obtain ⟨κ_m, A_m, hA_m0, hA_m⟩ := ideal_class_coprime_count_error K hm
  rw [Asymptotics.isBigO_iff]
  refine ⟨(Fintype.card (ClassGroup (𝓞 K)) : ℝ) * A_m, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  -- Reindex ∑_{k=1}^N coprimeClassCoeff k by class C ∈ ClassGroup (𝓞 K).
  have hsum_reindex :
      ∑ k ∈ Finset.Icc 1 N, coprimeClassCoeff K m ψ k =
      ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) *
        (Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ (N : ℝ) ∧
          Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m ∧ ClassGroup.mk0 I = C} : ℝ) := by
    have : Finite {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m} := by
      have : Finite {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ N} :=
        finite_setOfPred_absNorm_le₀ N
      exact Finite.of_injective
        (fun I : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ N ∧
            Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m} =>
          (⟨I.1, I.2.1⟩ : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ N}))
        (fun a b h => by cases a; cases b; simp only [Subtype.mk.injEq] at h ⊢; exact h)
    let _ : Fintype {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m} := Fintype.ofFinite _
    -- Express both sides as ∑ over all coprime I with norm ≤ N.
    have hlhs :
        ∑ k ∈ Finset.Icc 1 N, coprimeClassCoeff K m ψ k =
        ∑ I : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ N ∧
          Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m}, (ψ (ClassGroup.mk0 I.1) : ℂ) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ N ∧
          Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m}))
        (t := Finset.Icc 1 N)
        (g := fun I => absNorm (I.1 : Ideal (𝓞 K)))
        (f := fun I => (ψ (ClassGroup.mk0 I.1) : ℂ))
        (fun I _ => Finset.mem_Icc.mpr ⟨absNorm_pos_of_nonZeroDivisors I.1, I.2.1⟩)
      rw [← hfib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      have hk0 : k ≠ 0 := by omega
      by_cases hcop : Nat.Coprime k m
      · rw [coprimeClassCoeff, if_neg (by push Not; exact ⟨hk0, hcop⟩)]
        let _ := fintypeNormEq K k
        refine Finset.sum_nbij
          (fun I : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = k} =>
            (⟨I.1, I.2.symm ▸ hkN, I.2.symm ▸ hcop⟩ :
              {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ N ∧
                Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m}))
          ?_ ?_ ?_ ?_
        · intro I _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.2⟩
        · intro a _ b _ h
          exact Subtype.ext (congrArg (fun x => x.1) h)
        · intro J hJ
          exact ⟨⟨J.1, (Finset.mem_filter.mp hJ).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
        · intro _ _
          rfl
      · rw [coprimeClassCoeff, if_pos (Or.inr hcop)]
        symm
        refine Finset.sum_eq_zero fun I hI => ?_
        exfalso
        have h1 := (Finset.mem_filter.mp hI).2
        exact hcop (h1 ▸ I.2.2)
    have hrhs :
        ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) *
          (Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ (N : ℝ) ∧
            Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m ∧ ClassGroup.mk0 I = C} : ℝ) =
        ∑ I : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ N ∧
          Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m}, (ψ (ClassGroup.mk0 I.1) : ℂ) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ N ∧
          Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m}))
        (t := (Finset.univ : Finset (ClassGroup (𝓞 K))))
        (g := fun I => ClassGroup.mk0 I.1)
        (f := fun I => (ψ (ClassGroup.mk0 I.1) : ℂ))
        (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun C _ => ?_
      have heqC :
          {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ (N : ℝ) ∧
            Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m ∧ ClassGroup.mk0 I = C} ≃
          {I : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ N ∧
            Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m} // ClassGroup.mk0 I.1 = C} :=
        { toFun := fun ⟨I, h1, h2, h3⟩ => ⟨⟨I, by exact_mod_cast h1, h2⟩, h3⟩
          invFun := fun ⟨⟨I, h1, h2⟩, h3⟩ => ⟨I, by exact_mod_cast h1, h2, h3⟩
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
      rw [Nat.card_congr heqC, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hconst :
          ∑ I ∈ Finset.univ.filter (fun I : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ N ∧
              Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m} => ClassGroup.mk0 I.1 = C),
            (ψ (ClassGroup.mk0 I.1) : ℂ) =
          ∑ _I ∈ Finset.univ.filter (fun I : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ N ∧
              Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m} => ClassGroup.mk0 I.1 = C),
            (ψ C : ℂ) :=
        Finset.sum_congr rfl fun I hI => by rw [(Finset.mem_filter.mp hI).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
      push_cast; rfl
    rw [hlhs, hrhs]
  rw [hsum_reindex]
  -- Subtract `0 = (∑ C, ψ C) * (κ_m * N)`.
  have hzero : ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) * ((κ_m * (N : ℝ) : ℝ) : ℂ) = 0 := by
    rw [← Finset.sum_mul, sum_classGroup_char_eq_zero K hψ, zero_mul]
  rw [← sub_zero (∑ C : ClassGroup (𝓞 K), _), ← hzero, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hnorm_rhs : ‖(N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹)‖ =
      (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) :=
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  rw [hnorm_rhs]
  calc ∑ C : ClassGroup (𝓞 K),
        ‖(ψ C : ℂ) * (Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ (N : ℝ) ∧
            Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m ∧ ClassGroup.mk0 I = C} : ℝ) -
          (ψ C : ℂ) * ((κ_m * (N : ℝ) : ℝ) : ℂ)‖
      = ∑ C : ClassGroup (𝓞 K),
        |(Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ (N : ℝ) ∧
            Nat.Coprime (absNorm (I : Ideal (𝓞 K))) m ∧ ClassGroup.mk0 I = C} : ℝ) -
          κ_m * (N : ℝ)| := by
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [← mul_sub, norm_mul, norm_classGroup_char_eq_one, one_mul, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ _C : ClassGroup (𝓞 K), A_m * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) :=
        Finset.sum_le_sum fun C _ => hA_m C (N : ℝ) hN1
    _ = (Fintype.card (ClassGroup (𝓞 K)) : ℝ) * A_m * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Main analytic theorem of Part 1: for every prime `m` and every nontrivial class-group character
`ψ ≠ 1`, the coprime-to-`m` L-series `L_K^{(m)}(s, ψ)` has a finite limit as `s → 1⁺`. -/
theorem tendsto_coprimeClassLSeries_of_ne_one {m : ℕ} (hm : m.Prime)
    {ψ : ClassGroup (𝓞 K) →* ℂˣ} (hψ : ψ ≠ 1) :
    ∃ L₁ : ℂ, Tendsto (fun s : ℝ => coprimeClassLSeries K m ψ (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 L₁) := by
  let r : ℝ := 1 - (Module.finrank ℚ K : ℝ)⁻¹
  have hd_pos : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hd_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hr0 : 0 ≤ r := by
    have : (Module.finrank ℚ K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd_ge1
    linarith
  have hr1 : r < 1 := by
    have : (0 : ℝ) < (Module.finrank ℚ K : ℝ)⁻¹ := inv_pos.mpr hd_pos
    linarith
  have hO := partial_sum_coprimeClassCoeff_isBigO K hm hψ
  -- Extract an explicit bound ‖S(t)‖ ≤ C * t^r for all t ≥ 1.
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC₀
  let C_fin : ℝ := ∑ n ∈ Finset.Icc 1 N₀, ‖∑ k ∈ Finset.Icc 1 n, coprimeClassCoeff K m ψ k‖
  let C : ℝ := max C₀ 0 + C_fin
  have hC0 : 0 ≤ C := by
    have : 0 ≤ C_fin := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith [le_max_right C₀ 0]
  have hS_bound : ∀ t : ℝ, 1 ≤ t →
      ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coprimeClassCoeff K m ψ k‖ ≤ C * t ^ r := by
    intro t ht
    have hfl_ge1 : 1 ≤ ⌊t⌋₊ := (Nat.le_floor_iff (zero_le_one.trans ht)).mpr (by exact_mod_cast ht)
    have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (zero_le_one.trans ht)
    have htr_ge1 : 1 ≤ t ^ r := Real.one_le_rpow ht hr0
    by_cases hN : N₀ ≤ ⌊t⌋₊
    · have h1 := hN₀ ⌊t⌋₊ hN
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h1
      have h2 : (⌊t⌋₊ : ℝ) ^ r ≤ t ^ r := Real.rpow_le_rpow (Nat.cast_nonneg _) hfl_le hr0
      have h3 : C₀ * (⌊t⌋₊ : ℝ) ^ r ≤ max C₀ 0 * t ^ r := by
        calc C₀ * (⌊t⌋₊ : ℝ) ^ r
            ≤ max C₀ 0 * (⌊t⌋₊ : ℝ) ^ r :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ ≤ max C₀ 0 * t ^ r := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      have hCf0 : 0 ≤ C_fin := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have : max C₀ 0 * t ^ r ≤ C * t ^ r :=
        mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans htr_ge1)
      exact h1.trans (h3.trans this)
    · have hlt : ⌊t⌋₊ ≤ N₀ := le_of_not_ge hN
      have hmem : ⌊t⌋₊ ∈ Finset.Icc 1 N₀ := Finset.mem_Icc.mpr ⟨hfl_ge1, hlt⟩
      have h1 : ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coprimeClassCoeff K m ψ k‖ ≤ C_fin :=
        Finset.single_le_sum (f := fun n => ‖∑ k ∈ Finset.Icc 1 n, coprimeClassCoeff K m ψ k‖)
          (fun _ _ => norm_nonneg _) hmem
      have h2 : C_fin ≤ C := by linarith [le_max_right C₀ 0]
      exact h1.trans (h2.trans (le_mul_of_one_le_right hC0 htr_ge1))
  -- Define the limit integral at s = 1.
  let F : ℝ → ℝ → ℂ := fun s t =>
    (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coprimeClassCoeff K m ψ k) * (t : ℂ) ^ (-((s : ℂ) + 1))
  let bound : ℝ → ℝ := fun t => C * t ^ (r - 2)
  have hbound_int : IntegrableOn bound (Set.Ioi (1 : ℝ)) := by
    exact (integrableOn_Ioi_rpow_of_lt (by linarith : r - 2 < -1) zero_lt_one).const_mul C
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    intro s
    have h1 : LocallyIntegrableOn (fun t : ℝ =>
        (t : ℂ) ^ (-((s : ℂ) + 1)) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coprimeClassCoeff K m ψ k) (Set.Ici 1) := by
      refine locallyIntegrableOn_mul_sum_Icc (coprimeClassCoeff K m ψ) zero_le_one ?_
      refine ContinuousOn.locallyIntegrableOn (fun t ht => ?_) measurableSet_Ici
      exact (Complex.continuousAt_ofReal_cpow_const _ _
        (Or.inr (zero_lt_one.trans_le ht).ne')).continuousWithinAt
    have h2 := (h1.mono_set Set.Ioi_subset_Ici_self).aestronglyMeasurable
    exact h2.congr (Eventually.of_forall fun t => mul_comm _ _)
  have hF_dom : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))), ‖F s t‖ ≤ bound t := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht1
    simp only [F, bound, norm_mul]
    have hcpow : ‖(t : ℂ) ^ (-((s : ℂ) + 1))‖ = t ^ (-(s + 1)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp
    rw [hcpow]
    have hpow_le : t ^ (-(s + 1)) ≤ t ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith [Set.mem_Ioi.mp hs])
    calc ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coprimeClassCoeff K m ψ k‖ * t ^ (-(s + 1))
        ≤ (C * t ^ r) * t ^ (-2 : ℝ) :=
          mul_le_mul (hS_bound t ht1.le) hpow_le (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = C * t ^ (r - 2) := by
          rw [mul_assoc, ← Real.rpow_add ht0, sub_eq_add_neg]
  have hF_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      Tendsto (fun s : ℝ => F s t) (𝓝[>] (1 : ℝ)) (𝓝 (F 1 t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    refine Tendsto.mul tendsto_const_nhds ?_
    have hcont : Continuous (fun s : ℝ => (t : ℂ) ^ (-((s : ℂ) + 1))) := by
      refine Continuous.const_cpow (by fun_prop) (Or.inl ?_)
      exact Complex.ofReal_ne_zero.mpr ht0.ne'
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hint_lim : Tendsto (fun s : ℝ => ∫ t in Set.Ioi (1 : ℝ), F s t)
      (𝓝[>] (1 : ℝ)) (𝓝 (∫ t in Set.Ioi (1 : ℝ), F 1 t)) :=
    tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall hF_meas) hF_dom hbound_int hF_lim
  refine ⟨∫ t in Set.Ioi (1 : ℝ), F 1 t, ?_⟩
  have hmul_lim : Tendsto (fun s : ℝ => (s : ℂ) * ∫ t in Set.Ioi (1 : ℝ), F s t)
      (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℂ) * ∫ t in Set.Ioi (1 : ℝ), F 1 t)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hint_lim
  rw [one_mul] at hmul_lim
  refine hmul_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : (1 : ℝ) < s := hs
  have hS : LSeriesSummable (coprimeClassCoeff K m ψ) (s : ℂ) :=
    lSeriesSummable_coprimeClassCoeff K m ψ (by simpa using hs1)
  have heq := LSeries_eq_mul_integral (coprimeClassCoeff K m ψ) hr0
    (by simpa using hr1.trans hs1 : r < (s : ℂ).re) hS hO
  exact heq.symm

end IdealClassCounting

end Part1

section Part2

open NumberField Ideal Polynomial
open scoped nonZeroDivisors

/- ### Section 1: Auxiliary prime `m ≡ 1 (mod 2n)` and `n`-th powers `H ⊆ (ZMod m)ˣ` -/

section AuxPrime

lemma exists_aux_prime (L : Type*) [Field L] [NumberField L] {n : ℕ} (hn : 2 ≤ n) :
    ∃ m : ℕ, m.Prime ∧ 2 < m ∧ (2 * n) ∣ (m - 1) ∧
      Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(m : ℤ)}) := by
  have hq : 2 * n ≠ 0 := by omega
  obtain ⟨m, hm_gt, hm_prime, hm_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq ((discr L).natAbs + 2) hq (Nat.coprime_one_left _)
  have hm2 : 2 < m := by omega
  have hm_dvd : 2 * n ∣ m - 1 :=
    (Nat.modEq_iff_dvd' hm_prime.one_lt.le).mp hm_mod.symm
  have hndvd : ¬ (m : ℤ) ∣ discr L := by
    intro hdvd
    have hdvd_nat : m ∣ (discr L).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using this
    have hpos : 0 < (discr L).natAbs := Int.natAbs_pos.mpr (discr_ne_zero L)
    have hle : m ≤ (discr L).natAbs := Nat.le_of_dvd hpos hdvd_nat
    omega
  have hunr : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(m : ℤ)}) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L)
      (Nat.prime_iff_prime_int.mp hm_prime)).mp hndvd
  exact ⟨m, hm_prime, hm2, hm_dvd, hunr⟩

/-- Subgroup of `n`-th powers in `(ZMod m)ˣ`. -/
def nthPowersSubgroup (m n : ℕ) : Subgroup (ZMod m)ˣ :=
  (powMonoidHom (α := (ZMod m)ˣ) n).range

lemma mem_nthPowersSubgroup_iff {m n : ℕ} {u : (ZMod m)ˣ} :
    u ∈ nthPowersSubgroup m n ↔ ∃ v : (ZMod m)ˣ, v ^ n = u :=
  Iff.rfl

lemma neg_one_mem_nthPowers {m n : ℕ} (hm : m.Prime) (hdvd : 2 * n ∣ m - 1) :
    (-1 : (ZMod m)ˣ) ∈ nthPowersSubgroup m n := by
  have : Fact m.Prime := ⟨hm⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod m)ˣ)
  have hcard : Fintype.card (ZMod m)ˣ = m - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hm]
  have hord : orderOf g = m - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  obtain ⟨k, hk⟩ := hdvd
  let u₀ : (ZMod m)ˣ := g ^ (n * k)
  have hu₀_sq : u₀ ^ 2 = 1 := by
    rw [← pow_mul, show n * k * 2 = 2 * n * k by ring, ← hk, ← hord, pow_orderOf_eq_one]
  have hu₀_ne : u₀ ≠ 1 := by
    intro h1
    have hd : orderOf g ∣ n * k := orderOf_dvd_of_pow_eq_one h1
    rw [hord, hk] at hd
    have hm1 : 0 < m - 1 := Nat.sub_pos_of_lt hm.one_lt
    have hpos : 0 < n * k := by nlinarith
    have hle : 2 * n * k ≤ n * k := Nat.le_of_dvd hpos hd
    nlinarith
  have hu₀_eq : u₀ = -1 := by
    have hval : (u₀ : ZMod m) ^ 2 = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu₀_sq
    have hfac : ((u₀ : ZMod m) - 1) * ((u₀ : ZMod m) + 1) = 0 := by
      linear_combination hval
    rcases mul_eq_zero.mp hfac with h | h
    · exfalso; exact hu₀_ne (Units.ext (sub_eq_zero.mp h))
    · exact Units.ext (eq_neg_of_add_eq_zero_left h)
  refine ⟨g ^ k, ?_⟩
  change (g ^ k) ^ n = -1
  rw [← pow_mul, mul_comm k n]
  exact hu₀_eq

open scoped Classical in
lemma exists_gen_quot_nthPowers {m n : ℕ} (hm : m.Prime) (hn : 0 < n) (hdvd : n ∣ m - 1) :
    ∃ a : (ZMod m)ˣ,
      orderOf (QuotientGroup.mk a : (ZMod m)ˣ ⧸ nthPowersSubgroup m n) = n ∧
      (∀ q : (ZMod m)ˣ ⧸ nthPowersSubgroup m n,
        q ∈ Subgroup.zpowers (QuotientGroup.mk a : (ZMod m)ˣ ⧸ nthPowersSubgroup m n)) ∧
      Nat.card ((ZMod m)ˣ ⧸ nthPowersSubgroup m n) = n ∧
      Nat.card (nthPowersSubgroup m n) = (m - 1) / n := by
  have : Fact m.Prime := ⟨hm⟩
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := (ZMod m)ˣ)
  have hcard : Nat.card (ZMod m)ˣ = m - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hm]
  have hord_a : orderOf a = m - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha, hcard]
  let q_a : (ZMod m)ˣ ⧸ nthPowersSubgroup m n := QuotientGroup.mk a
  have hgen : ∀ q : (ZMod m)ˣ ⧸ nthPowersSubgroup m n, q ∈ Subgroup.zpowers q_a := by
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha u)
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, (map_zpow (QuotientGroup.mk' (nthPowersSubgroup m n)) a k).symm⟩
  have hpow_n : q_a ^ n = 1 := by
    change QuotientGroup.mk (a ^ n) = 1
    rw [QuotientGroup.eq_one_iff]
    exact ⟨a, rfl⟩
  have hord_q : orderOf q_a = n := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow_n) ?_
    have hmem : a ^ orderOf q_a ∈ nthPowersSubgroup m n := by
      rw [← QuotientGroup.eq_one_iff]
      have : (QuotientGroup.mk a : (ZMod m)ˣ ⧸ nthPowersSubgroup m n) ^ orderOf q_a = 1 :=
        pow_orderOf_eq_one q_a
      simpa [← map_pow] using this
    obtain ⟨v, hv⟩ := hmem
    change v ^ n = a ^ orderOf q_a at hv
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ha v)
    have hpow_eq : a ^ (k * (n : ℤ)) = a ^ ((orderOf q_a : ℤ)) := by
      rw [zpow_mul, hk, zpow_natCast, zpow_natCast, hv]
    have hsub1 : a ^ (k * (n : ℤ) - (orderOf q_a : ℤ)) = 1 := by
      rw [zpow_sub, hpow_eq, mul_inv_cancel]
    have hdvd_z : ((orderOf a : ℕ) : ℤ) ∣ k * (n : ℤ) - (orderOf q_a : ℤ) :=
      orderOf_dvd_iff_zpow_eq_one.mpr hsub1
    have hn_dvd_ord : (n : ℤ) ∣ (orderOf a : ℤ) := by
      rw [hord_a]; exact_mod_cast hdvd
    have hn_dvd_sub : (n : ℤ) ∣ k * (n : ℤ) - (orderOf q_a : ℤ) := hn_dvd_ord.trans hdvd_z
    have hn_dvd_q : (n : ℤ) ∣ (orderOf q_a : ℤ) := by
      have h1 : (n : ℤ) ∣ k * (n : ℤ) := dvd_mul_left _ _
      have h2 := dvd_sub h1 hn_dvd_sub
      simpa using h2
    exact_mod_cast hn_dvd_q
  have hcard_q : Nat.card ((ZMod m)ˣ ⧸ nthPowersSubgroup m n) = n := by
    rw [← orderOf_eq_card_of_forall_mem_zpowers hgen, hord_q]
  have hcard_H : Nat.card (nthPowersSubgroup m n) = (m - 1) / n := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (nthPowersSubgroup m n)
    rw [hcard, hcard_q] at hlag
    exact Nat.eq_div_of_mul_eq_right hn.ne' hlag.symm
  exact ⟨a, hord_q, hgen, hcard_q, hcard_H⟩

end AuxPrime

/- ### Section 2: Block-triangular determinant and principal norms in `H` -/

section PrincipalNormInH

/-- Determinant of a linear endomorphism preserving a subspace `W` factors as the product of the
determinants on `W` and on `V ⧸ W`. -/
lemma linearMap_det_short_exact {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (W : Submodule F V) (f : V →ₗ[F] V) (hW : ∀ x ∈ W, f x ∈ W) :
    LinearMap.det f =
      LinearMap.det (f.restrict hW) *
      LinearMap.det (W.mapQ W f (fun x hx => hW x hx)) := by
  classical
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let e : (W × W') ≃ₗ[F] V := Submodule.prodEquivOfIsCompl W W' hcompl
  let eQ : W' ≃ₗ[F] (V ⧸ W) := (Submodule.quotientEquivOfIsCompl W W' hcompl).symm
  let bW := Module.finBasis F W
  let bW' := Module.finBasis F W'
  let bProd : Module.Basis (Fin (Module.finrank F W) ⊕ Fin (Module.finrank F W')) F (W × W') :=
    bW.prod bW'
  let bV : Module.Basis (Fin (Module.finrank F W) ⊕ Fin (Module.finrank F W')) F V :=
    bProd.map e
  let M := LinearMap.toMatrix bV bV f
  have he_inl : ∀ w : W, e (w, 0) = (w : V) := fun w => by
    change (w : V) + 0 = (w : V)
    exact add_zero _
  have he_inr : ∀ w' : W', e (0, w') = (w' : V) := fun w' => by
    change 0 + (w' : V) = (w' : V)
    exact zero_add _
  have hM_eq : M = Matrix.fromBlocks (LinearMap.toMatrix bW bW (f.restrict hW))
      (Matrix.of fun i j => bW.repr (e.symm (f (bW' j : V))).1 i)
      0
      (LinearMap.toMatrix bW' bW' (eQ.symm.toLinearMap.comp ((W.mapQ W f (fun x hx => hW x hx)).comp eQ.toLinearMap))) := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [M, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁, bV, bProd,
          Module.Basis.map_apply, Module.Basis.map_repr, Module.Basis.prod_apply,
          Module.Basis.prod_repr_inl, LinearEquiv.trans_apply, Sum.elim_inl,
          Function.comp_apply, LinearMap.coe_inl]
        have hfx : f (e (bW j, 0)) = e (f.restrict hW (bW j), 0) := by
          rw [he_inl, he_inl]; rfl
        rw [hfx, e.symm_apply_apply]
      | inr j =>
        simp only [M, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, bV,
          bProd, Module.Basis.map_apply, Module.Basis.map_repr, Module.Basis.prod_apply,
          Module.Basis.prod_repr_inl, LinearEquiv.trans_apply, Sum.elim_inr,
          Function.comp_apply, LinearMap.coe_inr]
        rw [he_inr]
    | inr i =>
      cases b with
      | inl j =>
        simp only [M, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, bV,
          bProd, Module.Basis.map_apply, Module.Basis.map_repr, Module.Basis.prod_apply,
          Module.Basis.prod_repr_inr, LinearEquiv.trans_apply, Sum.elim_inl,
          Function.comp_apply, LinearMap.coe_inl]
        have hfx : f (e (bW j, 0)) = e (f.restrict hW (bW j), 0) := by
          rw [he_inl, he_inl]; rfl
        rw [hfx, e.symm_apply_apply]
        simp
      | inr j =>
        simp only [M, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂, bV, bProd,
          Module.Basis.map_apply, Module.Basis.map_repr, Module.Basis.prod_apply,
          Module.Basis.prod_repr_inr, LinearEquiv.trans_apply, Sum.elim_inr,
          Function.comp_apply, LinearMap.coe_inr, LinearMap.comp_apply, LinearEquiv.coe_coe]
        have hsplit : (e.symm (f (bW' j : V))).2 =
            eQ.symm (W.mapQ W f (fun x hx => hW x hx) (eQ (bW' j))) := by
          apply eQ.injective
          rw [eQ.apply_symm_apply]
          have hsum : f (bW' j : V) = ((e.symm (f (bW' j : V))).1 : V) + ((e.symm (f (bW' j : V))).2 : V) :=
            (e.apply_symm_apply (f (bW' j : V))).symm
          have heQ_apply : ∀ w' : W', eQ w' = W.mkQ (w' : V) := fun w' => by
            simp [eQ, Submodule.quotientEquivOfIsCompl]
          rw [heQ_apply, heQ_apply]
          change W.mkQ ((e.symm (f (bW' j : V))).2 : V) = W.mkQ (f (bW' j : V))
          conv_rhs =>
            rw [hsum, map_add, Submodule.mkQ_apply,
              (Submodule.Quotient.mk_eq_zero W).mpr (e.symm (f (bW' j : V))).1.2, zero_add]
        rw [he_inr, hsplit]
  rw [← LinearMap.det_toMatrix bV, show LinearMap.toMatrix bV bV f = M from rfl, hM_eq,
    Matrix.det_fromBlocks_zero₂₁, LinearMap.det_toMatrix bW, LinearMap.det_toMatrix bW']
  congr 1
  have hconj := LinearMap.det_conj (W.mapQ W f (fun x hx => hW x hx)) eQ.symm
  simpa [LinearEquiv.conj_apply] using hconj

/-- Determinant of a coordinatewise endomorphism on a finite heterogeneous product of finite-dimensional
vector spaces equals the product of the factor determinants. -/
lemma linearMap_det_pi_hetero {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    [∀ i, FiniteDimensional F (M i)] (f : ∀ i, M i →ₗ[F] M i) :
    LinearMap.det (LinearMap.pi fun i => (f i).comp (LinearMap.proj (R := F) (φ := M) i)) =
      ∏ i : ι, LinearMap.det (f i) := by
  classical
  suffices hfin : ∀ s : Finset ι,
      LinearMap.det (LinearMap.pi fun i : s => (f i.1).comp (LinearMap.proj (R := F) (φ := fun j : s => M j.1) i)) =
        ∏ i ∈ s, LinearMap.det (f i) by
    let e : (∀ i : (Finset.univ : Finset ι), M i.1) ≃ₗ[F] (∀ i : ι, M i) :=
      { toFun := fun x i => x ⟨i, Finset.mem_univ i⟩
        invFun := fun x i => x i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hconj := LinearMap.det_conj
      (LinearMap.pi fun i : (Finset.univ : Finset ι) =>
        (f i.1).comp (LinearMap.proj (R := F) (φ := fun j : (Finset.univ : Finset ι) => M j.1) i)) e
    have heq : e.conj (LinearMap.pi fun i : (Finset.univ : Finset ι) =>
        (f i.1).comp (LinearMap.proj (R := F) (φ := fun j : (Finset.univ : Finset ι) => M j.1) i)) =
        LinearMap.pi fun i : ι => (f i).comp (LinearMap.proj (R := F) (φ := M) i) := by
      ext x i; rfl
    exact (congrArg LinearMap.det heq.symm).trans (hconj.trans (hfin Finset.univ))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have : Subsingleton (∀ i : (∅ : Finset ι), M i.1) :=
      ⟨fun a b => funext fun ⟨_, hi⟩ => absurd hi (Finset.notMem_empty _)⟩
    exact LinearMap.det_eq_one_of_subsingleton _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    let e : (M a × (∀ i : s, M i.1)) ≃ₗ[F] (∀ i : (insert a s : Finset ι), M i.1) :=
      { toFun := fun p i =>
          if h : i.1 = a then h.symm ▸ p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        invFun := fun x =>
          (x ⟨a, Finset.mem_insert_self a s⟩,
           fun i => x ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        map_add' := fun p q => by
          ext ⟨i, hi⟩; simp only [Pi.add_apply]; split_ifs with h <;> first | (subst h; rfl) | rfl
        map_smul' := fun c p => by
          ext ⟨i, hi⟩; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs with h <;> first | (subst h; rfl) | rfl
        left_inv := fun ⟨x, y⟩ => by
          refine Prod.ext (dif_pos rfl) ?_
          funext ⟨i, hi⟩
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          exact dif_neg hne
        right_inv := fun x => by
          funext ⟨i, hi⟩
          dsimp only
          split_ifs with h <;> first | (subst h; rfl) | rfl }
    let g_s := LinearMap.pi fun i : s => (f i.1).comp (LinearMap.proj (R := F) (φ := fun j : s => M j.1) i)
    have heq : e.toLinearMap.comp (((f a).prodMap g_s).comp e.symm.toLinearMap) =
        LinearMap.pi fun i : (insert a s : Finset ι) =>
          (f i.1).comp (LinearMap.proj (R := F) (φ := fun j : (insert a s : Finset ι) => M j.1) i) := by
      apply LinearMap.ext; intro x; funext ⟨i, hi⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.prodMap_apply, LinearMap.pi_apply, LinearMap.proj_apply, e, g_s,
        LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_symm_mk]
      split_ifs with h <;> first | (subst h; rfl) | rfl
    rw [← heq, LinearMap.det_conj, LinearMap.det_prodMap, ih]

/-- Prime ideals of `𝓞 E` dividing `(m)`. -/
noncomputable def primesAboveNatAlg (E : Type*) [Field E] [NumberField E] (m : ℕ) :
    Finset (Ideal (𝓞 E)) :=
  (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(m : 𝓞 E)})).toFinset

lemma mem_primesAboveNatAlg_iff (E : Type*) [Field E] [NumberField E] {m : ℕ} (hm : m ≠ 0)
    {P : Ideal (𝓞 E)} :
    P ∈ primesAboveNatAlg E m ↔ P.IsPrime ∧ P ≠ ⊥ ∧ P ∣ Ideal.span {(m : 𝓞 E)} := by
  rw [primesAboveNatAlg, Multiset.mem_toFinset]
  have hbot : Ideal.span {(m : 𝓞 E)} ≠ ⊥ := by
    intro h; rw [Ideal.span_singleton_eq_bot] at h; exact hm (Nat.cast_eq_zero.mp h)
  constructor
  · intro hP
    have hprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    have hdvd : P ∣ Ideal.span {(m : 𝓞 E)} := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
    exact ⟨Ideal.isPrime_of_prime hprime, hprime.ne_zero, hdvd⟩
  · rintro ⟨hPp, hP0, hdvd⟩
    have hPprime : Prime P := Ideal.prime_of_isPrime hP0 hPp
    obtain ⟨q, hq_mem, hq_ass⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hbot hPprime.irreducible hdvd
    have hqeq : q = P := by
      rcases hq_ass with ⟨u, hu⟩
      have hu1 : (u : Ideal (𝓞 E)) = 1 :=
        (Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm
      simpa [hu1] using hu.symm
    rwa [hqeq] at hq_mem

/-- Canonical `ZMod m`-algebra structure on `𝓞 E ⧸ I` when `(m : 𝓞 E) ∈ I`. -/
noncomputable abbrev zmodAlgebraOfMem {E : Type*} [Field E] [NumberField E] {m : ℕ} {I : Ideal (𝓞 E)}
    (hmI : (m : 𝓞 E) ∈ I) : Algebra (ZMod m) (𝓞 E ⧸ I) :=
  let c := ringChar (𝓞 E ⧸ I)
  have hdvd : c ∣ m := ringChar.dvd (by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact hmI)
  (ZMod.castHom hdvd (𝓞 E ⧸ I)).toAlgebra

/-- Multiplication by `α : 𝓞 E` viewed as a `ZMod m`-linear endomorphism of `𝓞 E ⧸ I`. -/
noncomputable def lmulModZMod {E : Type*} [Field E] [NumberField E] {m : ℕ} {I : Ideal (𝓞 E)}
    (hmI : (m : 𝓞 E) ∈ I) (α : 𝓞 E) :
    letI := zmodAlgebraOfMem hmI
    (𝓞 E ⧸ I) →ₗ[ZMod m] (𝓞 E ⧸ I) :=
  letI := zmodAlgebraOfMem hmI
  Algebra.lmul (ZMod m) (𝓞 E ⧸ I) (Ideal.Quotient.mk I α)

lemma finiteDimensional_quot_zmod {E : Type*} [Field E] [NumberField E] {m : ℕ} [Fact m.Prime]
    {I : Ideal (𝓞 E)} (hmI : (m : 𝓞 E) ∈ I) :
    letI := zmodAlgebraOfMem hmI
    FiniteDimensional (ZMod m) (𝓞 E ⧸ I) := by
  let _ := zmodAlgebraOfMem hmI
  have hI0 : I ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hmI
    exact (Fact.out : m.Prime).ne_zero (Nat.cast_eq_zero.mp hmI)
  have hfin : Finite (𝓞 E ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp (by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hI0)
  exact Module.Finite.of_finite

/-- For a nonzero prime `P` of `𝓞 E` with `(m : 𝓞 E) ∈ P ^ n` (`n ≥ 1`), the `ZMod m`-determinant of
multiplication by `α` on `𝓞 E ⧸ P ^ k` equals `(det on 𝓞 E ⧸ P) ^ k` for all `k ≤ n`. -/
lemma det_lmulModZMod_prime_pow {E : Type*} [Field E] [NumberField E] {m n : ℕ} [hm : Fact m.Prime]
    (hn : 1 ≤ n) {P : Ideal (𝓞 E)} (hPp : P.IsPrime) (hP0 : P ≠ ⊥) (hmPn : (m : 𝓞 E) ∈ P ^ n) (α : 𝓞 E) :
    ∀ k : ℕ, (hk : k ≤ n) →
      let hmPk : (m : 𝓞 E) ∈ P ^ k := (Ideal.pow_le_pow_right hk) hmPn
      let hmP1 : (m : 𝓞 E) ∈ P := by simpa using (Ideal.pow_le_pow_right hn) hmPn
      letI := zmodAlgebraOfMem hmPk
      letI := zmodAlgebraOfMem hmP1
      LinearMap.det (lmulModZMod hmPk α) = (LinearMap.det (lmulModZMod hmP1 α)) ^ k := by
  intro k hk
  induction k with
  | zero =>
    simp only [pow_zero]
    have : Subsingleton (𝓞 E ⧸ P ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    let _ := zmodAlgebraOfMem ((Ideal.pow_le_pow_right hk) hmPn)
    exact LinearMap.det_eq_one_of_subsingleton _
  | succ k ih =>
    have hmP1 : (m : 𝓞 E) ∈ P := by simpa using (Ideal.pow_le_pow_right hn) hmPn
    have hmPk : (m : 𝓞 E) ∈ P ^ k := (Ideal.pow_le_pow_right (by omega : k ≤ n)) hmPn
    have hmPsk : (m : 𝓞 E) ∈ P ^ (k + 1) := (Ideal.pow_le_pow_right hk) hmPn
    let _ : Algebra (ZMod m) (𝓞 E ⧸ P ^ (k + 1)) := zmodAlgebraOfMem hmPsk
    let _ : Algebra (ZMod m) (𝓞 E ⧸ P ^ k) := zmodAlgebraOfMem hmPk
    let _ : Algebra (ZMod m) (𝓞 E ⧸ P) := zmodAlgebraOfMem hmP1
    have : FiniteDimensional (ZMod m) (𝓞 E ⧸ P ^ (k + 1)) := finiteDimensional_quot_zmod hmPsk
    have : FiniteDimensional (ZMod m) (𝓞 E ⧸ P ^ k) := finiteDimensional_quot_zmod hmPk
    have : FiniteDimensional (ZMod m) (𝓞 E ⧸ P) := finiteDimensional_quot_zmod hmP1
    -- Subspace W = P^k / P^(k+1) inside V = 𝓞 E / P^(k+1).
    let W : Submodule (ZMod m) (𝓞 E ⧸ P ^ (k + 1)) :=
      { carrier := Ideal.Quotient.mk (P ^ (k + 1)) '' ((P ^ k : Ideal (𝓞 E)) : Set (𝓞 E))
        add_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          exact ⟨x + y, Ideal.add_mem _ hx hy, map_add _ _ _⟩
        zero_mem' := ⟨0, Ideal.zero_mem _, map_zero _⟩
        smul_mem' := by
          rintro c _ ⟨x, hx, rfl⟩
          obtain ⟨r, rfl⟩ := ZMod.intCast_surjective c
          refine ⟨(r : 𝓞 E) * x, Ideal.mul_mem_left _ _ hx, ?_⟩
          rw [map_mul, Algebra.smul_def]
          congr 1
          rw [map_intCast, map_intCast] }
    have hW_inv : ∀ y ∈ W, lmulModZMod hmPsk α y ∈ W := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨α * x, Ideal.mul_mem_left _ _ hx, map_mul _ _ _⟩
    -- Apply block-triangular determinant!
    have hdet := linearMap_det_short_exact W (lmulModZMod hmPsk α) hW_inv
    -- Step A: Quotient `(𝓞 E ⧸ P^(k+1)) ⧸ W ≃ₗ[ZMod m] 𝓞 E ⧸ P^k` intertwining `mapQ` and `lmulModZMod hmPk α`.
    let qMap : (𝓞 E ⧸ P ^ (k + 1)) →ₗ[ZMod m] (𝓞 E ⧸ P ^ k) :=
      { toFun := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ k))
        map_add' := fun x y => map_add _ x y
        map_smul' := fun c x => by
          obtain ⟨r, rfl⟩ := ZMod.intCast_surjective c
          simp only [Algebra.smul_def, map_mul, map_intCast] }
    have hq_surj : Function.Surjective qMap := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk (P ^ (k + 1)) x, rfl⟩
    have hq_ker : LinearMap.ker qMap = W := by
      ext y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      simp only [LinearMap.mem_ker, qMap, LinearMap.coe_mk, AddHom.coe_mk,
        Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
      constructor
      · intro hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x', hx', heq⟩
        have hdiff : x' - x ∈ P ^ (k + 1) := Ideal.Quotient.eq.mp heq
        have hsub : x' - (x' - x) = x := by ring
        rw [← hsub]
        exact Ideal.sub_mem _ hx' (Ideal.pow_le_pow_right (Nat.le_succ k) hdiff)
    let eQ_lin : ((𝓞 E ⧸ P ^ (k + 1)) ⧸ W) →ₗ[ZMod m] (𝓞 E ⧸ P ^ k) :=
      W.liftQ qMap hq_ker.ge
    have heQ_mk : ∀ x : 𝓞 E,
        eQ_lin (Submodule.Quotient.mk (Ideal.Quotient.mk (P ^ (k + 1)) x)) =
          Ideal.Quotient.mk (P ^ k) x := fun _ => rfl
    have heQ_bij : Function.Bijective eQ_lin := by
      constructor
      · intro a b hab
        obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        rw [Submodule.Quotient.eq]
        have hker : y₁ - y₂ ∈ LinearMap.ker qMap := by
          rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
          exact hab
        rwa [hq_ker] at hker
      · intro y
        obtain ⟨z, rfl⟩ := hq_surj y
        exact ⟨Submodule.Quotient.mk z, rfl⟩
    let eQ : ((𝓞 E ⧸ P ^ (k + 1)) ⧸ W) ≃ₗ[ZMod m] (𝓞 E ⧸ P ^ k) :=
      LinearEquiv.ofBijective eQ_lin heQ_bij
    have heQ_conj : eQ.toLinearMap.comp
        ((W.mapQ W (lmulModZMod hmPsk α) (fun x hx => hW_inv x hx)).comp eQ.symm.toLinearMap) =
        lmulModZMod hmPk α := by
      apply LinearMap.ext; intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hpre : eQ.symm (Ideal.Quotient.mk (P ^ k) x) =
          Submodule.Quotient.mk (Ideal.Quotient.mk (P ^ (k + 1)) x) := by
        apply eQ.injective
        rw [eQ.apply_symm_apply]
        exact (heQ_mk x).symm
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        hpre, Submodule.mapQ_apply]
      have hmul : lmulModZMod hmPsk α (Ideal.Quotient.mk (P ^ (k + 1)) x) =
          Ideal.Quotient.mk (P ^ (k + 1)) (α * x) := (map_mul _ α x).symm
      rw [hmul]
      exact (heQ_mk (α * x)).trans (map_mul (Ideal.Quotient.mk (P ^ k)) α x)
    -- Step B: Pick `π ∈ P^k \ P^(k+1)` and build `eW : (𝓞 E ⧸ P) ≃ₗ[ZMod m] W` intertwining multiplication by `α`.
    have hstrict : P ^ (k + 1) < P ^ k := by
      refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ k)) ?_
      intro heq
      have hPne1 : P ≠ ⊤ := hPp.ne_top
      have hPk0 : P ^ k ≠ ⊥ := pow_ne_zero k hP0
      have hmul : P ^ k * P = P ^ k * ⊤ := by
        rw [← pow_succ, heq, Ideal.mul_top]
      have hPtop : P = ⊤ := mul_left_cancel₀ hPk0 hmul
      exact hPne1 hPtop
    obtain ⟨π, hπ_in, hπ_not⟩ := SetLike.exists_of_lt hstrict
    have hπ0 : π ≠ 0 := fun h => hπ_not (h ▸ Ideal.zero_mem _)
    -- Check `π * x ∈ P^(k+1) ↔ x ∈ P`.
    have hπ_dvd : ∀ x : 𝓞 E, π * x ∈ P ^ (k + 1) ↔ x ∈ P := by
      intro x
      constructor
      · intro hpx
        by_contra hxP
        have hPprime : Prime P := Ideal.prime_of_isPrime hP0 hPp
        have h1 : P ^ (k + 1) ∣ Ideal.span {π} * Ideal.span {x} := by
          rw [Ideal.span_singleton_mul_span_singleton, Ideal.dvd_iff_le]
          exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpx)
        have h2 : ¬ P ∣ Ideal.span {x} := fun hd =>
          hxP ((Ideal.le_of_dvd hd) (Ideal.subset_span rfl))
        have hcop : IsCoprime (P ^ (k + 1)) (Ideal.span {x}) := by
          refine IsCoprime.pow_left ?_
          have hPmax : P.IsMaximal := hPp.isMaximal hP0
          rw [Ideal.isCoprime_iff_sup_eq]
          by_cases htop : P ⊔ Ideal.span {x} = ⊤
          · exact htop
          · have hle := hPmax.eq_of_le htop le_sup_left
            exact absurd (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle.ge)) h2
        have h3 : P ^ (k + 1) ∣ Ideal.span {π} := hcop.dvd_of_dvd_mul_right h1
        exact hπ_not ((Ideal.le_of_dvd h3) (Ideal.subset_span rfl))
      · intro hxP
        rw [pow_succ]
        exact Ideal.mul_mem_mul hπ_in hxP
    -- Check `Ideal.span {π} ⊔ P^(k+1) = P^k`.
    have hπ_sup : Ideal.span {π} ⊔ P ^ (k + 1) = P ^ k := by
      have hle : Ideal.span {π} ⊔ P ^ (k + 1) ≤ P ^ k :=
        sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ_in))
          (Ideal.pow_le_pow_right (Nat.le_succ k))
      -- In a Dedekind domain, `I = span {π} ⊔ P^(k+1)` divides `P^(k+1)` and is divisible by `P^k`,
      -- so `I = P^k` or `I = P^(k+1)`. Since `π ∈ I \ P^(k+1)`, `I = P^k`!
      have hdvd1 : P ^ k ∣ Ideal.span {π} ⊔ P ^ (k + 1) := Ideal.dvd_iff_le.mpr hle
      have hdvd2 : Ideal.span {π} ⊔ P ^ (k + 1) ∣ P ^ (k + 1) := Ideal.dvd_iff_le.mpr le_sup_right
      obtain ⟨J, hJ⟩ := hdvd1
      rw [hJ, pow_succ] at hdvd2
      have hPk0 : P ^ k ≠ ⊥ := pow_ne_zero k hP0
      have hJP : J ∣ P := by
        obtain ⟨K', hK'⟩ := hdvd2
        refine ⟨K', mul_left_cancel₀ hPk0 ?_⟩
        rw [← mul_assoc, ← hK']
      have hPprime : Prime P := Ideal.prime_of_isPrime hP0 hPp
      rcases hPprime.irreducible.isUnit_or_isUnit (Classical.choose_spec hJP) with hJu | hKu
      · have hJ1 : J = 1 := (Ideal.isUnit_iff.mp hJu).trans Ideal.one_eq_top.symm
        rw [hJ, hJ1, mul_one]
      · exfalso
        have hK1 : Classical.choose hJP = 1 := (Ideal.isUnit_iff.mp hKu).trans Ideal.one_eq_top.symm
        have hJeqP : J = P := by
          have := (Classical.choose_spec hJP).symm
          rwa [hK1, mul_one] at this
        have hEq : Ideal.span {π} ⊔ P ^ (k + 1) = P ^ (k + 1) := by
          rw [hJ, hJeqP, ← pow_succ]
        exact hπ_not (hEq ▸ Ideal.mem_sup_left (Ideal.subset_span rfl))
    -- Construct `eW : (𝓞 E ⧸ P) ≃ₗ[ZMod m] W`.
    let eW_fun : (𝓞 E ⧸ P) → W :=
      Quotient.lift (fun x : 𝓞 E => (⟨Ideal.Quotient.mk (P ^ (k + 1)) (π * x),
          ⟨π * x, Ideal.mul_mem_right x _ hπ_in, rfl⟩⟩ : W)) (by
        intro a b hab
        have hsub : a - b ∈ P := Ideal.Quotient.eq.mp (Quotient.sound hab)
        ext
        change Ideal.Quotient.mk (P ^ (k + 1)) (π * a) = Ideal.Quotient.mk (P ^ (k + 1)) (π * b)
        rw [Ideal.Quotient.eq, ← mul_sub]
        exact (hπ_dvd (a - b)).mpr hsub)
    let eW_lin : (𝓞 E ⧸ P) →ₗ[ZMod m] W :=
      { toFun := eW_fun
        map_add' := fun x y => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          ext
          change Ideal.Quotient.mk (P ^ (k + 1)) (π * (a + b)) =
            Ideal.Quotient.mk (P ^ (k + 1)) (π * a) + Ideal.Quotient.mk (P ^ (k + 1)) (π * b)
          rw [mul_add, map_add]
        map_smul' := fun c x => by
          obtain ⟨r, rfl⟩ := ZMod.intCast_surjective c
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          ext
          have h1 : (r : ZMod m) • Ideal.Quotient.mk P a = Ideal.Quotient.mk P ((r : 𝓞 E) * a) := by
            rw [Algebra.smul_def, map_intCast, ← map_intCast (Ideal.Quotient.mk P), ← map_mul]
          rw [h1]
          change Ideal.Quotient.mk (P ^ (k + 1)) (π * ((r : 𝓞 E) * a)) =
            (r : ZMod m) • Ideal.Quotient.mk (P ^ (k + 1)) (π * a)
          rw [Algebra.smul_def, map_intCast, ← map_intCast (Ideal.Quotient.mk (P ^ (k + 1))),
            ← map_mul]
          congr 1; ring }
    have heW_bij : Function.Bijective eW_lin := by
      constructor
      · intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        have h1 : Ideal.Quotient.mk (P ^ (k + 1)) (π * a) = Ideal.Quotient.mk (P ^ (k + 1)) (π * b) :=
          congrArg Subtype.val hxy
        rw [Ideal.Quotient.eq, ← mul_sub, hπ_dvd] at h1
        exact Ideal.Quotient.eq.mpr h1
      · rintro ⟨_, x, hx, rfl⟩
        change x ∈ P ^ k at hx
        rw [← hπ_sup, Submodule.mem_sup] at hx
        obtain ⟨u, hu, v, hv, rfl⟩ := hx
        rw [Ideal.mem_span_singleton] at hu
        obtain ⟨a, rfl⟩ := hu
        refine ⟨Ideal.Quotient.mk P a, ?_⟩
        ext
        change Ideal.Quotient.mk (P ^ (k + 1)) (π * a) = Ideal.Quotient.mk (P ^ (k + 1)) (π * a + v)
        rw [Ideal.Quotient.eq, show π * a - (π * a + v) = -v by ring]
        exact neg_mem hv
    let eW : (𝓞 E ⧸ P) ≃ₗ[ZMod m] W := LinearEquiv.ofBijective eW_lin heW_bij
    have heW_conj : eW.toLinearMap.comp ((lmulModZMod hmP1 α).comp eW.symm.toLinearMap) =
        (lmulModZMod hmPsk α).restrict hW_inv := by
      apply LinearMap.ext; intro y
      obtain ⟨x, rfl⟩ := eW.surjective y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
      apply Subtype.ext
      change Ideal.Quotient.mk (P ^ (k + 1)) (π * (α * a)) =
        Ideal.Quotient.mk (P ^ (k + 1)) α * Ideal.Quotient.mk (P ^ (k + 1)) (π * a)
      rw [← map_mul]
      congr 1; ring
    have hdetW : LinearMap.det ((lmulModZMod hmPsk α).restrict hW_inv) =
        LinearMap.det (lmulModZMod hmP1 α) := by
      rw [← heW_conj, LinearMap.det_conj]
    have hdetQ : LinearMap.det (W.mapQ W (lmulModZMod hmPsk α) (fun x hx => hW_inv x hx)) =
        LinearMap.det (lmulModZMod hmPk α) := by
      rw [← heQ_conj, LinearMap.det_conj]
    dsimp only
    rw [hdet, hdetW, hdetQ, ih (by omega)]
    exact (pow_succ' _ k).symm

/-- If `m` is prime with `2n ∣ m - 1` and every prime `P ∣ m` in `𝓞 E` has ramification index `n`,
then for every `α : 𝓞 E` with `Coprime (absNorm (span {α})) m`, `(absNorm (span {α}) : (ZMod m)ˣ) ∈ H`. -/
theorem absNorm_principal_mem_nthPowers (E : Type*) [Field E] [NumberField E]
    {m n : ℕ} (hm : m.Prime) (hn : 1 ≤ n) (hdvd2n : 2 * n ∣ m - 1)
    (hram : ∀ P ∈ primesAboveNatAlg E m, Ideal.ramificationIdx P ℤ = n)
    (α : 𝓞 E) (hcop : Nat.Coprime (absNorm (Ideal.span {α})) m) :
    ZMod.unitOfCoprime (absNorm (Ideal.span {α})) hcop ∈ nthPowersSubgroup m n := by
  classical
  have : Fact m.Prime := ⟨hm⟩
  let Pm := primesAboveNatAlg E m
  have hm0 : m ≠ 0 := hm.ne_zero
  -- Step 1: Factor `Ideal.span {(m : 𝓞 E)} = ∏ P ∈ Pm, P ^ n = ⨅ P : Pm, P.1 ^ n`.
  have hspan_bot : Ideal.span {(m : 𝓞 E)} ≠ ⊥ := by
    intro h; rw [Ideal.span_singleton_eq_bot] at h; exact hm0 (Nat.cast_eq_zero.mp h)
  have hspan_eq_prod : Ideal.span {(m : 𝓞 E)} = ∏ P ∈ Pm, P ^ n := by
    have hprod := Ideal.prod_normalizedFactors_eq_self hspan_bot
    rw [← hprod]
    rw [Finset.prod_multiset_count (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(m : 𝓞 E)}))]
    refine Finset.prod_congr rfl fun P hP => ?_
    congr 1
    have hP_spec := (mem_primesAboveNatAlg_iff E hm0).mp hP
    have hP_prime : P.IsPrime := hP_spec.1
    have hP_ne : P ≠ ⊥ := hP_spec.2.1
    have hspan_map : Ideal.span {(m : 𝓞 E)} = Ideal.map (algebraMap ℤ (𝓞 E)) (Ideal.span {(m : ℤ)}) := by
      rw [Ideal.map_span, Set.image_singleton]
      simp
    have hlo : P.LiesOver (Ideal.span {(m : ℤ)}) := by
      have hPm : (m : 𝓞 E) ∈ P := (Ideal.le_of_dvd hP_spec.2.2) (Ideal.subset_span rfl)
      exact (Ideal.liesOver_span_iff hP_prime.ne_top (Nat.prime_iff_prime_int.mp hm)).mpr (by simpa using hPm)
    have heq_count : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(m : 𝓞 E)})) =
        Ideal.ramificationIdx P ℤ := by
      have h1 := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
        (Ideal.span {(m : ℤ)}) P (by rw [← hspan_map]; exact hspan_bot)
      rw [h1, hspan_map]
    rw [heq_count, hram P hP]
  have hpair_cop : Pairwise (Function.onFun IsCoprime fun P : Pm => P.1 ^ n) := by
    intro P Q hne
    refine IsCoprime.pow ?_
    have hP := (mem_primesAboveNatAlg_iff E hm0).mp P.2
    have hQ := (mem_primesAboveNatAlg_iff E hm0).mp Q.2
    exact Ideal.isCoprime_iff_sup_eq.mpr
      ((hP.1.isMaximal hP.2.1).coprime_of_ne (hQ.1.isMaximal hQ.2.1) (Subtype.coe_ne_coe.mpr hne))
  have hspan_eq_iInf : Ideal.span {(m : 𝓞 E)} = ⨅ P : Pm, P.1 ^ n := by
    rw [hspan_eq_prod, ← Finset.prod_coe_sort Pm (fun P => P ^ n),
      Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (fun P _ Q _ h => hpair_cop h)]
    simp
  -- Step 2: `((Algebra.norm ℤ α : ℤ) : ZMod m)` equals `LinearMap.det (lmulModZMod hm_self α)`.
  have hm_self : (m : 𝓞 E) ∈ Ideal.span {(m : 𝓞 E)} := Ideal.subset_span rfl
  let _ : Algebra (ZMod m) (𝓞 E ⧸ Ideal.span {(m : 𝓞 E)}) := zmodAlgebraOfMem hm_self
  have hdet_eq_norm : LinearMap.det (lmulModZMod hm_self α) = ((Algebra.norm ℤ α : ℤ) : ZMod m) := by
    let b := NumberField.RingOfIntegers.basis E
    let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
    -- Build the reduced `ZMod m`-basis of `𝓞 E ⧸ (m)`.
    let q := Ideal.Quotient.mk (Ideal.span {(m : 𝓞 E)})
    have hli : LinearIndependent (ZMod m) (fun i : ι => q (b i)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hrep : q (∑ i : ι, (ZMod.val (g i) : ℤ) • b i) = 0 := by
        rw [map_sum, ← hg]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [zsmul_eq_mul, map_mul, Algebra.smul_def]
        congr 1
        rw [Int.cast_natCast, map_natCast q]
        conv_rhs =>
          rw [← ZMod.natCast_zmod_val (g i),
            map_natCast (algebraMap (ZMod m) (𝓞 E ⧸ Ideal.span {(m : 𝓞 E)}))]
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hrep
      obtain ⟨y, hy⟩ := hrep
      intro i
      have hcoord := congrArg (fun x => b.repr x i) hy
      simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoord
      have hcoord_r : b.repr ((m : 𝓞 E) * y) i = (m : ℤ) * b.repr y i := by
        have hm_smul : (m : 𝓞 E) * y = (m : ℤ) • y := by rw [zsmul_eq_mul, Int.cast_natCast]
        rw [hm_smul, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hcoord_r] at hcoord
      have hdvd_i : (m : ℤ) ∣ (ZMod.val (g i) : ℤ) := ⟨b.repr y i, hcoord⟩
      have hdvd_nat : m ∣ ZMod.val (g i) := by exact_mod_cast hdvd_i
      rw [← ZMod.natCast_zmod_val (g i), ZMod.natCast_eq_zero_iff]
      exact hdvd_nat
    have hsp : ⊤ ≤ Submodule.span (ZMod m) (Set.range fun i : ι => q (b i)) := by
      intro y _
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← b.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [zsmul_eq_mul, map_mul]
      have hsm : q (b.repr x i : 𝓞 E) * q (b i) = ((b.repr x i : ZMod m)) • q (b i) := by
        rw [Algebra.smul_def, map_intCast, map_intCast]
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let bbar : Module.Basis ι (ZMod m) (𝓞 E ⧸ Ideal.span {(m : 𝓞 E)}) :=
      Module.Basis.mk hli hsp
    have hmat : LinearMap.toMatrix bbar bbar (lmulModZMod hm_self α) =
        (Algebra.leftMulMatrix b α).map (Int.castRingHom (ZMod m)) := by
      ext i j
      rw [Matrix.map_apply, Int.coe_castRingHom, Algebra.leftMulMatrix_eq_repr_mul,
        LinearMap.toMatrix_apply]
      have hmul_b : lmulModZMod hm_self α (bbar j) =
          ∑ k : ι, ((b.repr (α * b j) k : ZMod m)) • bbar k := by
        have hbbar : ∀ k, bbar k = q (b k) := fun k => Module.Basis.mk_apply hli hsp k
        rw [hbbar j]
        change q α * q (b j) = _
        conv_lhs => rw [← map_mul, ← b.sum_repr (α * b j), map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hbbar k, zsmul_eq_mul, map_mul, Algebra.smul_def, map_intCast q,
          map_intCast (algebraMap (ZMod m) (𝓞 E ⧸ Ideal.span {(m : 𝓞 E)}))]
      rw [hmul_b, map_sum]
      simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← LinearMap.det_toMatrix bbar, hmat]
    have hmd := RingHom.map_det (Int.castRingHom (ZMod m)) (Algebra.leftMulMatrix b α)
    exact hmd.symm.trans (by
      change ((Algebra.leftMulMatrix b α).det : ZMod m) = ((Algebra.norm ℤ α : ℤ) : ZMod m)
      rw [← Algebra.norm_eq_matrix_det b α])
  -- Step 3: CRT isomorphism `𝓞 E ⧸ (m) ≃ₗ[ZMod m] ∀ P : Pm, 𝓞 E ⧸ P.1 ^ n`.
  have hmPn : ∀ P : Pm, (m : 𝓞 E) ∈ P.1 ^ n := by
    intro P
    have hle : Ideal.span {(m : 𝓞 E)} ≤ P.1 ^ n := by
      rw [hspan_eq_iInf]; exact iInf_le (fun Q : Pm => Q.1 ^ n) P
    exact hle hm_self
  let _ : ∀ P : Pm, Algebra (ZMod m) (𝓞 E ⧸ P.1 ^ n) := fun P => zmodAlgebraOfMem (hmPn P)
  have : ∀ P : Pm, FiniteDimensional (ZMod m) (𝓞 E ⧸ P.1 ^ n) :=
    fun P => finiteDimensional_quot_zmod (hmPn P)
  let crtRing : (𝓞 E ⧸ Ideal.span {(m : 𝓞 E)}) ≃+* (∀ P : Pm, 𝓞 E ⧸ P.1 ^ n) :=
    (Ideal.quotEquivOfEq hspan_eq_iInf).trans
      (Ideal.quotientInfRingEquivPiQuotient (fun P : Pm => P.1 ^ n) hpair_cop)
  let crtLin : (𝓞 E ⧸ Ideal.span {(m : 𝓞 E)}) ≃ₗ[ZMod m] (∀ P : Pm, 𝓞 E ⧸ P.1 ^ n) :=
    { crtRing with
      map_smul' := fun c x => by
        obtain ⟨r, rfl⟩ := ZMod.intCast_surjective c
        simp only [RingEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe,
          Algebra.smul_def, map_mul, map_intCast] }
  have hcrt_mk : ∀ (a : 𝓞 E) (P : Pm),
      crtLin (Ideal.Quotient.mk (Ideal.span {(m : 𝓞 E)}) a) P = Ideal.Quotient.mk (P.1 ^ n) a :=
    fun _ _ => rfl
  have hcrt_conj :
      crtLin.toLinearMap.comp ((lmulModZMod hm_self α).comp crtLin.symm.toLinearMap) =
        LinearMap.pi fun P : Pm =>
          (lmulModZMod (hmPn P) α).comp
            (LinearMap.proj (R := ZMod m) (φ := fun Q : Pm => 𝓞 E ⧸ Q.1 ^ n) P) := by
    apply LinearMap.ext; intro x; funext P
    obtain ⟨y, rfl⟩ := crtLin.surjective x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.pi_apply, LinearMap.proj_apply]
    have hmul : lmulModZMod hm_self α (Ideal.Quotient.mk (Ideal.span {(m : 𝓞 E)}) a) =
        Ideal.Quotient.mk (Ideal.span {(m : 𝓞 E)}) (α * a) := (map_mul _ α a).symm
    rw [hmul, hcrt_mk (α * a) P, hcrt_mk a P, map_mul]
    rfl
  -- Step 4: Take determinant and conclude `((Algebra.norm ℤ α : ℤ) : ZMod m) = c ^ n`.
  have hnorm_pow : ∃ c : ZMod m, c ^ n = ((Algebra.norm ℤ α : ℤ) : ZMod m) := by
    have h1 : ((Algebra.norm ℤ α : ℤ) : ZMod m) =
        ∏ P : Pm, LinearMap.det (lmulModZMod (hmPn P) α) := by
      rw [← hdet_eq_norm, ← LinearMap.det_conj (lmulModZMod hm_self α) crtLin,
        hcrt_conj, linearMap_det_pi_hetero]
    have h2 : ∀ P : Pm, ∃ cP : ZMod m, cP ^ n = LinearMap.det (lmulModZMod (hmPn P) α) := by
      intro P
      have hP_spec := (mem_primesAboveNatAlg_iff E hm0).mp P.2
      have hmP1 : (m : 𝓞 E) ∈ P.1 := by
        simpa using (Ideal.pow_le_pow_right hn) (hmPn P)
      let _ := zmodAlgebraOfMem hmP1
      refine ⟨LinearMap.det (lmulModZMod hmP1 α), ?_⟩
      exact (det_lmulModZMod_prime_pow hn hP_spec.1 hP_spec.2.1 (hmPn P) α n le_rfl).symm
    choose cP hcP using h2
    refine ⟨∏ P : Pm, cP P, ?_⟩
    rw [← Finset.prod_pow, h1]
    exact Finset.prod_congr rfl fun P _ => hcP P
  -- Step 5: Relate `Algebra.norm ℤ α` to `± absNorm (Ideal.span {α})` using `-1 ∈ H`.
  obtain ⟨c, hc⟩ := hnorm_pow
  have habs : (absNorm (Ideal.span {α}) : ℤ) = |Algebra.norm ℤ α| := by
    rw [Ideal.absNorm_span_singleton, Int.natCast_natAbs]
  have hu_eq : (ZMod.unitOfCoprime (absNorm (Ideal.span {α})) hcop : ZMod m) =
      (absNorm (Ideal.span {α}) : ZMod m) := ZMod.coe_unitOfCoprime _ _
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow (by omega)] at hc
    have hnorm0 : ((absNorm (Ideal.span {α}) : ℤ) : ZMod m) = 0 := by
      rw [habs]
      rcases abs_choice (Algebra.norm ℤ α) with h | h <;> rw [h]
      · exact hc.symm
      · rw [Int.cast_neg, ← hc, neg_zero]
    rw [Int.cast_natCast, ← hu_eq] at hnorm0
    exact Units.ne_zero _ hnorm0
  let cu : (ZMod m)ˣ := Units.mk0 c hc_ne
  rcases abs_choice (Algebra.norm ℤ α) with hpos | hneg
  · refine ⟨cu, Units.ext ?_⟩
    change ((cu ^ n : (ZMod m)ˣ) : ZMod m) = _
    dsimp only [cu]
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, hu_eq,
      show (absNorm (Ideal.span {α}) : ZMod m) = ((absNorm (Ideal.span {α}) : ℤ) : ZMod m) from
        (Int.cast_natCast _).symm, habs, hpos]
    exact hc
  · have hneg_mem := neg_one_mem_nthPowers hm hdvd2n
    have hcu_mem : cu ^ n ∈ nthPowersSubgroup m n := ⟨cu, rfl⟩
    have hprod_mem : (-1 : (ZMod m)ˣ) * cu ^ n ∈ nthPowersSubgroup m n :=
      Subgroup.mul_mem _ hneg_mem hcu_mem
    convert hprod_mem using 1
    apply Units.ext
    dsimp only [cu]
    rw [Units.val_mul, Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val, Units.val_mk0,
      hu_eq, show (absNorm (Ideal.span {α}) : ZMod m) = ((absNorm (Ideal.span {α}) : ℤ) : ZMod m) from
        (Int.cast_natCast _).symm, habs, hneg, Int.cast_neg, hc, neg_one_mul]

end PrincipalNormInH

/- ### Section 3: Coprime ideal-class representatives and factoring `χ ∘ absNorm` through `ClassGroup` -/

section ClassGroupFactoring

/-- If `P` is a nonzero prime ideal of `𝓞 E` and prime `m ∣ absNorm P`, then `(m : 𝓞 E) ∈ P` and
`P ∈ primesAboveNatAlg E m`. -/
lemma mem_primesAboveNatAlg_of_dvd_absNorm {E : Type*} [Field E] [NumberField E]
    {m : ℕ} (hm : m.Prime) {P : Ideal (𝓞 E)} (hPp : P.IsPrime) (hP0 : P ≠ ⊥)
    (hmk : m ∣ absNorm P) : P ∈ primesAboveNatAlg E m := by
  have : P.IsMaximal := hPp.isMaximal hP0
  let _ : Field (𝓞 E ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 E ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hP0)
  cases nonempty_fintype (𝓞 E ⧸ P)
  obtain ⟨p, hp⟩ := CharP.exists (𝓞 E ⧸ P)
  have hp_prime : p.Prime := by
    rcases CharP.char_is_prime_or_zero (𝓞 E ⧸ P) p with hp' | hp0
    · exact hp'
    · exfalso
      have : CharP (𝓞 E ⧸ P) 0 := hp0 ▸ hp
      have : CharZero (𝓞 E ⧸ P) := CharP.charP_to_charZero (𝓞 E ⧸ P)
      exact not_finite (𝓞 E ⧸ P)
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨r, _, hcard⟩ := FiniteField.card (𝓞 E ⧸ P) p
  have hmp : m ∣ p ^ (r : ℕ) := by rw [← hcard, ← Nat.card_eq_fintype_card]; exact hmk
  have hmeqp : m = p := (Nat.prime_dvd_prime_iff_eq hm hp_prime).mp (hm.dvd_of_dvd_pow hmp)
  have hmP : (m : 𝓞 E) ∈ P := by
    rw [hmeqp, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact (CharP.cast_eq_zero_iff (𝓞 E ⧸ P) p p).mpr (dvd_refl p)
  exact (mem_primesAboveNatAlg_iff E hm.ne_zero).mpr ⟨hPp, hP0,
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmP))⟩

/-- A nonzero ideal `I` of `𝓞 E` has `Nat.Coprime (absNorm I) m` (for prime `m`) if no prime
`P ∈ primesAboveNatAlg E m` divides `I`. -/
lemma coprime_absNorm_of_not_dvd_primesAboveNatAlg {E : Type*} [Field E] [NumberField E]
    {m : ℕ} (hm : m.Prime) {I : Ideal (𝓞 E)} (hI0 : I ≠ ⊥)
    (hndvd : ∀ P ∈ primesAboveNatAlg E m, ¬ (P ∣ I)) :
    Nat.Coprime (absNorm I) m := by
  rw [Nat.coprime_comm, hm.coprime_iff_not_dvd]
  intro hmdvd
  have hprod := Ideal.prod_normalizedFactors_eq_self hI0
  have hnorm_prod : absNorm I =
      ((UniqueFactorizationMonoid.normalizedFactors I).map absNorm).prod := by
    conv_lhs => rw [← hprod]
    rw [map_multiset_prod]
  rw [hnorm_prod] at hmdvd
  have hex_dvd : ∀ s : Multiset ℕ, m ∣ s.prod → ∃ k ∈ s, m ∣ k := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro h1; rw [Multiset.prod_zero] at h1
      exact absurd (Nat.le_of_dvd one_pos h1) (not_le.mpr hm.one_lt)
    | cons a t ih =>
      intro h; rw [Multiset.prod_cons] at h
      rcases hm.dvd_mul.mp h with ha | ht
      · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
      · obtain ⟨k, hk, hmk⟩ := ih ht; exact ⟨k, Multiset.mem_cons_of_mem hk, hmk⟩
  obtain ⟨k, hk_mem, hmk⟩ := hex_dvd _ hmdvd
  obtain ⟨P, hP_mem, rfl⟩ := Multiset.mem_map.mp hk_mem
  have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP_mem
  have hPI : P ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP_mem
  have hPp : P.IsPrime := Ideal.isPrime_of_prime hPprime
  have hP_ne_bot : P ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact hPprime.ne_zero
  exact hndvd P (mem_primesAboveNatAlg_of_dvd_absNorm hm hPp hP_ne_bot hmk) hPI

/-- Every ideal class of `𝓞 E` contains an integral ideal whose norm is coprime to `m`. -/
lemma exists_class_rep_coprime (E : Type*) [Field E] [NumberField E] {m : ℕ} (hm : m.Prime)
    (C : ClassGroup (𝓞 E)) :
    ∃ I : (Ideal (𝓞 E))⁰, ClassGroup.mk0 I = C ∧ Nat.Coprime (absNorm (I : Ideal (𝓞 E))) m := by
  classical
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  have hJ0 : (J : Ideal (𝓞 E)) ≠ ⊥ := nonZeroDivisors.ne_zero J.2
  let Pm := primesAboveNatAlg E m
  have hm0 : m ≠ 0 := hm.ne_zero
  -- Split `J = (∏ P ∈ Pm, P ^ e_P) * J₀` where `J₀` is coprime to every `P ∈ Pm`.
  let e : Pm → ℕ := fun P =>
    Multiset.count P.1 (UniqueFactorizationMonoid.normalizedFactors (J : Ideal (𝓞 E)))
  let Pprod : Ideal (𝓞 E) := ∏ P : Pm, P.1 ^ e P
  have hPprod_dvd_of_mem : ∀ P : Pm, P.1 ^ e P ∣ Pprod := fun P =>
    Finset.dvd_prod_of_mem (fun Q : Pm => Q.1 ^ e Q) (Finset.mem_univ P)
  have hPprod_dvd : Pprod ∣ (J : Ideal (𝓞 E)) := by
    have hprod := Ideal.prod_normalizedFactors_eq_self hJ0
    conv_rhs => rw [← hprod, Finset.prod_multiset_count]
    have hsub : Pm.filter (fun P => P ∈ (UniqueFactorizationMonoid.normalizedFactors (J : Ideal (𝓞 E))).toFinset) ⊆
        (UniqueFactorizationMonoid.normalizedFactors (J : Ideal (𝓞 E))).toFinset :=
      fun _ hP => (Finset.mem_filter.mp hP).2
    have h1 : Pprod = ∏ P ∈ Pm.filter (fun P => P ∈ (UniqueFactorizationMonoid.normalizedFactors (J : Ideal (𝓞 E))).toFinset),
        P ^ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (J : Ideal (𝓞 E))) := by
      simp only [Pprod, e]
      rw [Finset.prod_coe_sort Pm (fun P => P ^ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (J : Ideal (𝓞 E))))]
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun P hPm hnot => ?_
      have hcnt : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (J : Ideal (𝓞 E))) = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        exact hnot (Finset.mem_filter.mpr ⟨hPm, Multiset.mem_toFinset.mpr hmem⟩)
      rw [hcnt, pow_zero]
    rw [h1]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  obtain ⟨J₀, hJ_eq⟩ := hPprod_dvd
  have hJ₀_ne : J₀ ≠ ⊥ := fun h => hJ0 (by rw [hJ_eq, h, Ideal.mul_bot])
  have hJ₀_ndvd : ∀ P : Pm, ¬ (P.1 ∣ J₀) := by
    intro P hPJ₀
    have hPspec := (mem_primesAboveNatAlg_iff E hm0).mp P.2
    have hPprime : Prime P.1 := Ideal.prime_of_isPrime hPspec.2.1 hPspec.1
    have hdvd_succ : P.1 ^ (e P + 1) ∣ (J : Ideal (𝓞 E)) := by
      rw [hJ_eq, pow_succ]
      exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun Q : Pm => Q.1 ^ e Q) (Finset.mem_univ P)) hPJ₀
    -- Count occurrences of P.1 in normalizedFactors of J = Pprod * J₀:
    have hcount_add : Multiset.count P.1 (UniqueFactorizationMonoid.normalizedFactors (J : Ideal (𝓞 E))) ≥ e P + 1 := by
      obtain ⟨R, hR⟩ := hdvd_succ
      have hR0 : R ≠ 0 := by
        rw [Ideal.zero_eq_bot]
        exact fun h => hJ0 (by rw [hR, h, Ideal.mul_bot])
      have hP0' : P.1 ≠ 0 := by
        rw [Ideal.zero_eq_bot]
        exact hPspec.2.1
      have hnf := UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero (e P + 1) hP0') hR0
      have hnf_pow := UniqueFactorizationMonoid.normalizedFactors_pow (x := P.1) (e P + 1)
      have hnf_P : UniqueFactorizationMonoid.normalizedFactors P.1 = {P.1} := by
        have h1 := UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible
        have hnorm : normalize P.1 = P.1 := by
          have hass := normalize_associated P.1
          rcases hass with ⟨u, hu⟩
          have hu1 : (u : Ideal (𝓞 E)) = 1 :=
            (Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm
          rw [hu1, mul_one] at hu
          exact hu
        rwa [hnorm] at h1
      rw [hR, hnf, Multiset.count_add, hnf_pow, hnf_P]
      simp
    exact absurd hcount_add (Nat.not_le.mpr (Nat.lt_succ_self (e P)))
  -- Pick `π_P ∈ P^{e P} \ P^{e P + 1}` for each `P : Pm`.
  have hex_π : ∀ P : Pm, ∃ π : 𝓞 E, π ∈ P.1 ^ e P ∧ π ∉ P.1 ^ (e P + 1) := by
    intro P
    have hPspec := (mem_primesAboveNatAlg_iff E hm0).mp P.2
    have hlt : P.1 ^ (e P + 1) < P.1 ^ e P := by
      refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ _)) fun heq => ?_
      have hPk0 : P.1 ^ e P ≠ ⊥ := pow_ne_zero _ hPspec.2.1
      have hmul : P.1 ^ e P * P.1 = P.1 ^ e P * ⊤ := by rw [← pow_succ, heq, Ideal.mul_top]
      exact hPspec.1.ne_top (mul_left_cancel₀ hPk0 hmul)
    exact SetLike.exists_of_lt hlt
  choose π hπ_in hπ_not using hex_π
  -- Apply CRT to the family `Option Pm → Ideal (𝓞 E)` sending `none ↦ J₀`, `some P ↦ P.1 ^ (e P + 1)`.
  let fam : Option Pm → Ideal (𝓞 E)
    | none => J₀
    | some P => P.1 ^ (e P + 1)
  have hfam_cop : Pairwise (Function.onFun IsCoprime fam) := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact absurd rfl hab
      | some P =>
        refine IsCoprime.pow_right ?_
        have hPspec := (mem_primesAboveNatAlg_iff E hm0).mp P.2
        have hPmax : P.1.IsMaximal := hPspec.1.isMaximal hPspec.2.1
        rw [Ideal.isCoprime_iff_sup_eq, sup_comm]
        by_cases htop : P.1 ⊔ J₀ = ⊤
        · exact htop
        · have hle := hPmax.eq_of_le htop le_sup_left
          exact absurd (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle.ge)) (hJ₀_ndvd P)
    | some P =>
      cases b with
      | none =>
        refine IsCoprime.pow_left ?_
        have hPspec := (mem_primesAboveNatAlg_iff E hm0).mp P.2
        have hPmax : P.1.IsMaximal := hPspec.1.isMaximal hPspec.2.1
        rw [Ideal.isCoprime_iff_sup_eq]
        by_cases htop : P.1 ⊔ J₀ = ⊤
        · exact htop
        · have hle := hPmax.eq_of_le htop le_sup_left
          exact absurd (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle.ge)) (hJ₀_ndvd P)
      | some Q =>
        have hne : P ≠ Q := fun h => hab (congrArg some h)
        refine IsCoprime.pow ?_
        have hPspec := (mem_primesAboveNatAlg_iff E hm0).mp P.2
        have hQspec := (mem_primesAboveNatAlg_iff E hm0).mp Q.2
        exact Ideal.isCoprime_iff_sup_eq.mpr
          ((hPspec.1.isMaximal hPspec.2.1).coprime_of_ne (hQspec.1.isMaximal hQspec.2.1)
            (Subtype.coe_ne_coe.mpr hne))
  let target : ∀ i : Option Pm, 𝓞 E ⧸ fam i
    | none => 0
    | some P => Ideal.Quotient.mk (P.1 ^ (e P + 1)) (π P)
  obtain ⟨y, hy⟩ := (Ideal.quotientInfRingEquivPiQuotient fam hfam_cop).surjective target
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx_J₀ : x ∈ J₀ := by
    have h0 := congrFun hy none
    change Ideal.Quotient.mk J₀ x = 0 at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hx_P : ∀ P : Pm, x - π P ∈ P.1 ^ (e P + 1) := by
    intro P
    have hP := congrFun hy (some P)
    change Ideal.Quotient.mk (P.1 ^ (e P + 1)) x = Ideal.Quotient.mk (P.1 ^ (e P + 1)) (π P) at hP
    exact Ideal.Quotient.eq.mp hP
  have hx_in_Pe : ∀ P : Pm, x ∈ P.1 ^ e P := by
    intro P
    have h1 := Ideal.pow_le_pow_right (Nat.le_succ (e P)) (hx_P P)
    have h2 := Ideal.add_mem _ h1 (hπ_in P)
    simpa [sub_add_cancel] using h2
  have hx_not_Psucc : ∀ P : Pm, x ∉ P.1 ^ (e P + 1) := by
    intro P hxsucc
    have h1 := Ideal.sub_mem _ hxsucc (hx_P P)
    have h2 : x - (x - π P) = π P := by ring
    rw [h2] at h1
    exact hπ_not P h1
  -- Show `x ∈ J` (i.e. `J ∣ span {x}`) and `x ≠ 0`.
  have hPm_nonempty : Pm.Nonempty := by
    have hspan_ne_top : Ideal.span {(m : 𝓞 E)} ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
      obtain ⟨r, hr⟩ := htop
      have hm_alg : (m : 𝓞 E) = algebraMap ℤ (𝓞 E) (m : ℤ) := by simp
      have hnorm := congrArg (Algebra.norm ℤ) hr
      rw [map_one, map_mul, hm_alg, Algebra.norm_algebraMap] at hnorm
      -- `(m : ℤ) ^ finrank * norm r = 1` contradicts `m.Prime`.
      have hdvd1 : (m : ℤ) ^ Module.finrank ℤ (𝓞 E) ∣ 1 := ⟨Algebra.norm ℤ r, hnorm⟩
      have hdvd_m : (m : ℤ) ∣ 1 :=
        (dvd_pow_self (m : ℤ) (Module.finrank_pos (R := ℤ) (M := 𝓞 E)).ne').trans hdvd1
      have hdvd_nat : m ∣ 1 := by exact_mod_cast hdvd_m
      exact hm.not_dvd_one hdvd_nat
    obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(m : 𝓞 E)}) hspan_ne_top
    have hM0 : M ≠ ⊥ := by
      intro hbot
      rw [hbot, le_bot_iff, Ideal.span_singleton_eq_bot] at hle
      exact hm0 (Nat.cast_eq_zero.mp hle)
    exact ⟨M, (mem_primesAboveNatAlg_iff E hm0).mpr ⟨hMmax.isPrime, hM0, Ideal.dvd_iff_le.mpr hle⟩⟩
  have hx0 : x ≠ 0 := by
    obtain ⟨P, hP⟩ := hPm_nonempty
    intro h0
    exact hx_not_Psucc ⟨P, hP⟩ (h0 ▸ Ideal.zero_mem _)
  -- `J = Pprod * J₀ = (⨅ P : Pm, P^e) ⊓ J₀`, so `x ∈ J`.
  have hx_J : x ∈ (J : Ideal (𝓞 E)) := by
    have hfam_e_cop : Pairwise (Function.onFun IsCoprime fun i : Option Pm =>
        match i with | none => J₀ | some P => P.1 ^ e P) := by
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => exact absurd rfl hab
        | some P =>
          refine IsCoprime.pow_right ?_
          have hPspec := (mem_primesAboveNatAlg_iff E hm0).mp P.2
          have hPmax : P.1.IsMaximal := hPspec.1.isMaximal hPspec.2.1
          rw [Ideal.isCoprime_iff_sup_eq, sup_comm]
          by_cases htop : P.1 ⊔ J₀ = ⊤
          · exact htop
          · have hle := hPmax.eq_of_le htop le_sup_left
            exact absurd (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle.ge)) (hJ₀_ndvd P)
      | some P =>
        cases b with
        | none =>
          refine IsCoprime.pow_left ?_
          have hPspec := (mem_primesAboveNatAlg_iff E hm0).mp P.2
          have hPmax : P.1.IsMaximal := hPspec.1.isMaximal hPspec.2.1
          rw [Ideal.isCoprime_iff_sup_eq]
          by_cases htop : P.1 ⊔ J₀ = ⊤
          · exact htop
          · have hle := hPmax.eq_of_le htop le_sup_left
            exact absurd (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle.ge)) (hJ₀_ndvd P)
        | some Q =>
          have hne : P ≠ Q := fun h => hab (congrArg some h)
          refine IsCoprime.pow ?_
          have hPspec := (mem_primesAboveNatAlg_iff E hm0).mp P.2
          have hQspec := (mem_primesAboveNatAlg_iff E hm0).mp Q.2
          exact Ideal.isCoprime_iff_sup_eq.mpr
            ((hPspec.1.isMaximal hPspec.2.1).coprime_of_ne (hQspec.1.isMaximal hQspec.2.1)
              (Subtype.coe_ne_coe.mpr hne))
    have hprod_eq_iInf : (J : Ideal (𝓞 E)) = ⨅ i : Option Pm,
        match i with | none => J₀ | some P => P.1 ^ e P := by
      have h1 := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
        (J := fun i : Option Pm => match i with | none => J₀ | some P => P.1 ^ e P)
        (fun a _ b _ h => hfam_e_cop h)
      simp only [Finset.mem_univ, iInf_pos] at h1
      rw [← h1, Fintype.prod_option, mul_comm, hJ_eq]
    rw [hprod_eq_iInf, Ideal.mem_iInf]
    rintro (_ | P)
    · exact hx_J₀
    · exact hx_in_Pe P
  -- Define `I` by `J * I = Ideal.span {x}`.
  have hJdvd : (J : Ideal (𝓞 E)) ∣ Ideal.span {x} :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_J))
  obtain ⟨I_raw, hJI⟩ := hJdvd
  have hI0 : I_raw ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJI
    exact hx0 hJI
  let I : (Ideal (𝓞 E))⁰ := ⟨I_raw, mem_nonZeroDivisors_of_ne_zero (by rwa [Ideal.zero_eq_bot])⟩
  refine ⟨I, ?_, ?_⟩
  · have hmul : J * I = ⟨Ideal.span {x}, mem_nonZeroDivisors_of_ne_zero (by
        rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hx0)⟩ :=
      Subtype.ext hJI.symm
    have hmk := congrArg ClassGroup.mk0 hmul
    rw [_root_.map_mul, hJ, (ClassGroup.mk0_eq_one_iff _).mpr ⟨x, rfl⟩] at hmk
    exact (inv_mul_eq_one.mp hmk).symm
  · -- Check `Nat.Coprime (absNorm I.1) m`: no `P ∈ Pm` divides `I_raw`.
    refine coprime_absNorm_of_not_dvd_primesAboveNatAlg hm hI0 fun P hP_in hPI => ?_
    have hPsucc_dvd : P ^ (e ⟨P, hP_in⟩ + 1) ∣ Ideal.span {x} := by
      rw [hJI, hJ_eq, pow_succ]
      exact mul_dvd_mul (dvd_mul_of_dvd_left (hPprod_dvd_of_mem ⟨P, hP_in⟩) J₀) hPI
    exact hx_not_Psucc ⟨P, hP_in⟩ ((Ideal.le_of_dvd hPsucc_dvd) (Ideal.subset_span rfl))

/-- Given `hram`, any character `χ : ((ZMod m)ˣ ⧸ H) →* ℂˣ` factors through a class-group character
`ψ : ClassGroup (𝓞 E) →* ℂˣ` agreeing with `χ ∘ absNorm` on all ideals coprime to `m`. -/
theorem classCharOfDirichlet (E : Type*) [Field E] [NumberField E]
    {m n : ℕ} (hm : m.Prime) (hn : 1 ≤ n) (hdvd2n : 2 * n ∣ m - 1)
    (hram : ∀ P ∈ primesAboveNatAlg E m, Ideal.ramificationIdx P ℤ = n)
    (χ : ((ZMod m)ˣ ⧸ nthPowersSubgroup m n) →* ℂˣ) :
    ∃ ψ : ClassGroup (𝓞 E) →* ℂˣ,
      ∀ (I : (Ideal (𝓞 E))⁰) (hcop : Nat.Coprime (absNorm (I : Ideal (𝓞 E))) m),
        ψ (ClassGroup.mk0 I) = χ (QuotientGroup.mk (ZMod.unitOfCoprime (absNorm (I : Ideal (𝓞 E))) hcop)) := by
  classical
  have hrep := exists_class_rep_coprime E hm
  choose rep hrep_cls hrep_cop using hrep
  -- Key well-definedness lemma: any two coprime ideals in the same class have the same χ-value.
  have hwd : ∀ (I₁ I₂ : (Ideal (𝓞 E))⁰)
      (h1 : Nat.Coprime (absNorm (I₁ : Ideal (𝓞 E))) m)
      (h2 : Nat.Coprime (absNorm (I₂ : Ideal (𝓞 E))) m),
      ClassGroup.mk0 I₁ = ClassGroup.mk0 I₂ →
      χ (QuotientGroup.mk (ZMod.unitOfCoprime (absNorm (I₁ : Ideal (𝓞 E))) h1)) =
      χ (QuotientGroup.mk (ZMod.unitOfCoprime (absNorm (I₂ : Ideal (𝓞 E))) h2)) := by
    intro I₁ I₂ h1 h2 hcls
    let J := rep (ClassGroup.mk0 I₁)⁻¹
    have hJcls : ClassGroup.mk0 J = (ClassGroup.mk0 I₁)⁻¹ := hrep_cls _
    have hJcop : Nat.Coprime (absNorm (J : Ideal (𝓞 E))) m := hrep_cop _
    have htriv : ∀ (I : (Ideal (𝓞 E))⁰) (hI : Nat.Coprime (absNorm (I : Ideal (𝓞 E))) m),
        ClassGroup.mk0 I = ClassGroup.mk0 I₁ →
        χ (QuotientGroup.mk (ZMod.unitOfCoprime (absNorm (I : Ideal (𝓞 E))) hI)) *
          χ (QuotientGroup.mk (ZMod.unitOfCoprime (absNorm (J : Ideal (𝓞 E))) hJcop)) = 1 := by
      intro I hI hIcls
      have hpr : Submodule.IsPrincipal ((I * J : (Ideal (𝓞 E))⁰) : Ideal (𝓞 E)) := by
        rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _), _root_.map_mul, hIcls, hJcls,
          mul_inv_cancel]
      obtain ⟨α, hα⟩ := hpr
      change ((I * J : (Ideal (𝓞 E))⁰) : Ideal (𝓞 E)) = Ideal.span {α} at hα
      have hcop_mul : Nat.Coprime (absNorm (Ideal.span {α})) m := by
        rw [← hα, Submonoid.coe_mul, map_mul]
        exact hI.mul_left hJcop
      have hmemH := absNorm_principal_mem_nthPowers E hm hn hdvd2n hram α hcop_mul
      have hu_eq : ZMod.unitOfCoprime (absNorm (I : Ideal (𝓞 E))) hI *
          ZMod.unitOfCoprime (absNorm (J : Ideal (𝓞 E))) hJcop =
          ZMod.unitOfCoprime (absNorm (Ideal.span {α})) hcop_mul := by
        apply Units.ext
        rw [Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
          ← hα, Submonoid.coe_mul, map_mul, Nat.cast_mul]
      rw [← map_mul, ← QuotientGroup.mk_mul, hu_eq, (QuotientGroup.eq_one_iff _).mpr hmemH, map_one]
    have hA := htriv I₁ h1 rfl
    have hB := htriv I₂ h2 hcls.symm
    exact mul_right_cancel (hA.trans hB.symm)
  let ψ : ClassGroup (𝓞 E) →* ℂˣ :=
    { toFun := fun C => χ (QuotientGroup.mk (ZMod.unitOfCoprime (absNorm (rep C : Ideal (𝓞 E))) (hrep_cop C)))
      map_one' := by
        have htop : ClassGroup.mk0 (1 : (Ideal (𝓞 E))⁰) = 1 := map_one _
        have hcop1 : Nat.Coprime (absNorm ((1 : (Ideal (𝓞 E))⁰) : Ideal (𝓞 E))) m := by
          simp [Ideal.one_eq_top]
        rw [hwd (rep 1) 1 (hrep_cop 1) hcop1 (hrep_cls 1 |>.trans htop.symm)]
        have hu1 : ZMod.unitOfCoprime (absNorm ((1 : (Ideal (𝓞 E))⁰) : Ideal (𝓞 E))) hcop1 = 1 := by
          apply Units.ext; simp [ZMod.coe_unitOfCoprime, Ideal.one_eq_top]
        rw [hu1, QuotientGroup.mk_one, map_one]
      map_mul' := fun C₁ C₂ => by
        have hcop12 : Nat.Coprime (absNorm ((rep C₁ * rep C₂ : (Ideal (𝓞 E))⁰) : Ideal (𝓞 E))) m := by
          rw [Submonoid.coe_mul, map_mul]
          exact (hrep_cop C₁).mul_left (hrep_cop C₂)
        have hcls12 : ClassGroup.mk0 (rep (C₁ * C₂)) = ClassGroup.mk0 (rep C₁ * rep C₂) := by
          rw [hrep_cls, _root_.map_mul, hrep_cls, hrep_cls]
        rw [hwd (rep (C₁ * C₂)) (rep C₁ * rep C₂) (hrep_cop _) hcop12 hcls12]
        have hu12 : ZMod.unitOfCoprime (absNorm ((rep C₁ * rep C₂ : (Ideal (𝓞 E))⁰) : Ideal (𝓞 E))) hcop12 =
            ZMod.unitOfCoprime (absNorm (rep C₁ : Ideal (𝓞 E))) (hrep_cop C₁) *
            ZMod.unitOfCoprime (absNorm (rep C₂ : Ideal (𝓞 E))) (hrep_cop C₂) := by
          apply Units.ext
          rw [Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
            Submonoid.coe_mul, map_mul, Nat.cast_mul]
        rw [hu12, QuotientGroup.mk_mul, map_mul] }
  refine ⟨ψ, fun I hcop => ?_⟩
  exact hwd (rep (ClassGroup.mk0 I)) I (hrep_cop _) hcop (hrep_cls _)

end ClassGroupFactoring

/- ### Section 4: The Cyclotomic Crossing Tower `ℚ ⊆ K ⊆ E ⊆ M ⊆ M'` -/

section CyclotomicCrossing

/-- The fixed field `K = L^{⟨σ⟩}` so `L / K` is cyclic of order `orderOf σ`. -/
def fixedBySigma (L : Type) [Field L] [Algebra ℚ L] (σ : L ≃ₐ[ℚ] L) : IntermediateField ℚ L :=
  IntermediateField.fixedField (Subgroup.zpowers σ)

/-- `σ` lifted to an element of `L ≃ₐ[fixedBySigma L σ] L`. -/
def sigmaOverFixed (L : Type) [Field L] [Algebra ℚ L] (σ : L ≃ₐ[ℚ] L) :
    L ≃ₐ[fixedBySigma L σ] L :=
  { σ with
    commutes' := fun x => x.2 ⟨σ, Subgroup.mem_zpowers σ⟩ }

lemma sigmaOverFixed_apply (L : Type) [Field L] [Algebra ℚ L] (σ : L ≃ₐ[ℚ] L) (x : L) :
    sigmaOverFixed L σ x = σ x := rfl

lemma orderOf_sigmaOverFixed (L : Type) [Field L] [Algebra ℚ L] (σ : L ≃ₐ[ℚ] L) :
    orderOf (sigmaOverFixed L σ) = orderOf σ := by
  have hinj : Function.Injective (fun g : L ≃ₐ[fixedBySigma L σ] L =>
      (g.restrictScalars ℚ : L ≃ₐ[ℚ] L)) := fun g₁ g₂ h =>
    AlgEquiv.ext fun x => AlgEquiv.congr_fun h x
  let hom : (L ≃ₐ[fixedBySigma L σ] L) →* (L ≃ₐ[ℚ] L) :=
    { toFun := fun g => g.restrictScalars ℚ
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have h1 : hom (sigmaOverFixed L σ) = σ := AlgEquiv.ext fun _ => rfl
  rw [← h1]
  exact (orderOf_injective hom hinj (sigmaOverFixed L σ)).symm

lemma zpowers_sigmaOverFixed_eq_top (L : Type) [Field L] [NumberField L] (σ : L ≃ₐ[ℚ] L) :
    Subgroup.zpowers (sigmaOverFixed L σ) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hmem : (g.restrictScalars ℚ) ∈ IntermediateField.fixingSubgroup (fixedBySigma L σ) := by
    intro x
    exact g.commutes x
  unfold fixedBySigma at hmem
  rw [IntermediateField.fixingSubgroup_fixedField] at hmem
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
  ext x
  let hom : (L ≃ₐ[fixedBySigma L σ] L) →* (L ≃ₐ[ℚ] L) :=
    { toFun := fun f => f.restrictScalars ℚ
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hpow : hom ((sigmaOverFixed L σ) ^ k) = σ ^ k := by
    rw [map_zpow]; congr 1
  exact AlgEquiv.congr_fun (hpow.trans hk) x

lemma finrank_fixedBySigma (L : Type) [Field L] [NumberField L] (σ : L ≃ₐ[ℚ] L) :
    Module.finrank (fixedBySigma L σ) L = orderOf σ := by
  unfold fixedBySigma
  rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]

/-- `CyclotomicField m L` is normal over `ℚ` whenever `L / ℚ` is a Galois number field. -/
lemma normal_cyclotomicField_rat (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    {m : ℕ} (hm : m.Prime) :
    letI : NeZero m := ⟨hm.ne_zero⟩
    Normal ℚ (CyclotomicField m L) := by
  classical
  have : NeZero m := ⟨hm.ne_zero⟩
  let M' := CyclotomicField m L
  let ζ : M' := IsCyclotomicExtension.zeta m L M'
  have hζ : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m L M'
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ L
  let p : ℚ[X] := minpoly ℚ θ * (X ^ m - 1)
  have hsplit_p : (p.map (algebraMap ℚ M')).Splits := by
    rw [Polynomial.map_mul]
    refine Polynomial.Splits.mul ?_ ?_
    · have hsL : ((minpoly ℚ θ).map (algebraMap ℚ L)).Splits :=
        Normal.splits (inferInstance : Normal ℚ L) θ
      rw [IsScalarTower.algebraMap_eq ℚ L M', ← Polynomial.map_map]
      exact hsL.map (algebraMap L M')
    · have hX : ((X ^ m - 1 : L[X]).map (algebraMap L M')).Splits :=
        IsCyclotomicExtension.splits_X_pow_sub_one L M' (Set.mem_singleton m)
      have hmap : Polynomial.map (algebraMap ℚ L) (X ^ m - 1 : ℚ[X]) = (X ^ m - 1 : L[X]) := by
        simp
      rw [IsScalarTower.algebraMap_eq ℚ L M', ← Polynomial.map_map, hmap]
      exact hX
  have hp_ne : p ≠ 0 :=
    mul_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral θ))
      (Polynomial.X_pow_sub_C_ne_zero hm.pos 1)
  have hadj : Algebra.adjoin ℚ (p.rootSet M') = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hθ_mem : algebraMap L M' θ ∈ p.rootSet M' := by
      rw [Polynomial.mem_rootSet_of_ne hp_ne, map_mul]
      have h1 : Polynomial.aeval (algebraMap L M' θ) (minpoly ℚ θ) = 0 := by
        rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
      rw [h1, zero_mul]
    have hζ_mem : ζ ∈ p.rootSet M' := by
      rw [Polynomial.mem_rootSet_of_ne hp_ne, map_mul, map_sub, map_pow, map_one,
        Polynomial.aeval_X, hζ.pow_eq_one, sub_self, mul_zero]
    have hL_sub : ∀ x : L, algebraMap L M' x ∈ Algebra.adjoin ℚ (p.rootSet M') := by
      intro x
      have hx : x ∈ IntermediateField.adjoin ℚ ({θ} : Set L) := hθ ▸ IntermediateField.mem_top
      have halg : (IntermediateField.adjoin ℚ ({θ} : Set L)).toSubalgebra = Algebra.adjoin ℚ ({θ} : Set L) :=
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (Algebra.IsIntegral.isIntegral θ).isAlgebraic
      have hx' : x ∈ Algebra.adjoin ℚ ({θ} : Set L) := halg ▸ hx
      have hmap_in : algebraMap L M' x ∈
          (Algebra.adjoin ℚ ({θ} : Set L)).map (IsScalarTower.toAlgHom ℚ L M') :=
        ⟨x, hx', rfl⟩
      rw [AlgHom.map_adjoin, Set.image_singleton] at hmap_in
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hθ_mem) hmap_in
    let pb := hζ.powerBasis L
    rw [← pb.basis.sum_repr y]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, PowerBasis.coe_basis, IsPrimitiveRoot.powerBasis_gen]
    exact Subalgebra.mul_mem _ (hL_sub _) (Subalgebra.pow_mem _ (Algebra.subset_adjoin hζ_mem) _)
  have : Polynomial.IsSplittingField ℚ M' p := ⟨hsplit_p, hadj⟩
  exact Normal.of_isSplittingField p

/-- Key sandwich lemma: if `m` is prime and unramified in `L`, then `[CyclotomicField m L : L] = m - 1`
and every prime `P'` of `CyclotomicField m L` above `m` has `e(P' | ℤ) = e(P' | 𝓞 L) = m - 1`. -/
lemma cyclotomic_crossing_finrank_and_ramification (L : Type) [Field L] [NumberField L]
    {m : ℕ} (hm : m.Prime)
    (hunr : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(m : ℤ)})) :
    letI : NeZero m := ⟨hm.ne_zero⟩
    let M' := CyclotomicField m L
    Module.finrank L M' = m - 1 ∧
    ∀ (P' : Ideal (𝓞 M')) [P'.IsPrime] [P'.LiesOver (Ideal.span {(m : ℤ)})],
      Ideal.ramificationIdx P' ℤ = m - 1 ∧ Ideal.ramificationIdx P' (𝓞 L) = m - 1 := by
  classical
  have : Fact m.Prime := ⟨hm⟩
  have : NeZero m := ⟨hm.ne_zero⟩
  let M' := CyclotomicField m L
  let ζ : M' := IsCyclotomicExtension.zeta m L M'
  have hζ : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m L M'
  -- Subfield F = ℚ(ζ) ⊆ M' is a cyclotomic extension of ℚ of degree m - 1.
  let F : IntermediateField ℚ M' := IntermediateField.adjoin ℚ {ζ}
  have hF_cyc : IsCyclotomicExtension {m} ℚ F := by
    refine ⟨?_, ?_⟩
    · intro k hk _
      rw [Set.mem_singleton_iff] at hk
      subst hk
      let ζF : F := ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
      refine ⟨ζF, ?_⟩
      exact (show IsPrimitiveRoot (algebraMap F M' ζF) k from hζ).of_map_of_injective
        (algebraMap F M').injective
    · intro x
      have hx_alg : Algebra.adjoin ℚ {b : F | ∃ n ∈ ({m} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} = ⊤ := by
        rw [eq_top_iff]
        intro y _
        have hζ_int : IsIntegral ℚ (⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} rfl⟩ : F) :=
          IsIntegral.of_finite ℚ _
        have hsub_top : IntermediateField.adjoin ℚ ({⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} rfl⟩} : Set F) = ⊤ := by
          rw [eq_top_iff]
          intro z _
          have hz_map : (z : M') ∈ IntermediateField.adjoin ℚ ({ζ} : Set M') := z.2
          have himg : IntermediateField.map (F.val)
              (IntermediateField.adjoin ℚ ({⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} rfl⟩} : Set F)) =
              IntermediateField.adjoin ℚ ({ζ} : Set M') := by
            rw [IntermediateField.adjoin_map, Set.image_singleton]
            rfl
          rw [← himg] at hz_map
          obtain ⟨w, hw, hweq⟩ := hz_map
          have : w = z := Subtype.ext hweq
          rwa [← this]
        have halg_top : Algebra.adjoin ℚ ({⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} rfl⟩} : Set F) = ⊤ := by
          rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic,
            hsub_top]
          rfl
        have hmono : Algebra.adjoin ℚ ({⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} rfl⟩} : Set F) ≤
            Algebra.adjoin ℚ {b : F | ∃ n ∈ ({m} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} := by
          refine Algebra.adjoin_mono ?_
          rw [Set.singleton_subset_iff]
          refine ⟨m, rfl, hm.ne_zero, Subtype.ext ?_⟩
          simpa using hζ.pow_eq_one
        exact hmono (halg_top ▸ Algebra.mem_top)
      rw [hx_alg]
      exact Algebra.mem_top
  -- Upper bound: `Module.finrank L M' ≤ m - 1` (since `ζ` is a root of `cyclotomic m L` and generates `M'/L`).
  have hfin_le : Module.finrank L M' ≤ m - 1 := by
    have hroot : Polynomial.aeval ζ (cyclotomic m L) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact hζ.isRoot_cyclotomic hm.pos
    have hdeg : (minpoly L ζ).natDegree ≤ (cyclotomic m L).natDegree :=
      Polynomial.natDegree_le_of_dvd (minpoly.dvd L ζ hroot) (cyclotomic.monic m L).ne_zero
    rw [(hζ.powerBasis L).finrank, hζ.powerBasis_dim L]
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hm] at hdeg
    exact hdeg
  -- Prove the sandwich for any prime P' of 𝓞 M' over (m : ℤ).
  have hsand : ∀ (P' : Ideal (𝓞 M')) [P'.IsPrime] [P'.LiesOver (Ideal.span {(m : ℤ)})],
      Module.finrank L M' = m - 1 ∧
      Ideal.ramificationIdx P' ℤ = m - 1 ∧
      Ideal.ramificationIdx P' (𝓞 L) = m - 1 := by
    intro P' hP'p hP'lo
    have : NumberField F := NumberField.of_intermediateField F
    let P_F : Ideal (𝓞 F) := P'.under (𝓞 F)
    let P_L : Ideal (𝓞 L) := P'.under (𝓞 L)
    have hPF_lo : P_F.LiesOver (Ideal.span {(m : ℤ)}) :=
      Ideal.LiesOver.tower_bot P' P_F (Ideal.span {(m : ℤ)})
    have hPL_lo : P_L.LiesOver (Ideal.span {(m : ℤ)}) :=
      Ideal.LiesOver.tower_bot P' P_L (Ideal.span {(m : ℤ)})
    -- Tower ℤ → 𝓞 F → 𝓞 M': `m - 1 ≤ e(P' | ℤ)`.
    have heF : Ideal.ramificationIdx P_F ℤ = m - 1 :=
      IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime m F P_F
    have htower_F : Ideal.ramificationIdx P' ℤ =
        Ideal.ramificationIdx P_F ℤ * Ideal.ramificationIdx P' (𝓞 F) :=
      Ideal.ramificationIdx_tower P_F P'
    have he_pos_F : 0 < Ideal.ramificationIdx P' (𝓞 F) := Ideal.ramificationIdx_pos P' (𝓞 F)
    have hge : m - 1 ≤ Ideal.ramificationIdx P' ℤ := by
      rw [htower_F, heF]
      exact Nat.le_mul_of_pos_right _ he_pos_F
    -- Tower ℤ → 𝓞 L → 𝓞 M': `e(P' | ℤ) = e(P' | 𝓞 L)`.
    have heL : Ideal.ramificationIdx P_L ℤ = 1 := hunr.ramificationIdx_eq_one hPL_lo
    have htower_L : Ideal.ramificationIdx P' ℤ =
        Ideal.ramificationIdx P_L ℤ * Ideal.ramificationIdx P' (𝓞 L) :=
      Ideal.ramificationIdx_tower P_L P'
    have heq_L : Ideal.ramificationIdx P' ℤ = Ideal.ramificationIdx P' (𝓞 L) := by
      rw [htower_L, heL, one_mul]
    -- Upper bound `e(P' | 𝓞 L) ≤ Module.finrank L M'` using the Galois fundamental identity on `M' / L`.
    have : IsGalois L M' := IsCyclotomicExtension.isGalois {m} L M'
    have hle_fin : Ideal.ramificationIdx P' (𝓞 L) ≤ Module.finrank L M' := by
      have : Module.Finite (𝓞 L) (𝓞 M') := IsIntegralClosure.finite (𝓞 L) L M' (𝓞 M')
      have : IsFractionRing (𝓞 M') M' :=
        IsIntegralClosure.isFractionRing_of_finite_extension (𝓞 L) L M' (𝓞 M')
      let : MulSemiringAction (M' ≃ₐ[L] M') (𝓞 M') :=
        IsIntegralClosure.MulSemiringAction (𝓞 L) L M' (𝓞 M')
      have : IsGaloisGroup (M' ≃ₐ[L] M') (𝓞 L) (𝓞 M') :=
        IsGaloisGroup.of_isFractionRing (M' ≃ₐ[L] M') (𝓞 L) (𝓞 M') L M'
      have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
        P_L (𝓞 M') (M' ≃ₐ[L] M')
      rw [IsGalois.card_aut_eq_finrank L M',
        Ideal.ramificationIdxIn_eq_ramificationIdx P_L P' (M' ≃ₐ[L] M'),
        Ideal.inertiaDegIn_eq_inertiaDeg P_L P' (M' ≃ₐ[L] M')] at hfund
      have hncard_pos : 0 < (P_L.primesOver (𝓞 M')).ncard := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        rw [h0, zero_mul] at hfund
        exact (Module.finrank_pos (R := L) (M := M')).ne' hfund.symm
      have hf_pos : 0 < P'.inertiaDeg (𝓞 L) := P'.inertiaDeg_pos (𝓞 L)
      calc Ideal.ramificationIdx P' (𝓞 L)
          ≤ Ideal.ramificationIdx P' (𝓞 L) * P'.inertiaDeg (𝓞 L) :=
            Nat.le_mul_of_pos_right _ hf_pos
        _ ≤ (P_L.primesOver (𝓞 M')).ncard * (Ideal.ramificationIdx P' (𝓞 L) * P'.inertiaDeg (𝓞 L)) :=
            Nat.le_mul_of_pos_left _ hncard_pos
        _ = Module.finrank L M' := hfund
    exact ⟨by omega, by omega, by omega⟩
  -- Pick one prime P₀' above (m : ℤ) to establish `Module.finrank L M' = m - 1` unconditionally.
  have : (Ideal.span {(m : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hm.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hm)
  obtain ⟨⟨P₀', hP₀'p, hP₀'lo⟩⟩ :=
    (inferInstance : Nonempty ((Ideal.span {(m : ℤ)}).primesOver (𝓞 M')))
  exact ⟨(hsand P₀').1, fun P' _ _ => ⟨(hsand P').2.1, (hsand P').2.2⟩⟩

/-- Product decomposition `(CyclotomicField m L ≃ₐ[K] CyclotomicField m L) ≃* (L ≃ₐ[K] L) × (ZMod m)ˣ`
when `m` is prime and unramified in `L`. -/
noncomputable def galCrossingEquiv (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (σ : L ≃ₐ[ℚ] L) {m : ℕ} (hm : m.Prime)
    (hunr : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(m : ℤ)})) :
    letI : NeZero m := ⟨hm.ne_zero⟩
    (CyclotomicField m L ≃ₐ[fixedBySigma L σ] CyclotomicField m L) ≃*
      (L ≃ₐ[fixedBySigma L σ] L) × (ZMod m)ˣ := by
  classical
  have : Fact m.Prime := ⟨hm⟩
  have : NeZero m := ⟨hm.ne_zero⟩
  let K := fixedBySigma L σ
  let M' := CyclotomicField m L
  let ζ : M' := IsCyclotomicExtension.zeta m L M'
  have hζ : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m L M'
  have hfin_LM' : Module.finrank L M' = m - 1 :=
    (cyclotomic_crossing_finrank_and_ramification L hm hunr).1
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  have : IsGalois L M' := IsCyclotomicExtension.isGalois {m} L M'
  have : Normal ℚ M' := normal_cyclotomicField_rat L hm
  have : Normal K M' := Normal.tower_top_of_normal ℚ K M'
  have : IsGalois K M' := ⟨⟩
  let Φ : (M' ≃ₐ[K] M') →* (L ≃ₐ[K] L) × (ZMod m)ˣ :=
    MonoidHom.prod (AlgEquiv.restrictNormalHom L) (hζ.autToPow K)
  have hΦ_inj : Function.Injective Φ := by
    intro g₁ g₂ h
    have h1 : AlgEquiv.restrictNormalHom L g₁ = AlgEquiv.restrictNormalHom L g₂ :=
      congrArg Prod.fst h
    have h2 : hζ.autToPow K g₁ = hζ.autToPow K g₂ := congrArg Prod.snd h
    have hL_eq : ∀ x : L, g₁ (algebraMap L M' x) = g₂ (algebraMap L M' x) := by
      intro x
      have h1x : (AlgEquiv.restrictNormalHom L g₁) x = (AlgEquiv.restrictNormalHom L g₂) x :=
        AlgEquiv.congr_fun h1 x
      calc g₁ (algebraMap L M' x) = algebraMap L M' ((AlgEquiv.restrictNormalHom L g₁) x) :=
            (AlgEquiv.restrictNormal_commutes g₁ L x).symm
        _ = algebraMap L M' ((AlgEquiv.restrictNormalHom L g₂) x) := congrArg _ h1x
        _ = g₂ (algebraMap L M' x) := AlgEquiv.restrictNormal_commutes g₂ L x
    have hζ_eq : g₁ ζ = g₂ ζ := by
      have s1 := hζ.autToPow_spec K g₁
      have s2 := hζ.autToPow_spec K g₂
      rw [h2] at s1
      exact s1.symm.trans s2
    let g_L : M' ≃ₐ[L] M' :=
      { (g₂.trans g₁.symm) with
        commutes' := fun x => by
          change g₁.symm (g₂ (algebraMap L M' x)) = algebraMap L M' x
          rw [← hL_eq x, g₁.symm_apply_apply] }
    have hgL_id : g_L.toAlgHom = AlgHom.id L M' := by
      apply (hζ.powerBasis L).algHom_ext
      change g₁.symm (g₂ ζ) = ζ
      rw [← hζ_eq, g₁.symm_apply_apply]
    ext y
    have hy : g₁.symm (g₂ y) = y := AlgHom.congr_fun hgL_id y
    have := congrArg g₁ hy
    simpa using this.symm
  have hΦ_bij : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, ?_⟩
    rw [Fintype.card_prod, ZMod.card_units_eq_totient, Nat.totient_prime hm,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank K M', IsGalois.card_aut_eq_finrank K L,
      ← Module.finrank_mul_finrank K L M', hfin_LM']
  exact MulEquiv.ofBijective Φ hΦ_bij

lemma galCrossingEquiv_fst_apply (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (σ : L ≃ₐ[ℚ] L) {m : ℕ} (hm : m.Prime)
    (hunr : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(m : ℤ)}))
    (g : CyclotomicField m L ≃ₐ[fixedBySigma L σ] CyclotomicField m L) (x : L) :
    letI : NeZero m := ⟨hm.ne_zero⟩
    g (algebraMap L (CyclotomicField m L) x) =
      algebraMap L (CyclotomicField m L) ((galCrossingEquiv L σ hm hunr g).1 x) := by
  have : NeZero m := ⟨hm.ne_zero⟩
  exact (AlgEquiv.restrictNormal_commutes g L x).symm

lemma galCrossingEquiv_snd_spec (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (σ : L ≃ₐ[ℚ] L) {m : ℕ} (hm : m.Prime)
    (hunr : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(m : ℤ)}))
    (g : CyclotomicField m L ≃ₐ[fixedBySigma L σ] CyclotomicField m L) :
    letI : NeZero m := ⟨hm.ne_zero⟩
    let ζ := IsCyclotomicExtension.zeta m L (CyclotomicField m L)
    g ζ = ζ ^ ((galCrossingEquiv L σ hm hunr g).2 : ZMod m).val := by
  have : NeZero m := ⟨hm.ne_zero⟩
  have hζ := IsCyclotomicExtension.zeta_spec m L (CyclotomicField m L)
  exact (hζ.autToPow_spec (fixedBySigma L σ) g).symm

/-- Helper for `exists_cyclotomic_crossing_tower`: ramification index at `m` in `E = fixedField G_E`. -/
lemma crossing_ramification_E (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (σ : L ≃ₐ[ℚ] L) {m : ℕ} (hm : m.Prime)
    (hunr : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(m : ℤ)}))
    (hn_pos : 0 < orderOf σ) (hdvdn : orderOf σ ∣ m - 1)
    [NeZero m] [Fact m.Prime]
    (ψ_cyc : (L ≃ₐ[fixedBySigma L σ] L) ≃* ((ZMod m)ˣ ⧸ nthPowersSubgroup m (orderOf σ)))
    (G_E G_M : Subgroup (CyclotomicField m L ≃ₐ[fixedBySigma L σ] CyclotomicField m L))
    (hGM_le_GE : G_M ≤ G_E)
    (hmem_GE : ∀ g, g ∈ G_E ↔
      (QuotientGroup.mk (galCrossingEquiv L σ hm hunr g).2 :
        (ZMod m)ˣ ⧸ nthPowersSubgroup m (orderOf σ)) = ψ_cyc (galCrossingEquiv L σ hm hunr g).1)
    (hmem_GM : ∀ g, g ∈ G_M ↔
      (galCrossingEquiv L σ hm hunr g).1 = 1 ∧
      (galCrossingEquiv L σ hm hunr g).2 ∈ nthPowersSubgroup m (orderOf σ))
    (hcard_GM : Nat.card G_M = (m - 1) / orderOf σ)
    [IsGalois (IntermediateField.fixedField G_E) (CyclotomicField m L)] :
    ∀ P ∈ primesAboveNatAlg (IntermediateField.fixedField G_E) m,
      Ideal.ramificationIdx P ℤ = orderOf σ := by
  classical
  let n := orderOf σ
  let K := fixedBySigma L σ
  let M' := CyclotomicField m L
  let E : IntermediateField K M' := IntermediateField.fixedField G_E
  let Φ := galCrossingEquiv L σ hm hunr
  have hfin_LM' : Module.finrank L M' = m - 1 :=
    (cyclotomic_crossing_finrank_and_ramification L hm hunr).1
  have hram_M' := (cyclotomic_crossing_finrank_and_ramification L hm hunr).2
  have : IsGalois L M' := IsCyclotomicExtension.isGalois {m} L M'
  intro P hP
  have hPspec := (mem_primesAboveNatAlg_iff E hm.ne_zero).mp hP
  have hPp : P.IsPrime := hPspec.1
  have hPne : P ≠ ⊥ := hPspec.2.1
  have hmP : (m : 𝓞 E) ∈ P := (Ideal.le_of_dvd hPspec.2.2) (Ideal.subset_span rfl)
  have hPlo : P.LiesOver (Ideal.span {(m : ℤ)}) :=
    (Ideal.liesOver_span_iff hPp.ne_top (Nat.prime_iff_prime_int.mp hm)).mpr (by simpa using hmP)
  obtain ⟨⟨P', hP'p, hP'lo⟩⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 M')))
  have hP'lo_m : P'.LiesOver (Ideal.span {(m : ℤ)}) :=
    Ideal.LiesOver.trans P' P (Ideal.span {(m : ℤ)})
  have hP'ram := hram_M' P'
  have : Module.Finite (𝓞 E) (𝓞 M') := IsIntegralClosure.finite (𝓞 E) E M' (𝓞 M')
  have : IsFractionRing (𝓞 M') M' :=
    IsIntegralClosure.isFractionRing_of_finite_extension (𝓞 E) E M' (𝓞 M')
  have : IsGaloisGroup (M' ≃ₐ[E] M') (𝓞 E) (𝓞 M') :=
    IsGaloisGroup.of_isFractionRing (M' ≃ₐ[E] M') (𝓞 E) (𝓞 M') E M'
  have hP_fin : Finite (𝓞 E ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hPne)
  have hP_max : P.IsMaximal := hPp.isMaximal hPne
  have : Finite P.ResidueField :=
    Finite.of_surjective _ P.bijective_algebraMap_quotient_residueField.surjective
  have hcard_in : Nat.card (P'.inertia (M' ≃ₐ[E] M')) = Ideal.ramificationIdx P' (𝓞 E) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn P P',
      Ideal.ramificationIdxIn_eq_ramificationIdx P P' (M' ≃ₐ[E] M')]
  have hin_iff : ∀ g : M' ≃ₐ[E] M',
      g ∈ P'.inertia (M' ≃ₐ[E] M') ↔ g.restrictScalars K ∈ G_M := by
    intro g
    have hg_GE : g.restrictScalars K ∈ G_E := by
      have hmem : g.restrictScalars K ∈ IntermediateField.fixingSubgroup E := fun x => g.commutes x
      rwa [IntermediateField.fixingSubgroup_fixedField] at hmem
    let P_L : Ideal (𝓞 L) := P'.under (𝓞 L)
    have hPL_lo : P_L.LiesOver (Ideal.span {(m : ℤ)}) :=
      Ideal.LiesOver.tower_bot P' P_L (Ideal.span {(m : ℤ)})
    constructor
    · intro hgin
      let τK : L ≃ₐ[K] L := (Φ (g.restrictScalars K)).1
      let τQ : L ≃ₐ[ℚ] L := τK.restrictScalars ℚ
      have : Module.Finite ℤ (𝓞 L) := IsIntegralClosure.finite ℤ ℚ L (𝓞 L)
      have : IsFractionRing (𝓞 L) L := IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ L (𝓞 L)
      have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
        IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
      have hτ_in : τQ ∈ P_L.inertia (L ≃ₐ[ℚ] L) := by
        intro x
        have hmemP' : g • (algebraMap (𝓞 L) (𝓞 M') x) - algebraMap (𝓞 L) (𝓞 M') x ∈ P' :=
          hgin (algebraMap (𝓞 L) (𝓞 M') x)
        have heq_el : g • (algebraMap (𝓞 L) (𝓞 M') x) =
            algebraMap (𝓞 L) (𝓞 M') (τQ • x) := by
          apply Subtype.ext
          change g (algebraMap L M' (x : L)) = algebraMap L M' (τK (x : L))
          exact galCrossingEquiv_fst_apply L σ hm hunr (g.restrictScalars K) (x : L)
        rw [heq_el, ← map_sub] at hmemP'
        exact hmemP'
      have hm_max : (Ideal.span {(m : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hm).irreducible
      have : Finite (Ideal.span {(m : ℤ)}).ResidueField := by
        have : Finite (ℤ ⧸ Ideal.span {(m : ℤ)}) :=
          Finite.of_equiv (ZMod m) (Int.quotientSpanNatEquivZMod m).symm.toEquiv
        exact Finite.of_surjective _
          (Ideal.span {(m : ℤ)}).bijective_algebraMap_quotient_residueField.surjective
      have hcard_in_L : Nat.card (P_L.inertia (L ≃ₐ[ℚ] L)) = 1 := by
        rw [Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(m : ℤ)}) P_L,
          Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(m : ℤ)}) P_L (L ≃ₐ[ℚ] L),
          hunr.ramificationIdx_eq_one hPL_lo]
      have hτQ1 : τQ = 1 := by
        have hsub : Subsingleton (P_L.inertia (L ≃ₐ[ℚ] L)) :=
          (Nat.card_eq_one_iff_unique.mp hcard_in_L).1
        have := hsub.elim ⟨τQ, hτ_in⟩ ⟨1, Subgroup.one_mem _⟩
        exact congrArg Subtype.val this
      have hτK1 : τK = 1 := AlgEquiv.ext fun x => AlgEquiv.congr_fun hτQ1 x
      rw [hmem_GM]
      refine ⟨hτK1, ?_⟩
      rw [← QuotientGroup.eq_one_iff, (hmem_GE _).mp hg_GE]
      change ψ_cyc τK = 1
      rw [hτK1, map_one]
    · intro hgM
      have hgM' := (hmem_GM _).mp hgM
      let gL : M' ≃ₐ[L] M' :=
        { g.restrictScalars K with
          commutes' := fun x => by
            change (g.restrictScalars K) (algebraMap L M' x) = algebraMap L M' x
            rw [galCrossingEquiv_fst_apply L σ hm hunr (g.restrictScalars K) x, hgM'.1]
            rfl }
      have : Module.Finite (𝓞 L) (𝓞 M') := IsIntegralClosure.finite (𝓞 L) L M' (𝓞 M')
      have : IsGaloisGroup (M' ≃ₐ[L] M') (𝓞 L) (𝓞 M') :=
        IsGaloisGroup.of_isFractionRing (M' ≃ₐ[L] M') (𝓞 L) (𝓞 M') L M'
      have hPL_ne : P_L ≠ ⊥ := by
        have hm_ne_bot : Ideal.span {(m : ℤ)} ≠ ⊥ := by
          intro h; rw [Ideal.span_singleton_eq_bot] at h
          exact hm.ne_zero (Int.natCast_eq_zero.mp h)
        exact Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(m : ℤ)}) hm_ne_bot P_L
      have hPL_max : P_L.IsMaximal := (inferInstance : P_L.IsPrime).isMaximal hPL_ne
      have : Finite P_L.ResidueField := by
        have : Finite (𝓞 L ⧸ P_L) := (Ideal.absNorm_ne_zero_iff P_L).mp (by
          rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hPL_ne)
        exact Finite.of_surjective _ P_L.bijective_algebraMap_quotient_residueField.surjective
      have hcard_in_ML : Nat.card (P'.inertia (M' ≃ₐ[L] M')) = Nat.card (M' ≃ₐ[L] M') := by
        rw [Ideal.card_inertia_eq_ramificationIdxIn P_L P',
          Ideal.ramificationIdxIn_eq_ramificationIdx P_L P' (M' ≃ₐ[L] M'),
          hP'ram.2, IsGalois.card_aut_eq_finrank L M', hfin_LM']
      have hin_top : P'.inertia (M' ≃ₐ[L] M') = ⊤ :=
        Subgroup.eq_top_of_card_eq _ hcard_in_ML
      have hgL_in : gL ∈ P'.inertia (M' ≃ₐ[L] M') := hin_top ▸ Subgroup.mem_top gL
      intro x
      have hmem := hgL_in x
      have heq_smul : g • x = gL • x := Subtype.ext rfl
      rwa [heq_smul]
  have eIn : P'.inertia (M' ≃ₐ[E] M') ≃ G_M :=
    { toFun := fun g => ⟨g.1.restrictScalars K, (hin_iff g.1).mp g.2⟩
      invFun := fun g =>
        let gE : M' ≃ₐ[E] M' :=
          { g.1 with
            commutes' := fun x => x.2 ⟨g.1, hGM_le_GE g.2⟩ }
        ⟨gE, (hin_iff gE).mpr g.2⟩
      left_inv := fun ⟨_, _⟩ => Subtype.ext (AlgEquiv.ext fun _ => rfl)
      right_inv := fun ⟨_, _⟩ => Subtype.ext (AlgEquiv.ext fun _ => rfl) }
  have heP'E : Ideal.ramificationIdx P' (𝓞 E) = (m - 1) / n := by
    rw [← hcard_in, Nat.card_congr eIn, hcard_GM]
  have htower : Ideal.ramificationIdx P' ℤ =
      Ideal.ramificationIdx P ℤ * Ideal.ramificationIdx P' (𝓞 E) :=
    Ideal.ramificationIdx_tower P P'
  rw [hP'ram.1, heP'E] at htower
  have hq_pos : 0 < (m - 1) / n := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hm.one_lt) hdvdn) hn_pos
  have hmul_eq : n * ((m - 1) / n) = m - 1 := Nat.mul_div_cancel' hdvdn
  exact Nat.eq_of_mul_eq_mul_right hq_pos (htower.symm.trans hmul_eq.symm)

/-- Helper for `exists_cyclotomic_crossing_tower`: `Gal(M/E) ≃* (ZMod m)ˣ / H`. -/
lemma crossing_galME_equiv (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (σ : L ≃ₐ[ℚ] L) {m : ℕ} (hm : m.Prime)
    (hunr : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(m : ℤ)}))
    [NeZero m] [Fact m.Prime]
    (ψ_cyc : (L ≃ₐ[fixedBySigma L σ] L) ≃* ((ZMod m)ˣ ⧸ nthPowersSubgroup m (orderOf σ)))
    (G_E G_M : Subgroup (CyclotomicField m L ≃ₐ[fixedBySigma L σ] CyclotomicField m L))
    (hGM_le_GE : G_M ≤ G_E)
    (hmem_GE : ∀ g, g ∈ G_E ↔
      (QuotientGroup.mk (galCrossingEquiv L σ hm hunr g).2 :
        (ZMod m)ˣ ⧸ nthPowersSubgroup m (orderOf σ)) = ψ_cyc (galCrossingEquiv L σ hm hunr g).1)
    (hmem_GM : ∀ g, g ∈ G_M ↔
      (galCrossingEquiv L σ hm hunr g).1 = 1 ∧
      (galCrossingEquiv L σ hm hunr g).2 ∈ nthPowersSubgroup m (orderOf σ))
    [IsGalois (fixedBySigma L σ) (CyclotomicField m L)]
    [IsGalois (IntermediateField.fixedField G_E) (CyclotomicField m L)]
    (hNormEM : letI : Algebra (IntermediateField.fixedField G_E) (IntermediateField.fixedField G_M) :=
        (IntermediateField.inclusion (IntermediateField.fixedField_antitone hGM_le_GE)).toAlgebra
      Normal (IntermediateField.fixedField G_E) (IntermediateField.fixedField G_M)) :
    let E := IntermediateField.fixedField G_E
    let M := IntermediateField.fixedField G_M
    letI : Algebra E M := (IntermediateField.inclusion (IntermediateField.fixedField_antitone hGM_le_GE)).toAlgebra
    letI : IsScalarTower E M (CyclotomicField m L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI := hNormEM
    ∃ (galME : (M ≃ₐ[E] M) ≃* ((ZMod m)ˣ ⧸ nthPowersSubgroup m (orderOf σ))),
      ∀ g : CyclotomicField m L ≃ₐ[E] CyclotomicField m L,
        galME (g.restrictNormal M) =
          QuotientGroup.mk (galCrossingEquiv L σ hm hunr (g.restrictScalars (fixedBySigma L σ))).2 := by
  classical
  let K := fixedBySigma L σ
  let M' := CyclotomicField m L
  let H := nthPowersSubgroup m (orderOf σ)
  let E : IntermediateField K M' := IntermediateField.fixedField G_E
  let M : IntermediateField K M' := IntermediateField.fixedField G_M
  let _ : Algebra E M := (IntermediateField.inclusion (IntermediateField.fixedField_antitone hGM_le_GE)).toAlgebra
  have : IsScalarTower E M M' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Normal E M := hNormEM
  let Φ := galCrossingEquiv L σ hm hunr
  let res : (M' ≃ₐ[E] M') →* (M ≃ₐ[E] M) := AlgEquiv.restrictNormalHom M
  let cyc : (M' ≃ₐ[E] M') →* ((ZMod m)ˣ ⧸ H) :=
    { toFun := fun g => QuotientGroup.mk (Φ (g.restrictScalars K)).2
      map_one' := by
        have h1 : ((1 : M' ≃ₐ[E] M').restrictScalars K : M' ≃ₐ[K] M') = 1 := AlgEquiv.ext fun _ => rfl
        rw [h1, map_one, Prod.snd_one, QuotientGroup.mk_one]
      map_mul' := fun g₁ g₂ => by
        have hm1 : ((g₁ * g₂).restrictScalars K : M' ≃ₐ[K] M') =
            g₁.restrictScalars K * g₂.restrictScalars K := AlgEquiv.ext fun _ => rfl
        rw [hm1, map_mul, Prod.snd_mul, QuotientGroup.mk_mul] }
  have hres_surj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective M'
  have hcyc_surj : Function.Surjective cyc := by
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    let gK : M' ≃ₐ[K] M' := Φ.symm (ψ_cyc.symm (QuotientGroup.mk u), u)
    have hgK_GE : gK ∈ G_E := by
      rw [hmem_GE]
      simp [gK, Φ]
    let gE : M' ≃ₐ[E] M' := { gK with commutes' := fun x => x.2 ⟨gK, hgK_GE⟩ }
    refine ⟨gE, ?_⟩
    change QuotientGroup.mk (Φ gK).2 = QuotientGroup.mk u
    simp [gK]
  have hker_eq : res.ker = cyc.ker := by
    ext g
    have hg_GE : g.restrictScalars K ∈ G_E := by
      have hmem : g.restrictScalars K ∈ IntermediateField.fixingSubgroup E := fun x => g.commutes x
      rwa [IntermediateField.fixingSubgroup_fixedField] at hmem
    constructor
    · intro hker
      have hfixM : ∀ x : M, g (algebraMap M M' x) = algebraMap M M' x := fun x => by
        have := (AlgEquiv.restrictNormal_commutes g M x).symm
        change g (algebraMap M M' x) = algebraMap M M' (res g x) at this
        rw [hker] at this
        exact this
      have hg_GM : g.restrictScalars K ∈ G_M := by
        have hmem : g.restrictScalars K ∈ IntermediateField.fixingSubgroup M := fun x => hfixM x
        rwa [IntermediateField.fixingSubgroup_fixedField] at hmem
      change QuotientGroup.mk (Φ (g.restrictScalars K)).2 = 1
      exact (QuotientGroup.eq_one_iff _).mpr ((hmem_GM _).mp hg_GM).2
    · intro hker
      have h2H : (Φ (g.restrictScalars K)).2 ∈ H := (QuotientGroup.eq_one_iff _).mp hker
      have h1 : (Φ (g.restrictScalars K)).1 = 1 := by
        have := (hmem_GE _).mp hg_GE
        rw [(QuotientGroup.eq_one_iff _).mpr h2H] at this
        exact ψ_cyc.injective (this.symm.trans (map_one ψ_cyc).symm)
      have hg_GM : g.restrictScalars K ∈ G_M := (hmem_GM _).mpr ⟨h1, h2H⟩
      change res g = 1
      ext x
      change algebraMap M M' (g.restrictNormal M x) = algebraMap M M' x
      rw [AlgEquiv.restrictNormal_commutes g M x]
      exact x.2 ⟨g.restrictScalars K, hg_GM⟩
  let e1 : ((M' ≃ₐ[E] M') ⧸ res.ker) ≃* (M ≃ₐ[E] M) :=
    QuotientGroup.quotientKerEquivOfSurjective res hres_surj
  let e2 : ((M' ≃ₐ[E] M') ⧸ cyc.ker) ≃* ((ZMod m)ˣ ⧸ H) :=
    QuotientGroup.quotientKerEquivOfSurjective cyc hcyc_surj
  let eMid : ((M' ≃ₐ[E] M') ⧸ res.ker) ≃* ((M' ≃ₐ[E] M') ⧸ cyc.ker) :=
    QuotientGroup.quotientMulEquivOfEq hker_eq
  refine ⟨e1.symm.trans (eMid.trans e2), fun g => ?_⟩
  have h1 : e1.symm (res g) = QuotientGroup.mk g := by
    apply e1.injective
    rw [e1.apply_symm_apply]
    rfl
  change e2 (eMid (e1.symm (res g))) = cyc g
  rw [h1]
  rfl

/-- Packaged crossing-tower data for a Galois number field `L / ℚ` and `σ : L ≃ₐ[ℚ] L` of order `n ≥ 2`. -/
theorem exists_cyclotomic_crossing_tower (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (σ : L ≃ₐ[ℚ] L) (hn : 2 ≤ orderOf σ) :
    ∃ (m : ℕ) (hm : m.Prime), 2 * orderOf σ ∣ m - 1 ∧ ∃ (a : (ZMod m)ˣ),
      letI : NeZero m := ⟨hm.ne_zero⟩
      letI : Fact m.Prime := ⟨hm⟩
      let K := fixedBySigma L σ
      let M' := CyclotomicField m L
      let H := nthPowersSubgroup m (orderOf σ)
      ∃ (hunr : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(m : ℤ)}))
        (G_E G_M : Subgroup (M' ≃ₐ[K] M'))
        (hle : G_M ≤ G_E),
        let E := IntermediateField.fixedField G_E
        let M := IntermediateField.fixedField G_M
        letI : Algebra E M := (IntermediateField.inclusion (IntermediateField.fixedField_antitone hle)).toAlgebra
        letI : IsScalarTower E M M' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        -- 1. Cyclic quotient `(ZMod m)ˣ / H` of order `n` generated by `a`.
        Nat.card ((ZMod m)ˣ ⧸ H) = orderOf σ ∧
        orderOf (QuotientGroup.mk a : (ZMod m)ˣ ⧸ H) = orderOf σ ∧
        (∀ q : (ZMod m)ˣ ⧸ H, q ∈ Subgroup.zpowers (QuotientGroup.mk a : (ZMod m)ˣ ⧸ H)) ∧
        -- 2. Ramification at `m` in `E`: every prime above `m` has `e(P | ℤ) = orderOf σ`.
        (∀ P ∈ primesAboveNatAlg E m, Ideal.ramificationIdx P ℤ = orderOf σ) ∧
        -- 3. `M / E` is Galois with `Gal(M/E) ≃* (ZMod m)ˣ / H` matching the cyclotomic coordinate.
        (∃ (hGalEM : IsGalois E M) (_ : IsGalois E M')
            (galME : (M ≃ₐ[E] M) ≃* ((ZMod m)ˣ ⧸ H)),
          haveI := hGalEM.to_normal
          ∀ g : M' ≃ₐ[E] M',
            let gK : M' ≃ₐ[K] M' := g.restrictScalars K
            galME (g.restrictNormal M) = QuotientGroup.mk (galCrossingEquiv L σ hm hunr gK).2) ∧
        -- 4. Injectivity of the cyclotomic coordinate on `G_E` (gives unramifiedness away from `m`).
        (∀ g ∈ G_E, (galCrossingEquiv L σ hm hunr g).2 = 1 → g = 1) ∧
        -- 5. Crossing property: if `g ∈ G_E` has cyclotomic coordinate in `a H`, then `g|_L = σ`!
        (∀ g ∈ G_E, (QuotientGroup.mk (galCrossingEquiv L σ hm hunr g).2 : (ZMod m)ˣ ⧸ H) =
            QuotientGroup.mk a →
          ∀ x : L, g (algebraMap L M' x) = algebraMap L M' (σ x)) := by
  classical
  set n := orderOf σ
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  obtain ⟨m, hm, _, hdvd2n, hunr⟩ := exists_aux_prime L hn
  have hdvdn : n ∣ m - 1 := (dvd_mul_left n 2).trans hdvd2n
  have : NeZero m := ⟨hm.ne_zero⟩
  have : Fact m.Prime := ⟨hm⟩
  obtain ⟨a, hord_a, hgen_a, hcard_q, hcard_H⟩ := exists_gen_quot_nthPowers hm hn_pos hdvdn
  let K := fixedBySigma L σ
  let M' := CyclotomicField m L
  let H := nthPowersSubgroup m n
  let Φ := galCrossingEquiv L σ hm hunr
  have hfin_LM' : Module.finrank L M' = m - 1 :=
    (cyclotomic_crossing_finrank_and_ramification L hm hunr).1
  have hram_M' := (cyclotomic_crossing_finrank_and_ramification L hm hunr).2
  -- Build the isomorphism `ψ_cyc : (L ≃ₐ[K] L) ≃* ((ZMod m)ˣ ⧸ H)` sending `sigmaOverFixed L σ ↦ a mod H`.
  let σK := sigmaOverFixed L σ
  have hord_σK : orderOf σK = n := orderOf_sigmaOverFixed L σ
  have hpow_nat : ∀ g : L ≃ₐ[K] L, ∃ k : ℕ, σK ^ k = g := by
    intro g
    have hmem : g ∈ Subgroup.zpowers σK := by
      rw [zpowers_sigmaOverFixed_eq_top L σ]; trivial
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hfin_ord : IsOfFinOrder σK := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, hord_σK ▸ pow_orderOf_eq_one σK⟩
    rw [← hfin_ord.mem_powers_iff_mem_zpowers] at hmem
    exact hmem
  have hqa_pow : (QuotientGroup.mk a : (ZMod m)ˣ ⧸ H) ^ n = 1 :=
    hord_a ▸ pow_orderOf_eq_one _
  have hψ_wd : ∀ (k₁ k₂ : ℕ), σK ^ k₁ = σK ^ k₂ →
      (QuotientGroup.mk a : (ZMod m)ˣ ⧸ H) ^ k₁ = (QuotientGroup.mk a : (ZMod m)ˣ ⧸ H) ^ k₂ := by
    intro k₁ k₂ h
    have hmod : k₁ ≡ k₂ [MOD orderOf σK] := pow_eq_pow_iff_modEq.mp h
    rw [hord_σK] at hmod
    rw [pow_eq_pow_iff_modEq, hord_a]
    exact hmod
  let ψ_hom : (L ≃ₐ[K] L) →* ((ZMod m)ˣ ⧸ H) :=
    { toFun := fun g => (QuotientGroup.mk a : (ZMod m)ˣ ⧸ H) ^ (Classical.choose (hpow_nat g))
      map_one' := by
        have hspec := Classical.choose_spec (hpow_nat 1)
        exact (hψ_wd _ 0 (hspec.trans (pow_zero σK).symm)).trans (pow_zero _)
      map_mul' := fun g₁ g₂ => by
        have h1 := Classical.choose_spec (hpow_nat g₁)
        have h2 := Classical.choose_spec (hpow_nat g₂)
        have h12 := Classical.choose_spec (hpow_nat (g₁ * g₂))
        have heq : σK ^ Classical.choose (hpow_nat (g₁ * g₂)) =
            σK ^ (Classical.choose (hpow_nat g₁) + Classical.choose (hpow_nat g₂)) := by
          rw [pow_add, h1, h2, h12]
        exact (hψ_wd _ _ heq).trans (pow_add _ _ _) }
  have hψ_pow : ∀ k : ℕ, ψ_hom (σK ^ k) = (QuotientGroup.mk a : (ZMod m)ˣ ⧸ H) ^ k := fun k =>
    hψ_wd _ k (Classical.choose_spec (hpow_nat (σK ^ k)))
  have hψ_σK : ψ_hom σK = QuotientGroup.mk a := by
    simpa using hψ_pow 1
  have hψ_inj : Function.Injective ψ_hom := by
    intro g₁ g₂ h
    obtain ⟨k₁, rfl⟩ := hpow_nat g₁
    obtain ⟨k₂, rfl⟩ := hpow_nat g₂
    rw [hψ_pow, hψ_pow, pow_eq_pow_iff_modEq, hord_a] at h
    rw [pow_eq_pow_iff_modEq, hord_σK]
    exact h
  have hψ_bij : Function.Bijective ψ_hom := by
    refine (Fintype.bijective_iff_injective_and_card ψ_hom).mpr ⟨hψ_inj, ?_⟩
    have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank K L, finrank_fixedBySigma, hcard_q]
  let ψ_cyc : (L ≃ₐ[K] L) ≃* ((ZMod m)ˣ ⧸ H) := MulEquiv.ofBijective ψ_hom hψ_bij
  -- Define `G_E` and `G_M` inside `M' ≃ₐ[K] M'`.
  let diffHom : (M' ≃ₐ[K] M') →* ((ZMod m)ˣ ⧸ H) :=
    { toFun := fun g => QuotientGroup.mk (Φ g).2 * (ψ_cyc (Φ g).1)⁻¹
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        rw [map_mul Φ g₁ g₂, Prod.fst_mul, Prod.snd_mul, QuotientGroup.mk_mul, map_mul ψ_cyc,
          mul_inv_rev]
        ac_rfl }
  let G_E : Subgroup (M' ≃ₐ[K] M') := diffHom.ker
  have hmem_GE : ∀ g, g ∈ G_E ↔ QuotientGroup.mk (Φ g).2 = ψ_cyc (Φ g).1 := fun g => by
    change QuotientGroup.mk (Φ g).2 * (ψ_cyc (Φ g).1)⁻¹ = 1 ↔ _
    exact mul_inv_eq_one
  let G_M : Subgroup (M' ≃ₐ[K] M') :=
    { carrier := {g | (Φ g).1 = 1 ∧ (Φ g).2 ∈ H}
      one_mem' := by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ => by
        change (Φ (g₁ * g₂)).1 = 1 ∧ (Φ (g₁ * g₂)).2 ∈ H
        simp only [map_mul, Prod.fst_mul, Prod.snd_mul]
        exact ⟨by rw [h₁.1, h₂.1, mul_one], Subgroup.mul_mem H h₁.2 h₂.2⟩
      inv_mem' := fun {g} h => by
        change (Φ g⁻¹).1 = 1 ∧ (Φ g⁻¹).2 ∈ H
        simp only [map_inv, Prod.fst_inv, Prod.snd_inv]
        exact ⟨by rw [h.1, inv_one], Subgroup.inv_mem H h.2⟩ }
  have hGM_le_GE : G_M ≤ G_E := by
    intro g hg
    rw [hmem_GE, hg.1, map_one, QuotientGroup.eq_one_iff]
    exact hg.2
  -- Key properties 4 & 5 on `G_E`:
  have hGE_inj2 : ∀ g ∈ G_E, (Φ g).2 = 1 → g = 1 := by
    intro g hg h2
    have h1 : ψ_cyc (Φ g).1 = 1 := by
      rw [← (hmem_GE g).mp hg, h2, QuotientGroup.mk_one]
    have hf1 : (Φ g).1 = 1 := ψ_cyc.injective (h1.trans (map_one ψ_cyc).symm)
    exact Φ.injective (Prod.ext (hf1.trans (by simp)) (h2.trans (by simp)))
  have hGE_cross : ∀ g ∈ G_E, (QuotientGroup.mk (Φ g).2 : (ZMod m)ˣ ⧸ H) = QuotientGroup.mk a →
      ∀ x : L, g (algebraMap L M' x) = algebraMap L M' (σ x) := by
    intro g hg ha_eq x
    have h1 : ψ_cyc (Φ g).1 = ψ_cyc σK := by
      rw [← (hmem_GE g).mp hg, ha_eq]
      exact hψ_σK.symm
    have hf1 : (Φ g).1 = σK := ψ_cyc.injective h1
    rw [galCrossingEquiv_fst_apply L σ hm hunr g x, hf1]
    rfl
  -- Bijections `G_M ≃ H` and `G_E ≃ (ZMod m)ˣ`.
  have hcard_GM : Nat.card G_M = (m - 1) / n := by
    have eGM : G_M ≃ H :=
      { toFun := fun g => ⟨(Φ g.1).2, g.2.2⟩
        invFun := fun u => ⟨Φ.symm (1, u.1), by simp [G_M, u.2]⟩
        left_inv := fun ⟨g, hg⟩ => Subtype.ext (Φ.injective (Prod.ext (by simp [hg.1]) (by simp)))
        right_inv := fun ⟨u, hu⟩ => Subtype.ext (by simp) }
    rw [Nat.card_congr eGM, hcard_H]
  -- Now set `E = fixedField G_E`, `M = fixedField G_M`.
  let E : IntermediateField K M' := IntermediateField.fixedField G_E
  let M : IntermediateField K M' := IntermediateField.fixedField G_M
  have hE_le_M : E ≤ M := IntermediateField.fixedField_antitone hGM_le_GE
  let _ : Algebra E M := (IntermediateField.inclusion hE_le_M).toAlgebra
  have : IsScalarTower E M M' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K E M' := inferInstance
  have : IsScalarTower K M M' := inferInstance
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  have : IsGalois L M' := IsCyclotomicExtension.isGalois {m} L M'
  have : Normal ℚ M' := normal_cyclotomicField_rat L hm
  have : Normal K M' := Normal.tower_top_of_normal ℚ K M'
  have : IsGalois K M' := ⟨⟩
  have : IsGalois E M' := IsGalois.tower_top_of_isGalois K E M'
  have : IsGalois M M' := IsGalois.tower_top_of_isGalois K M M'
  -- Notice `M' ≃ₐ[K] M'` is abelian (since `Φ` embeds it into `⟨σK⟩ × (ZMod m)ˣ`, both abelian)!
  have hcomm_G : ∀ g₁ g₂ : M' ≃ₐ[K] M', g₁ * g₂ = g₂ * g₁ := by
    intro g₁ g₂
    apply Φ.injective
    rw [map_mul, map_mul]
    refine Prod.ext ?_ (mul_comm _ _)
    obtain ⟨k₁, hk₁⟩ := hpow_nat (Φ g₁).1
    obtain ⟨k₂, hk₂⟩ := hpow_nat (Φ g₂).1
    rw [Prod.fst_mul, Prod.fst_mul, ← hk₁, ← hk₂, ← pow_add, ← pow_add, add_comm]
  have : G_M.Normal := ⟨fun g hg h => by
    have : h * g * h⁻¹ = g := by rw [hcomm_G h g, mul_assoc, mul_inv_cancel, mul_one]
    rwa [this]⟩
  have : Normal E M := by
    have : Normal K M := IsGalois.to_normal (F := K) (E := M)
    exact Normal.tower_top_of_normal K E M
  have : IsGalois E M := ⟨⟩
  have hmem_GM : ∀ g, g ∈ G_M ↔ (Φ g).1 = 1 ∧ (Φ g).2 ∈ H := fun _ => Iff.rfl
  -- Property 2: Every `P ∈ primesAboveNatAlg E m` has `Ideal.ramificationIdx P ℤ = n`.
  have hram_E : ∀ P ∈ primesAboveNatAlg E m, Ideal.ramificationIdx P ℤ = n :=
    crossing_ramification_E L σ hm hunr hn_pos hdvdn ψ_cyc G_E G_M hGM_le_GE hmem_GE hmem_GM hcard_GM
  -- Property 3: `galME : (M ≃ₐ[E] M) ≃* ((ZMod m)ˣ ⧸ H)` matching `g ↦ QuotientGroup.mk (Φ gK).2`.
  have hgalME : ∃ (galME : (M ≃ₐ[E] M) ≃* ((ZMod m)ˣ ⧸ H)),
      ∀ g : M' ≃ₐ[E] M',
        galME (g.restrictNormal M) = QuotientGroup.mk (Φ (g.restrictScalars K)).2 :=
    crossing_galME_equiv L σ hm hunr ψ_cyc G_E G_M hGM_le_GE hmem_GE hmem_GM inferInstance
  exact ⟨m, hm, hdvd2n, a, hunr, G_E, G_M, hGM_le_GE, hcard_q, hord_a, hgen_a,
    hram_E, ⟨inferInstance, inferInstance, hgalME⟩, hGE_inj2, hGE_cross⟩

end CyclotomicCrossing

end Part2

section Part3A
open scoped BigOperators Classical Real
open NumberField Ideal Filter Topology nonZeroDivisors

/- ### Part 3A: Log-Euler Product, Finite Euler Factors, Connectedness of Log, and Order-1 Case -/

section LogEuler

/-- Subsum inequality for nonnegative summable functions along an injective map. -/
lemma tsum_comp_le_tsum_of_inj {α β : Type*} {f : β → ℝ} (hf : Summable f)
    (hnn : ∀ b, 0 ≤ f b) {ι : α → β} (hι : Function.Injective ι) :
    ∑' a : α, f (ι a) ≤ ∑' b : β, f b := by
  let S : Set β := Set.range ι
  have hsplit : (∑' b : S, f b.1) + (∑' b : (Sᶜ : Set β), f b.1) = ∑' b : β, f b :=
    (hf.subtype S).tsum_add_tsum_compl (hf.subtype _)
  have hcompl : 0 ≤ ∑' b : (Sᶜ : Set β), f b.1 := tsum_nonneg fun b => hnn b.1
  let e : α ≃ S := Equiv.ofInjective ι hι
  have heq : ∑' a : α, f (ι a) = ∑' b : S, f b.1 := e.tsum_eq (fun b : S => f b.1)
  linarith

/-- Dyadic-block summability criterion: if `a : ℕ → ℝ` is nonnegative with linear partial-sum
bound `∑ k ∈ Icc 1 N, a k ≤ C * N`, then `∑ k, a k * k ^ (-s)` is summable for every `s > 1`. -/
lemma summable_mul_rpow_neg_of_sum_le {a : ℕ → ℝ} {C s : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hC : 0 ≤ C) (hs : 1 < s)
    (hbound : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, a k ≤ C * (N : ℝ)) :
    Summable (fun n : ℕ => a n * (n : ℝ) ^ (-s)) := by
  have hr_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - s) := by positivity
  have hr_lt : (2 : ℝ) ^ (1 - s) < 1 := by
    have hneg : 1 - s < 0 := by linarith
    calc (2 : ℝ) ^ (1 - s) < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hneg
      _ = 1 := Real.rpow_zero 2
  have hgeom : Summable (fun j : ℕ => (2 * C) * ((2 : ℝ) ^ (1 - s)) ^ j) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left (2 * C)
  -- Show every partial sum `∑ n ∈ Finset.range N` is bounded by `∑' j, (2 * C) * (2^(1-s))^j`.
  refine summable_of_sum_range_le (fun n => mul_nonneg (ha n) (by positivity))
    (c := ∑' j : ℕ, (2 * C) * ((2 : ℝ) ^ (1 - s)) ^ j) fun N => ?_
  -- Pick `J` with `N ≤ 2 ^ J`.
  have hN_le : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
  have hstep : ∀ j : ℕ, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), a n * (n : ℝ) ^ (-s) ≤
      (2 * C) * ((2 : ℝ) ^ (1 - s)) ^ j := by
    intro j
    have hle_each : ∀ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        a n * (n : ℝ) ^ (-s) ≤ a n * ((2 ^ j : ℕ) : ℝ) ^ (-s) := by
      intro n hn
      have hge : (2 ^ j : ℕ) ≤ n := (Finset.mem_Ico.mp hn).1
      have h2pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      refine mul_le_mul_of_nonneg_left ?_ (ha n)
      exact Real.rpow_le_rpow_of_nonpos h2pos (by exact_mod_cast hge) (by linarith)
    calc ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), a n * (n : ℝ) ^ (-s)
        ≤ ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), a n * ((2 ^ j : ℕ) : ℝ) ^ (-s) :=
          Finset.sum_le_sum hle_each
      _ = (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), a n) * ((2 ^ j : ℕ) : ℝ) ^ (-s) := by
          rw [← Finset.sum_mul]
      _ ≤ (∑ n ∈ Finset.Icc 1 (2 ^ (j + 1)), a n) * ((2 ^ j : ℕ) : ℝ) ^ (-s) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => ha n)
          rw [Finset.mem_Ico] at hn
          rw [Finset.mem_Icc]
          exact ⟨Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.two_pow_pos j) hn.1), hn.2.le⟩
      _ ≤ (C * ((2 ^ (j + 1) : ℕ) : ℝ)) * ((2 ^ j : ℕ) : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right (hbound (2 ^ (j + 1))) (by positivity)
      _ = (2 * C) * ((2 : ℝ) ^ (1 - s)) ^ j := by
          push_cast
          rw [pow_succ, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast ((2 : ℝ) ^ (1 - s)) j,
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
          have hmul : (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * -s) = (2 : ℝ) ^ ((1 - s) * (j : ℝ)) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
            congr 1; ring
          calc C * ((2 : ℝ) ^ (j : ℝ) * 2) * (2 : ℝ) ^ ((j : ℝ) * -s)
              = (2 * C) * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * -s)) := by ring
            _ = (2 * C) * (2 : ℝ) ^ ((1 - s) * (j : ℝ)) := by rw [hmul]
  have hsum_Ico : ∀ J : ℕ, ∑ n ∈ Finset.Ico 1 (2 ^ J), a n * (n : ℝ) ^ (-s) =
      ∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), a n * (n : ℝ) ^ (-s) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hle1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
      have hle2 : 2 ^ J ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ J)
      exact (Finset.sum_Ico_consecutive _ hle1 hle2).symm
  have hzero : a 0 * ((0 : ℕ) : ℝ) ^ (-s) = 0 := by
    simp [Real.zero_rpow (by linarith : -s ≠ 0)]
  have hrange_le : ∑ n ∈ Finset.range N, a n * (n : ℝ) ^ (-s) ≤
      ∑ n ∈ Finset.Ico 1 (2 ^ N), a n * (n : ℝ) ^ (-s) := by
    have hsub : Finset.range N ⊆ insert 0 (Finset.Ico 1 (2 ^ N)) := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨hpos, lt_of_lt_of_le (Finset.mem_range.mp hn) hN_le⟩)
    calc ∑ n ∈ Finset.range N, a n * (n : ℝ) ^ (-s)
        ≤ ∑ n ∈ insert 0 (Finset.Ico 1 (2 ^ N)), a n * (n : ℝ) ^ (-s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => mul_nonneg (ha n) (by positivity))
      _ = ∑ n ∈ Finset.Ico 1 (2 ^ N), a n * (n : ℝ) ^ (-s) := by
          rw [Finset.sum_insert (by simp), hzero, zero_add]
  calc ∑ n ∈ Finset.range N, a n * (n : ℝ) ^ (-s)
      ≤ ∑ j ∈ Finset.range N, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), a n * (n : ℝ) ^ (-s) := by
        rw [← hsum_Ico N]; exact hrange_le
    _ ≤ ∑ j ∈ Finset.range N, (2 * C) * ((2 : ℝ) ^ (1 - s)) ^ j :=
        Finset.sum_le_sum fun j _ => hstep j
    _ ≤ ∑' j : ℕ, (2 * C) * ((2 : ℝ) ^ (1 - s)) ^ j :=
        hgeom.sum_le_tsum (Finset.range N) (fun j _ => mul_nonneg (by linarith) (pow_nonneg hr_nonneg j))

/-- For any number field `K` and real `s > 1`, `∑_{I ≠ 0} (absNorm I : ℝ) ^ (-s)` is summable. -/
lemma summable_absNorm_rpow_neg (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable (fun I : (Ideal (𝓞 K))⁰ => (absNorm I.1 : ℝ) ^ (-s)) := by
  -- From Mathlib's `Ideal.tendsto_norm_le_div_atTop₀ K`, partial sums of ideal counts are `O(N)`.
  have htend := (Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := (htend.isBoundedUnder_le)
  rw [Filter.eventually_map, Filter.eventually_atTop] at hM
  obtain ⟨N₀, hN₀⟩ := hM
  let a : ℕ → ℝ := fun n => (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ)
  have hsum_card : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, a k =
      (Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ N} : ℝ) := by
    intro N
    simp only [a, ← Nat.cast_sum]
    congr 1
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 N = Finset.Ioc 0 N from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc N.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  let C : ℝ := max (max M 1) (∑ k ∈ Finset.Icc 1 N₀, a k)
  have hC : 0 ≤ C := le_trans (by norm_num) (le_trans (le_max_right M 1) (le_max_left _ _))
  have hbound : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, a k ≤ C * (N : ℝ) := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp
    · by_cases hle : N₀ ≤ N
      · have h1 := hN₀ N hle
        simp only [Function.comp_apply] at h1
        have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
        have h2 : (Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ N} : ℝ) ≤ M * (N : ℝ) := by
          have := (div_le_iff₀ hNposR).mp (by simpa [Nat.cast_le] using h1)
          exact this
        rw [hsum_card N]
        exact h2.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left M 1) (le_max_left _ _)) hNposR.le)
      · have hle' : N ≤ N₀ := by omega
        have h1 : ∑ k ∈ Finset.Icc 1 N, a k ≤ ∑ k ∈ Finset.Icc 1 N₀, a k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hle') (fun k _ _ => Nat.cast_nonneg _)
        have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
        calc ∑ k ∈ Finset.Icc 1 N, a k
            ≤ ∑ k ∈ Finset.Icc 1 N₀, a k := h1
          _ ≤ C := le_max_right _ _
          _ = C * 1 := (mul_one C).symm
          _ ≤ C * (N : ℝ) := mul_le_mul_of_nonneg_left hNge1 hC
  have hsum_nat : Summable (fun n : ℕ => a n * (n : ℝ) ^ (-s)) :=
    summable_mul_rpow_neg_of_sum_le (fun _ => Nat.cast_nonneg _) hC hs hbound
  -- Pull back along the finite-fiber map `I ↦ absNorm I.1`.
  let e : (Σ n : ℕ, {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n}) ≃ (Ideal (𝓞 K))⁰ :=
    Equiv.sigmaFiberEquiv (fun I : (Ideal (𝓞 K))⁰ => absNorm I.1)
  rw [← e.summable_iff]
  refine (summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr ⟨fun n => ?_, ?_⟩
  · have hfin : Finite {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n} := by
      have hfin0 : Set.Finite {I : Ideal (𝓞 K) | absNorm I = n} := Ideal.finite_setOfPred_absNorm_eq n
      have : Finite {I : Ideal (𝓞 K) // absNorm I = n} := hfin0.to_subtype
      exact Finite.of_injective (fun I : {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n} =>
        (⟨I.1.1, I.2⟩ : {I : Ideal (𝓞 K) // absNorm I = n})) (fun _ _ h =>
          Subtype.ext (Subtype.ext (congrArg (fun x : {I : Ideal (𝓞 K) // absNorm I = n} => x.1) h)))
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  · refine hsum_nat.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun n => ?_
    have hfin : Finite {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n} := by
      have hfin0 : Set.Finite {I : Ideal (𝓞 K) | absNorm I = n} := Ideal.finite_setOfPred_absNorm_eq n
      have : Finite {I : Ideal (𝓞 K) // absNorm I = n} := hfin0.to_subtype
      exact Finite.of_injective (fun I : {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n} =>
        (⟨I.1.1, I.2⟩ : {I : Ideal (𝓞 K) // absNorm I = n})) (fun _ _ h =>
          Subtype.ext (Subtype.ext (congrArg (fun x : {I : Ideal (𝓞 K) // absNorm I = n} => x.1) h)))
    cases nonempty_fintype {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n}
    rw [tsum_fintype]
    have heq : ∀ I : {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n}, (absNorm (e ⟨n, I⟩).1 : ℝ) ^ (-s) = (n : ℝ) ^ (-s) :=
      fun I => by change (absNorm I.1.1 : ℝ) ^ (-s) = (n : ℝ) ^ (-s); rw [I.2]
    simp_rw [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hcard_le : Fintype.card {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n} ≤
        Nat.card {I : Ideal (𝓞 K) // absNorm I = n} := by
      have hfin0 : Finite {I : Ideal (𝓞 K) // absNorm I = n} :=
        (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective
        (fun I : {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n} => (⟨I.1.1, I.2⟩ : {I : Ideal (𝓞 K) // absNorm I = n}))
        (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : {I : Ideal (𝓞 K) // absNorm I = n} => x.1) h)))
    change (Fintype.card {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n} : ℝ) ≤
      (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ)
    exact_mod_cast hcard_le

/-- Every nonzero prime ideal `P` of `𝓞 K` has `2 ≤ absNorm P`. -/
lemma two_le_absNorm_of_isPrime {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hPp : P.IsPrime) (hP0 : P ≠ ⊥) : 2 ≤ absNorm P := by
  have : P.IsMaximal := hPp.isMaximal hP0
  let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 K ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hP0)
  cases nonempty_fintype (𝓞 K ⧸ P)
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

/-- Every nonzero prime ideal `P` of `𝓞 K` has `absNorm P = p ^ r` for a prime `p` and `1 ≤ r`,
with `(p : 𝓞 K) ∈ P`. -/
lemma exists_prime_pow_absNorm {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hPp : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ (p r : ℕ), p.Prime ∧ 1 ≤ r ∧ absNorm P = p ^ r ∧ (p : 𝓞 K) ∈ P := by
  have : P.IsMaximal := hPp.isMaximal hP0
  let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 K ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hP0)
  cases nonempty_fintype (𝓞 K ⧸ P)
  obtain ⟨p, hp⟩ := CharP.exists (𝓞 K ⧸ P)
  have hp_prime : p.Prime := by
    rcases CharP.char_is_prime_or_zero (𝓞 K ⧸ P) p with hp' | hp0
    · exact hp'
    · exfalso
      have : CharP (𝓞 K ⧸ P) 0 := hp0 ▸ hp
      have : CharZero (𝓞 K ⧸ P) := CharP.charP_to_charZero (𝓞 K ⧸ P)
      exact not_finite (𝓞 K ⧸ P)
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨r, _, hcard⟩ := FiniteField.card (𝓞 K ⧸ P) p
  have hpP : (p : 𝓞 K) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) p p).mpr (dvd_refl p)
  have habs : absNorm P = p ^ (r : ℕ) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
  exact ⟨p, r, hp_prime, r.pos, habs, hpP⟩

/-- The number of nonzero prime ideals of `𝓞 K` containing a prime `p` is at most `[K : ℚ]`. -/
lemma card_primes_above_prime_le_finrank (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset).card ≤
      Module.finrank ℚ K := by
  let S := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset
  have hbot : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    intro h; rw [Ideal.span_singleton_eq_bot] at h; exact hp.ne_zero (Nat.cast_eq_zero.mp h)
  have hmem : ∀ P ∈ S, P.IsPrime ∧ P ≠ ⊥ ∧ P ∣ Ideal.span {(p : 𝓞 K)} := by
    intro P hP
    rw [Multiset.mem_toFinset] at hP
    have hprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    refine ⟨Ideal.isPrime_of_prime hprime, ?_, UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP⟩
    rw [← Ideal.zero_eq_bot]; exact hprime.ne_zero
  have hcop : (S : Set (Ideal (𝓞 K))).Pairwise (Function.onFun IsCoprime (fun P : Ideal (𝓞 K) => P)) := by
    intro P hP Q hQ hne
    have hP' := hmem P hP
    have hQ' := hmem Q hQ
    exact Ideal.isCoprime_iff_sup_eq.mpr ((hP'.1.isMaximal hP'.2.1).coprime_of_ne (hQ'.1.isMaximal hQ'.2.1) hne)
  have hprod_dvd : (∏ P ∈ S, P) ∣ Ideal.span {(p : 𝓞 K)} := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := fun P => P) hcop, Ideal.dvd_iff_le]
    exact le_iInf fun P => le_iInf fun hP => Ideal.le_of_dvd (hmem P hP).2.2
  have hnorm_dvd : (∏ P ∈ S, absNorm P) ∣ absNorm (Ideal.span {(p : 𝓞 K)}) := by
    rw [← map_prod]; exact map_dvd absNorm hprod_dvd
  have hnorm_p : absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ Module.finrank ℚ K := by
    rw [Ideal.absNorm_span_singleton]
    have hp_alg : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
    rw [hp_alg, Algebra.norm_algebraMap]
    have hfin : Module.finrank ℤ (𝓞 K) = Module.finrank ℚ K :=
      NumberField.RingOfIntegers.rank K
    rw [hfin, ← Int.natCast_pow, Int.natAbs_natCast]
  have hge_p : ∀ P ∈ S, p ≤ absNorm P := by
    intro P hP
    have hP' := hmem P hP
    have hPdvd_p : absNorm P ∣ p ^ Module.finrank ℚ K := by
      rw [← hnorm_p]; exact map_dvd absNorm hP'.2.2
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hPdvd_p
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hge2 := two_le_absNorm_of_isPrime hP'.1 hP'.2.1
      rw [hk, hk0, pow_zero] at hge2; omega
    rw [hk]
    exact Nat.le_self_pow (by omega) p
  have hpow_le : p ^ S.card ≤ p ^ Module.finrank ℚ K := by
    calc p ^ S.card = ∏ _P ∈ S, p := by simp
      _ ≤ ∏ P ∈ S, absNorm P := Finset.prod_le_prod' hge_p
      _ ≤ absNorm (Ideal.span {(p : 𝓞 K)}) :=
          Nat.le_of_dvd (by rw [hnorm_p]; exact pow_pos hp.pos _) hnorm_dvd
      _ = p ^ Module.finrank ℚ K := hnorm_p
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le

/-- Nonzero prime ideals of `𝓞 K` with norm coprime to `m`. -/
abbrev PrimeCop (K : Type*) [Field K] [NumberField K] (m : ℕ) :=
  {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥ ∧ Nat.Coprime (absNorm P) m}

/-- Nonzero ideals of `𝓞 K` with norm coprime to `m`. -/
abbrev IdealCop (K : Type*) [Field K] [NumberField K] (m : ℕ) :=
  {I : (Ideal (𝓞 K))⁰ // Nat.Coprime (absNorm I.1) m}

/-- Degree-1 primes of `𝓞 K` coprime to `m` (characterized simply by `(absNorm P).Prime`). -/
abbrev PrimeDeg1 (K : Type*) [Field K] [NumberField K] (m : ℕ) :=
  {P : PrimeCop K m // (absNorm P.1).Prime}

/-- Convert a `PrimeCop` to a nonzero ideal `(Ideal (𝓞 K))⁰`. -/
def primeCopToIdeal {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (P : PrimeCop K m) : (Ideal (𝓞 K))⁰ :=
  ⟨P.1, mem_nonZeroDivisors_of_ne_zero (by rw [Ideal.zero_eq_bot]; exact P.2.2.1)⟩

/-- Convert `(P, k)` to the nonzero prime-power ideal `P ^ (k + 1)`. -/
def primePowIdeal {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (P : PrimeCop K m) (k : ℕ) : (Ideal (𝓞 K))⁰ :=
  ⟨P.1 ^ (k + 1), mem_nonZeroDivisors_of_ne_zero (by
    rw [Ideal.zero_eq_bot]; exact pow_ne_zero _ P.2.2.1)⟩

lemma primePowIdeal_injective {K : Type*} [Field K] [NumberField K] {m : ℕ} :
    Function.Injective (fun Pk : PrimeCop K m × ℕ => primePowIdeal Pk.1 Pk.2) := by
  rintro ⟨P₁, k₁⟩ ⟨P₂, k₂⟩ h
  have hI : P₁.1 ^ (k₁ + 1) = P₂.1 ^ (k₂ + 1) := congrArg Subtype.val h
  have hP1_dvd : P₁.1 ∣ P₂.1 ^ (k₂ + 1) := by
    rw [← hI]; exact dvd_pow_self P₁.1 (Nat.succ_ne_zero k₁)
  have hP1_prime : Prime P₁.1 := Ideal.prime_of_isPrime P₁.2.2.1 P₁.2.1
  have hP1_dvd_P2 : P₁.1 ∣ P₂.1 := hP1_prime.dvd_of_dvd_pow hP1_dvd
  have hP2_max : P₂.1.IsMaximal := P₂.2.1.isMaximal P₂.2.2.1
  have hP1_eq : P₁.1 = P₂.1 := by
    have hle : P₂.1 ≤ P₁.1 := Ideal.le_of_dvd hP1_dvd_P2
    exact (hP2_max.eq_of_le P₁.2.1.ne_top hle).symm
  have hP_eq : P₁ = P₂ := Subtype.ext hP1_eq
  subst hP_eq
  have hnorm : absNorm P₁.1 ^ (k₁ + 1) = absNorm P₁.1 ^ (k₂ + 1) := by
    rw [← map_pow, ← map_pow, hI]
  have hgt1 : 1 < absNorm P₁.1 := lt_of_lt_of_le one_lt_two (two_le_absNorm_of_isPrime P₁.2.1 P₁.2.2.1)
  have hk : k₁ + 1 = k₂ + 1 := Nat.pow_right_injective hgt1 hnorm
  exact Prod.ext rfl (Nat.succ.inj hk)

/-- The individual `(P, k)` term in the formal log-Euler series `∑_P ∑_{k ≥ 0} f(P^{k+1}) / ((k+1) N(P)^{(k+1)s})`. -/
noncomputable def logEulerTerm (K : Type*) [Field K] [NumberField K] (m : ℕ)
    (f : (Ideal (𝓞 K))⁰ → ℂ) (s : ℝ) (Pk : PrimeCop K m × ℕ) : ℂ :=
  f (primePowIdeal Pk.1 Pk.2) *
    (((((Pk.2 + 1 : ℕ) : ℝ)⁻¹ * (absNorm Pk.1.1 : ℝ) ^ (-(((Pk.2 + 1 : ℕ) : ℝ) * s))) : ℝ) : ℂ)

/-- The formal log-Euler series `z_f(s) = ∑'_{P ∤ m, k ≥ 0} f(P^{k+1}) / ((k+1) N(P)^{(k+1)s})`. -/
noncomputable def logEuler (K : Type*) [Field K] [NumberField K] (m : ℕ)
    (f : (Ideal (𝓞 K))⁰ → ℂ) (s : ℝ) : ℂ :=
  ∑' Pk : PrimeCop K m × ℕ, logEulerTerm K m f s Pk

lemma norm_logEulerTerm_le (K : Type*) [Field K] [NumberField K] (m : ℕ)
    {f : (Ideal (𝓞 K))⁰ → ℂ} (hfnorm : ∀ I, ‖f I‖ ≤ 1) (s : ℝ) (Pk : PrimeCop K m × ℕ) :
    ‖logEulerTerm K m f s Pk‖ ≤ (absNorm (primePowIdeal Pk.1 Pk.2).1 : ℝ) ^ (-s) := by
  rw [logEulerTerm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpow : (absNorm (primePowIdeal Pk.1 Pk.2).1 : ℝ) ^ (-s) =
      (absNorm Pk.1.1 : ℝ) ^ (-(((Pk.2 + 1 : ℕ) : ℝ) * s)) := by
    simp only [primePowIdeal, map_pow, Nat.cast_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring
  rw [hpow]
  have hinv : (((Pk.2 + 1 : ℕ) : ℝ)⁻¹) ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos Pk.2)
  calc ‖f (primePowIdeal Pk.1 Pk.2)‖ *
        (((Pk.2 + 1 : ℕ) : ℝ)⁻¹ * (absNorm Pk.1.1 : ℝ) ^ (-(((Pk.2 + 1 : ℕ) : ℝ) * s)))
      ≤ 1 * (1 * (absNorm Pk.1.1 : ℝ) ^ (-(((Pk.2 + 1 : ℕ) : ℝ) * s))) := by
        refine mul_le_mul (hfnorm _) (mul_le_mul_of_nonneg_right hinv (by positivity))
          (by positivity) zero_le_one
    _ = (absNorm Pk.1.1 : ℝ) ^ (-(((Pk.2 + 1 : ℕ) : ℝ) * s)) := by ring

lemma summable_norm_logEulerTerm (K : Type*) [Field K] [NumberField K] (m : ℕ)
    {f : (Ideal (𝓞 K))⁰ → ℂ} (hfnorm : ∀ I, ‖f I‖ ≤ 1) {s : ℝ} (hs : 1 < s) :
    Summable (fun Pk : PrimeCop K m × ℕ => ‖logEulerTerm K m f s Pk‖) := by
  have hsum : Summable (fun Pk : PrimeCop K m × ℕ => (absNorm (primePowIdeal Pk.1 Pk.2).1 : ℝ) ^ (-s)) :=
    (summable_absNorm_rpow_neg K hs).comp_injective primePowIdeal_injective
  exact hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_logEulerTerm_le K m hfnorm s)

lemma continuousOn_logEuler (K : Type*) [Field K] [NumberField K] (m : ℕ)
    {f : (Ideal (𝓞 K))⁰ → ℂ} (hfnorm : ∀ I, ‖f I‖ ≤ 1) :
    ContinuousOn (logEuler K m f) (Set.Ioi 1) := by
  intro s₀ hs₀
  have hhalf : 1 < (1 + s₀) / 2 := by linarith [Set.mem_Ioi.mp hs₀]
  have hle_s₀ : (1 + s₀) / 2 < s₀ := by linarith [Set.mem_Ioi.mp hs₀]
  have hcont_Ici : ContinuousOn (logEuler K m f) (Set.Ici ((1 + s₀) / 2)) := by
    refine continuousOn_tsum
      (u := fun Pk : PrimeCop K m × ℕ => (absNorm (primePowIdeal Pk.1 Pk.2).1 : ℝ) ^ (-((1 + s₀) / 2)))
      ?_ ((summable_absNorm_rpow_neg K hhalf).comp_injective primePowIdeal_injective) ?_
    · intro Pk
      refine ContinuousOn.mul continuousOn_const ?_
      refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
      refine ContinuousOn.mul continuousOn_const ?_
      have hpos : (0 : ℝ) < (absNorm Pk.1.1 : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (two_le_absNorm_of_isPrime Pk.1.2.1 Pk.1.2.2.1)
      have hfun : Continuous (fun s : ℝ => (absNorm Pk.1.1 : ℝ) ^ (-(((Pk.2 + 1 : ℕ) : ℝ) * s))) :=
        Continuous.rpow continuous_const (continuous_const.mul continuous_id).neg (fun _ => Or.inl hpos.ne')
      exact hfun.continuousOn
    · intro Pk s hs
      refine (norm_logEulerTerm_le K m hfnorm s Pk).trans ?_
      have hge1 : (1 : ℝ) ≤ (absNorm (primePowIdeal Pk.1 Pk.2).1 : ℝ) := by
        have hpos : 0 < absNorm (primePowIdeal Pk.1 Pk.2).1 := by
          simp only [primePowIdeal, map_pow]
          exact pow_pos (lt_of_lt_of_le (by norm_num : 0 < 2) (two_le_absNorm_of_isPrime Pk.1.2.1 Pk.1.2.2.1)) _
        exact_mod_cast hpos
      exact Real.rpow_le_rpow_of_exponent_le hge1 (neg_le_neg (Set.mem_Ici.mp hs))
  have hmem : Set.Ici ((1 + s₀) / 2) ∈ 𝓝 s₀ :=
    Filter.mem_of_superset (Ioi_mem_nhds hle_s₀) Set.Ioi_subset_Ici_self
  exact (hcont_Ici.continuousAt hmem).continuousWithinAt

/-- Norm-summability of `e ↦ ‖∏ a : S, w a ^ e a‖` when `∀ a ∈ S, ‖w a‖ < 1`. -/
lemma summable_prod_pow_norm {α : Type*} (S : Finset α) (w : α → ℂ)
    (hw : ∀ a ∈ S, ‖w a‖ < 1) :
    Summable (fun e : S → ℕ => ‖∏ a : S, w a.1 ^ e a‖) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  | @insert b T hb ihT =>
    let eqv : (ℕ × (T → ℕ)) ≃ (↥(insert b T) → ℕ) :=
      { toFun := fun p x => if h : x.1 = b then p.1 else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        invFun := fun f => (f ⟨b, Finset.mem_insert_self b T⟩, fun t => f ⟨t.1, Finset.mem_insert_of_mem t.2⟩)
        left_inv := fun ⟨k, g⟩ => Prod.ext (dif_pos rfl) (funext fun ⟨t, ht⟩ =>
          dif_neg (show t ≠ b from fun h => hb (h ▸ ht)))
        right_inv := fun f => funext fun ⟨x, hx⟩ => by
          dsimp only; split_ifs with h
          · subst h; rfl
          · rfl }
    let eIdx : Option T ≃ ↥(insert b T) :=
      { toFun := fun o => match o with
          | none => ⟨b, Finset.mem_insert_self b T⟩
          | some t => ⟨t.1, Finset.mem_insert_of_mem t.2⟩
        invFun := fun x => if h : x.1 = b then none else some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        left_inv := fun o => by
          cases o with
          | none => exact dif_pos rfl
          | some t =>
            have hne : t.1 ≠ b := fun h => hb (h ▸ t.2)
            exact dif_neg hne
        right_inv := fun ⟨x, hx⟩ => by
          dsimp only; split_ifs with h
          · subst h; rfl
          · rfl }
    rw [← eqv.summable_iff]
    have hsum_b : Summable (fun k : ℕ => ‖w b‖ ^ k) :=
      summable_geometric_of_lt_one (norm_nonneg _) (hw b (Finset.mem_insert_self b T))
    have hsum_T := ihT (fun c hc => hw c (Finset.mem_insert_of_mem hc))
    have hmul := hsum_b.mul_of_nonneg hsum_T (fun _ => by positivity) (fun _ => norm_nonneg _)
    refine hmul.congr fun ⟨k, g⟩ => ?_
    dsimp only [Function.comp_apply, eqv, Equiv.coe_fn_mk]
    rw [← norm_pow, ← norm_mul]
    congr 1
    symm
    rw [← Fintype.prod_equiv eIdx _ _ (fun _ => rfl), Fintype.prod_option]
    dsimp only [eIdx, Equiv.coe_fn_mk]
    rw [dif_pos rfl]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    have hne : t.1 ≠ b := fun h => hb (h ▸ t.2)
    rw [dif_neg hne]

/-- Iterated product of geometric `tsum`s over a `Finset`:
`∏ P ∈ S, ∑' e : ℕ, w P ^ e = ∑' (e : S → ℕ), ∏ P : S, w P.1 ^ e P`. -/
lemma prod_tsum_pow_eq_tsum_pi {α : Type*} (S : Finset α) (w : α → ℂ)
    (hw : ∀ a ∈ S, ‖w a‖ < 1) :
    ∏ a ∈ S, (∑' e : ℕ, w a ^ e) = ∑' (e : S → ℕ), ∏ a : S, w a.1 ^ e a := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have : Unique ((∅ : Finset α) → ℕ) := ⟨⟨fun x => absurd x.2 (Finset.notMem_empty _)⟩,
      fun f => funext fun x => absurd x.2 (Finset.notMem_empty _)⟩
    rw [tsum_fintype, Fintype.sum_unique]
    simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, ih (fun b hb => hw b (Finset.mem_insert_of_mem hb))]
    have hsum_a : Summable (fun e : ℕ => ‖w a ^ e‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hw a (Finset.mem_insert_self a S))
    have hsum_S : Summable (fun e : S → ℕ => ‖∏ b : S, w b.1 ^ e b‖) :=
      summable_prod_pow_norm S w (fun b hb => hw b (Finset.mem_insert_of_mem hb))
    rw [tsum_mul_tsum_of_summable_norm hsum_a hsum_S]
    let eqv : (ℕ × (S → ℕ)) ≃ (↥(insert a S) → ℕ) :=
      { toFun := fun p x => if h : x.1 = a then p.1 else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        invFun := fun f => (f ⟨a, Finset.mem_insert_self a S⟩, fun s => f ⟨s.1, Finset.mem_insert_of_mem s.2⟩)
        left_inv := fun ⟨k, g⟩ => Prod.ext (dif_pos rfl) (funext fun ⟨s, hs⟩ =>
          dif_neg (show s ≠ a from fun h => ha (h ▸ hs)))
        right_inv := fun f => funext fun ⟨x, hx⟩ => by
          dsimp only; split_ifs with h
          · subst h; rfl
          · rfl }
    let eIdx : Option S ≃ ↥(insert a S) :=
      { toFun := fun o => match o with
          | none => ⟨a, Finset.mem_insert_self a S⟩
          | some s => ⟨s.1, Finset.mem_insert_of_mem s.2⟩
        invFun := fun x => if h : x.1 = a then none else some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        left_inv := fun o => by
          cases o with
          | none => exact dif_pos rfl
          | some s =>
            have hne : s.1 ≠ a := fun h => ha (h ▸ s.2)
            exact dif_neg hne
        right_inv := fun ⟨x, hx⟩ => by
          dsimp only; split_ifs with h
          · subst h; rfl
          · rfl }
    rw [← eqv.tsum_eq]
    refine tsum_congr fun ⟨k, g⟩ => ?_
    dsimp only [eqv, Equiv.coe_fn_mk]
    symm
    rw [← Fintype.prod_equiv eIdx _ _ (fun _ => rfl), Fintype.prod_option]
    dsimp only [eIdx, Equiv.coe_fn_mk]
    rw [dif_pos rfl]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    have hne : s.1 ≠ a := fun h => ha (h ▸ s.2)
    rw [dif_neg hne]

/-- **Universal Log-Euler Product**: for any bounded completely multiplicative `f : (Ideal (𝓞 K))⁰ → ℂ`,
`Complex.exp (logEuler K m f s) = ∑' I : IdealCop K m, f I.1 * (absNorm I.1.1 : ℝ) ^ (-s)` for all `s > 1`. -/
theorem exp_logEuler_eq_tsum (K : Type*) [Field K] [NumberField K] (m : ℕ)
    {f : (Ideal (𝓞 K))⁰ → ℂ} (hf1 : f 1 = 1) (hfmul : ∀ I J, f (I * J) = f I * f J)
    (hfnorm : ∀ I, ‖f I‖ ≤ 1) {s : ℝ} (hs : 1 < s) :
    Complex.exp (logEuler K m f s) =
      ∑' I : IdealCop K m, f I.1 * (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
  have hs_pos : 0 < s := by linarith
  have hsum_term : Summable (fun Pk : PrimeCop K m × ℕ => logEulerTerm K m f s Pk) :=
    (summable_norm_logEulerTerm K m hfnorm hs).of_norm
  have hsum_ideal_norm : Summable (fun I : IdealCop K m => ‖f I.1 * (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)‖) := by
    have h0 : Summable (fun I : IdealCop K m => (absNorm I.1.1 : ℝ) ^ (-s)) :=
      (summable_absNorm_rpow_neg K hs).comp_injective Subtype.val_injective
    refine h0.of_nonneg_of_le (fun _ => norm_nonneg _) fun I => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (hfnorm I.1)
  have hsum_ideal : Summable (fun I : IdealCop K m => f I.1 * (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) :=
    hsum_ideal_norm.of_norm
  -- For each `N : ℕ`, consider the finite set `S N` of coprime primes with norm `≤ N`.
  have hfin_SN : ∀ N : ℕ, Set.Finite {P : PrimeCop K m | absNorm P.1 ≤ N} := by
    intro N
    have hfin0 : Set.Finite {I : Ideal (𝓞 K) | absNorm I ≤ N} := by
      have hU : {I : Ideal (𝓞 K) | absNorm I ≤ N} = ⋃ k ∈ Finset.range (N + 1), {I : Ideal (𝓞 K) | absNorm I = k} := by
        ext I; simp
      rw [hU]
      exact Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => Ideal.finite_setOfPred_absNorm_eq k
    exact hfin0.preimage Subtype.val_injective.injOn
  let S : ℕ → Finset (PrimeCop K m) := fun N => (hfin_SN N).toFinset
  have hmem_S : ∀ N (P : PrimeCop K m), P ∈ S N ↔ absNorm P.1 ≤ N := fun N P => by
    simp [S]
  let w : PrimeCop K m → ℂ := fun P => f (primeCopToIdeal P) * (((absNorm P.1 : ℝ) ^ (-s) : ℝ) : ℂ)
  have hw_lt : ∀ P : PrimeCop K m, ‖w P‖ < 1 := by
    intro P
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hge2 : (2 : ℝ) ≤ (absNorm P.1 : ℝ) := by
      exact_mod_cast two_le_absNorm_of_isPrime P.2.1 P.2.2.1
    calc ‖f (primeCopToIdeal P)‖ * (absNorm P.1 : ℝ) ^ (-s)
        ≤ 1 * (absNorm P.1 : ℝ) ^ (-s) := mul_le_mul_of_nonneg_right (hfnorm _) (by positivity)
      _ = (absNorm P.1 : ℝ) ^ (-s) := one_mul _
      _ ≤ (2 : ℝ) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by norm_num) hge2 (by linarith)
      _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 2
  have hfmul_pow : ∀ (P : PrimeCop K m) (e : ℕ), f (primeCopToIdeal P ^ e) = f (primeCopToIdeal P) ^ e := by
    intro P e
    induction e with
    | zero => simp [hf1]
    | succ e ih => rw [pow_succ, pow_succ, hfmul, ih]
  -- Local Euler factor identity for each prime `P`:
  have hlocal : ∀ P : PrimeCop K m,
      Complex.exp (∑' k : ℕ, logEulerTerm K m f s (P, k)) = ∑' e : ℕ, w P ^ e := by
    intro P
    have hterm_eq : ∀ k : ℕ, logEulerTerm K m f s (P, k) = w P ^ (k + 1) / ((k + 1 : ℕ) : ℂ) := by
      intro k
      simp only [logEulerTerm, w, mul_pow]
      have hpow_I : primePowIdeal P k = primeCopToIdeal P ^ (k + 1) := by
        apply Subtype.ext; rfl
      rw [hpow_I, hfmul_pow P (k + 1)]
      have hrpow : ((((absNorm P.1 : ℝ) ^ (-s) : ℝ) : ℂ) ^ (k + 1)) =
          (((absNorm P.1 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * s)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 2; ring
      rw [hrpow, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
      ring
    simp_rw [hterm_eq]
    have hlog := (Complex.hasSum_taylorSeries_neg_log' (hw_lt P)).tsum_eq
    have hlog' : ∑' k : ℕ, w P ^ (k + 1) / ((k + 1 : ℕ) : ℂ) = -Complex.log (1 - w P) := by
      simpa [Nat.cast_add, Nat.cast_one] using hlog
    rw [hlog', Complex.exp_neg]
    have hne : 1 - w P ≠ 0 := by
      intro h0
      have hw1 : w P = 1 := (sub_eq_zero.mp h0).symm
      have := hw_lt P
      rw [hw1, norm_one] at this
      exact lt_irrefl 1 this
    rw [Complex.exp_log hne, (hasSum_geometric_of_norm_lt_one (hw_lt P)).tsum_eq]
  -- Finite Euler product at cutoff `N`:
  -- `Supported N` is the set of coprime ideals whose prime factors all lie in `S N`.
  let Supported : ℕ → Set (IdealCop K m) := fun N =>
    {I | ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I.1.1, absNorm P ≤ N}
  have hfin_prod : ∀ N : ℕ,
      Complex.exp (∑ P ∈ S N, ∑' k : ℕ, logEulerTerm K m f s (P, k)) =
        ∑' I : Supported N, f I.1.1 * (((absNorm I.1.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
    intro N
    rw [Complex.exp_sum]
    simp_rw [hlocal]
    rw [prod_tsum_pow_eq_tsum_pi (S N) w (fun P _ => hw_lt P)]
    -- Build the unique-factorization equivalence `(S N → ℕ) ≃ Supported N`.
    let toId : (S N → ℕ) → IdealCop K m := fun e =>
      ⟨∏ P : S N, primeCopToIdeal P.1 ^ e P, by
        have hval : (∏ P : S N, primeCopToIdeal P.1 ^ e P).1 = ∏ P : S N, P.1.1 ^ e P := by
          rw [Submonoid.coe_finsetProd]
          refine Finset.prod_congr rfl fun P _ => rfl
        rw [hval, map_prod]
        refine Nat.Coprime.prod_left fun P _ => ?_
        rw [map_pow]
        exact P.1.2.2.2.pow_left _⟩
    have htoId_mem : ∀ e : S N → ℕ, toId e ∈ Supported N := by
      intro e Q hQ
      have hQprime : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
      have hQdvd : Q ∣ ∏ P : S N, P.1.1 ^ e P := by
        have h1 := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ
        have hval : (toId e).1.1 = ∏ P : S N, P.1.1 ^ e P := by
          change (∏ P : S N, primeCopToIdeal P.1 ^ e P).1 = _
          rw [Submonoid.coe_finsetProd]; rfl
        rwa [← hval]
      obtain ⟨P, _, hQP⟩ := (hQprime.dvd_finsetProd_iff _).mp hQdvd
      have hQP1 : Q ∣ P.1.1 := hQprime.dvd_of_dvd_pow hQP
      have hPmax : P.1.1.IsMaximal := P.1.2.1.isMaximal P.1.2.2.1
      have hQp : Q.IsPrime := Ideal.isPrime_of_prime hQprime
      have hQeq : Q = P.1.1 := (hPmax.eq_of_le hQp.ne_top (Ideal.le_of_dvd hQP1)).symm
      rw [hQeq]
      exact (hmem_S N P.1).mp P.2
    let eqv : (S N → ℕ) ≃ Supported N :=
      { toFun := fun e => ⟨toId e, htoId_mem e⟩
        invFun := fun I P => Multiset.count P.1.1 (UniqueFactorizationMonoid.normalizedFactors I.1.1.1)
        left_inv := fun e => by
          funext P
          change Multiset.count P.1.1 (UniqueFactorizationMonoid.normalizedFactors (toId e).1.1) = e P
          have hval : (toId e).1.1 = ∏ Q : S N, Q.1.1 ^ e Q := by
            change (∏ Q : S N, primeCopToIdeal Q.1 ^ e Q).1 = _
            rw [Submonoid.coe_finsetProd]; rfl
          rw [hval]
          have hnf_prod : ∀ T : Finset (S N),
              Multiset.count P.1.1 (UniqueFactorizationMonoid.normalizedFactors (∏ Q ∈ T, Q.1.1 ^ e Q)) =
                if P ∈ T then e P else 0 := by
            intro T
            induction T using Finset.induction_on with
            | empty =>
              rw [Finset.prod_empty, UniqueFactorizationMonoid.normalizedFactors_one]
              simp
            | @insert Q T hQT ihT =>
              rw [Finset.prod_insert hQT]
              have hQ0 : Q.1.1 ^ e Q ≠ 0 := by
                rw [Ideal.zero_eq_bot]; exact pow_ne_zero _ Q.1.2.2.1
              have hT0 : (∏ R ∈ T, R.1.1 ^ e R) ≠ 0 := by
                rw [Ideal.zero_eq_bot]
                exact Finset.prod_ne_zero_iff.mpr fun R _ => pow_ne_zero _ R.1.2.2.1
              have hnf := UniqueFactorizationMonoid.normalizedFactors_mul hQ0 hT0
              have hQprime : Prime Q.1.1 := Ideal.prime_of_isPrime Q.1.2.2.1 Q.1.2.1
              have hnf_Q : UniqueFactorizationMonoid.normalizedFactors Q.1.1 = {Q.1.1} := by
                have h1 := UniqueFactorizationMonoid.normalizedFactors_irreducible hQprime.irreducible
                have hnorm : normalize Q.1.1 = Q.1.1 := by
                  rcases normalize_associated Q.1.1 with ⟨u, hu⟩
                  have hu1 : (u : Ideal (𝓞 K)) = 1 :=
                    (Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm
                  rw [hu1, mul_one] at hu; exact hu
                rwa [hnorm] at h1
              rw [hnf, Multiset.count_add, UniqueFactorizationMonoid.normalizedFactors_pow,
                hnf_Q, Multiset.count_nsmul, Multiset.count_singleton, ihT]
              by_cases hPQ : P = Q
              · subst hPQ; simp [hQT]
              · have hne : Q.1.1 ≠ P.1.1 := fun h => hPQ (Subtype.ext (Subtype.ext h.symm))
                simp [hPQ, hne.symm]
          simpa using hnf_prod Finset.univ
        right_inv := fun ⟨I, hI⟩ => by
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
          change (∏ P : S N, primeCopToIdeal P.1 ^
            Multiset.count P.1.1 (UniqueFactorizationMonoid.normalizedFactors I.1.1)).1 = I.1.1
          rw [Submonoid.coe_finsetProd]
          have hI0 : I.1.1 ≠ ⊥ := nonZeroDivisors.ne_zero I.1.2
          have hprod := Ideal.prod_normalizedFactors_eq_self hI0
          conv_rhs => rw [← hprod, Finset.prod_multiset_count]
          -- Show every prime in `(normalizedFactors I.1.1).toFinset` belongs to `S N`, and others have count 0.
          have hsub : (UniqueFactorizationMonoid.normalizedFactors I.1.1).toFinset ⊆
              (S N).map ⟨Subtype.val, Subtype.val_injective⟩ := by
            intro P hP
            rw [Multiset.mem_toFinset] at hP
            have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
            have hPp : P.IsPrime := Ideal.isPrime_of_prime hPprime
            have hP0 : P ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact hPprime.ne_zero
            have hPdvd : P ∣ I.1.1 := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
            have hPcop : Nat.Coprime (absNorm P) m :=
              Nat.Coprime.coprime_dvd_left (map_dvd absNorm hPdvd) I.2
            have hPle : absNorm P ≤ N := hI P hP
            refine Finset.mem_map.mpr ⟨⟨P, hPp, hP0, hPcop⟩, (hmem_S N _).mpr hPle, rfl⟩
          have hcoe_pow : ∀ P : S N, (primeCopToIdeal P.1 ^
              Multiset.count P.1.1 (UniqueFactorizationMonoid.normalizedFactors I.1.1)).1 =
              P.1.1 ^ Multiset.count P.1.1 (UniqueFactorizationMonoid.normalizedFactors I.1.1) := fun _ => rfl
          simp_rw [hcoe_pow]
          rw [Finset.prod_coe_sort (S N) (fun P => P.1 ^ Multiset.count P.1 (UniqueFactorizationMonoid.normalizedFactors I.1.1))]
          have hpm := Finset.prod_map (S N) (⟨Subtype.val, Subtype.val_injective⟩ : PrimeCop K m ↪ Ideal (𝓞 K))
            (fun P => P ^ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I.1.1))
          dsimp only [Function.Embedding.coeFn_mk] at hpm
          rw [← hpm]
          symm
          refine Finset.prod_subset hsub fun P _ hnot => ?_
          have h0 : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I.1.1) = 0 := by
            rw [Multiset.count_eq_zero]
            intro hmem; exact hnot (Multiset.mem_toFinset.mpr hmem)
          rw [h0, pow_zero] }
    rw [← eqv.tsum_eq]
    refine tsum_congr fun e => ?_
    dsimp only [eqv, Equiv.coe_fn_mk, toId]
    have hfmul_prod : ∀ T : Finset (S N),
        f (∏ P ∈ T, primeCopToIdeal P.1 ^ e P) = ∏ P ∈ T, f (primeCopToIdeal P.1) ^ e P := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [hf1]
      | @insert P T hPT ihT => rw [Finset.prod_insert hPT, Finset.prod_insert hPT, hfmul, hfmul_pow, ihT]
    rw [hfmul_prod Finset.univ]
    have hnorm_prod : ((((absNorm (∏ P : S N, primeCopToIdeal P.1 ^ e P).1 : ℝ) ^ (-s)) : ℝ) : ℂ) =
        ∏ P : S N, (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) ^ e P := by
      have hval : (∏ P : S N, primeCopToIdeal P.1 ^ e P).1 = ∏ P : S N, P.1.1 ^ e P := by
        rw [Submonoid.coe_finsetProd]; rfl
      have hrpow_prod : ∀ T : Finset (S N),
          (∏ P ∈ T, (absNorm (P.1.1 ^ e P) : ℝ)) ^ (-s) = ∏ P ∈ T, (absNorm (P.1.1 ^ e P) : ℝ) ^ (-s) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert P T hPT ihT =>
          rw [Finset.prod_insert hPT, Finset.prod_insert hPT,
            Real.mul_rpow (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _), ihT]
      rw [hval, map_prod, Nat.cast_prod, hrpow_prod Finset.univ, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun P _ => ?_
      rw [map_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_comm, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast, Complex.ofReal_pow]
    rw [hnorm_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun P _ => mul_pow _ _ _
  -- Now let `N → ∞` on both sides of `hfin_prod N`!
  have hLHS : Tendsto (fun N : ℕ => Complex.exp (∑ P ∈ S N, ∑' k : ℕ, logEulerTerm K m f s (P, k)))
      atTop (𝓝 (Complex.exp (logEuler K m f s))) := by
    refine (Complex.continuous_exp.tendsto _).comp ?_
    have hsplit : logEuler K m f s = ∑' P : PrimeCop K m, ∑' k : ℕ, logEulerTerm K m f s (P, k) :=
      hsum_term.tsum_prod
    rw [hsplit]
    have hsum_P : Summable (fun P : PrimeCop K m => ∑' k : ℕ, logEulerTerm K m f s (P, k)) :=
      hsum_term.prod
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hHas : Tendsto (fun T : Finset (PrimeCop K m) => ∑ P ∈ T, ∑' k : ℕ, logEulerTerm K m f s (P, k))
        atTop (𝓝 (∑' P : PrimeCop K m, ∑' k : ℕ, logEulerTerm K m f s (P, k))) := hsum_P.hasSum
    rw [Metric.tendsto_atTop] at hHas
    obtain ⟨T, hT⟩ := hHas ε hε
    let N₀ : ℕ := T.sup (fun P => absNorm P.1)
    refine ⟨N₀, fun N hN => ?_⟩
    have hsub : T ⊆ S N := fun P hP => (hmem_S N P).mpr ((Finset.le_sup hP).trans hN)
    exact hT (S N) hsub
  have hRHS : Tendsto (fun N : ℕ => ∑' I : Supported N, f I.1.1 * (((absNorm I.1.1.1 : ℝ) ^ (-s) : ℝ) : ℂ))
      atTop (𝓝 (∑' I : IdealCop K m, f I.1 * (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ))) := by
    let g : IdealCop K m → ℂ := fun I => f I.1 * (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hHas : Tendsto (fun T : Finset (IdealCop K m) => ∑ I ∈ T, ‖g I‖)
        atTop (𝓝 (∑' I : IdealCop K m, ‖g I‖)) := hsum_ideal_norm.hasSum
    rw [Metric.tendsto_atTop] at hHas
    obtain ⟨T, hT⟩ := hHas ε hε
    let N₀ : ℕ := T.sup (fun I => absNorm I.1.1)
    refine ⟨N₀, fun N hN => ?_⟩
    -- Every `I ∈ T` lies in `Supported N` (since `P ∣ I ⇒ absNorm P ≤ absNorm I ≤ N₀ ≤ N`).
    have hT_sub : ∀ I ∈ T, I ∈ Supported N := by
      intro I hI P hP
      have hPdvd : P ∣ I.1.1 := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
      have hIpos : 0 < absNorm I.1.1 := Nat.pos_of_ne_zero (by
        rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact nonZeroDivisors.ne_zero I.1.2)
      exact (Nat.le_of_dvd hIpos (map_dvd absNorm hPdvd)).trans ((Finset.le_sup hI).trans hN)
    -- Rewrite the difference as `∑' I : (Supported N)ᶜ, g I` and bound by the complement of `T`.
    have hsum_g : Summable g := hsum_ideal
    have hsum_g_norm : Summable (fun I => ‖g I‖) := hsum_ideal_norm
    have hsplit_g : (∑' I : Supported N, g I.1) +
        (∑' I : ((Supported N)ᶜ : Set (IdealCop K m)), g I.1) =
        ∑' I : IdealCop K m, g I :=
      (hsum_g.subtype (Supported N)).tsum_add_tsum_compl (hsum_g.subtype _)
    have hdiff : (∑' I : Supported N, g I.1) - (∑' I : IdealCop K m, g I) =
        -(∑' I : ((Supported N)ᶜ : Set (IdealCop K m)), g I.1) := by
      rw [← hsplit_g]; ring
    rw [dist_eq_norm, hdiff, norm_neg]
    have hle1 : ‖∑' I : ((Supported N)ᶜ : Set (IdealCop K m)), g I.1‖ ≤
        ∑' I : ((Supported N)ᶜ : Set (IdealCop K m)), ‖g I.1‖ :=
      norm_tsum_le_tsum_norm (hsum_g_norm.subtype _)
    have hcompl_sub : ((Supported N)ᶜ : Set (IdealCop K m)) ⊆ (T : Set (IdealCop K m))ᶜ := by
      intro I hI hIT; exact hI (hT_sub I hIT)
    have hle2 : ∑' I : ((Supported N)ᶜ : Set (IdealCop K m)), ‖g I.1‖ ≤
        ∑' I : ((T : Set (IdealCop K m))ᶜ : Set (IdealCop K m)), ‖g I.1‖ :=
      tsum_comp_le_tsum_of_inj (hsum_g_norm.subtype _) (fun _ => norm_nonneg _)
        (ι := fun I : ((Supported N)ᶜ : Set (IdealCop K m)) =>
          (⟨I.1, hcompl_sub I.2⟩ : ((T : Set (IdealCop K m))ᶜ : Set (IdealCop K m))))
        (fun _ _ h => Subtype.ext (congrArg (fun x : ((T : Set (IdealCop K m))ᶜ : Set (IdealCop K m)) => x.1) h))
    have hsum_T_compl : (∑ I ∈ T, ‖g I‖) + (∑' I : ((T : Set (IdealCop K m))ᶜ : Set (IdealCop K m)), ‖g I.1‖) =
        ∑' I : IdealCop K m, ‖g I‖ := by
      have h1 : (∑' I : (T : Set (IdealCop K m)), ‖g I.1‖) +
          (∑' I : ((T : Set (IdealCop K m))ᶜ : Set (IdealCop K m)), ‖g I.1‖) =
          ∑' I : IdealCop K m, ‖g I‖ :=
        (hsum_g_norm.subtype (T : Set (IdealCop K m))).tsum_add_tsum_compl (hsum_g_norm.subtype _)
      have hT_eq : (∑' I : (T : Set (IdealCop K m)), ‖g I.1‖) = ∑ I ∈ T, ‖g I‖ := by
        rw [tsum_fintype]
        exact Finset.sum_coe_sort T (fun I => ‖g I‖)
      rwa [hT_eq] at h1
    have hlt_eps : ∑' I : ((T : Set (IdealCop K m))ᶜ : Set (IdealCop K m)), ‖g I.1‖ < ε := by
      have hdist := hT T Finset.Subset.rfl
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hsum_ideal_norm.sum_le_tsum T (fun _ _ => norm_nonneg _))),
        neg_sub] at hdist
      linarith
    exact lt_of_le_of_lt (hle1.trans hle2) hlt_eps
  have hRHS' : Tendsto (fun N : ℕ => Complex.exp (∑ P ∈ S N, ∑' k : ℕ, logEulerTerm K m f s (P, k)))
      atTop (𝓝 (∑' I : IdealCop K m, f I.1 * (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ))) :=
    hRHS.congr fun N => (hfin_prod N).symm
  exact tendsto_nhds_unique hLHS hRHS'

/-- For `m = 1`, the coprime sum with `f = 1` equals `NumberField.dedekindZeta K (s : ℂ)`. -/
lemma tsum_idealCop_one_eq_dedekindZeta (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    (∑' I : IdealCop K 1, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) =
      NumberField.dedekindZeta K (s : ℂ) := by
  have hsum_I : Summable (fun I : (Ideal (𝓞 K))⁰ => (((absNorm I.1 : ℝ) ^ (-s) : ℝ) : ℂ)) :=
    ((summable_absNorm_rpow_neg K hs).congr fun I => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]).of_norm
  let e1 : IdealCop K 1 ≃ (Ideal (𝓞 K))⁰ :=
    { toFun := Subtype.val
      invFun := fun I => ⟨I, Nat.coprime_one_right _⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← e1.symm.tsum_eq]
  -- Group by `n = absNorm I.1` and compare with `LSeries`.
  let e2 : (Σ n : ℕ, {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n}) ≃ (Ideal (𝓞 K))⁰ :=
    Equiv.sigmaFiberEquiv (fun I : (Ideal (𝓞 K))⁰ => absNorm I.1)
  have hsum_e2 : Summable (fun x : Σ n : ℕ, {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n} =>
      (((absNorm (e2 x).1 : ℝ) ^ (-s) : ℝ) : ℂ)) := hsum_I.comp_injective e2.injective
  dsimp only [e1, Equiv.coe_fn_symm_mk]
  rw [← e2.tsum_eq, hsum_e2.tsum_sigma]
  rw [NumberField.dedekindZeta, LSeries]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [LSeries.term_zero]
    have hempty : IsEmpty {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = 0} :=
      ⟨fun I => nonZeroDivisors.ne_zero I.1.2 (Ideal.absNorm_eq_zero_iff.mp I.2)⟩
    simp
  · rw [LSeries.term_of_ne_zero hn.ne']
    have hfin : Finite {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n} := by
      have hfin0 : Finite {I : Ideal (𝓞 K) // absNorm I = n} :=
        (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
      exact Finite.of_injective (fun I : {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n} =>
        (⟨I.1.1, I.2⟩ : {I : Ideal (𝓞 K) // absNorm I = n})) (fun _ _ h =>
          Subtype.ext (Subtype.ext (congrArg (fun x : {I : Ideal (𝓞 K) // absNorm I = n} => x.1) h)))
    cases nonempty_fintype {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n}
    rw [tsum_fintype]
    have heq : ∀ I : {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n},
        (((absNorm (e2 ⟨n, I⟩).1 : ℝ) ^ (-s) : ℝ) : ℂ) = (n : ℂ) ^ (-(s : ℂ)) := by
      intro I
      change (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) = (n : ℂ) ^ (-(s : ℂ))
      rw [I.2, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast, Complex.ofReal_neg]
    simp_rw [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_eq_mul_inv, Complex.cpow_neg]
    congr 1
    have hcard_eq : Fintype.card {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n} =
        Nat.card {I : Ideal (𝓞 K) // absNorm I = n} := by
      rw [← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun I => ⟨I.1.1, I.2⟩
          invFun := fun I => ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero (by
            rw [Ideal.zero_eq_bot]; intro hbot; have hI2 := I.2; rw [hbot, Ideal.absNorm_bot] at hI2; exact hn.ne' hI2.symm)⟩, I.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    exact_mod_cast hcard_eq

/-- For `m = 1` or `m` prime, the coprime Dedekind zeta function equals
`(∏ P ∣ (m), (1 - N(P)^{-s})) * dedekindZeta K s`, hence `(s - 1) * ζ_K^{(m)}(s) → c > 0` as `s → 1⁺`. -/
theorem tendsto_sub_one_mul_coprimeZeta (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : m = 1 ∨ m.Prime) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun s : ℝ => ((s - 1 : ℝ) : ℂ) *
          ∑' I : IdealCop K m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ))
        (𝓝[>] 1) (𝓝 (c : ℂ)) := by
  rcases hm with rfl | hmp
  · refine ⟨NumberField.dedekindZeta_residue K, NumberField.dedekindZeta_residue_pos K, ?_⟩
    have h0 := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [tsum_idealCop_one_eq_dedekindZeta K (Set.mem_Ioi.mp hs)]
    push_cast; rfl
  · -- Prime `m`: split `PrimeCop K 1` into `primesAbove` (finite!) and `PrimeCop K m`.
    let Pm : Finset (Ideal (𝓞 K)) :=
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(m : 𝓞 K)})).toFinset
    have hPm_spec : ∀ P ∈ Pm, P.IsPrime ∧ P ≠ ⊥ ∧ P ∣ Ideal.span {(m : 𝓞 K)} := by
      intro P hP
      rw [Multiset.mem_toFinset] at hP
      have hpr := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
      exact ⟨Ideal.isPrime_of_prime hpr, by rw [← Ideal.zero_eq_bot]; exact hpr.ne_zero,
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP⟩
    have hPm_iff : ∀ P : PrimeCop K 1, P.1 ∈ Pm ↔ ¬ Nat.Coprime (absNorm P.1) m := by
      intro P
      constructor
      · intro hP hcop
        have hspec := hPm_spec P.1 hP
        have hnorm_m : absNorm (Ideal.span {(m : 𝓞 K)}) = m ^ Module.finrank ℚ K := by
          rw [Ideal.absNorm_span_singleton]
          have hm_alg : (m : 𝓞 K) = algebraMap ℤ (𝓞 K) (m : ℤ) := by simp
          rw [hm_alg, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank K,
            ← Int.natCast_pow, Int.natAbs_natCast]
        have hPdvd_m : absNorm P.1 ∣ m ^ Module.finrank ℚ K := by
          rw [← hnorm_m]; exact map_dvd absNorm hspec.2.2
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hmp).mp hPdvd_m
        have hk_pos : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          have hge2 := two_le_absNorm_of_isPrime P.2.1 P.2.2.1
          rw [hk, hk0, pow_zero] at hge2; omega
        have hmdvd : m ∣ absNorm P.1 := by rw [hk]; exact dvd_pow_self m (by omega)
        exact hmp.not_dvd_one (hcop.symm.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl m) hmdvd)
      · intro hncop
        have hmdvd : m ∣ absNorm P.1 := by
          rw [Nat.coprime_comm, hmp.coprime_iff_not_dvd, not_not] at hncop
          exact hncop
        obtain ⟨q, r, hq, hr, habs, hqP⟩ := exists_prime_pow_absNorm P.2.1 P.2.2.1
        have hmq : m = q := (Nat.prime_dvd_prime_iff_eq hmp hq).mp (hmp.dvd_of_dvd_pow (habs ▸ hmdvd))
        have hbot : Ideal.span {(m : 𝓞 K)} ≠ ⊥ := by
          intro h; rw [Ideal.span_singleton_eq_bot] at h; exact hmp.ne_zero (Nat.cast_eq_zero.mp h)
        have hPdvd : P.1 ∣ Ideal.span {(m : 𝓞 K)} :=
          Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hmq ▸ hqP)))
        have hPpr : Prime P.1 := Ideal.prime_of_isPrime P.2.2.1 P.2.1
        obtain ⟨Q, hQmem, hQass⟩ :=
          UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hbot hPpr.irreducible hPdvd
        have hQeq : Q = P.1 := by
          rcases hQass with ⟨u, hu⟩
          have hu1 : (u : Ideal (𝓞 K)) = 1 :=
            (Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm
          rw [hu1, mul_one] at hu; exact hu.symm
        exact Multiset.mem_toFinset.mpr (hQeq ▸ hQmem)
    -- Identity for every `s > 1`:
    -- `coprimeZeta K m s = (∏ P ∈ Pm, (1 - N(P)^{-s})) * dedekindZeta K s`.
    have hfactor : ∀ s : ℝ, 1 < s →
        (∑' I : IdealCop K m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) =
          (∏ P ∈ Pm, (1 - (((absNorm P : ℝ) ^ (-s) : ℝ) : ℂ))) * NumberField.dedekindZeta K (s : ℂ) := by
      intro s hs
      have hsum1 := (summable_norm_logEulerTerm K 1 (f := fun _ => 1) (fun _ => by simp) hs).of_norm
      have h1 := exp_logEuler_eq_tsum K 1 (f := fun _ => 1) rfl (fun _ _ => by simp) (fun _ => by simp) hs
      have hm_eq := exp_logEuler_eq_tsum K m (f := fun _ => 1) rfl (fun _ _ => by simp) (fun _ => by simp) hs
      simp only [one_mul] at h1 hm_eq
      rw [tsum_idealCop_one_eq_dedekindZeta K hs] at h1
      -- Split `logEuler K 1 1 s = logEuler K m 1 s + ∑ P ∈ Pm, ∑' k, logEulerTerm K 1 1 s (P, k)`.
      let Sbad : Set (PrimeCop K 1 × ℕ) := {Pk | Pk.1.1 ∈ Pm}
      have hsplit := (hsum1.subtype Sbad).tsum_add_tsum_compl (hsum1.subtype _)
      have hbad_eq : ∑' Pk : Sbad, logEulerTerm K 1 (fun _ => 1) s Pk.1 =
          ∑ P ∈ Pm, (-Complex.log (1 - (((absNorm P : ℝ) ^ (-s) : ℝ) : ℂ))) := by
        let eqvBad : Sbad ≃ (P : Pm) × ℕ :=
          { toFun := fun ⟨⟨P, k⟩, hP⟩ => ⟨⟨P.1, hP⟩, k⟩
            invFun := fun ⟨P, k⟩ => ⟨⟨⟨P.1, (hPm_spec P.1 P.2).1, (hPm_spec P.1 P.2).2.1, Nat.coprime_one_right _⟩, k⟩, P.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← eqvBad.symm.tsum_eq]
        have hsumBad : Summable (fun p : (P : Pm) × ℕ => logEulerTerm K 1 (fun _ => 1) s (eqvBad.symm p).1) :=
          (hsum1.subtype _).comp_injective eqvBad.symm.injective
        rw [hsumBad.tsum_sigma, tsum_fintype, ← Finset.sum_coe_sort Pm (fun P => -Complex.log (1 - (((absNorm P : ℝ) ^ (-s) : ℝ) : ℂ)))]
        refine Finset.sum_congr rfl fun P _ => ?_
        have hspec := hPm_spec P.1 P.2
        have hw_lt : ‖(((absNorm P.1 : ℝ) ^ (-s) : ℝ) : ℂ)‖ < 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hge2 : (2 : ℝ) ≤ (absNorm P.1 : ℝ) := by
            exact_mod_cast two_le_absNorm_of_isPrime hspec.1 hspec.2.1
          calc (absNorm P.1 : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by norm_num) hge2 (by linarith)
            _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
            _ = 1 := Real.rpow_zero 2
        have hlog := (Complex.hasSum_taylorSeries_neg_log' hw_lt).tsum_eq
        refine (tsum_congr fun k => ?_).trans (by simpa [Nat.cast_add, Nat.cast_one] using hlog)
        simp only [logEulerTerm, one_mul, eqvBad, Equiv.coe_fn_symm_mk]
        have hrpow : ((((absNorm P.1 : ℝ) ^ (-s) : ℝ) : ℂ) ^ (k + 1)) =
            (((absNorm P.1 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * s)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 2; ring
        rw [hrpow, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
        push_cast; ring
      have hgood_eq : ∑' Pk : (Sbadᶜ : Set (PrimeCop K 1 × ℕ)), logEulerTerm K 1 (fun _ => 1) s Pk.1 =
          logEuler K m (fun _ => 1) s := by
        let eqvGood : (Sbadᶜ : Set (PrimeCop K 1 × ℕ)) ≃ PrimeCop K m × ℕ :=
          { toFun := fun ⟨⟨P, k⟩, hP⟩ =>
              ⟨⟨P.1, P.2.1, P.2.2.1, by
                have := (hPm_iff P).not.mp hP
                rwa [not_not] at this⟩, k⟩
            invFun := fun ⟨P, k⟩ =>
              ⟨⟨⟨P.1, P.2.1, P.2.2.1, Nat.coprime_one_right _⟩, k⟩, fun hmem =>
                ((hPm_iff ⟨P.1, P.2.1, P.2.2.1, Nat.coprime_one_right _⟩).mp hmem) P.2.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← eqvGood.symm.tsum_eq]
        refine tsum_congr fun _ => rfl
      have hexp_bad : Complex.exp (∑ P ∈ Pm, (-Complex.log (1 - (((absNorm P : ℝ) ^ (-s) : ℝ) : ℂ)))) =
          (∏ P ∈ Pm, (1 - (((absNorm P : ℝ) ^ (-s) : ℝ) : ℂ)))⁻¹ := by
        rw [Complex.exp_sum, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun P hP => ?_
        have hspec := hPm_spec P hP
        rw [Complex.exp_neg]
        congr 1
        refine Complex.exp_log ?_
        intro h0
        have h1' : (((absNorm P : ℝ) ^ (-s) : ℝ) : ℂ) = 1 := (sub_eq_zero.mp h0).symm
        have h2' : (absNorm P : ℝ) ^ (-s) = 1 := Complex.ofReal_injective h1'
        have hge2 : (2 : ℝ) ≤ (absNorm P : ℝ) := by exact_mod_cast two_le_absNorm_of_isPrime hspec.1 hspec.2.1
        have hlt1 : (absNorm P : ℝ) ^ (-s) < 1 :=
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hge2 (by linarith)).trans_lt
            (by rw [← Real.rpow_zero (2 : ℝ)]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith))
        linarith
      have hprod_ne : (∏ P ∈ Pm, (1 - (((absNorm P : ℝ) ^ (-s) : ℝ) : ℂ))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun P hP h0 => ?_
        have hspec := hPm_spec P hP
        have h2' : (absNorm P : ℝ) ^ (-s) = 1 := Complex.ofReal_injective (sub_eq_zero.mp h0).symm
        have hge2 : (2 : ℝ) ≤ (absNorm P : ℝ) := by exact_mod_cast two_le_absNorm_of_isPrime hspec.1 hspec.2.1
        have hlt1 : (absNorm P : ℝ) ^ (-s) < 1 :=
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hge2 (by linarith)).trans_lt
            (by rw [← Real.rpow_zero (2 : ℝ)]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith))
        linarith
      have hlog_add : logEuler K 1 (fun _ => 1) s =
          (∑ P ∈ Pm, (-Complex.log (1 - (((absNorm P : ℝ) ^ (-s) : ℝ) : ℂ)))) + logEuler K m (fun _ => 1) s := by
        rw [← hbad_eq, ← hgood_eq]; exact hsplit.symm
      rw [hlog_add, Complex.exp_add, hexp_bad, hm_eq] at h1
      calc (∑' I : IdealCop K m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ))
          = (∏ P ∈ Pm, (1 - (((absNorm P : ℝ) ^ (-s) : ℝ) : ℂ))) *
              ((∏ P ∈ Pm, (1 - (((absNorm P : ℝ) ^ (-s) : ℝ) : ℂ)))⁻¹ *
                (∑' I : IdealCop K m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ))) := by
            rw [← mul_assoc, mul_inv_cancel₀ hprod_ne, one_mul]
        _ = (∏ P ∈ Pm, (1 - (((absNorm P : ℝ) ^ (-s) : ℝ) : ℂ))) * NumberField.dedekindZeta K (s : ℂ) := by
            rw [h1]
    -- Take the limit as `s → 1⁺`.
    let prodVal : ℝ := ∏ P ∈ Pm, (1 - (absNorm P : ℝ) ^ (-(1 : ℝ)))
    have hprod_pos : 0 < prodVal := by
      refine Finset.prod_pos fun P hP => ?_
      have hspec := hPm_spec P hP
      have hge2 : (2 : ℝ) ≤ (absNorm P : ℝ) := by exact_mod_cast two_le_absNorm_of_isPrime hspec.1 hspec.2.1
      rw [Real.rpow_neg_one, sub_pos]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    refine ⟨prodVal * NumberField.dedekindZeta_residue K,
      mul_pos hprod_pos (NumberField.dedekindZeta_residue_pos K), ?_⟩
    have htend_prod : Tendsto (fun s : ℝ => ∏ P ∈ Pm, (1 - (((absNorm P : ℝ) ^ (-s) : ℝ) : ℂ)))
        (𝓝[>] 1) (𝓝 (prodVal : ℂ)) := by
      rw [Complex.ofReal_prod]
      refine tendsto_finsetProd Pm fun P hP => ?_
      have hspec := hPm_spec P hP
      have hpos : (0 : ℝ) < (absNorm P : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (two_le_absNorm_of_isPrime hspec.1 hspec.2.1)
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      refine tendsto_const_nhds.sub (Complex.continuous_ofReal.tendsto _ |>.comp ?_)
      have hcont : Continuous (fun s : ℝ => (absNorm P : ℝ) ^ (-s)) :=
        Continuous.rpow continuous_const continuous_neg (fun _ => Or.inl hpos.ne')
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend_zeta := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
    have htend_mul := htend_prod.mul htend_zeta
    rw [← Complex.ofReal_mul] at htend_mul
    refine htend_mul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hfactor s (Set.mem_Ioi.mp hs)]
    push_cast; ring

/-- Uniform `O(1)` bound on `logEuler K m f s - ∑'_{deg-1 P ∤ m} f(P) N(P)^{-s}` for all `s > 1`. -/
theorem exists_bound_logEuler_sub_deg1 (K : Type*) [Field K] [NumberField K] (m : ℕ) :
    ∃ B : ℝ, ∀ (f : (Ideal (𝓞 K))⁰ → ℂ), (∀ I, ‖f I‖ ≤ 1) →
      ∀ s : ℝ, 1 < s →
        Summable (fun P : PrimeDeg1 K m => f (primeCopToIdeal P.1) * (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) ∧
        ‖logEuler K m f s -
          ∑' P : PrimeDeg1 K m, f (primeCopToIdeal P.1) * (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)‖ ≤ B := by
  -- Bound B₁ for higher powers `k ≥ 1`: `2 * ∑' I : (Ideal (𝓞 K))⁰, (absNorm I) ^ (-2)`.
  have hsum2 : Summable (fun I : (Ideal (𝓞 K))⁰ => (absNorm I.1 : ℝ) ^ (-(2 : ℝ))) :=
    summable_absNorm_rpow_neg K (by norm_num)
  let B₁ : ℝ := 2 * ∑' I : (Ideal (𝓞 K))⁰, (absNorm I.1 : ℝ) ^ (-(2 : ℝ))
  -- Bound B₂ for higher-degree primes `¬ (absNorm P).Prime`: `finrank ℚ K * ∑' n : ℕ, (n : ℝ) ^ (-2)`.
  have hsum_nat2 : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    refine h0.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two]
  let B₂ : ℝ := (Module.finrank ℚ K : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ))
  refine ⟨B₁ + B₂, fun f hfnorm s hs => ?_⟩
  have hsum_all := summable_norm_logEulerTerm K m hfnorm hs
  let Sdeg1 : Set (PrimeCop K m × ℕ) := {Pk | Pk.2 = 0 ∧ (absNorm Pk.1.1).Prime}
  -- Equivalence between `Sdeg1` and `PrimeDeg1 K m`:
  let eqvDeg1 : Sdeg1 ≃ PrimeDeg1 K m :=
    { toFun := fun ⟨⟨P, _⟩, h⟩ => ⟨P, h.2⟩
      invFun := fun P => ⟨⟨P.1, 0⟩, rfl, P.2⟩
      left_inv := fun ⟨⟨P, k⟩, h⟩ => by cases h.1; rfl
      right_inv := fun _ => rfl }
  have hdeg1_term : ∀ P : PrimeDeg1 K m,
      logEulerTerm K m f s (eqvDeg1.symm P).1 =
        f (primeCopToIdeal P.1) * (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
    intro P
    simp only [logEulerTerm, eqvDeg1, Equiv.coe_fn_symm_mk, primePowIdeal, primeCopToIdeal,
      Nat.zero_add, pow_one, Nat.cast_one, inv_one, one_mul]
  have hsum_deg1 : Summable (fun P : PrimeDeg1 K m =>
      f (primeCopToIdeal P.1) * (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) := by
    refine ((hsum_all.of_norm.subtype Sdeg1).comp_injective eqvDeg1.symm.injective).congr fun P => hdeg1_term P
  refine ⟨hsum_deg1, ?_⟩
  -- Split `logEuler` into `Sdeg1` and `Sdeg1ᶜ`.
  have hsplit : (∑' Pk : Sdeg1, logEulerTerm K m f s Pk.1) +
      (∑' Pk : (Sdeg1ᶜ : Set (PrimeCop K m × ℕ)), logEulerTerm K m f s Pk.1) =
      logEuler K m f s :=
    (hsum_all.of_norm.subtype Sdeg1).tsum_add_tsum_compl (hsum_all.of_norm.subtype _)
  have hdeg1_eq : ∑' Pk : Sdeg1, logEulerTerm K m f s Pk.1 =
      ∑' P : PrimeDeg1 K m, f (primeCopToIdeal P.1) * (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
    rw [← eqvDeg1.symm.tsum_eq]
    exact tsum_congr hdeg1_term
  have hsub_eq : logEuler K m f s -
      ∑' P : PrimeDeg1 K m, f (primeCopToIdeal P.1) * (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) =
      ∑' Pk : (Sdeg1ᶜ : Set (PrimeCop K m × ℕ)), logEulerTerm K m f s Pk.1 := by
    rw [← hsplit, hdeg1_eq]; ring
  rw [hsub_eq]
  -- Further split `Sdeg1ᶜ` into `ShighPow = {k ≥ 1}` and `ShighDeg = {k = 0 ∧ ¬ (absNorm P).Prime}`.
  let ShighPow : Set (PrimeCop K m × ℕ) := {Pk | 1 ≤ Pk.2}
  let ShighDeg : Set (PrimeCop K m × ℕ) := {Pk | Pk.2 = 0 ∧ ¬ (absNorm Pk.1.1).Prime}
  have hnorm_le : ‖∑' Pk : (Sdeg1ᶜ : Set (PrimeCop K m × ℕ)), logEulerTerm K m f s Pk.1‖ ≤
      (∑' Pk : ShighPow, ‖logEulerTerm K m f s Pk.1‖) +
      (∑' Pk : ShighDeg, ‖logEulerTerm K m f s Pk.1‖) := by
    calc ‖∑' Pk : (Sdeg1ᶜ : Set (PrimeCop K m × ℕ)), logEulerTerm K m f s Pk.1‖
        ≤ ∑' Pk : (Sdeg1ᶜ : Set (PrimeCop K m × ℕ)), ‖logEulerTerm K m f s Pk.1‖ :=
          norm_tsum_le_tsum_norm (hsum_all.subtype _)
      _ = (∑' Pk : ShighPow, ‖logEulerTerm K m f s Pk.1‖) +
          (∑' Pk : ShighDeg, ‖logEulerTerm K m f s Pk.1‖) := by
          let S_sub : Set (Sdeg1ᶜ : Set (PrimeCop K m × ℕ)) := {x | 1 ≤ x.1.2}
          have hsub_sum : Summable (fun x : (Sdeg1ᶜ : Set (PrimeCop K m × ℕ)) => ‖logEulerTerm K m f s x.1‖) :=
            hsum_all.subtype _
          rw [← (hsub_sum.subtype S_sub).tsum_add_tsum_compl (hsub_sum.subtype _)]
          congr 1
          · let eHP : S_sub ≃ ShighPow :=
              { toFun := fun ⟨⟨Pk, _⟩, h1⟩ => ⟨Pk, h1⟩
                invFun := fun ⟨Pk, h1⟩ => ⟨⟨Pk, fun h => by exact absurd h.1 (Nat.pos_iff_ne_zero.mp h1)⟩, h1⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact eHP.tsum_eq (fun Pk => ‖logEulerTerm K m f s Pk.1‖)
          · let eHD : (S_subᶜ : Set (Sdeg1ᶜ : Set (PrimeCop K m × ℕ))) ≃ ShighDeg :=
              { toFun := fun ⟨⟨Pk, hnc⟩, hnot1⟩ =>
                  have hk0 : Pk.2 = 0 := Nat.eq_zero_of_not_pos (fun hpos => hnot1 hpos)
                  ⟨Pk, hk0, fun hp => hnc ⟨hk0, hp⟩⟩
                invFun := fun ⟨Pk, hk0, hnp⟩ => ⟨⟨Pk, fun h => hnp h.2⟩, fun h1 => by
                  simp [S_sub, hk0] at h1⟩
                left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                right_inv := fun ⟨_, _, _⟩ => rfl }
            exact eHD.tsum_eq (fun Pk => ‖logEulerTerm K m f s Pk.1‖)
  -- Bound 1: `∑' Pk : ShighPow, ‖logEulerTerm ...‖ ≤ B₁`.
  have hB1 : ∑' Pk : ShighPow, ‖logEulerTerm K m f s Pk.1‖ ≤ B₁ := by
    let eqvHP : ShighPow ≃ PrimeCop K m × ℕ :=
      { toFun := fun ⟨⟨P, k⟩, _⟩ => (P, k - 1)
        invFun := fun ⟨P, j⟩ => ⟨⟨P, j + 1⟩, Nat.succ_le_succ (Nat.zero_le j)⟩
        left_inv := fun ⟨⟨P, k⟩, hk⟩ => Subtype.ext (Prod.ext rfl (Nat.sub_add_cancel hk))
        right_inv := fun ⟨P, j⟩ => Prod.ext rfl (Nat.add_sub_cancel j 1) }
    rw [← eqvHP.symm.tsum_eq]
    have hsum_HP : Summable (fun Pj : PrimeCop K m × ℕ =>
        ‖logEulerTerm K m f s (eqvHP.symm Pj).1‖) :=
      (hsum_all.subtype _).comp_injective eqvHP.symm.injective
    have hsum_dom_P : Summable (fun P : PrimeCop K m => 2 * (absNorm P.1 : ℝ) ^ (-(2 : ℝ))) :=
      (hsum2.comp_injective (fun P₁ P₂ (h : primeCopToIdeal P₁ = primeCopToIdeal P₂) =>
        Subtype.ext (congrArg (fun x : (Ideal (𝓞 K))⁰ => x.1) h))).mul_left 2
    rw [hsum_HP.tsum_prod]
    have hinner : ∀ P : PrimeCop K m,
        (∑' j : ℕ, ‖logEulerTerm K m f s (eqvHP.symm (P, j)).1‖) ≤
          2 * (absNorm P.1 : ℝ) ^ (-(2 : ℝ)) := by
      intro P
      have hge2 : (2 : ℝ) ≤ (absNorm P.1 : ℝ) := by
        exact_mod_cast two_le_absNorm_of_isPrime P.2.1 P.2.2.1
      have hinv_le : (absNorm P.1 : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hge2
      have hgeom_P : Summable (fun j : ℕ => ((absNorm P.1 : ℝ)⁻¹) ^ 2 * ((absNorm P.1 : ℝ)⁻¹) ^ j) :=
        (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
      calc ∑' j : ℕ, ‖logEulerTerm K m f s (eqvHP.symm (P, j)).1‖
          ≤ ∑' j : ℕ, ((absNorm P.1 : ℝ)⁻¹) ^ 2 * ((absNorm P.1 : ℝ)⁻¹) ^ j := by
            refine Summable.tsum_le_tsum (fun j => ?_) (hsum_HP.prod_factor P) hgeom_P
            refine (norm_logEulerTerm_le K m hfnorm s (eqvHP.symm (P, j)).1).trans ?_
            simp only [eqvHP, Equiv.coe_fn_symm_mk, primePowIdeal, map_pow, Nat.cast_pow]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← pow_add,
              ← Real.rpow_natCast ((absNorm P.1 : ℝ)⁻¹), Real.inv_rpow (Nat.cast_nonneg _),
              ← Real.rpow_neg (Nat.cast_nonneg _)]
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            push_cast; nlinarith
        _ = ((absNorm P.1 : ℝ)⁻¹) ^ 2 * (1 - (absNorm P.1 : ℝ)⁻¹)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
        _ ≤ ((absNorm P.1 : ℝ)⁻¹) ^ 2 * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hhalf : (2 : ℝ)⁻¹ ≤ 1 - (absNorm P.1 : ℝ)⁻¹ := by linarith
            calc (1 - (absNorm P.1 : ℝ)⁻¹)⁻¹ ≤ ((2 : ℝ)⁻¹)⁻¹ := inv_anti₀ (by norm_num) hhalf
              _ = 2 := by norm_num
        _ = 2 * (absNorm P.1 : ℝ) ^ (-(2 : ℝ)) := by
            rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two, inv_pow]; ring
    calc ∑' P : PrimeCop K m, ∑' j : ℕ, ‖logEulerTerm K m f s (eqvHP.symm (P, j)).1‖
        ≤ ∑' P : PrimeCop K m, 2 * (absNorm P.1 : ℝ) ^ (-(2 : ℝ)) :=
          Summable.tsum_le_tsum hinner hsum_HP.prod hsum_dom_P
      _ = 2 * ∑' P : PrimeCop K m, (absNorm (primeCopToIdeal P).1 : ℝ) ^ (-(2 : ℝ)) := by
          rw [tsum_mul_left]; rfl
      _ ≤ B₁ := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact tsum_comp_le_tsum_of_inj hsum2 (fun _ => by positivity)
            (ι := primeCopToIdeal)
            (fun P₁ P₂ (h : primeCopToIdeal P₁ = primeCopToIdeal P₂) =>
              Subtype.ext (congrArg (fun x : (Ideal (𝓞 K))⁰ => x.1) h))
  -- Bound 2: `∑' Pk : ShighDeg, ‖logEulerTerm ...‖ ≤ B₂`.
  have hB2 : ∑' Pk : ShighDeg, ‖logEulerTerm K m f s Pk.1‖ ≤ B₂ := by
    -- Map each `Pk ∈ ShighDeg` to the underlying rational prime `p` (with `p ^ 2 ≤ absNorm P`).
    let baseP : ShighDeg → ℕ := fun Pk =>
      Classical.choose (exists_prime_pow_absNorm Pk.1.1.2.1 Pk.1.1.2.2.1)
    have hbaseP_spec : ∀ Pk : ShighDeg,
        (baseP Pk).Prime ∧ (baseP Pk : 𝓞 K) ∈ Pk.1.1.1 ∧ (baseP Pk) ^ 2 ≤ absNorm Pk.1.1.1 := by
      intro Pk
      have hspec := Classical.choose_spec (exists_prime_pow_absNorm Pk.1.1.2.1 Pk.1.1.2.2.1)
      obtain ⟨r, hp, hr, habs, hpP⟩ := hspec
      have hr2 : 2 ≤ r := by
        by_contra hlt
        have hr1 : r = 1 := by omega
        rw [hr1, pow_one] at habs
        exact Pk.2.2 (habs ▸ hp)
      exact ⟨hp, hpP, by rw [habs]; exact Nat.pow_le_pow_right hp.pos hr2⟩
    have hfib_card : ∀ p : ℕ, Finite {Pk : ShighDeg // baseP Pk = p} ∧
        Nat.card {Pk : ShighDeg // baseP Pk = p} ≤ Module.finrank ℚ K := by
      intro p
      by_cases hp : p.Prime
      · let S := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset
        have hbot : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
          intro h; rw [Ideal.span_singleton_eq_bot] at h; exact hp.ne_zero (Nat.cast_eq_zero.mp h)
        let toS : {Pk : ShighDeg // baseP Pk = p} → S := fun ⟨Pk, hEq⟩ =>
          ⟨Pk.1.1.1, by
            have hpP : (p : 𝓞 K) ∈ Pk.1.1.1 := hEq ▸ (hbaseP_spec Pk).2.1
            have hPdvd : Pk.1.1.1 ∣ Ideal.span {(p : 𝓞 K)} :=
              Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpP))
            have hPpr : Prime Pk.1.1.1 := Ideal.prime_of_isPrime Pk.1.1.2.2.1 Pk.1.1.2.1
            obtain ⟨Q, hQmem, hQass⟩ :=
              UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hbot hPpr.irreducible hPdvd
            have hQeq : Q = Pk.1.1.1 := by
              rcases hQass with ⟨u, hu⟩
              have hu1 : (u : Ideal (𝓞 K)) = 1 :=
                (Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm
              rw [hu1, mul_one] at hu; exact hu.symm
            exact Multiset.mem_toFinset.mpr (hQeq ▸ hQmem)⟩
        have hinj : Function.Injective toS := by
          rintro ⟨⟨⟨P₁, k₁⟩, h₁⟩, _⟩ ⟨⟨⟨P₂, k₂⟩, h₂⟩, _⟩ h
          have hPeq : P₁ = P₂ := Subtype.ext (congrArg (fun x : S => x.1) h)
          have hkeq : k₁ = k₂ := h₁.1.trans h₂.1.symm
          exact Subtype.ext (Subtype.ext (Prod.ext hPeq hkeq))
        have hfin : Finite {Pk : ShighDeg // baseP Pk = p} := Finite.of_injective toS hinj
        refine ⟨hfin, ?_⟩
        calc Nat.card {Pk : ShighDeg // baseP Pk = p}
            ≤ Nat.card S := Nat.card_le_card_of_injective toS hinj
          _ = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
          _ ≤ Module.finrank ℚ K := card_primes_above_prime_le_finrank K hp
      · have hempty : IsEmpty {Pk : ShighDeg // baseP Pk = p} :=
          ⟨fun ⟨Pk, hEq⟩ => hp (hEq ▸ (hbaseP_spec Pk).1)⟩
        exact ⟨inferInstance, by rw [Nat.card_of_isEmpty]; exact Nat.zero_le _⟩
    let eqvFib : (Σ p : ℕ, {Pk : ShighDeg // baseP Pk = p}) ≃ ShighDeg :=
      Equiv.sigmaFiberEquiv baseP
    rw [← eqvFib.tsum_eq]
    have hsum_HD : Summable (fun x : Σ p : ℕ, {Pk : ShighDeg // baseP Pk = p} =>
        ‖logEulerTerm K m f s (eqvFib x).1‖) :=
      (hsum_all.subtype _).comp_injective eqvFib.injective
    rw [hsum_HD.tsum_sigma]
    have hbound_p : ∀ p : ℕ,
        (∑' Pk : {Pk : ShighDeg // baseP Pk = p}, ‖logEulerTerm K m f s (eqvFib ⟨p, Pk⟩).1‖) ≤
          (Module.finrank ℚ K : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) := by
      intro p
      have : Finite {Pk : ShighDeg // baseP Pk = p} := (hfib_card p).1
      cases nonempty_fintype {Pk : ShighDeg // baseP Pk = p}
      rw [tsum_fintype]
      calc ∑ Pk : {Pk : ShighDeg // baseP Pk = p}, ‖logEulerTerm K m f s (eqvFib ⟨p, Pk⟩).1‖
          ≤ ∑ _Pk : {Pk : ShighDeg // baseP Pk = p}, (p : ℝ) ^ (-(2 : ℝ)) := by
            refine Finset.sum_le_sum fun Pk _ => ?_
            have hspec := hbaseP_spec Pk.1
            have hp_pos : (0 : ℝ) < (p : ℝ) := by
              exact_mod_cast (Pk.2 ▸ hspec.1).pos
            refine (norm_logEulerTerm_le K m hfnorm s (eqvFib ⟨p, Pk⟩).1).trans ?_
            have hk0 : Pk.1.1.2 = 0 := Pk.1.2.1
            simp only [eqvFib, Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk, primePowIdeal, hk0,
              Nat.zero_add, pow_one]
            have hle_p2 : ((p : ℝ) ^ (2 : ℝ)) ≤ (absNorm Pk.1.1.1.1 : ℝ) := by
              rw [Real.rpow_two]; exact_mod_cast (Pk.2 ▸ hspec.2.2)
            calc (absNorm Pk.1.1.1.1 : ℝ) ^ (-s)
                ≤ (absNorm Pk.1.1.1.1 : ℝ) ^ (-(1 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by
                    have : 1 ≤ absNorm Pk.1.1.1.1 :=
                      le_trans (by norm_num) (two_le_absNorm_of_isPrime Pk.1.1.1.2.1 Pk.1.1.1.2.2.1)
                    exact_mod_cast this) (by linarith)
              _ ≤ ((p : ℝ) ^ (2 : ℝ)) ^ (-(1 : ℝ)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hle_p2 (by norm_num)
              _ = (p : ℝ) ^ (-(2 : ℝ)) := by
                  rw [← Real.rpow_mul hp_pos.le]; norm_num
        _ = (Fintype.card {Pk : ShighDeg // baseP Pk = p} : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (Module.finrank ℚ K : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← Nat.card_eq_fintype_card]
            exact_mod_cast (hfib_card p).2
    calc ∑' p : ℕ, ∑' Pk : {Pk : ShighDeg // baseP Pk = p}, ‖logEulerTerm K m f s (eqvFib ⟨p, Pk⟩).1‖
        ≤ ∑' p : ℕ, (Module.finrank ℚ K : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) :=
          Summable.tsum_le_tsum hbound_p hsum_HD.sigma (hsum_nat2.mul_left _)
      _ = B₂ := tsum_mul_left
  exact hnorm_le.trans (add_le_add hB1 hB2)

/-- Connectedness-of-log boundedness lemma: if `z : ℝ → ℂ` is continuous on `(1, ∞)` and
`Complex.exp (z s) → L ≠ 0` as `s → 1⁺`, then `‖z s‖` is bounded on `(1, 1 + δ)` for some `δ > 0`. -/
lemma exists_bound_of_exp_tendsto_ne_zero {z : ℝ → ℂ} {L : ℂ}
    (hcont : ContinuousOn z (Set.Ioi 1)) (hL : L ≠ 0)
    (htend : Tendsto (fun s : ℝ => Complex.exp (z s)) (𝓝[>] 1) (𝓝 L)) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ s ∈ Set.Ioo 1 (1 + δ), ‖z s‖ ≤ C := by
  have htend_div : Tendsto (fun s : ℝ => Complex.exp (z s) / L) (𝓝[>] 1) (𝓝 1) := by
    simpa [div_self hL] using htend.div_const L
  have hball : ∀ᶠ s in 𝓝[>] (1 : ℝ), ‖Complex.exp (z s) / L - 1‖ < (1 / 2 : ℝ) := by
    have hmem : Metric.ball (1 : ℂ) (1 / 2 : ℝ) ∈ 𝓝 (1 : ℂ) := Metric.ball_mem_nhds 1 (by norm_num)
    filter_upwards [htend_div.eventually hmem] with s hs
    simpa [Metric.mem_ball, dist_eq_norm] using hs
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
  obtain ⟨δ, hδ, hδ_spec⟩ := hball
  -- On `I = Set.Ioo 1 (1 + δ)`, `Complex.exp (z s) / L` stays in the open ball `B(1, 1/2)`, hence has `re > 1/2 > 0`.
  have hre_pos : ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ), (0 : ℝ) < (Complex.exp (z s) / L).re := by
    intro s hs
    have hdist : dist s 1 < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]; linarith [hs.2]
    have hnorm := hδ_spec hdist hs.1
    have hre_le : |(Complex.exp (z s) / L - 1).re| ≤ ‖Complex.exp (z s) / L - 1‖ :=
      Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re] at hre_le
    linarith [(abs_lt.mp (lt_of_le_of_lt hre_le hnorm)).1]
  -- Define `k(s) = (z(s) - log(exp(z s) / L) - log L) / (2 * π * I)` on `I`.
  let w : ℝ → ℂ := fun s => Complex.log (Complex.exp (z s) / L)
  let g : ℝ → ℂ := fun s => (z s - w s - Complex.log L) / (2 * (Real.pi : ℂ) * Complex.I)
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcont_w : ContinuousOn w (Set.Ioo 1 (1 + δ)) := by
    intro s hs
    have hcont_div : ContinuousWithinAt (fun t : ℝ => Complex.exp (z t) / L) (Set.Ioo 1 (1 + δ)) s :=
      ((Complex.continuous_exp.continuousAt.comp_continuousWithinAt
        (hcont.mono (fun _ ht => ht.1) s hs)).div_const L)
    have hlog_cont : ContinuousAt Complex.log (Complex.exp (z s) / L) :=
      continuousAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl (hre_pos s hs)))
    exact hlog_cont.comp_continuousWithinAt (f := fun t : ℝ => Complex.exp (z t) / L) hcont_div
  have hcont_g : ContinuousOn g (Set.Ioo 1 (1 + δ)) := by
    refine ((hcont.mono (fun _ ht => ht.1)).sub hcont_w |>.sub continuousOn_const).div_const _
  -- For every `s ∈ I`, `g s` is an integer cast to `ℂ`!
  have hg_int : ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ), ∃ n : ℤ, g s = (n : ℂ) := by
    intro s hs
    have hdiv_ne : Complex.exp (z s) / L ≠ 0 := by
      intro h0; have := hre_pos s hs; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
    have hexp_eq : Complex.exp (z s) = Complex.exp (w s + Complex.log L) := by
      rw [Complex.exp_add, Complex.exp_log hdiv_ne, Complex.exp_log hL, div_mul_cancel₀ _ hL]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    refine ⟨n, ?_⟩
    have hsub : z s - w s - Complex.log L = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      linear_combination hn
    rw [show g s = (z s - w s - Complex.log L) / (2 * (Real.pi : ℂ) * Complex.I) from rfl,
      hsub, mul_div_cancel_right₀ _ h2pi_ne]
  -- Pick `s₁ = 1 + δ / 2 ∈ I`, let `n₁` be the integer at `s₁`; by connectedness of `I`, `g s = n₁` on all of `I`!
  have hs₁ : 1 + δ / 2 ∈ Set.Ioo (1 : ℝ) (1 + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨n₁, hn₁⟩ := hg_int (1 + δ / 2) hs₁
  have hg_const : ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ), g s = (n₁ : ℂ) := by
    have hconn : IsPreconnected (Set.Ioo (1 : ℝ) (1 + δ)) := isPreconnected_Ioo
    have himg : IsPreconnected (g '' Set.Ioo (1 : ℝ) (1 + δ)) := hconn.image g hcont_g
    -- Separate `{n₁}` from all other integers using `Metric.ball (n₁ : ℂ) (1/2)`.
    intro s hs
    obtain ⟨n, hn⟩ := hg_int s hs
    by_contra hne
    have hne_z : n ≠ n₁ := fun h => hne (hn.trans (congrArg Int.cast h))
    let U : Set ℂ := Metric.ball (n₁ : ℂ) (1 / 2 : ℝ)
    let V : Set ℂ := (Metric.closedBall (n₁ : ℂ) (1 / 2 : ℝ))ᶜ
    have hsub_UV : g '' Set.Ioo (1 : ℝ) (1 + δ) ⊆ U ∪ V := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨m, hm⟩ := hg_int t ht
      rw [hm]
      by_cases hm1 : m = n₁
      · left; subst hm1; exact Metric.mem_ball_self (by norm_num)
      · right
        simp only [V, Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]
        have h1 : (1 : ℝ) ≤ (|(m - n₁ : ℤ)| : ℝ) := by
          have : (m - n₁ : ℤ) ≠ 0 := sub_ne_zero.mpr hm1
          exact_mod_cast Int.one_le_abs this
        have hnorm : ‖(m : ℂ) - (n₁ : ℂ)‖ = (|(m - n₁ : ℤ)| : ℝ) := by
          rw [← Int.cast_sub, Complex.norm_intCast, ← Int.cast_abs]
        linarith
    have hU_nonempty : (g '' Set.Ioo (1 : ℝ) (1 + δ) ∩ U).Nonempty :=
      ⟨(n₁ : ℂ), ⟨1 + δ / 2, hs₁, hn₁⟩, Metric.mem_ball_self (by norm_num)⟩
    have hV_nonempty : (g '' Set.Ioo (1 : ℝ) (1 + δ) ∩ V).Nonempty := by
      refine ⟨(n : ℂ), ⟨s, hs, hn⟩, ?_⟩
      simp only [V, Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]
      have h1 : (1 : ℝ) ≤ (|(n - n₁ : ℤ)| : ℝ) := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne_z)
      have hnorm : ‖(n : ℂ) - (n₁ : ℂ)‖ = (|(n - n₁ : ℤ)| : ℝ) := by
        rw [← Int.cast_sub, Complex.norm_intCast, ← Int.cast_abs]
      linarith
    have hinter := himg U V Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl
      hsub_UV hU_nonempty hV_nonempty
    obtain ⟨x, _, hxU, hxV⟩ := hinter
    exact hxV (Metric.ball_subset_closedBall hxU)
  -- Finally bound `w(s)` on `(1, 1 + δ')` (since `w s → log 1 = 0`), giving `‖z s‖ ≤ C`!
  have htend_w : Tendsto w (𝓝[>] 1) (𝓝 0) := by
    have hlog1 : ContinuousAt Complex.log (1 : ℂ) :=
      continuousAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))
    have h : Tendsto w (𝓝[>] 1) (𝓝 (Complex.log 1)) := hlog1.tendsto.comp htend_div
    rwa [Complex.log_one] at h
  have hw_bdd : ∀ᶠ s in 𝓝[>] (1 : ℝ), ‖w s‖ < 1 := by
    filter_upwards [htend_w.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with s hs
    simpa [Metric.mem_ball, dist_eq_norm] using hs
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hw_bdd
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := hw_bdd
  refine ⟨min δ δ₂, lt_min hδ hδ₂,
    1 + ‖Complex.log L‖ + ‖(n₁ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖, fun s hs => ?_⟩
  have hs_I : s ∈ Set.Ioo (1 : ℝ) (1 + δ) := ⟨hs.1, lt_of_lt_of_le hs.2 (by linarith [min_le_left δ δ₂])⟩
  have hdist₂ : dist s 1 < δ₂ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]
    linarith [hs.2, min_le_right δ δ₂]
  have hw1 : ‖w s‖ < 1 := hδ₂_spec hdist₂ hs.1
  have hz_eq : z s = w s + Complex.log L + (n₁ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hgs := hg_const s hs_I
    have hmul := (div_eq_iff h2pi_ne).mp hgs
    linear_combination hmul
  rw [hz_eq]
  calc ‖w s + Complex.log L + (n₁ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖
      ≤ ‖w s + Complex.log L‖ + ‖(n₁ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖ := norm_add_le _ _
    _ ≤ (‖w s‖ + ‖Complex.log L‖) + ‖(n₁ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖ := by
        linarith [norm_add_le (w s) (Complex.log L)]
    _ ≤ 1 + ‖Complex.log L‖ + ‖(n₁ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖ := by linarith

/-- The real part of `logEuler K m 1 s` tends to `+∞` as `s → 1⁺` (for `m = 1` or `m` prime). -/
theorem tendsto_re_logEuler_one_atTop (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (hm : m = 1 ∨ m.Prime) :
    Tendsto (fun s : ℝ => (logEuler K m (fun _ => 1) s).re) (𝓝[>] 1) atTop := by
  obtain ⟨c, hc_pos, htend⟩ := tendsto_sub_one_mul_coprimeZeta K hm
  -- `‖(s - 1) * exp (logEuler s)‖ = (s - 1) * exp ((logEuler s).re) → c > 0`,
  -- so `exp ((logEuler s).re) → +∞`, hence `(logEuler s).re → +∞`.
  have htend_norm : Tendsto (fun s : ℝ => ‖((s - 1 : ℝ) : ℂ) *
      ∑' I : IdealCop K m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)‖) (𝓝[>] 1) (𝓝 c) := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hc_pos.le] using htend.norm
  have htend_exp : Tendsto (fun s : ℝ => Real.exp (logEuler K m (fun _ => 1) s).re) (𝓝[>] 1) atTop := by
    rw [tendsto_atTop]
    intro M
    have hgt : ∀ᶠ s in 𝓝[>] (1 : ℝ),
        c / 2 < ‖((s - 1 : ℝ) : ℂ) * ∑' I : IdealCop K m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)‖ :=
      htend_norm.eventually (Ioi_mem_nhds (by linarith))
    have hsmall : ∀ᶠ s in 𝓝[>] (1 : ℝ), s - 1 < c / (2 * max M 1) := by
      have h0 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 (0 : ℝ)) := by
        have hcont : Continuous (fun s : ℝ => s - (1 : ℝ)) := continuous_id.sub continuous_const
        have h1 : Tendsto (fun s : ℝ => s - (1 : ℝ)) (𝓝 1) (𝓝 ((1 : ℝ) - 1)) := hcont.continuousAt.tendsto
        rw [sub_self] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      exact h0.eventually (Iio_mem_nhds (div_pos hc_pos (mul_pos two_pos (lt_of_lt_of_le zero_lt_one (le_max_right M 1)))))
    filter_upwards [self_mem_nhdsWithin, hgt, hsmall] with s hs hgt_s hsmall_s
    have hs1 : 1 < s := Set.mem_Ioi.mp hs
    have hexp := exp_logEuler_eq_tsum K m (f := fun _ => 1) rfl (fun _ _ => by simp) (fun _ => by simp) hs1
    simp only [one_mul] at hexp
    rw [← hexp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ s - 1),
      Complex.norm_exp] at hgt_s
    have hmax_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hprod_lt : (s - 1) * max M 1 < c / 2 := by
      have := (lt_div_iff₀ (mul_pos two_pos hmax_pos)).mp hsmall_s
      linarith
    have hgt_max : max M 1 < Real.exp (logEuler K m (fun _ => 1) s).re := by
      by_contra hle
      push Not at hle
      have : (s - 1) * Real.exp (logEuler K m (fun _ => 1) s).re ≤ (s - 1) * max M 1 :=
        mul_le_mul_of_nonneg_left hle (by linarith)
      linarith
    exact le_trans (le_max_left M 1) hgt_max.le
  rw [tendsto_atTop] at htend_exp ⊢
  intro B
  filter_upwards [htend_exp (Real.exp B)] with s hs
  exact Real.exp_le_exp.mp hs

/-- Base case `σ = 1` of weak Chebotarev: for any Galois number field `L / ℚ` and finite `bad`,
there exists a prime `p ∉ bad` and a ring homomorphism `r : 𝓞 L →+* AlgebraicClosure (ZMod p)`
with `∀ a, r a = r a ^ p`. -/
theorem chebotarev_order_one (L : Type) [Field L] [NumberField L]
    (bad : Finset ℕ) :
    ∃ (p : ℕ) (hp : p.Prime), p ∉ bad ∧
      letI : Fact p.Prime := ⟨hp⟩
      ∃ r : 𝓞 L →+* AlgebraicClosure (ZMod p), ∀ a : 𝓞 L, r a = r a ^ p := by
  -- Use `tendsto_re_logEuler_one_atTop` + `exists_bound_logEuler_sub_deg1` to find a degree-1 prime `P` with `absNorm P ∉ bad`.
  obtain ⟨B, hB⟩ := exists_bound_logEuler_sub_deg1 L 1
  have htend := tendsto_re_logEuler_one_atTop L (m := 1) (Or.inl rfl)
  -- The set of degree-1 primes with `absNorm P ∈ bad` is finite, so its sum is uniformly bounded for `s > 1`.
  let BadP : Set (PrimeDeg1 L 1) := {P | absNorm P.1.1 ∈ bad}
  have hfin_bad : BadP.Finite := by
    have hU : {I : Ideal (𝓞 L) | absNorm I ∈ bad} = ⋃ n ∈ bad, {I : Ideal (𝓞 L) | absNorm I = n} := by
      ext I; simp
    have hfin0 : {I : Ideal (𝓞 L) | absNorm I ∈ bad}.Finite := by
      rw [hU]; exact Set.Finite.biUnion bad.finite_toSet fun n _ => Ideal.finite_setOfPred_absNorm_eq n
    exact hfin0.preimage (f := fun P : PrimeDeg1 L 1 => P.1.1)
      (Function.Injective.injOn (fun (P₁ P₂ : PrimeDeg1 L 1) (h : P₁.1.1 = P₂.1.1) => Subtype.ext (Subtype.ext h)))
  let badFin : Finset (PrimeDeg1 L 1) := hfin_bad.toFinset
  have hbad_le : ∀ s : ℝ, 1 < s →
      (∑ P ∈ badFin, (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)).re ≤ (badFin.card : ℝ) := by
    intro s hs
    rw [Complex.re_sum]
    calc ∑ P ∈ badFin, ((((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)).re
        = ∑ P ∈ badFin, (absNorm P.1.1 : ℝ) ^ (-s) := by simp
      _ ≤ ∑ _P ∈ badFin, (1 : ℝ) := by
          refine Finset.sum_le_sum fun P _ => ?_
          have hge1 : (1 : ℝ) ≤ (absNorm P.1.1 : ℝ) := by exact_mod_cast P.2.pos
          calc (absNorm P.1.1 : ℝ) ^ (-s) ≤ (absNorm P.1.1 : ℝ) ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
            _ = 1 := Real.rpow_zero _
      _ = (badFin.card : ℝ) := by simp
  -- Pick `s > 1` where `(logEuler L 1 1 s).re > B + badFin.card + 1`.
  have hev := htend.eventually (Filter.Ioi_mem_atTop (B + (badFin.card : ℝ) + 1))
  obtain ⟨s, hs_big, hs_gt1⟩ := (hev.and self_mem_nhdsWithin).exists
  have hBs := hB (fun _ => 1) (fun _ => by simp) s (Set.mem_Ioi.mp hs_gt1)
  have hsum_deg1 : Summable (fun P : PrimeDeg1 L 1 => (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) := by
    simpa [one_mul] using hBs.1
  have hdiff_re : (logEuler L 1 (fun _ => 1) s).re -
      (∑' P : PrimeDeg1 L 1, (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)).re ≤ B := by
    have h1 := hBs.2
    simp only [one_mul] at h1
    calc (logEuler L 1 (fun _ => 1) s).re - (∑' P : PrimeDeg1 L 1, (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)).re
        = (logEuler L 1 (fun _ => 1) s - ∑' P : PrimeDeg1 L 1, (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)).re := rfl
      _ ≤ ‖logEuler L 1 (fun _ => 1) s - ∑' P : PrimeDeg1 L 1, (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)‖ :=
          Complex.re_le_norm _
      _ ≤ B := h1
  -- If every `P : PrimeDeg1 L 1` were in `badFin`, then the `tsum` would be `≤ badFin.card`, contradiction!
  have hex_good : ∃ P : PrimeDeg1 L 1, absNorm P.1.1 ∉ bad := by
    by_contra hall
    push Not at hall
    have hsub_all : ∀ P : PrimeDeg1 L 1, P ∈ badFin := fun P =>
      hfin_bad.mem_toFinset.mpr (hall P)
    have htsum_eq : ∑' P : PrimeDeg1 L 1, (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) =
        ∑ P ∈ badFin, (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) :=
      tsum_eq_sum fun P hP => absurd (hsub_all P) hP
    rw [htsum_eq] at hdiff_re
    have hle := hbad_le s (Set.mem_Ioi.mp hs_gt1)
    linarith
  obtain ⟨P, hP_not_bad⟩ := hex_good
  let p := absNorm P.1.1
  have hp : p.Prime := P.2
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, hP_not_bad, ?_⟩
  -- Since `absNorm P.1.1 = p` is prime, `𝓞 L ⧸ P.1.1 ≃+* ZMod p`!
  have : P.1.1.IsMaximal := P.1.2.1.isMaximal P.1.2.2.1
  let _ : Field (𝓞 L ⧸ P.1.1) := Ideal.Quotient.field P.1.1
  have : Finite (𝓞 L ⧸ P.1.1) := (Ideal.absNorm_ne_zero_iff P.1.1).mp (by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact P.1.2.2.1)
  cases nonempty_fintype (𝓞 L ⧸ P.1.1)
  have hcard : Fintype.card (𝓞 L ⧸ P.1.1) = p := by
    rw [← Nat.card_eq_fintype_card]; exact rfl
  let eZMod : (𝓞 L ⧸ P.1.1) ≃+* ZMod p := (ZMod.ringEquivOfPrime (𝓞 L ⧸ P.1.1) hp hcard).symm
  let r : 𝓞 L →+* AlgebraicClosure (ZMod p) :=
    (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).comp
      (eZMod.toRingHom.comp (Ideal.Quotient.mk P.1.1))
  refine ⟨r, fun a => ?_⟩
  change algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (eZMod (Ideal.Quotient.mk P.1.1 a)) =
    (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (eZMod (Ideal.Quotient.mk P.1.1 a))) ^ p
  rw [← map_pow, ZMod.pow_card]

end LogEuler

end Part3A

section Part3BFrob
open scoped BigOperators Classical Real
open NumberField Ideal

section Part3BHelpers

/-- If `m` is prime and `P` is a nonzero prime of `𝓞 K` with `Nat.Coprime (absNorm P) m`,
then `(m : 𝓞 K) ∉ P`. -/
lemma natCast_notMem_of_coprime_absNorm {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (hm : m.Prime) {P : Ideal (𝓞 K)} (hPp : P.IsPrime) (hP0 : P ≠ ⊥)
    (hcop : Nat.Coprime (absNorm P) m) : (m : 𝓞 K) ∉ P := by
  intro hmP
  have : P.IsMaximal := hPp.isMaximal hP0
  let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have : Finite (𝓞 K ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hP0)
  cases nonempty_fintype (𝓞 K ⧸ P)
  have hchar : (m : 𝓞 K ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact hmP
  have hcp : CharP (𝓞 K ⧸ P) m := by
    obtain ⟨q, hq⟩ := CharP.exists (𝓞 K ⧸ P)
    have hqm : q ∣ m := (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) q m).mp hchar
    have hq0 : q ≠ 0 := by
      intro hq0'
      have : CharP (𝓞 K ⧸ P) 0 := hq0' ▸ hq
      have : CharZero (𝓞 K ⧸ P) := CharP.charP_to_charZero (𝓞 K ⧸ P)
      exact hm.ne_zero (Nat.cast_eq_zero.mp hchar)
    have hq1 : q ≠ 1 := by
      intro hq1'
      have h10 : ((1 : ℕ) : 𝓞 K ⧸ P) = 0 :=
        (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) q 1).mpr (by rw [hq1'])
      rw [Nat.cast_one] at h10
      exact one_ne_zero h10
    have hqeq : q = m := (hm.eq_one_or_self_of_dvd q hqm).resolve_left hq1
    exact hqeq ▸ hq
  have : Fact m.Prime := ⟨hm⟩
  obtain ⟨k, _, hcard⟩ := FiniteField.card (𝓞 K ⧸ P) m
  have hmdvd : m ∣ absNorm P := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
    exact dvd_pow_self m k.ne_zero
  exact hm.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hmdvd (dvd_refl m))

/-- In any Galois extension of number fields `F₀ / E`, if `𝔔` lies over a nonzero prime `𝔮` of `𝓞 E`
with trivial inertia `𝔔.inertia (F₀ ≃ₐ[E] F₀) = ⊥`, then any arithmetic Frobenius `φ` at `𝔔`
has `orderOf φ = 𝔔.inertiaDeg (𝓞 E)`. -/
lemma orderOf_arithFrob_eq_inertiaDeg {E F₀ : Type*} [Field E] [NumberField E]
    [Field F₀] [NumberField F₀] [Algebra E F₀] [IsGalois E F₀]
    {𝔮 : Ideal (𝓞 E)} (h𝔮p : 𝔮.IsPrime) (h𝔮0 : 𝔮 ≠ ⊥)
    {𝔔 : Ideal (𝓞 F₀)} (h𝔔p : 𝔔.IsPrime) [hlo : 𝔔.LiesOver 𝔮]
    (hin : 𝔔.inertia (F₀ ≃ₐ[E] F₀) = ⊥)
    {φ : F₀ ≃ₐ[E] F₀} (hφ : IsArithFrobAt (𝓞 E) φ 𝔔) :
    orderOf φ = 𝔔.inertiaDeg (𝓞 E) := by
  have : 𝔮.IsMaximal := h𝔮p.isMaximal h𝔮0
  have h𝔔0 : 𝔔 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h𝔮0 𝔔
  have : 𝔔.IsMaximal := h𝔔p.isMaximal h𝔔0
  have : Module.Finite (𝓞 E) (𝓞 F₀) := IsIntegralClosure.finite (𝓞 E) E F₀ (𝓞 F₀)
  let _ : Field (𝓞 E ⧸ 𝔮) := Ideal.Quotient.field 𝔮
  let _ : Field (𝓞 F₀ ⧸ 𝔔) := Ideal.Quotient.field 𝔔
  have hfin_q : Finite (𝓞 E ⧸ 𝔮) := (Ideal.absNorm_ne_zero_iff 𝔮).mp (by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact h𝔮0)
  have hfin_Q : Finite (𝓞 F₀ ⧸ 𝔔) := (Ideal.absNorm_ne_zero_iff 𝔔).mp (by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact h𝔔0)
  cases nonempty_fintype (𝓞 E ⧸ 𝔮)
  cases nonempty_fintype (𝓞 F₀ ⧸ 𝔔)
  set q := Nat.card (𝓞 E ⧸ 𝔮)
  set f := 𝔔.inertiaDeg (𝓞 E)
  have hq_ge2 : 2 ≤ q := by
    rw [show q = Fintype.card (𝓞 E ⧸ 𝔮) from Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hf_pos : 0 < f := 𝔔.inertiaDeg_pos (𝓞 E)
  have hunder : 𝔔.under (𝓞 E) = 𝔮 := (Ideal.over_def 𝔔 𝔮).symm
  have hcard_Q : Fintype.card (𝓞 F₀ ⧸ 𝔔) = q ^ f := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔔 𝔮 h𝔮p h𝔮0,
      Ideal.inertiaDeg'_eq_inertiaDeg]
    rfl
  -- Action of `φ ^ k` on `𝓞 F₀ ⧸ 𝔔` is `y ↦ y ^ (q ^ k)`.
  have hpow_mk : ∀ (k : ℕ) (x : 𝓞 F₀),
      Ideal.Quotient.mk 𝔔 ((φ ^ k) • x) = (Ideal.Quotient.mk 𝔔 x) ^ (q ^ k) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', mul_smul]
      have hstep := hφ.mk_apply ((φ ^ k) • x)
      rw [hunder] at hstep
      change Ideal.Quotient.mk 𝔔 ((MulSemiringAction.toAlgHom (𝓞 E) (𝓞 F₀) φ) ((φ ^ k) • x)) = _
      rw [hstep]
      change (Ideal.Quotient.mk 𝔔 ((φ ^ k) • x)) ^ q = _
      rw [ih x, ← pow_mul, ← pow_succ]
  -- Step 1: `φ ^ f = 1`, so `orderOf φ ∣ f`.
  have hpow_f : φ ^ f = 1 := by
    have hmem : φ ^ f ∈ 𝔔.inertia (F₀ ≃ₐ[E] F₀) := by
      intro x
      change (φ ^ f) • x - x ∈ 𝔔
      rw [← Ideal.Quotient.eq, hpow_mk f x, ← hcard_Q, FiniteField.pow_card]
    rw [hin] at hmem
    exact hmem
  have hdvd : orderOf φ ∣ f := orderOf_dvd_of_pow_eq_one hpow_f
  have hle : orderOf φ ≤ f := Nat.le_of_dvd hf_pos hdvd
  -- Step 2: `f ≤ orderOf φ` using a generator of `(𝓞 F₀ ⧸ 𝔔)ˣ`.
  have hord_pos : 0 < orderOf φ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite φ)
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (𝓞 F₀ ⧸ 𝔔)ˣ)
  have hord_u : orderOf u = q ^ f - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard_Q]
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 F₀ ⧸ 𝔔)
  have hu_pow : (u : 𝓞 F₀ ⧸ 𝔔) ^ (q ^ orderOf φ) = (u : 𝓞 F₀ ⧸ 𝔔) := by
    rw [← hx, ← hpow_mk (orderOf φ) x, pow_orderOf_eq_one, one_smul]
  have hqpow_pos : 1 ≤ q ^ orderOf φ := Nat.one_le_pow _ _ (by omega)
  have hqpow_gt1 : 1 < q ^ orderOf φ :=
    Nat.one_lt_pow hord_pos.ne' (by omega)
  have hu_sub : u ^ (q ^ orderOf φ - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    have hmul : (u : 𝓞 F₀ ⧸ 𝔔) ^ (q ^ orderOf φ - 1) * (u : 𝓞 F₀ ⧸ 𝔔) = 1 * (u : 𝓞 F₀ ⧸ 𝔔) := by
      rw [← pow_succ, Nat.sub_add_cancel hqpow_pos, hu_pow, one_mul]
    exact mul_right_cancel₀ u.ne_zero hmul
  have hdvd_u : q ^ f - 1 ∣ q ^ orderOf φ - 1 := hord_u ▸ orderOf_dvd_of_pow_eq_one hu_sub
  have hsub_le : q ^ f - 1 ≤ q ^ orderOf φ - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hqpow_gt1) hdvd_u
  have hpow_le : q ^ f ≤ q ^ orderOf φ := by
    have hqf_ge1 : 1 ≤ q ^ f := Nat.one_le_pow _ _ (by omega)
    omega
  have hge : f ≤ orderOf φ := (Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp hpow_le
  omega

/-- Explicit cyclic characters of a finite cyclic group `G = ⟨g⟩` of order `n > 0`. -/
noncomputable def cycChar {G : Type*} [Group G] (g : G) {n : ℕ} (hn : 0 < n)
    (hord : orderOf g = n) (hgen : ∀ u : G, u ∈ Subgroup.zpowers g) (r : Fin n) : G →* ℂˣ := by
  have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hord ▸ pow_orderOf_eq_one g⟩
  have hpow_nat : ∀ u : G, ∃ k : ℕ, g ^ k = u := fun u =>
    hfin.mem_powers_iff_mem_zpowers.mpr (hgen u)
  have hwd : ∀ (k₁ k₂ : ℕ), g ^ k₁ = g ^ k₂ →
      Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * (k₁ : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * (k₂ : ℂ) / (n : ℂ)) := by
    intro k₁ k₂ h
    have hmod : k₁ ≡ k₂ [MOD n] := hord ▸ pow_eq_pow_iff_modEq.mp h
    rw [Complex.exp_eq_exp_iff_exists_int]
    have hdvd_int : (n : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
    obtain ⟨q, hq⟩ := hdvd_int
    refine ⟨(r.1 : ℤ) * q, ?_⟩
    have hqC : (k₁ : ℂ) - (k₂ : ℂ) = (n : ℂ) * (q : ℂ) := by exact_mod_cast hq
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hdiff : 2 * Real.pi * Complex.I * (r.1 : ℂ) * (k₁ : ℂ) / (n : ℂ) -
        2 * Real.pi * Complex.I * (r.1 : ℂ) * (k₂ : ℂ) / (n : ℂ) =
        ((r.1 : ℤ) * q : ℤ) * (2 * Real.pi * Complex.I) := by
      calc 2 * Real.pi * Complex.I * (r.1 : ℂ) * (k₁ : ℂ) / (n : ℂ) -
            2 * Real.pi * Complex.I * (r.1 : ℂ) * (k₂ : ℂ) / (n : ℂ)
          = 2 * Real.pi * Complex.I * (r.1 : ℂ) * ((k₁ : ℂ) - (k₂ : ℂ)) / (n : ℂ) := by ring
        _ = 2 * Real.pi * Complex.I * (r.1 : ℂ) * ((n : ℂ) * (q : ℂ)) / (n : ℂ) := by rw [hqC]
        _ = (r.1 : ℂ) * (q : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hnC]
        _ = ((r.1 : ℤ) * q : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    linear_combination hdiff
  refine
    { toFun := fun u =>
        Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) *
          ((Classical.choose (hpow_nat u) : ℕ) : ℂ) / (n : ℂ))) (Complex.exp_ne_zero _)
      map_one' := by
        apply Units.ext
        simp only [Units.val_mk0, Units.val_one]
        have hspec := Classical.choose_spec (hpow_nat 1)
        rw [hwd _ 0 (hspec.trans (pow_zero g).symm)]
        simp
      map_mul' := fun u₁ u₂ => by
        apply Units.ext
        simp only [Units.val_mk0, Units.val_mul]
        have h1 := Classical.choose_spec (hpow_nat u₁)
        have h2 := Classical.choose_spec (hpow_nat u₂)
        have h12 := Classical.choose_spec (hpow_nat (u₁ * u₂))
        have heq : g ^ Classical.choose (hpow_nat (u₁ * u₂)) =
            g ^ (Classical.choose (hpow_nat u₁) + Classical.choose (hpow_nat u₂)) := by
          rw [pow_add, h1, h2, h12]
        rw [hwd _ _ heq, ← Complex.exp_add]
        congr 1; push_cast; ring }

lemma cycChar_apply_pow {G : Type*} [Group G] (g : G) {n : ℕ} (hn : 0 < n)
    (hord : orderOf g = n) (hgen : ∀ u : G, u ∈ Subgroup.zpowers g) (r : Fin n) (k : ℕ) :
    (cycChar g hn hord hgen r (g ^ k) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * (k : ℂ) / (n : ℂ)) := by
  have h1 : (cycChar g hn hord hgen r (g ^ 1) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * (1 : ℂ) / (n : ℂ)) := by
    have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hord ▸ pow_orderOf_eq_one g⟩
    have hpow_nat : ∀ u : G, ∃ k : ℕ, g ^ k = u := fun u =>
      hfin.mem_powers_iff_mem_zpowers.mpr (hgen u)
    change Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) *
      ((Classical.choose (hpow_nat (g ^ 1)) : ℕ) : ℂ) / (n : ℂ)) = _
    have hspec := Classical.choose_spec (hpow_nat (g ^ 1))
    have hmod : Classical.choose (hpow_nat (g ^ 1)) ≡ 1 [MOD n] :=
      hord ▸ pow_eq_pow_iff_modEq.mp hspec
    rw [Complex.exp_eq_exp_iff_exists_int]
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
    refine ⟨(r.1 : ℤ) * q, ?_⟩
    have hqC : ((Classical.choose (hpow_nat (g ^ 1)) : ℕ) : ℂ) - (1 : ℂ) = (n : ℂ) * (q : ℂ) := by
      exact_mod_cast hq
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hdiff : 2 * Real.pi * Complex.I * (r.1 : ℂ) * ((Classical.choose (hpow_nat (g ^ 1)) : ℕ) : ℂ) / (n : ℂ) -
        2 * Real.pi * Complex.I * (r.1 : ℂ) * (1 : ℂ) / (n : ℂ) =
        ((r.1 : ℤ) * q : ℤ) * (2 * Real.pi * Complex.I) := by
      calc _ = 2 * Real.pi * Complex.I * (r.1 : ℂ) * (((Classical.choose (hpow_nat (g ^ 1)) : ℕ) : ℂ) - 1) / (n : ℂ) := by ring
        _ = 2 * Real.pi * Complex.I * (r.1 : ℂ) * ((n : ℂ) * (q : ℂ)) / (n : ℂ) := by rw [hqC]
        _ = (r.1 : ℂ) * (q : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hnC]
        _ = ((r.1 : ℤ) * q : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    linear_combination hdiff
  rw [map_pow, Units.val_pow_eq_pow_val]
  have h1' : (cycChar g hn hord hgen r g : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * (1 : ℂ) / (n : ℂ)) := by
    simpa only [pow_one] using h1
  rw [h1', ← Complex.exp_nat_mul]
  congr 1; ring

lemma cycChar_zero {G : Type*} [Group G] (g : G) {n : ℕ} (hn : 0 < n)
    (hord : orderOf g = n) (hgen : ∀ u : G, u ∈ Subgroup.zpowers g) :
    cycChar g hn hord hgen ⟨0, hn⟩ = 1 := by
  ext u
  have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hord ▸ pow_orderOf_eq_one g⟩
  obtain ⟨k, rfl⟩ := hfin.mem_powers_iff_mem_zpowers.mpr (hgen u)
  change (cycChar g hn hord hgen ⟨0, hn⟩ (g ^ k) : ℂ) = 1
  rw [cycChar_apply_pow]
  simp

lemma cycChar_gen_ne_one {G : Type*} [Group G] (g : G) {n : ℕ} (hn : 0 < n)
    (hord : orderOf g = n) (hgen : ∀ u : G, u ∈ Subgroup.zpowers g)
    {r : Fin n} (hr : r.1 ≠ 0) :
    cycChar g hn hord hgen r g ≠ 1 := by
  intro h
  have hC : (cycChar g hn hord hgen r (g ^ 1) : ℂ) = 1 := by
    rw [pow_one, h, Units.val_one]
  rw [cycChar_apply_pow, Complex.exp_eq_one_iff] at hC
  obtain ⟨q, hq⟩ := hC
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmul : (r.1 : ℂ) = (q : ℂ) * (n : ℂ) := by
    have h1 : (r.1 : ℂ) / (n : ℂ) * (2 * Real.pi * Complex.I) = (q : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination hq
    have h2 : (r.1 : ℂ) / (n : ℂ) = (q : ℂ) := mul_right_cancel₀ h2pi h1
    exact (div_eq_iff hnC).mp h2
  have hZ : (r.1 : ℤ) = q * (n : ℤ) := by exact_mod_cast hmul
  have hdvd : n ∣ r.1 := by
    have : (n : ℤ) ∣ (r.1 : ℤ) := ⟨q, by linarith⟩
    exact Int.natCast_dvd_natCast.mp this
  have hle : n ≤ r.1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hdvd
  omega

/-- Power-orthogonality for cyclic characters: `∑ r, (χ_r u)^k = n` if `orderOf u ∣ k`, else `0`. -/
lemma sum_cycChar_pow {G : Type*} [Group G] (g : G) {n : ℕ} (hn : 0 < n)
    (hord : orderOf g = n) (hgen : ∀ u : G, u ∈ Subgroup.zpowers g) (u : G) (k : ℕ) :
    ∑ r : Fin n, ((cycChar g hn hord hgen r u : ℂ)) ^ k =
      if orderOf u ∣ k then (n : ℂ) else 0 := by
  have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hord ▸ pow_orderOf_eq_one g⟩
  obtain ⟨t, rfl⟩ := hfin.mem_powers_iff_mem_zpowers.mpr (hgen u)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((t * k : ℕ) : ℂ) / (n : ℂ))
  have hterm : ∀ r : Fin n, ((cycChar g hn hord hgen r (g ^ t) : ℂ)) ^ k = ζ ^ r.1 := by
    intro r
    rw [cycChar_apply_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hterm]
  have hdvd_iff : orderOf (g ^ t) ∣ k ↔ n ∣ t * k := by
    rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord]
  simp only [hdvd_iff]
  split_ifs with hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have hζ1 : ζ = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨(q : ℤ), ?_⟩
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hqC : ((t * k : ℕ) : ℂ) = (n : ℂ) * (q : ℂ) := by exact_mod_cast hq
      rw [hqC]; field_simp [hnC]; push_cast; ring
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hmul : ((t * k : ℕ) : ℂ) = (q : ℂ) * (n : ℂ) := by
        have h1' : ((t * k : ℕ) : ℂ) / (n : ℂ) * (2 * Real.pi * Complex.I) =
            (q : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hq
        exact (div_eq_iff hnC).mp (mul_right_cancel₀ h2pi h1')
      have hZ : ((t * k : ℕ) : ℤ) = q * (n : ℤ) := by exact_mod_cast hmul
      exact hdvd (Int.natCast_dvd_natCast.mp ⟨q, by linarith⟩)
    have hζ_pow : ζ ^ n = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨((t * k : ℕ) : ℤ), ?_⟩
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hnC]; push_cast; ring
    have hgeom : (∑ r ∈ Finset.range n, ζ ^ r) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζ_pow, sub_self]
    have hsum_range : ∑ r ∈ Finset.range n, ζ ^ r = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
    rw [Fin.sum_univ_eq_sum_range (fun i => ζ ^ i) n]
    exact hsum_range

/-- Character orthogonality isolating the generator `g`:
`∑ r, (χ_r g)⁻¹ * (χ_r u) = n` if `u = g`, else `0`. -/
lemma sum_cycChar_orthog {G : Type*} [Group G] (g : G) {n : ℕ} (hn : 0 < n)
    (hord : orderOf g = n) (hgen : ∀ u : G, u ∈ Subgroup.zpowers g) (u : G) :
    ∑ r : Fin n, (((cycChar g hn hord hgen r g)⁻¹ : ℂˣ) : ℂ) * (cycChar g hn hord hgen r u : ℂ) =
      if u = g then (n : ℂ) else 0 := by
  have hrew : ∀ r : Fin n,
      (((cycChar g hn hord hgen r g)⁻¹ : ℂˣ) : ℂ) * (cycChar g hn hord hgen r u : ℂ) =
        ((cycChar g hn hord hgen r (g⁻¹ * u) : ℂ)) ^ 1 := by
    intro r
    rw [pow_one, ← Units.val_mul, ← map_inv, ← map_mul]
  simp_rw [hrew]
  rw [sum_cycChar_pow g hn hord hgen (g⁻¹ * u) 1]
  have hiff : orderOf (g⁻¹ * u) ∣ 1 ↔ u = g := by
    rw [Nat.dvd_one, orderOf_eq_one_iff, inv_mul_eq_one, eq_comm]
  simp [hiff]

/-- Given a prime `p`, a nonzero prime `𝔓` of `𝓞 L` containing `(p : 𝓞 L)` such that
`σ • a - a ^ p ∈ 𝔓` for all `a : 𝓞 L`, produce a ring homomorphism
`r : 𝓞 L →+* AlgebraicClosure (ZMod p)` satisfying `∀ a, r (σ • a) = r a ^ p`. -/
lemma exists_frob_ringHom_of_arithFrob {L : Type} [Field L] [NumberField L]
    (σ : L ≃ₐ[ℚ] L) {p : ℕ} (hp : p.Prime)
    (𝔓 : Ideal (𝓞 L)) (h𝔓p : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (hp_mem : (p : 𝓞 L) ∈ 𝔓)
    (hfrob : ∀ a : 𝓞 L, σ • a - a ^ p ∈ 𝔓) :
    letI : Fact p.Prime := ⟨hp⟩
    ∃ r : 𝓞 L →+* AlgebraicClosure (ZMod p), ∀ a : 𝓞 L, r (σ • a) = r a ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  have : 𝔓.IsMaximal := h𝔓p.isMaximal h𝔓0
  let _ : Field (𝓞 L ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  have : Finite (𝓞 L ⧸ 𝔓) := (Ideal.absNorm_ne_zero_iff 𝔓).mp (by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact h𝔓0)
  have hchar0 : (p : 𝓞 L ⧸ 𝔓) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]
    exact hp_mem
  have : CharP (𝓞 L ⧸ 𝔓) p := by
    obtain ⟨q, hq⟩ := CharP.exists (𝓞 L ⧸ 𝔓)
    have hqm : q ∣ p := (CharP.cast_eq_zero_iff (𝓞 L ⧸ 𝔓) q p).mp hchar0
    have hq0 : q ≠ 0 := by
      intro hq0'
      have : CharP (𝓞 L ⧸ 𝔓) 0 := hq0' ▸ hq
      have : CharZero (𝓞 L ⧸ 𝔓) := CharP.charP_to_charZero (𝓞 L ⧸ 𝔓)
      exact hp.ne_zero (Nat.cast_eq_zero.mp hchar0)
    have hq1 : q ≠ 1 := by
      intro hq1'
      have h10 : ((1 : ℕ) : 𝓞 L ⧸ 𝔓) = 0 :=
        (CharP.cast_eq_zero_iff (𝓞 L ⧸ 𝔓) q 1).mpr (by rw [hq1'])
      rw [Nat.cast_one] at h10
      exact one_ne_zero h10
    exact ((hp.eq_one_or_self_of_dvd q hqm).resolve_left hq1) ▸ hq
  let _ : Algebra (ZMod p) (𝓞 L ⧸ 𝔓) := (ZMod.castHom (dvd_refl p) (𝓞 L ⧸ 𝔓)).toAlgebra
  have : Module.Finite (ZMod p) (𝓞 L ⧸ 𝔓) := Module.Finite.of_finite
  have : Algebra.IsAlgebraic (ZMod p) (𝓞 L ⧸ 𝔓) := Algebra.IsAlgebraic.of_finite (ZMod p) (𝓞 L ⧸ 𝔓)
  let e : (𝓞 L ⧸ 𝔓) →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  let r : 𝓞 L →+* AlgebraicClosure (ZMod p) := e.toRingHom.comp (Ideal.Quotient.mk 𝔓)
  refine ⟨r, fun a => ?_⟩
  have hmk : Ideal.Quotient.mk 𝔓 (σ • a) = Ideal.Quotient.mk 𝔓 (a ^ p) :=
    Ideal.Quotient.eq.mpr (hfrob a)
  change e (Ideal.Quotient.mk 𝔓 (σ • a)) = (e (Ideal.Quotient.mk 𝔓 a)) ^ p
  rw [hmk, map_pow, map_pow]

end Part3BHelpers

end Part3BFrob

/- ### Part 3B (Final): L-series Bridge, Crossing Splitting, Non-vanishing, and Weak Chebotarev -/

section ChebotarevFinish

open scoped BigOperators Classical Real
open NumberField Ideal Filter Topology nonZeroDivisors

/-- Bridge between Part 3A's `tsum` over `IdealCop K m` and Part 1's `coprimeClassLSeries K m ψ`. -/
lemma tsum_idealCop_eq_coprimeClassLSeries (K : Type*) [Field K] [NumberField K]
    (m : ℕ) (ψ : ClassGroup (𝓞 K) →* ℂˣ) {s : ℝ} (hs : 1 < s) :
    (∑' I : IdealCop K m, (ψ (ClassGroup.mk0 I.1) : ℂ) * (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) =
      coprimeClassLSeries K m ψ (s : ℂ) := by
  have hsum_norm : Summable (fun I : IdealCop K m =>
      ‖(ψ (ClassGroup.mk0 I.1) : ℂ) * (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)‖) := by
    have h0 := (summable_absNorm_rpow_neg K hs).comp_injective
      (i := fun I : IdealCop K m => I.1) (fun _ _ h => Subtype.ext h)
    refine h0.congr fun I => ?_
    change (absNorm I.1.1 : ℝ) ^ (-s) = _
    rw [norm_mul, norm_classGroup_char_eq_one, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hsum := hsum_norm.of_norm
  let e : (Σ n : ℕ, {I : IdealCop K m // absNorm I.1.1 = n}) ≃ IdealCop K m :=
    Equiv.sigmaFiberEquiv (fun I : IdealCop K m => absNorm I.1.1)
  have hsum_e : Summable (fun c : Σ n : ℕ, {I : IdealCop K m // absNorm I.1.1 = n} =>
      (ψ (ClassGroup.mk0 (e c).1) : ℂ) * (((absNorm (e c).1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) :=
    hsum.comp_injective e.injective
  rw [← e.tsum_eq, hsum_e.tsum_sigma, coprimeClassLSeries, LSeries]
  refine tsum_congr fun n => ?_
  by_cases hbad : n = 0 ∨ ¬ Nat.Coprime n m
  · have hempty : IsEmpty {I : IdealCop K m // absNorm I.1.1 = n} := by
      refine ⟨fun ⟨I, hI⟩ => ?_⟩
      rcases hbad with rfl | hnc
      · exact nonZeroDivisors.ne_zero I.1.2 (Ideal.absNorm_eq_zero_iff.mp hI)
      · exact hnc (hI ▸ I.2)
    rw [tsum_empty]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn.ne', coprimeClassCoeff, if_pos hbad, zero_div]
  · push Not at hbad
    obtain ⟨hn0, hcop⟩ := hbad
    rw [LSeries.term_of_ne_zero hn0, coprimeClassCoeff, if_neg (by push Not; exact ⟨hn0, hcop⟩)]
    let eN : {I : IdealCop K m // absNorm I.1.1 = n} ≃ {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n} :=
      { toFun := fun I => ⟨I.1.1, I.2⟩
        invFun := fun I => ⟨⟨I.1, I.2.symm ▸ hcop⟩, I.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let _ := fintypeNormEq K n
    rw [← eN.symm.tsum_eq, tsum_fintype]
    have hterm : ∀ I : {I : (Ideal (𝓞 K))⁰ // absNorm I.1 = n},
        (ψ (ClassGroup.mk0 (e ⟨n, eN.symm I⟩).1) : ℂ) *
          (((absNorm (e ⟨n, eN.symm I⟩).1.1 : ℝ) ^ (-s) : ℝ) : ℂ) =
        (ψ (ClassGroup.mk0 I.1) : ℂ) * ((n : ℂ) ^ (s : ℂ))⁻¹ := by
      intro I
      change (ψ (ClassGroup.mk0 I.1) : ℂ) * (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) = _
      rw [I.2, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast,
        Complex.ofReal_neg, Complex.cpow_neg]
    simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv]

/-- In the cyclotomic crossing tower, any prime `𝔮 : PrimeCop E m` is unramified in `M' / E`
(trivial inertia at every `𝔔' ∣ 𝔮`) and has a Frobenius `φ : M' ≃ₐ[E] M'` whose cyclotomic
coordinate equals `ZMod.unitOfCoprime (absNorm 𝔮.1) 𝔮.2.2.2`. -/
lemma crossing_inertia_M'_eq_bot (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (σ : L ≃ₐ[ℚ] L) {m : ℕ} (hm : m.Prime)
    (hunr : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(m : ℤ)}))
    [NeZero m] [Fact m.Prime]
    (G_E : Subgroup (CyclotomicField m L ≃ₐ[fixedBySigma L σ] CyclotomicField m L))
    (hGE_inj2 : ∀ g ∈ G_E, (galCrossingEquiv L σ hm hunr g).2 = 1 → g = 1)
    [IsGalois (fixedBySigma L σ) (CyclotomicField m L)]
    [IsGalois (IntermediateField.fixedField G_E) (CyclotomicField m L)]
    (𝔮 : PrimeCop (IntermediateField.fixedField G_E) m)
    (𝔔' : Ideal (𝓞 (CyclotomicField m L))) [h𝔔'p : 𝔔'.IsPrime] [hlo : 𝔔'.LiesOver 𝔮.1] :
    let E := IntermediateField.fixedField G_E
    let M' := CyclotomicField m L
    𝔔'.inertia (M' ≃ₐ[E] M') = ⊥ ∧
      ∃ φ : M' ≃ₐ[E] M', IsArithFrobAt (𝓞 E) φ 𝔔' ∧
        (galCrossingEquiv L σ hm hunr (φ.restrictScalars (fixedBySigma L σ))).2 =
          ZMod.unitOfCoprime (absNorm 𝔮.1) 𝔮.2.2.2 := by
  let K := fixedBySigma L σ
  let M' := CyclotomicField m L
  let E : IntermediateField K M' := IntermediateField.fixedField G_E
  let Φ := galCrossingEquiv L σ hm hunr
  have hm_not_q : (m : 𝓞 E) ∉ 𝔮.1 :=
    natCast_notMem_of_coprime_absNorm hm 𝔮.2.1 𝔮.2.2.1 𝔮.2.2.2
  have hm_not_Q' : (m : 𝓞 M') ∉ 𝔔' := by
    intro hmem
    apply hm_not_q
    rw [Ideal.over_def 𝔔' 𝔮.1]
    change algebraMap (𝓞 E) (𝓞 M') (m : 𝓞 E) ∈ 𝔔'
    simpa only [map_natCast] using hmem
  let ζ : M' := IsCyclotomicExtension.zeta m L M'
  have hζ : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m L M'
  have hζ_int : IsIntegral ℤ ζ := by
    refine ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm.ne_zero, ?_⟩
    simp [hζ.pow_eq_one]
  let ζO : 𝓞 M' := ⟨ζ, hζ_int⟩
  have hζO_pow : ζO ^ m = 1 := by
    apply Subtype.ext
    change ζ ^ m = 1
    exact hζ.pow_eq_one
  -- Step 1: `𝔔'.inertia (M' ≃ₐ[E] M') = ⊥`.
  have hin : 𝔔'.inertia (M' ≃ₐ[E] M') = ⊥ := by
    ext g
    simp only [Subgroup.mem_bot]
    refine ⟨fun hg => ?_, fun hg => hg ▸ Subgroup.one_mem _⟩
    have hg_GE : g.restrictScalars K ∈ G_E := by
      have hmem : g.restrictScalars K ∈ IntermediateField.fixingSubgroup E := fun x => g.commutes x
      rwa [IntermediateField.fixingSubgroup_fixedField] at hmem
    set u := (Φ (g.restrictScalars K)).2
    set k := (u : ZMod m).val
    have hk_lt : k < m := ZMod.val_lt _
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      have hu0 : (u : ZMod m) = 0 := by
        rw [← ZMod.natCast_zmod_val (u : ZMod m)]
        change (k : ZMod m) = 0
        rw [hk0, Nat.cast_zero]
      exact u.ne_zero hu0
    have hgζ : g • ζO = ζO ^ k := by
      apply Subtype.ext
      change g ζ = ζ ^ k
      exact galCrossingEquiv_snd_spec L σ hm hunr (g.restrictScalars K)
    have hdiff : ζO ^ k - ζO ∈ 𝔔' := by
      rw [← hgζ]; exact hg ζO
    have hmul : ζO * (ζO ^ (k - 1) - 1) ∈ 𝔔' := by
      have : ζO * (ζO ^ (k - 1) - 1) = ζO ^ k - ζO := by
        rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk_ne0)]
      rwa [this]
    have hζ_not : ζO ∉ 𝔔' := fun h =>
      h𝔔'p.ne_top ((Ideal.eq_top_iff_one 𝔔').mpr (hζO_pow ▸ 𝔔'.pow_mem_of_mem h m hm.pos))
    have hpow_sub : ζO ^ (k - 1) - 1 ∈ 𝔔' :=
      (h𝔔'p.mem_or_mem hmul).resolve_left hζ_not
    have hk1 : k = 1 := by
      by_contra hne1
      have hsub_pos : 0 < k - 1 := by omega
      have hsub_lt : k - 1 < m := by omega
      have hne_one : ζO ^ (k - 1) - 1 ≠ 0 := by
        intro h0
        have h1 : ζ ^ (k - 1) = 1 := congrArg Subtype.val (sub_eq_zero.mp h0)
        have hdvd := hζ.dvd_of_pow_eq_one (k - 1) h1
        have := Nat.le_of_dvd hsub_pos hdvd
        omega
      have hgeom : (∑ j ∈ Finset.range m, (ζO ^ (k - 1)) ^ j) * (ζO ^ (k - 1) - 1) = 0 := by
        rw [geom_sum_mul, ← pow_mul, mul_comm (k - 1) m, pow_mul, hζO_pow, one_pow, sub_self]
      have hsum0 : ∑ j ∈ Finset.range m, (ζO ^ (k - 1)) ^ j = 0 :=
        (mul_eq_zero.mp hgeom).resolve_right hne_one
      have hmk1 : Ideal.Quotient.mk 𝔔' (ζO ^ (k - 1)) = 1 := by
        rw [← map_one (Ideal.Quotient.mk 𝔔'), Ideal.Quotient.eq]
        exact hpow_sub
      have hmk_m : (m : 𝓞 M' ⧸ 𝔔') = 0 := by
        have h0 := congrArg (Ideal.Quotient.mk 𝔔') hsum0
        rw [map_zero, map_sum] at h0
        have hsum1 : ∑ j ∈ Finset.range m, Ideal.Quotient.mk 𝔔' ((ζO ^ (k - 1)) ^ j) =
            ∑ _j ∈ Finset.range m, (1 : 𝓞 M' ⧸ 𝔔') :=
          Finset.sum_congr rfl fun j _ => by rw [map_pow, hmk1, one_pow]
        rw [hsum1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
        exact h0
      exact hm_not_Q' ((Ideal.Quotient.eq_zero_iff_mem).mp (by simpa only [map_natCast] using hmk_m))
    have hu1 : u = 1 := by
      apply Units.ext
      rw [Units.val_one, ← ZMod.natCast_zmod_val (u : ZMod m)]
      change (k : ZMod m) = 1
      rw [hk1, Nat.cast_one]
    have hgK1 : g.restrictScalars K = 1 := hGE_inj2 _ hg_GE hu1
    exact AlgEquiv.ext fun x => AlgEquiv.congr_fun hgK1 x
  -- Step 2: Frobenius existence & cyclotomic coordinate identification.
  have h𝔔'ne : 𝔔' ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔮.2.2.1 𝔔'
  have : Finite (𝓞 M' ⧸ 𝔔') := (Ideal.absNorm_ne_zero_iff 𝔔').mp (by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact h𝔔'ne)
  have : Algebra.IsInvariant (𝓞 E) (𝓞 M') (M' ≃ₐ[E] M') := IsGaloisGroup.isInvariant
  obtain ⟨φ, hφ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 E) (M' ≃ₐ[E] M') 𝔔'
  refine ⟨hin, φ, hφ, ?_⟩
  have hφζO := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hφ hζO_pow hm_not_Q'
  have hunder : 𝔔'.under (𝓞 E) = 𝔮.1 := (Ideal.over_def 𝔔' 𝔮.1).symm
  rw [hunder] at hφζO
  have hφζ1 : φ ζ = ζ ^ (absNorm 𝔮.1) := congrArg Subtype.val hφζO
  have hφζ2 : φ ζ = ζ ^ ((Φ (φ.restrictScalars K)).2 : ZMod m).val :=
    galCrossingEquiv_snd_spec L σ hm hunr (φ.restrictScalars K)
  have hmod : ((Φ (φ.restrictScalars K)).2 : ZMod m).val ≡ absNorm 𝔮.1 [MOD m] := by
    have hpow_mod : ζ ^ (absNorm 𝔮.1) = ζ ^ (absNorm 𝔮.1 % m) := by
      conv_lhs => rw [← Nat.div_add_mod (absNorm 𝔮.1) m, pow_add, pow_mul, hζ.pow_eq_one,
        one_pow, one_mul]
    have hval_eq : ((Φ (φ.restrictScalars K)).2 : ZMod m).val = absNorm 𝔮.1 % m :=
      hζ.pow_inj (ZMod.val_lt _) (Nat.mod_lt _ hm.pos) (hφζ2.symm.trans (hφζ1.trans hpow_mod))
    rw [Nat.ModEq, hval_eq, Nat.mod_mod]
  apply Units.ext
  rw [ZMod.coe_unitOfCoprime, ← ZMod.natCast_zmod_val ((Φ (φ.restrictScalars K)).2 : ZMod m)]
  exact (ZMod.natCast_eq_natCast_iff _ _ m).mpr hmod

/-- Splitting data for any Galois subextension `E ⊆ F₀ ⊆ M'` at a prime `𝔮` of `𝓞 E`
that is unramified in `M' / E` with arithmetic Frobenius `φ` at `𝔔' ∣ 𝔮`. -/
lemma splitting_of_subextension {E F₀ M' : Type*} [Field E] [NumberField E]
    [Field F₀] [NumberField F₀] [Field M'] [NumberField M']
    [Algebra E F₀] [Algebra F₀ M'] [Algebra E M'] [IsScalarTower E F₀ M']
    [IsGalois E F₀] [IsGalois E M']
    {𝔮 : Ideal (𝓞 E)} (h𝔮p : 𝔮.IsPrime) (h𝔮0 : 𝔮 ≠ ⊥)
    {𝔔' : Ideal (𝓞 M')} [h𝔔'p : 𝔔'.IsPrime] [hlo : 𝔔'.LiesOver 𝔮]
    (hin : 𝔔'.inertia (M' ≃ₐ[E] M') = ⊥)
    {φ : M' ≃ₐ[E] M'} (hφ : IsArithFrobAt (𝓞 E) φ 𝔔') :
    let 𝔔₀ := 𝔔'.under (𝓞 F₀)
    let φ₀ := φ.restrictNormal F₀
    𝔔₀.IsPrime ∧ 𝔔₀.LiesOver 𝔮 ∧ 𝔔₀.inertia (F₀ ≃ₐ[E] F₀) = ⊥ ∧
      IsArithFrobAt (𝓞 E) φ₀ 𝔔₀ ∧
      (𝔮.primesOver (𝓞 F₀)).ncard * orderOf φ₀ = Module.finrank E F₀ ∧
      ∀ 𝔔₁ ∈ 𝔮.primesOver (𝓞 F₀), absNorm 𝔔₁ = (absNorm 𝔮) ^ (orderOf φ₀) := by
  let 𝔔₀ : Ideal (𝓞 F₀) := 𝔔'.under (𝓞 F₀)
  let φ₀ : F₀ ≃ₐ[E] F₀ := φ.restrictNormal F₀
  have h𝔔₀p : 𝔔₀.IsPrime := inferInstance
  have h𝔔₀lo : 𝔔₀.LiesOver 𝔮 := Ideal.LiesOver.tower_bot 𝔔' 𝔔₀ 𝔮
  have : 𝔮.IsMaximal := h𝔮p.isMaximal h𝔮0
  have h𝔔₀ne : 𝔔₀ ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h𝔮0 𝔔₀
  have : 𝔔₀.IsMaximal := h𝔔₀p.isMaximal h𝔔₀ne
  have : Module.Finite (𝓞 E) (𝓞 M') := IsIntegralClosure.finite (𝓞 E) E M' (𝓞 M')
  have : Module.Finite (𝓞 E) (𝓞 F₀) := IsIntegralClosure.finite (𝓞 E) E F₀ (𝓞 F₀)
  have : Module.Finite (𝓞 F₀) (𝓞 M') := IsIntegralClosure.finite (𝓞 F₀) F₀ M' (𝓞 M')
  have : Finite (𝓞 E ⧸ 𝔮) := (Ideal.absNorm_ne_zero_iff 𝔮).mp (by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact h𝔮0)
  have : Finite 𝔮.ResidueField :=
    Finite.of_surjective _ 𝔮.bijective_algebraMap_quotient_residueField.surjective
  have heM' : Ideal.ramificationIdx 𝔔' (𝓞 E) = 1 := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx 𝔮 𝔔' (M' ≃ₐ[E] M'),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := M' ≃ₐ[E] M') 𝔮 𝔔', hin]
    exact Nat.card_unique
  have htow : Ideal.ramificationIdx 𝔔' (𝓞 E) =
      Ideal.ramificationIdx 𝔔₀ (𝓞 E) * Ideal.ramificationIdx 𝔔' (𝓞 F₀) :=
    Ideal.ramificationIdx_tower 𝔔₀ 𝔔'
  have heF₀ : Ideal.ramificationIdx 𝔔₀ (𝓞 E) = 1 := by
    rw [heM'] at htow
    exact (mul_eq_one.mp htow.symm).1
  have hinF₀ : 𝔔₀.inertia (F₀ ≃ₐ[E] F₀) = ⊥ := by
    have hcard : Nat.card (𝔔₀.inertia (F₀ ≃ₐ[E] F₀)) = 1 := by
      rw [Ideal.card_inertia_eq_ramificationIdxIn 𝔮 𝔔₀,
        Ideal.ramificationIdxIn_eq_ramificationIdx 𝔮 𝔔₀ (F₀ ≃ₐ[E] F₀), heF₀]
    ext g
    simp only [Subgroup.mem_bot]
    refine ⟨fun hg => ?_, fun hg => hg ▸ Subgroup.one_mem _⟩
    exact congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp hcard).1.elim ⟨g, hg⟩ ⟨1, Subgroup.one_mem _⟩)
  have hφ₀ : IsArithFrobAt (𝓞 E) φ₀ 𝔔₀ := by
    intro x
    have hunder : 𝔔₀.under (𝓞 E) = 𝔔'.under (𝓞 E) :=
      (Ideal.over_def 𝔔₀ 𝔮).symm.trans (Ideal.over_def 𝔔' 𝔮)
    change algebraMap (𝓞 F₀) (𝓞 M') (φ₀ • x - x ^ Nat.card (𝓞 E ⧸ 𝔔₀.under (𝓞 E))) ∈ 𝔔'
    have hcomm : algebraMap (𝓞 F₀) (𝓞 M') (φ₀ • x) = φ • (algebraMap (𝓞 F₀) (𝓞 M') x) := by
      apply Subtype.ext
      change algebraMap F₀ M' (φ.restrictNormal F₀ (x : F₀)) = φ (algebraMap F₀ M' (x : F₀))
      exact AlgEquiv.restrictNormal_commutes φ F₀ (x : F₀)
    rw [map_sub, map_pow, hcomm, hunder]
    exact hφ (algebraMap (𝓞 F₀) (𝓞 M') x)
  have hfF₀ : 𝔔₀.inertiaDeg (𝓞 E) = orderOf φ₀ :=
    (orderOf_arithFrob_eq_inertiaDeg h𝔮p h𝔮0 h𝔔₀p hinF₀ hφ₀).symm
  have hfund : (𝔮.primesOver (𝓞 F₀)).ncard * orderOf φ₀ = Module.finrank E F₀ := by
    have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn 𝔮 (𝓞 F₀) (F₀ ≃ₐ[E] F₀)
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx 𝔮 𝔔₀ (F₀ ≃ₐ[E] F₀), heF₀, one_mul,
      Ideal.inertiaDegIn_eq_inertiaDeg 𝔮 𝔔₀ (F₀ ≃ₐ[E] F₀), hfF₀,
      IsGalois.card_aut_eq_finrank E F₀] at h
    exact h
  have habs : ∀ 𝔔₁ ∈ 𝔮.primesOver (𝓞 F₀), absNorm 𝔔₁ = (absNorm 𝔮) ^ (orderOf φ₀) := by
    intro 𝔔₁ h𝔔₁
    have : 𝔔₁.IsPrime := h𝔔₁.1
    have : 𝔔₁.LiesOver 𝔮 := h𝔔₁.2
    have h𝔔₁ne : 𝔔₁ ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h𝔮0 𝔔₁
    have : 𝔔₁.IsMaximal := h𝔔₁.1.isMaximal h𝔔₁ne
    rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔔₁ 𝔮 h𝔮p h𝔮0,
      Ideal.inertiaDeg'_eq_inertiaDeg,
      Ideal.inertiaDeg_eq_of_isGaloisGroup 𝔮 𝔔₁ 𝔔₀ (F₀ ≃ₐ[E] F₀), hfF₀]
  exact ⟨h𝔔₀p, h𝔔₀lo, hinF₀, hφ₀, hfund, habs⟩

/-- Fiberwise grouping of `logEuler F₀ m 1 s` over primes `𝔮 : PrimeCop E m` when every prime
above `𝔮` has absolute norm `(absNorm 𝔮) ^ (f 𝔮)`. -/
lemma logEuler_eq_tsum_under (E F₀ : Type*) [Field E] [NumberField E] [Field F₀] [NumberField F₀]
    [Algebra E F₀] {m : ℕ} {s : ℝ} (hs : 1 < s)
    (f : PrimeCop E m → ℕ)
    (habs : ∀ (𝔮 : PrimeCop E m) (𝔔 : Ideal (𝓞 F₀)),
      𝔔 ∈ 𝔮.1.primesOver (𝓞 F₀) → absNorm 𝔔 = (absNorm 𝔮.1) ^ (f 𝔮)) :
    logEuler F₀ m (fun _ => 1) s =
      ∑' 𝔮 : PrimeCop E m, ((𝔮.1.primesOver (𝓞 F₀)).ncard : ℂ) *
        ∑' j : ℕ, (((((j + 1 : ℕ) : ℝ)⁻¹ *
          ((((absNorm 𝔮.1) ^ (f 𝔮) : ℕ) : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * s)))) : ℝ) : ℂ) := by
  have : Module.Finite (𝓞 E) (𝓞 F₀) := IsIntegralClosure.finite (𝓞 E) E F₀ (𝓞 F₀)
  have hsum_F₀ := (summable_norm_logEulerTerm F₀ m (f := fun _ => 1) (fun _ => by simp) hs).of_norm
  let underE : PrimeCop F₀ m → PrimeCop E m := fun 𝔔 =>
    have h𝔔p : 𝔔.1.IsPrime := 𝔔.2.1
    have hq_ne : 𝔔.1.under (𝓞 E) ≠ ⊥ := by
      intro hbot
      have : 𝔔.1.LiesOver (⊥ : Ideal (𝓞 E)) := ⟨hbot.symm⟩
      exact 𝔔.2.2.1 (Ideal.eq_bot_of_liesOver_bot (𝓞 E) 𝔔.1)
    have hq_cop : Nat.Coprime (absNorm (𝔔.1.under (𝓞 E))) m := by
      have : 𝔔.1.LiesOver (𝔔.1.under (𝓞 E)) := ⟨rfl⟩
      have hpow := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔔.1 (𝔔.1.under (𝓞 E)) inferInstance hq_ne
      have hdvd : absNorm (𝔔.1.under (𝓞 E)) ∣ absNorm 𝔔.1 := by
        rw [hpow]
        exact dvd_pow_self _ (Ideal.inertiaDeg'_pos' (𝔔.1.under (𝓞 E)) 𝔔.1).ne'
      exact 𝔔.2.2.2.coprime_dvd_left hdvd
    ⟨𝔔.1.under (𝓞 E), inferInstance, hq_ne, hq_cop⟩
  rw [logEuler, hsum_F₀.tsum_prod]
  let eFib : (Σ 𝔮 : PrimeCop E m, {𝔔 : PrimeCop F₀ m // underE 𝔔 = 𝔮}) ≃ PrimeCop F₀ m :=
    Equiv.sigmaFiberEquiv underE
  have hsum_outer : Summable (fun 𝔔 : PrimeCop F₀ m =>
      ∑' j : ℕ, logEulerTerm F₀ m (fun _ => 1) s (𝔔, j)) := hsum_F₀.prod
  have hsum_fib : Summable (fun c : Σ 𝔮 : PrimeCop E m, {𝔔 : PrimeCop F₀ m // underE 𝔔 = 𝔮} =>
      ∑' j : ℕ, logEulerTerm F₀ m (fun _ => 1) s (eFib c, j)) :=
    hsum_outer.comp_injective eFib.injective
  rw [← eFib.tsum_eq, hsum_fib.tsum_sigma]
  refine tsum_congr fun 𝔮 => ?_
  let eOver : {𝔔 : PrimeCop F₀ m // underE 𝔔 = 𝔮} ≃ 𝔮.1.primesOver (𝓞 F₀) :=
    { toFun := fun ⟨𝔔, hEq⟩ => ⟨𝔔.1, 𝔔.2.1, ⟨(congrArg Subtype.val hEq).symm⟩⟩
      invFun := fun ⟨𝔔, h𝔔p, h𝔔lo⟩ =>
        have h𝔔ne : 𝔔 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔮.2.2.1 𝔔
        have h𝔔cop : Nat.Coprime (absNorm 𝔔) m := by
          rw [habs 𝔮 𝔔 ⟨h𝔔p, h𝔔lo⟩]; exact 𝔮.2.2.2.pow_left _
        ⟨⟨𝔔, h𝔔p, h𝔔ne, h𝔔cop⟩, Subtype.ext (Ideal.over_def 𝔔 𝔮.1).symm⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have h𝔮p : 𝔮.1.IsPrime := 𝔮.2.1
  have hfin_over : (𝔮.1.primesOver (𝓞 F₀)).Finite := Algebra.QuasiFinite.finite_primesOver 𝔮.1
  have : Fintype (𝔮.1.primesOver (𝓞 F₀)) := hfin_over.fintype
  have : Fintype {𝔔 : PrimeCop F₀ m // underE 𝔔 = 𝔮} := Fintype.ofEquiv _ eOver.symm
  rw [tsum_fintype]
  have hterm : ∀ 𝔔 : {𝔔 : PrimeCop F₀ m // underE 𝔔 = 𝔮},
      (∑' j : ℕ, logEulerTerm F₀ m (fun _ => 1) s ((eFib ⟨𝔮, 𝔔⟩), j)) =
        ∑' j : ℕ, (((((j + 1 : ℕ) : ℝ)⁻¹ *
          ((((absNorm 𝔮.1) ^ (f 𝔮) : ℕ) : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * s)))) : ℝ) : ℂ) := by
    intro 𝔔
    have hnorm : absNorm (eFib ⟨𝔮, 𝔔⟩).1 = (absNorm 𝔮.1) ^ (f 𝔮) :=
      habs 𝔮 𝔔.1.1 ⟨𝔔.1.2.1, ⟨(congrArg Subtype.val 𝔔.2).symm⟩⟩
    refine tsum_congr fun j => ?_
    simp only [logEulerTerm, one_mul, hnorm]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  rw [Fintype.card_congr eOver, Set.fintypeCard_eq_ncard]

/-- Log-Euler factorization `∑ r, logEuler E m (f_r) s = logEuler M m 1 s` for a cyclic extension `M / E`. -/
lemma sum_logEuler_eq_logEuler_M {E M : Type*} [Field E] [NumberField E] [Field M] [NumberField M]
    [Algebra E M] {m n : ℕ} (hn : 0 < n)
    {G : Type*} [Group G] (q_a : G) (hord : orderOf q_a = n)
    (hgen : ∀ u : G, u ∈ Subgroup.zpowers q_a)
    (u_of : ∀ (I : (Ideal (𝓞 E))⁰), Nat.Coprime (absNorm I.1) m → G)
    (hu_pow : ∀ (𝔮 : PrimeCop E m) (k : ℕ) (hcop : Nat.Coprime (absNorm (primePowIdeal 𝔮 k).1) m),
      u_of (primePowIdeal 𝔮 k) hcop = (u_of (primeCopToIdeal 𝔮) 𝔮.2.2.2) ^ (k + 1))
    (hsplit_card : ∀ 𝔮 : PrimeCop E m,
      (𝔮.1.primesOver (𝓞 M)).ncard * orderOf (u_of (primeCopToIdeal 𝔮) 𝔮.2.2.2) = n)
    (hsplit_norm : ∀ (𝔮 : PrimeCop E m) (𝔔 : Ideal (𝓞 M)),
      𝔔 ∈ 𝔮.1.primesOver (𝓞 M) →
        absNorm 𝔔 = (absNorm 𝔮.1) ^ (orderOf (u_of (primeCopToIdeal 𝔮) 𝔮.2.2.2)))
    {s : ℝ} (hs : 1 < s) :
    let f_char : Fin n → (Ideal (𝓞 E))⁰ → ℂ := fun r I =>
      if hcop : Nat.Coprime (absNorm I.1) m then (cycChar q_a hn hord hgen r (u_of I hcop) : ℂ) else 0
    ∑ r : Fin n, logEuler E m (f_char r) s = logEuler M m (fun _ => 1) s := by
  intro f_char
  have hnorm_chi : ∀ (r : Fin n) (u : G), ‖(cycChar q_a hn hord hgen r u : ℂ)‖ = 1 := by
    intro r u
    have hfin : IsOfFinOrder q_a := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hord ▸ pow_orderOf_eq_one q_a⟩
    obtain ⟨t, rfl⟩ := hfin.mem_powers_iff_mem_zpowers.mpr (hgen u)
    rw [cycChar_apply_pow]
    have harg : 2 * Real.pi * Complex.I * (r.1 : ℂ) * (t : ℂ) / (n : ℂ) =
        ((2 * Real.pi * (r.1 : ℝ) * (t : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hf_norm : ∀ (r : Fin n) (I : (Ideal (𝓞 E))⁰), ‖f_char r I‖ ≤ 1 := by
    intro r I
    simp only [f_char]
    split_ifs
    · rw [hnorm_chi]
    · simp
  have hsum_r : ∀ r : Fin n, Summable (fun Pk : PrimeCop E m × ℕ => logEulerTerm E m (f_char r) s Pk) :=
    fun r => (summable_norm_logEulerTerm E m (hf_norm r) hs).of_norm
  have hsum_fin : Summable (fun Pk : PrimeCop E m × ℕ => ∑ r : Fin n, logEulerTerm E m (f_char r) s Pk) :=
    (hasSum_sum fun r _ => (hsum_r r).hasSum).summable
  rw [logEuler_eq_tsum_under E M hs (fun 𝔮 => orderOf (u_of (primeCopToIdeal 𝔮) 𝔮.2.2.2)) hsplit_norm]
  simp only [logEuler]
  rw [← Summable.tsum_finsetSum (fun r _ => hsum_r r), hsum_fin.tsum_prod]
  refine tsum_congr fun 𝔮 => ?_
  set u := u_of (primeCopToIdeal 𝔮) 𝔮.2.2.2
  set f := orderOf u
  have hf_pos : 0 < f := by
    by_contra h0
    have hf0 : f = 0 := by omega
    have hcard := hsplit_card 𝔮
    change (𝔮.1.primesOver (𝓞 M)).ncard * f = n at hcard
    rw [hf0, mul_zero] at hcard; omega
  have hterm : ∀ k : ℕ,
      (∑ r : Fin n, logEulerTerm E m (f_char r) s (𝔮, k)) =
        if f ∣ k + 1 then
          (n : ℂ) * (((((k + 1 : ℕ) : ℝ)⁻¹ * (absNorm 𝔮.1 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * s))) : ℝ) : ℂ)
        else 0 := by
    intro k
    have hcop_pow : Nat.Coprime (absNorm (primePowIdeal 𝔮 k).1) m := by
      simp only [primePowIdeal, map_pow]; exact 𝔮.2.2.2.pow_left (k + 1)
    have hrew : ∀ r : Fin n, logEulerTerm E m (f_char r) s (𝔮, k) =
        ((cycChar q_a hn hord hgen r u : ℂ)) ^ (k + 1) *
          (((((k + 1 : ℕ) : ℝ)⁻¹ * (absNorm 𝔮.1 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * s))) : ℝ) : ℂ) := by
      intro r
      dsimp only [logEulerTerm, f_char]
      rw [dif_pos hcop_pow, hu_pow 𝔮 k hcop_pow]
      change (cycChar q_a hn hord hgen r (u ^ (k + 1)) : ℂ) * _ = _
      rw [map_pow, Units.val_pow_eq_pow_val]
    simp_rw [hrew, ← Finset.sum_mul, sum_cycChar_pow q_a hn hord hgen u (k + 1)]
    split_ifs <;> simp
  simp_rw [hterm]
  let Sdiv : Set ℕ := {k | f ∣ k + 1}
  have hsum_k : Summable (fun k : ℕ =>
      if f ∣ k + 1 then
        (n : ℂ) * (((((k + 1 : ℕ) : ℝ)⁻¹ * (absNorm 𝔮.1 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * s))) : ℝ) : ℂ)
      else 0) :=
    (hsum_fin.prod_factor 𝔮).congr hterm
  have hsplit_k : (∑' k : Sdiv, if f ∣ k.1 + 1 then
        (n : ℂ) * (((((k.1 + 1 : ℕ) : ℝ)⁻¹ * (absNorm 𝔮.1 : ℝ) ^ (-(((k.1 + 1 : ℕ) : ℝ) * s))) : ℝ) : ℂ)
      else 0) +
      (∑' k : (Sdivᶜ : Set ℕ), if f ∣ k.1 + 1 then
        (n : ℂ) * (((((k.1 + 1 : ℕ) : ℝ)⁻¹ * (absNorm 𝔮.1 : ℝ) ^ (-(((k.1 + 1 : ℕ) : ℝ) * s))) : ℝ) : ℂ)
      else 0) =
      ∑' k : ℕ, if f ∣ k + 1 then
        (n : ℂ) * (((((k + 1 : ℕ) : ℝ)⁻¹ * (absNorm 𝔮.1 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * s))) : ℝ) : ℂ)
      else 0 :=
    (hsum_k.subtype Sdiv).tsum_add_tsum_compl (hsum_k.subtype _)
  have hcompl0 : (∑' k : (Sdivᶜ : Set ℕ), if f ∣ k.1 + 1 then
      (n : ℂ) * (((((k.1 + 1 : ℕ) : ℝ)⁻¹ * (absNorm 𝔮.1 : ℝ) ^ (-(((k.1 + 1 : ℕ) : ℝ) * s))) : ℝ) : ℂ)
    else 0) = 0 := by
    refine (tsum_congr fun k => if_neg k.2).trans tsum_zero
  rw [← hsplit_k, hcompl0, add_zero]
  let eDiv : ℕ ≃ Sdiv :=
    { toFun := fun j => ⟨(j + 1) * f - 1, by
        have hpos : 1 ≤ (j + 1) * f := Nat.mul_pos (Nat.succ_pos j) hf_pos
        change f ∣ ((j + 1) * f - 1) + 1
        rw [Nat.sub_add_cancel hpos]; exact dvd_mul_left f (j + 1)⟩
      invFun := fun k => (k.1 + 1) / f - 1
      left_inv := fun j => by
        have hpos : 1 ≤ (j + 1) * f := Nat.mul_pos (Nat.succ_pos j) hf_pos
        dsimp only
        rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel _ hf_pos, Nat.add_sub_cancel]
      right_inv := fun ⟨k, hk⟩ => by
        apply Subtype.ext
        have hdiv_pos : 1 ≤ (k + 1) / f := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hk) hf_pos
        dsimp only
        rw [Nat.sub_add_cancel hdiv_pos, Nat.div_mul_cancel hk, Nat.add_sub_cancel] }
  rw [← eDiv.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hpos : 1 ≤ (j + 1) * f := Nat.mul_pos (Nat.succ_pos j) hf_pos
  have hk_add : (eDiv j).1 + 1 = (j + 1) * f := Nat.sub_add_cancel hpos
  have hmem : f ∣ (eDiv j).1 + 1 := (eDiv j).2
  rw [if_pos hmem, hk_add]
  have hcard : (n : ℝ) = ((𝔮.1.primesOver (𝓞 M)).ncard : ℝ) * (f : ℝ) := by
    exact_mod_cast (hsplit_card 𝔮).symm
  have hf_ne : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
  have hrpow : ((((absNorm 𝔮.1) ^ f : ℕ) : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * s))) =
      (absNorm 𝔮.1 : ℝ) ^ (-((((j + 1) * f : ℕ) : ℝ) * s)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; push_cast; ring
  rw [hrpow, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  rw [hcard, Nat.cast_mul, mul_inv]
  field_simp [hf_ne]

/-- Abstract nontriviality lemma: for an abelian cyclic Galois extension `M / E` with `Gal(M/E) ≃* G = ⟨q_a⟩`
of order `n ≥ 2` and Frobenius matching `u_of`, every nontrivial character `χ_r` (`r ≠ 0`) factors through
a NONTRIVIAL class-group character `ψ ≠ 1`. -/
lemma classChar_ne_one_of_ne_zero {E M : Type*} [Field E] [NumberField E] [Field M] [NumberField M]
    [Algebra E M] [IsGalois E M] {m n : ℕ} (hm : m.Prime) (hn : 2 ≤ n)
    {G : Type*} [Group G] (q_a : G) (hord : orderOf q_a = n)
    (hgen : ∀ u : G, u ∈ Subgroup.zpowers q_a)
    (galME : (M ≃ₐ[E] M) ≃* G)
    (u_of : ∀ (I : (Ideal (𝓞 E))⁰), Nat.Coprime (absNorm I.1) m → G)
    (hsplit_frob : ∀ 𝔮 : PrimeCop E m,
      ∃ (𝔔 : Ideal (𝓞 M)), 𝔔.IsPrime ∧ 𝔔.LiesOver 𝔮.1 ∧
        𝔔.inertia (M ≃ₐ[E] M) = ⊥ ∧
        ∃ φ : M ≃ₐ[E] M, IsArithFrobAt (𝓞 E) φ 𝔔 ∧ galME φ = u_of (primeCopToIdeal 𝔮) 𝔮.2.2.2)
    {r : Fin n} (hr : r.1 ≠ 0)
    (ψ : ClassGroup (𝓞 E) →* ℂˣ)
    (hψ_spec : ∀ (I : (Ideal (𝓞 E))⁰) (hcop : Nat.Coprime (absNorm I.1) m),
      ψ (ClassGroup.mk0 I) = cycChar q_a (by omega : 0 < n) hord hgen r (u_of I hcop)) :
    ψ ≠ 1 := by
  intro hψ1
  have hn_pos : 0 < n := by omega
  have : IsScalarTower ℚ E M :=
    IsScalarTower.of_algebraMap_eq fun q => (map_ratCast (algebraMap E M) q).symm
  have : FiniteDimensional E M := FiniteDimensional.right ℚ E M
  let χ : G →* ℂˣ := cycChar q_a hn_pos hord hgen r
  let φ_cyc : (M ≃ₐ[E] M) →* ℂˣ := χ.comp galME.toMonoidHom
  let H₀ : Subgroup (M ≃ₐ[E] M) := φ_cyc.ker
  have : H₀.Normal := MonoidHom.normal_ker φ_cyc
  let M₀ : IntermediateField E M := IntermediateField.fixedField H₀
  have : IsGalois E M₀ := inferInstance
  have : FiniteDimensional E M₀ := FiniteDimensional.left E M₀ M
  have : FiniteDimensional M₀ M := FiniteDimensional.right E M₀ M
  have : NumberField M₀ :=
    { to_charZero := inferInstance
      to_finiteDimensional := by
        have : IsScalarTower ℚ E M₀ :=
          IsScalarTower.of_algebraMap_eq fun q => (map_ratCast (algebraMap E M₀) q).symm
        exact FiniteDimensional.trans ℚ E M₀ }
  set k := Module.finrank E M₀
  have hk_ge2 : 2 ≤ k := by
    have hnot_top : H₀ ≠ ⊤ := by
      intro htop
      have hmem : galME.symm q_a ∈ H₀ := htop ▸ Subgroup.mem_top _
      have heq1 : χ q_a = 1 := by simpa [H₀, φ_cyc] using hmem
      exact cycChar_gen_ne_one q_a hn_pos hord hgen hr heq1
    have hfin_mul : Module.finrank E M₀ * Module.finrank M₀ M = Module.finrank E M :=
      Module.finrank_mul_finrank E M₀ M
    have hfin_M0M : Module.finrank M₀ M = Nat.card H₀ := by
      rw [← IsGalois.card_aut_eq_finrank M₀ M]
      have hfix : IntermediateField.fixingSubgroup M₀ = H₀ :=
        IntermediateField.fixingSubgroup_fixedField H₀
      let eFix : (M ≃ₐ[M₀] M) ≃ H₀ :=
        { toFun := fun g => ⟨g.restrictScalars E, hfix ▸ fun x => g.commutes x⟩
          invFun := fun g => { g.1 with commutes' := fun x => x.2 g }
          left_inv := fun _ => AlgEquiv.ext fun _ => rfl
          right_inv := fun _ => Subtype.ext (AlgEquiv.ext fun _ => rfl) }
      exact Nat.card_congr eFix
    have hlag : Nat.card H₀ * H₀.index = Nat.card (M ≃ₐ[E] M) := Subgroup.card_mul_index H₀
    rw [IsGalois.card_aut_eq_finrank E M, ← hfin_mul, hfin_M0M, mul_comm k] at hlag
    have hcard_pos : 0 < Nat.card H₀ := Nat.card_pos
    have hk_eq : k = H₀.index := (Nat.mul_left_cancel hcard_pos hlag).symm
    have hind_ne1 : H₀.index ≠ 1 := fun h1 => hnot_top (Subgroup.index_eq_one.mp h1)
    have hind_pos : 0 < H₀.index := Subgroup.index_ne_zero_of_finite.bot_lt
    omega
  have hsplit_M0 : ∀ 𝔮 : PrimeCop E m,
      (𝔮.1.primesOver (𝓞 M₀)).ncard = k ∧
      ∀ 𝔔₁ ∈ 𝔮.1.primesOver (𝓞 M₀), absNorm 𝔔₁ = absNorm 𝔮.1 := by
    intro 𝔮
    obtain ⟨𝔔, h𝔔p, h𝔔lo, hinM, φM, hφM, hgal_φM⟩ := hsplit_frob 𝔮
    have hφM_in : φM ∈ H₀ := by
      change χ (galME φM) = 1
      rw [hgal_φM]
      have h1 := hψ_spec (primeCopToIdeal 𝔮) 𝔮.2.2.2
      rw [hψ1, MonoidHom.one_apply] at h1
      exact h1.symm
    obtain ⟨_, _, _, _, hfund0, habs0⟩ :=
      splitting_of_subextension (E := E) (F₀ := M₀) (M' := M) 𝔮.2.1 𝔮.2.2.1 hinM hφM
    have hres1 : φM.restrictNormal M₀ = 1 := by
      ext x
      change algebraMap M₀ M (φM.restrictNormal M₀ x) = algebraMap M₀ M x
      rw [AlgEquiv.restrictNormal_commutes]
      exact x.2 ⟨φM, hφM_in⟩
    rw [hres1, orderOf_one, mul_one] at hfund0
    refine ⟨hfund0, fun 𝔔₁ h𝔔₁ => ?_⟩
    have h1 := habs0 𝔔₁ h𝔔₁
    rwa [hres1, orderOf_one, pow_one] at h1
  have hzeta_eq : ∀ s : ℝ, 1 < s →
      (∑' I : IdealCop M₀ m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) =
        (∑' I : IdealCop E m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) ^ k := by
    intro s hs
    have hlogM0 := logEuler_eq_tsum_under E M₀ hs (fun _ => 1) (fun 𝔮 𝔔 h => by
      rw [pow_one]; exact (hsplit_M0 𝔮).2 𝔔 h)
    have hlog_eq : logEuler M₀ m (fun _ => 1) s = (k : ℂ) * logEuler E m (fun _ => 1) s := by
      rw [hlogM0]
      have hsumE := (summable_norm_logEulerTerm E m (f := fun _ => 1) (fun _ => by simp) hs).of_norm
      rw [logEuler, hsumE.tsum_prod, ← tsum_mul_left]
      refine tsum_congr fun 𝔮 => ?_
      rw [(hsplit_M0 𝔮).1]
      congr 1
      refine tsum_congr fun j => ?_
      simp [logEulerTerm]
    have hE := exp_logEuler_eq_tsum E m (f := fun _ => 1) rfl (fun _ _ => by simp) (fun _ => by simp) hs
    have hM0 := exp_logEuler_eq_tsum M₀ m (f := fun _ => 1) rfl (fun _ _ => by simp) (fun _ => by simp) hs
    simp only [one_mul] at hE hM0
    rw [← hM0, hlog_eq, Complex.exp_nat_mul, hE]
  obtain ⟨cE, hcE_pos, htendE⟩ := tendsto_sub_one_mul_coprimeZeta E (Or.inr hm)
  obtain ⟨cM0, _, htendM0⟩ := tendsto_sub_one_mul_coprimeZeta M₀ (Or.inr hm)
  have hlim_rhs : Tendsto (fun s : ℝ =>
      (((s - 1 : ℝ) : ℂ) * ∑' I : IdealCop E m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) ^ k)
      (𝓝[>] 1) (𝓝 ((cE : ℂ) ^ k)) := htendE.pow k
  have hlim_zero : Tendsto (fun s : ℝ => ((s - 1 : ℝ) : ℂ) ^ (k - 1)) (𝓝[>] 1) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => ((s - 1 : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 0) := by
      have hcont : Continuous (fun s : ℝ => ((s - 1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)
      have h1 : Tendsto (fun s : ℝ => ((s - 1 : ℝ) : ℂ)) (𝓝 (1 : ℝ)) (𝓝 (((1 - 1 : ℝ) : ℂ))) :=
        hcont.continuousAt.tendsto
      simpa using h1.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa [zero_pow (by omega : k - 1 ≠ 0)] using h0.pow (k - 1)
  have hlim_lhs : Tendsto (fun s : ℝ =>
      ((s - 1 : ℝ) : ℂ) ^ (k - 1) *
        (((s - 1 : ℝ) : ℂ) * ∑' I : IdealCop M₀ m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)))
      (𝓝[>] 1) (𝓝 0) := by
    simpa using hlim_zero.mul htendM0
  have hlim_lhs' : Tendsto (fun s : ℝ =>
      (((s - 1 : ℝ) : ℂ) * ∑' I : IdealCop E m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) ^ k)
      (𝓝[>] 1) (𝓝 0) := by
    refine hlim_lhs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hzeta_eq s (Set.mem_Ioi.mp hs), mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have h0eq : (0 : ℂ) = (cE : ℂ) ^ k := tendsto_nhds_unique hlim_lhs' hlim_rhs
  exact pow_ne_zero k (Complex.ofReal_ne_zero.mpr hcE_pos.ne') h0eq.symm

/-- Abstract degree-1 prime extraction for a cyclic extension `M / E` with class-group character factoring. -/
lemma exists_deg1_prime_of_cyclic_splitting {E M : Type*} [Field E] [NumberField E]
    [Field M] [NumberField M] [Algebra E M] [IsGalois E M]
    {m n : ℕ} (hm : m.Prime) (hn : 2 ≤ n)
    {G : Type*} [Group G] (q_a : G) (hcard_G : Nat.card G = n) (hord : orderOf q_a = n)
    (hgen : ∀ u : G, u ∈ Subgroup.zpowers q_a)
    (galME : (M ≃ₐ[E] M) ≃* G)
    (u_of : ∀ (I : (Ideal (𝓞 E))⁰), Nat.Coprime (absNorm I.1) m → G)
    (hu_one : ∀ hcop : Nat.Coprime (absNorm ((1 : (Ideal (𝓞 E))⁰) : Ideal (𝓞 E))) m, u_of 1 hcop = 1)
    (hu_mul : ∀ (I J : (Ideal (𝓞 E))⁰) (hI : Nat.Coprime (absNorm I.1) m)
        (hJ : Nat.Coprime (absNorm J.1) m) (hIJ : Nat.Coprime (absNorm (I * J).1) m),
      u_of (I * J) hIJ = u_of I hI * u_of J hJ)
    (hu_pow : ∀ (𝔮 : PrimeCop E m) (k : ℕ) (hcop : Nat.Coprime (absNorm (primePowIdeal 𝔮 k).1) m),
      u_of (primePowIdeal 𝔮 k) hcop = (u_of (primeCopToIdeal 𝔮) 𝔮.2.2.2) ^ (k + 1))
    (hsplit_frob : ∀ 𝔮 : PrimeCop E m,
      ∃ (𝔔 : Ideal (𝓞 M)), 𝔔.IsPrime ∧ 𝔔.LiesOver 𝔮.1 ∧
        𝔔.inertia (M ≃ₐ[E] M) = ⊥ ∧
        ∃ φ : M ≃ₐ[E] M, IsArithFrobAt (𝓞 E) φ 𝔔 ∧ galME φ = u_of (primeCopToIdeal 𝔮) 𝔮.2.2.2)
    (hclass : ∀ r : Fin n, ∃ ψ : ClassGroup (𝓞 E) →* ℂˣ,
      ∀ (I : (Ideal (𝓞 E))⁰) (hcop : Nat.Coprime (absNorm I.1) m),
        ψ (ClassGroup.mk0 I) = cycChar q_a (by omega : 0 < n) hord hgen r (u_of I hcop))
    (bad : Finset ℕ) :
    ∃ 𝔮 : PrimeDeg1 E m, absNorm 𝔮.1.1 ∉ bad ∧ u_of (primeCopToIdeal 𝔮.1) 𝔮.1.2.2.2 = q_a := by
  have hn_pos : 0 < n := by omega
  have : IsScalarTower ℚ E M :=
    IsScalarTower.of_algebraMap_eq fun q => (map_ratCast (algebraMap E M) q).symm
  have : FiniteDimensional E M := FiniteDimensional.right ℚ E M
  let χ : Fin n → G →* ℂˣ := fun r => cycChar q_a hn_pos hord hgen r
  let f_char : Fin n → (Ideal (𝓞 E))⁰ → ℂ := fun r I =>
    if hcop : Nat.Coprime (absNorm I.1) m then (χ r (u_of I hcop) : ℂ) else 0
  have hnorm_chi : ∀ (r : Fin n) (u : G), ‖(χ r u : ℂ)‖ = 1 := by
    intro r u
    have hfin : IsOfFinOrder q_a := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, by rw [← hord]; exact pow_orderOf_eq_one q_a⟩
    obtain ⟨t, rfl⟩ := hfin.mem_powers_iff_mem_zpowers.mpr (hgen u)
    rw [cycChar_apply_pow]
    have harg : 2 * Real.pi * Complex.I * (r.1 : ℂ) * (t : ℂ) / (n : ℂ) =
        ((2 * Real.pi * (r.1 : ℝ) * (t : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hnorm_inv : ∀ r : Fin n, ‖(((χ r q_a)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
    intro r
    have h1 : (χ r q_a : ℂ) * (((χ r q_a)⁻¹ : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hmul := congrArg norm h1
    rw [norm_mul, hnorm_chi r q_a, one_mul, norm_one] at hmul
    exact hmul
  have hf_norm : ∀ (r : Fin n) (I : (Ideal (𝓞 E))⁰), ‖f_char r I‖ ≤ 1 := by
    intro r I
    simp only [f_char]
    split_ifs
    · rw [hnorm_chi]
    · simp
  choose ψ hψ_spec using hclass
  -- Splitting in `M / E` from `hsplit_frob` + `splitting_of_subextension (F₀ := M) (M' := M)`.
  have hfinEM : Module.finrank E M = n := by
    rw [← IsGalois.card_aut_eq_finrank E M, Nat.card_congr galME.toEquiv, hcard_G]
  have hsplit_M : ∀ 𝔮 : PrimeCop E m,
      (𝔮.1.primesOver (𝓞 M)).ncard * orderOf (u_of (primeCopToIdeal 𝔮) 𝔮.2.2.2) = n ∧
      ∀ 𝔔₁ ∈ 𝔮.1.primesOver (𝓞 M),
        absNorm 𝔔₁ = (absNorm 𝔮.1) ^ (orderOf (u_of (primeCopToIdeal 𝔮) 𝔮.2.2.2)) := by
    intro 𝔮
    obtain ⟨𝔔, h𝔔p, h𝔔lo, hinM, φ, hφ, hgal_φ⟩ := hsplit_frob 𝔮
    have : Module.Finite (𝓞 E) (𝓞 M) := IsIntegralClosure.finite (𝓞 E) E M (𝓞 M)
    have : 𝔮.1.IsMaximal := 𝔮.2.1.isMaximal 𝔮.2.2.1
    have : Finite (𝓞 E ⧸ 𝔮.1) := (Ideal.absNorm_ne_zero_iff 𝔮.1).mp (by
      rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact 𝔮.2.2.1)
    have : Finite 𝔮.1.ResidueField :=
      Finite.of_surjective _ 𝔮.1.bijective_algebraMap_quotient_residueField.surjective
    have heM : Ideal.ramificationIdx 𝔔 (𝓞 E) = 1 := by
      rw [← Ideal.ramificationIdxIn_eq_ramificationIdx 𝔮.1 𝔔 (M ≃ₐ[E] M),
        ← Ideal.card_inertia_eq_ramificationIdxIn (G := M ≃ₐ[E] M) 𝔮.1 𝔔, hinM]
      exact Nat.card_unique
    have hfM : 𝔔.inertiaDeg (𝓞 E) = orderOf φ :=
      (orderOf_arithFrob_eq_inertiaDeg 𝔮.2.1 𝔮.2.2.1 h𝔔p hinM hφ).symm
    have hord_eq : orderOf φ = orderOf (u_of (primeCopToIdeal 𝔮) 𝔮.2.2.2) := by
      rw [← hgal_φ]; exact (MulEquiv.orderOf_eq galME φ).symm
    have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn 𝔮.1 (𝓞 M) (M ≃ₐ[E] M)
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx 𝔮.1 𝔔 (M ≃ₐ[E] M), heM, one_mul,
      Ideal.inertiaDegIn_eq_inertiaDeg 𝔮.1 𝔔 (M ≃ₐ[E] M), hfM, hord_eq,
      IsGalois.card_aut_eq_finrank E M, hfinEM] at hfund
    refine ⟨hfund, fun 𝔔₁ h𝔔₁ => ?_⟩
    have : 𝔔₁.IsPrime := h𝔔₁.1
    have : 𝔔₁.LiesOver 𝔮.1 := h𝔔₁.2
    have h𝔔₁ne : 𝔔₁ ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔮.2.2.1 𝔔₁
    have : 𝔔₁.IsMaximal := h𝔔₁.1.isMaximal h𝔔₁ne
    have h𝔔ne : 𝔔 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔮.2.2.1 𝔔
    have : 𝔔.IsMaximal := h𝔔p.isMaximal h𝔔ne
    rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔔₁ 𝔮.1 𝔮.2.1 𝔮.2.2.1,
      Ideal.inertiaDeg'_eq_inertiaDeg,
      Ideal.inertiaDeg_eq_of_isGaloisGroup 𝔮.1 𝔔₁ 𝔔 (M ≃ₐ[E] M), hfM, hord_eq]
  have hsum_log : ∀ s : ℝ, 1 < s →
      ∑ r : Fin n, logEuler E m (f_char r) s = logEuler M m (fun _ => 1) s := fun s hs =>
    sum_logEuler_eq_logEuler_M hn_pos q_a hord hgen u_of hu_pow
      (fun 𝔮 => (hsplit_M 𝔮).1) (fun 𝔮 => (hsplit_M 𝔮).2) hs
  have hexp_L : ∀ (r : Fin n) (s : ℝ), 1 < s →
      Complex.exp (logEuler E m (f_char r) s) = coprimeClassLSeries E m (ψ r) (s : ℂ) := by
    intro r s hs
    have h1 : Complex.exp (logEuler E m (f_char r) s) =
        ∑' I : IdealCop E m, f_char r I.1 * (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
      refine exp_logEuler_eq_tsum E m ?_ ?_ (hf_norm r) hs
      · have hcop1 : Nat.Coprime (absNorm ((1 : (Ideal (𝓞 E))⁰) : Ideal (𝓞 E))) m := by
          simp [Ideal.one_eq_top]
        simp only [f_char, dif_pos hcop1, hu_one hcop1, map_one, Units.val_one]
      · intro I J
        simp only [f_char]
        by_cases hI : Nat.Coprime (absNorm I.1) m
        · by_cases hJ : Nat.Coprime (absNorm J.1) m
          · have hIJ : Nat.Coprime (absNorm (I * J).1) m := by
              rw [Submonoid.coe_mul, map_mul]; exact hI.mul_left hJ
            rw [dif_pos hIJ, dif_pos hI, dif_pos hJ, hu_mul I J hI hJ hIJ, map_mul, Units.val_mul]
          · have hIJ : ¬ Nat.Coprime (absNorm (I * J).1) m := by
              rw [Submonoid.coe_mul, map_mul]
              exact fun h => hJ (Nat.Coprime.coprime_dvd_left (dvd_mul_left _ _) h)
            rw [dif_neg hIJ, dif_pos hI, dif_neg hJ, mul_zero]
        · have hIJ : ¬ Nat.Coprime (absNorm (I * J).1) m := by
            rw [Submonoid.coe_mul, map_mul]
            exact fun h => hI (Nat.Coprime.coprime_dvd_left (dvd_mul_right _ _) h)
          rw [dif_neg hIJ, dif_neg hI, zero_mul]
    rw [h1, ← tsum_idealCop_eq_coprimeClassLSeries E m (ψ r) hs]
    refine tsum_congr fun I => ?_
    simp only [f_char, dif_pos I.2, hψ_spec r I.1 I.2, χ]
  let r₀ : Fin n := ⟨0, hn_pos⟩
  have hlog_r0 : ∀ s : ℝ, logEuler E m (f_char r₀) s = logEuler E m (fun _ => 1) s := by
    intro s
    refine tsum_congr fun Pk => ?_
    have hcop : Nat.Coprime (absNorm (primePowIdeal Pk.1 Pk.2).1) m := by
      simp only [primePowIdeal, map_pow]; exact Pk.1.2.2.2.pow_left _
    simp only [logEulerTerm, f_char, dif_pos hcop, r₀, χ, cycChar_zero, MonoidHom.one_apply, Units.val_one]
  have hψ_ne : ∀ r : Fin n, r ≠ r₀ → ψ r ≠ 1 := fun r hr =>
    classChar_ne_one_of_ne_zero hm hn q_a hord hgen galME u_of hsplit_frob
      (fun h0 => hr (Fin.ext h0)) (ψ r) (hψ_spec r)
  have hlim_ex : ∀ r : Fin n, r ≠ r₀ →
      ∃ L_r : ℂ, Tendsto (fun s : ℝ => coprimeClassLSeries E m (ψ r) (s : ℂ)) (𝓝[>] 1) (𝓝 L_r) :=
    fun r hr => tendsto_coprimeClassLSeries_of_ne_one E hm (hψ_ne r hr)
  let L_val : Fin n → ℂ := fun r =>
    if hr : r ≠ r₀ then Classical.choose (hlim_ex r hr) else 1
  have hL_tend : ∀ r ∈ Finset.univ.erase r₀,
      Tendsto (fun s : ℝ => coprimeClassLSeries E m (ψ r) (s : ℂ)) (𝓝[>] 1) (𝓝 (L_val r)) := by
    intro r hr
    have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
    have hEq : L_val r = Classical.choose (hlim_ex r hne) := dif_pos hne
    rw [hEq]
    exact Classical.choose_spec (hlim_ex r hne)
  obtain ⟨cE, hcE_pos, htendE⟩ := tendsto_sub_one_mul_coprimeZeta E (Or.inr hm)
  obtain ⟨cM, hcM_pos, htendM⟩ := tendsto_sub_one_mul_coprimeZeta M (Or.inr hm)
  have hprod_lim : Tendsto (fun s : ℝ =>
      (((s - 1 : ℝ) : ℂ) * ∑' I : IdealCop E m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) *
        ∏ r ∈ Finset.univ.erase r₀, coprimeClassLSeries E m (ψ r) (s : ℂ))
      (𝓝[>] 1) (𝓝 ((cE : ℂ) * ∏ r ∈ Finset.univ.erase r₀, L_val r)) :=
    htendE.mul (tendsto_finsetProd (Finset.univ.erase r₀) hL_tend)
  have hprod_eq_M : ∀ᶠ s in 𝓝[>] (1 : ℝ),
      (((s - 1 : ℝ) : ℂ) * ∑' I : IdealCop E m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) *
        ∏ r ∈ Finset.univ.erase r₀, coprimeClassLSeries E m (ψ r) (s : ℂ) =
      ((s - 1 : ℝ) : ℂ) * ∑' I : IdealCop M m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : 1 < s := Set.mem_Ioi.mp hs
    have hE0 := exp_logEuler_eq_tsum E m (f := fun _ => 1) rfl (fun _ _ => by simp) (fun _ => by simp) hs1
    have hM0 := exp_logEuler_eq_tsum M m (f := fun _ => 1) rfl (fun _ _ => by simp) (fun _ => by simp) hs1
    simp only [one_mul] at hE0 hM0
    have hprod : (∑' I : IdealCop E m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) *
        ∏ r ∈ Finset.univ.erase r₀, coprimeClassLSeries E m (ψ r) (s : ℂ) =
        ∑' I : IdealCop M m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
      calc _ = Complex.exp (logEuler E m (f_char r₀) s) *
              ∏ r ∈ Finset.univ.erase r₀, Complex.exp (logEuler E m (f_char r) s) := by
              rw [hlog_r0, hE0]
              congr 1
              exact Finset.prod_congr rfl fun r _ => (hexp_L r s hs1).symm
        _ = ∏ r : Fin n, Complex.exp (logEuler E m (f_char r) s) :=
              Finset.mul_prod_erase Finset.univ
                (fun r : Fin n => Complex.exp (logEuler E m (f_char r) s)) (Finset.mem_univ r₀)
        _ = Complex.exp (∑ r : Fin n, logEuler E m (f_char r) s) := (Complex.exp_sum _ _).symm
        _ = Complex.exp (logEuler M m (fun _ => 1) s) := by rw [hsum_log s hs1]
        _ = ∑' I : IdealCop M m, (((absNorm I.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) := hM0
    rw [mul_assoc, hprod]
  have hc_prod_eq : (cE : ℂ) * ∏ r ∈ Finset.univ.erase r₀, L_val r = (cM : ℂ) :=
    tendsto_nhds_unique (hprod_lim.congr' hprod_eq_M) htendM
  have hL_ne0 : ∀ r ∈ Finset.univ.erase r₀, L_val r ≠ 0 := by
    intro r hr h0
    have hprod0 : ∏ r' ∈ Finset.univ.erase r₀, L_val r' = 0 := Finset.prod_eq_zero hr h0
    rw [hprod0, mul_zero] at hc_prod_eq
    exact Complex.ofReal_ne_zero.mpr hcM_pos.ne' hc_prod_eq.symm
  have hbdd_r : ∀ r ∈ Finset.univ.erase r₀,
      ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ), ‖logEuler E m (f_char r) s‖ ≤ C := by
    intro r hr
    refine exists_bound_of_exp_tendsto_ne_zero (continuousOn_logEuler E m (hf_norm r)) (hL_ne0 r hr) ?_
    refine (hL_tend r hr).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hexp_L r s (Set.mem_Ioi.mp hs)).symm
  have hbdd_sum : ∃ δ > (0 : ℝ), ∃ C_err : ℝ, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ),
      ‖∑ r ∈ Finset.univ.erase r₀, (((χ r q_a)⁻¹ : ℂˣ) : ℂ) * logEuler E m (f_char r) s‖ ≤ C_err := by
    let δ_fn : Fin n → ℝ := fun r =>
      if hr : r ∈ Finset.univ.erase r₀ then Classical.choose (hbdd_r r hr) else 1
    have hδ_pos : ∀ r : Fin n, 0 < δ_fn r := fun r => by
      dsimp only [δ_fn]; split_ifs with hr
      · exact (Classical.choose_spec (hbdd_r r hr)).1
      · exact zero_lt_one
    let C_fn : Fin n → ℝ := fun r =>
      if hr : r ∈ Finset.univ.erase r₀ then
        Classical.choose (Classical.choose_spec (hbdd_r r hr)).2
      else 0
    have hC_fn : ∀ r, ∀ hr : r ∈ Finset.univ.erase r₀, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ_fn r),
        ‖logEuler E m (f_char r) s‖ ≤ C_fn r := fun r hr s hs => by
      simp only [δ_fn, C_fn, dif_pos hr] at hs ⊢
      exact Classical.choose_spec (Classical.choose_spec (hbdd_r r hr)).2 s hs
    let δ : ℝ := (Finset.univ : Finset (Fin n)).inf' ⟨r₀, Finset.mem_univ _⟩ δ_fn
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun r _ => hδ_pos r
    refine ⟨δ, hδ, ∑ r ∈ Finset.univ.erase r₀, max (C_fn r) 0, fun s hs => ?_⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    rw [norm_mul, hnorm_inv r, one_mul]
    have hs_r : s ∈ Set.Ioo (1 : ℝ) (1 + δ_fn r) :=
      ⟨hs.1, lt_of_lt_of_le hs.2 (by linarith [Finset.inf'_le δ_fn (Finset.mem_univ r)])⟩
    exact (hC_fn r hr s hs_r).trans (le_max_left _ _)
  obtain ⟨δ, hδ, C_err, hC_err⟩ := hbdd_sum
  obtain ⟨B, hB⟩ := exists_bound_logEuler_sub_deg1 E m
  let BadP : Set (PrimeDeg1 E m) := {P | absNorm P.1.1 ∈ bad}
  have hfin_bad : BadP.Finite := by
    have hU : {I : Ideal (𝓞 E) | absNorm I ∈ bad} = ⋃ k ∈ bad, {I : Ideal (𝓞 E) | absNorm I = k} := by
      ext I; simp
    have hfin0 : {I : Ideal (𝓞 E) | absNorm I ∈ bad}.Finite := by
      rw [hU]; exact Set.Finite.biUnion bad.finite_toSet fun k _ => Ideal.finite_setOfPred_absNorm_eq k
    exact hfin0.preimage (f := fun P : PrimeDeg1 E m => P.1.1)
      (Function.Injective.injOn (fun (P₁ P₂ : PrimeDeg1 E m) (h : P₁.1.1 = P₂.1.1) => Subtype.ext (Subtype.ext h)))
  let badFin : Finset (PrimeDeg1 E m) := hfin_bad.toFinset
  have htend_re := tendsto_re_logEuler_one_atTop E (Or.inr hm)
  have hev1 := htend_re.eventually (Filter.Ioi_mem_atTop (C_err + (n : ℝ) * B + (n : ℝ) * (badFin.card : ℝ) + 1))
  have hev2 : ∀ᶠ s in 𝓝[>] (1 : ℝ), s < 1 + δ :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  obtain ⟨s, ⟨hs_big, hs_lt⟩, hs_gt1⟩ := ((hev1.and hev2).and self_mem_nhdsWithin).exists
  have hs1 : 1 < s := Set.mem_Ioi.mp hs_gt1
  have hs_Ioo : s ∈ Set.Ioo (1 : ℝ) (1 + δ) := ⟨hs1, hs_lt⟩
  have hB_each : ∀ r : Fin n,
      Summable (fun P : PrimeDeg1 E m => f_char r (primeCopToIdeal P.1) * (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) ∧
      ‖logEuler E m (f_char r) s -
        ∑' P : PrimeDeg1 E m, f_char r (primeCopToIdeal P.1) * (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)‖ ≤ B :=
    fun r => hB (f_char r) (hf_norm r) s hs1
  have hweighted_diff :
      ‖(∑ r : Fin n, (((χ r q_a)⁻¹ : ℂˣ) : ℂ) * logEuler E m (f_char r) s) -
        ∑' P : PrimeDeg1 E m, (if u_of (primeCopToIdeal P.1) P.1.2.2.2 = q_a then (n : ℂ) else 0) *
          (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)‖ ≤ (n : ℝ) * B := by
    have hsum_deg1 :
        ∑ r : Fin n, (((χ r q_a)⁻¹ : ℂˣ) : ℂ) *
          (∑' P : PrimeDeg1 E m, f_char r (primeCopToIdeal P.1) * (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) =
        ∑' P : PrimeDeg1 E m, (if u_of (primeCopToIdeal P.1) P.1.2.2.2 = q_a then (n : ℂ) else 0) *
          (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
      have h1 : ∀ r : Fin n,
          (((χ r q_a)⁻¹ : ℂˣ) : ℂ) *
            (∑' P : PrimeDeg1 E m, f_char r (primeCopToIdeal P.1) * (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) =
          ∑' P : PrimeDeg1 E m,
            (((χ r q_a)⁻¹ : ℂˣ) : ℂ) * (f_char r (primeCopToIdeal P.1) * (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) :=
        fun r => tsum_mul_left.symm
      simp_rw [h1]
      rw [← Summable.tsum_finsetSum (fun r _ => (hB_each r).1.mul_left _)]
      refine tsum_congr fun P => ?_
      have hrew : ∀ r : Fin n,
          (((χ r q_a)⁻¹ : ℂˣ) : ℂ) * (f_char r (primeCopToIdeal P.1) * (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) =
          ((((χ r q_a)⁻¹ : ℂˣ) : ℂ) * (χ r (u_of (primeCopToIdeal P.1) P.1.2.2.2) : ℂ)) *
            (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
        intro r
        have hcopP : Nat.Coprime (absNorm (primeCopToIdeal P.1).1) m := P.1.2.2.2
        dsimp only [f_char]
        rw [dif_pos hcopP, mul_assoc]
      simp_rw [hrew, ← Finset.sum_mul]
      dsimp only [χ]
      rw [sum_cycChar_orthog q_a hn_pos hord hgen]
    rw [← hsum_deg1, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r : Fin n, ‖(((χ r q_a)⁻¹ : ℂˣ) : ℂ) * logEuler E m (f_char r) s -
            (((χ r q_a)⁻¹ : ℂˣ) : ℂ) * ∑' P : PrimeDeg1 E m,
              f_char r (primeCopToIdeal P.1) * (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)‖
        ≤ ∑ _r : Fin n, B := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [← mul_sub, norm_mul, hnorm_inv r, one_mul]
          exact (hB_each r).2
      _ = (n : ℝ) * B := by simp
  by_contra hall
  push Not at hall
  have htsum_eq : (∑' P : PrimeDeg1 E m,
      (if u_of (primeCopToIdeal P.1) P.1.2.2.2 = q_a then (n : ℂ) else 0) *
        (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)) =
      ∑ P ∈ badFin,
        (if u_of (primeCopToIdeal P.1) P.1.2.2.2 = q_a then (n : ℂ) else 0) *
          (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
    refine tsum_eq_sum fun P hP => ?_
    have hnb : absNorm P.1.1 ∉ bad := fun hb => hP (hfin_bad.mem_toFinset.mpr hb)
    rw [if_neg (hall P hnb), zero_mul]
  have hbad_re : (∑ P ∈ badFin,
      (if u_of (primeCopToIdeal P.1) P.1.2.2.2 = q_a then (n : ℂ) else 0) *
        (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)).re ≤ (n : ℝ) * (badFin.card : ℝ) := by
    rw [Complex.re_sum]
    calc ∑ P ∈ badFin, ((if u_of (primeCopToIdeal P.1) P.1.2.2.2 = q_a then (n : ℂ) else 0) *
            (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)).re
        ≤ ∑ _P ∈ badFin, (n : ℝ) := by
          refine Finset.sum_le_sum fun P _ => ?_
          split_ifs
          · simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
            have hge1 : (1 : ℝ) ≤ (absNorm P.1.1 : ℝ) := by exact_mod_cast P.2.pos
            have hle1 : (absNorm P.1.1 : ℝ) ^ (-s) ≤ 1 := by
              calc (absNorm P.1.1 : ℝ) ^ (-s) ≤ (absNorm P.1.1 : ℝ) ^ (0 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
                _ = 1 := Real.rpow_zero _
            nlinarith
          · simp
      _ = (n : ℝ) * (badFin.card : ℝ) := by simp [mul_comm]
  have hsplit_r0 : ∑ r : Fin n, (((χ r q_a)⁻¹ : ℂˣ) : ℂ) * logEuler E m (f_char r) s =
      logEuler E m (fun _ => 1) s +
        ∑ r ∈ Finset.univ.erase r₀, (((χ r q_a)⁻¹ : ℂˣ) : ℂ) * logEuler E m (f_char r) s := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun r : Fin n => (((χ r q_a)⁻¹ : ℂˣ) : ℂ) * logEuler E m (f_char r) s) (Finset.mem_univ r₀),
      hlog_r0]
    simp [r₀, χ, cycChar_zero]
  have hre_err : |(∑ r ∈ Finset.univ.erase r₀, (((χ r q_a)⁻¹ : ℂˣ) : ℂ) * logEuler E m (f_char r) s).re| ≤ C_err :=
    (Complex.abs_re_le_norm _).trans (hC_err s hs_Ioo)
  have hre_diff : |(∑ r : Fin n, (((χ r q_a)⁻¹ : ℂˣ) : ℂ) * logEuler E m (f_char r) s).re -
      (∑ P ∈ badFin, (if u_of (primeCopToIdeal P.1) P.1.2.2.2 = q_a then (n : ℂ) else 0) *
        (((absNorm P.1.1 : ℝ) ^ (-s) : ℝ) : ℂ)).re| ≤ (n : ℝ) * B := by
    rw [← htsum_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hweighted_diff
  rw [hsplit_r0, Complex.add_re] at hre_diff
  have h1 := (abs_le.mp hre_err).1
  have h2 := (abs_le.mp hre_diff).2
  linarith

/-- Order `≥ 2` case of weak Chebotarev over `ℚ`. -/
theorem chebotarev_order_ge_two (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (σ : L ≃ₐ[ℚ] L) (hn : 2 ≤ orderOf σ) (bad : Finset ℕ) :
    ∃ (p : ℕ) (hp : p.Prime), p ∉ bad ∧
      letI : Fact p.Prime := ⟨hp⟩
      ∃ r : 𝓞 L →+* AlgebraicClosure (ZMod p), ∀ a : 𝓞 L, r (σ • a) = r a ^ p := by
  classical
  set n := orderOf σ
  have hn_pos : 0 < n := by omega
  obtain ⟨m, hm, hdvd2n, a, hunr, G_E, G_M, hle, hcard_q, hord_a, hgen_a, hram_E,
    ⟨hGalEM, hGalEM', galME, hgalME_eq⟩, hGE_inj2, hGE_cross⟩ :=
    exists_cyclotomic_crossing_tower L σ hn
  have : NeZero m := ⟨hm.ne_zero⟩
  have : Fact m.Prime := ⟨hm⟩
  let K := fixedBySigma L σ
  let M' := CyclotomicField m L
  let H := nthPowersSubgroup m n
  let E : IntermediateField K M' := IntermediateField.fixedField G_E
  let M : IntermediateField K M' := IntermediateField.fixedField G_M
  let _ : Algebra E M := (IntermediateField.inclusion (IntermediateField.fixedField_antitone hle)).toAlgebra
  have : IsScalarTower E M M' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsGalois E M := hGalEM
  have : IsGalois E M' := hGalEM'
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  have : Normal ℚ M' := normal_cyclotomicField_rat L hm
  have : Normal K M' := Normal.tower_top_of_normal ℚ K M'
  have : IsGalois K M' := ⟨⟩
  let q_a : (ZMod m)ˣ ⧸ H := QuotientGroup.mk a
  let u_of : ∀ (I : (Ideal (𝓞 E))⁰), Nat.Coprime (absNorm I.1) m → ((ZMod m)ˣ ⧸ H) :=
    fun I hcop => QuotientGroup.mk (ZMod.unitOfCoprime (absNorm I.1) hcop)
  have hu_one : ∀ hcop : Nat.Coprime (absNorm ((1 : (Ideal (𝓞 E))⁰) : Ideal (𝓞 E))) m, u_of 1 hcop = 1 := by
    intro hcop
    simp only [u_of]
    have hu1 : ZMod.unitOfCoprime (absNorm ((1 : (Ideal (𝓞 E))⁰) : Ideal (𝓞 E))) hcop = 1 := by
      apply Units.ext; simp [ZMod.coe_unitOfCoprime, Ideal.one_eq_top]
    rw [hu1, QuotientGroup.mk_one]
  have hu_mul : ∀ (I J : (Ideal (𝓞 E))⁰) (hI : Nat.Coprime (absNorm I.1) m)
      (hJ : Nat.Coprime (absNorm J.1) m) (hIJ : Nat.Coprime (absNorm (I * J).1) m),
      u_of (I * J) hIJ = u_of I hI * u_of J hJ := by
    intro I J hI hJ hIJ
    simp only [u_of, ← QuotientGroup.mk_mul]
    congr 1; apply Units.ext
    rw [Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
      ZMod.coe_unitOfCoprime, Submonoid.coe_mul, map_mul, Nat.cast_mul]
  have hu_pow : ∀ (𝔮 : PrimeCop E m) (k : ℕ) (hcop : Nat.Coprime (absNorm (primePowIdeal 𝔮 k).1) m),
      u_of (primePowIdeal 𝔮 k) hcop = (u_of (primeCopToIdeal 𝔮) 𝔮.2.2.2) ^ (k + 1) := by
    intro 𝔮 k hcop
    simp only [u_of, ← QuotientGroup.mk_pow]
    congr 1; apply Units.ext
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, primePowIdeal, primeCopToIdeal,
      map_pow, Nat.cast_pow]
  have hsplit_frob : ∀ 𝔮 : PrimeCop E m,
      ∃ (𝔔 : Ideal (𝓞 M)), 𝔔.IsPrime ∧ 𝔔.LiesOver 𝔮.1 ∧
        𝔔.inertia (M ≃ₐ[E] M) = ⊥ ∧
        ∃ φ : M ≃ₐ[E] M, IsArithFrobAt (𝓞 E) φ 𝔔 ∧ galME φ = u_of (primeCopToIdeal 𝔮) 𝔮.2.2.2 := by
    intro 𝔮
    have : 𝔮.1.IsPrime := 𝔮.2.1
    obtain ⟨⟨𝔔', h𝔔'p, h𝔔'lo⟩⟩ := (inferInstance : Nonempty (𝔮.1.primesOver (𝓞 M')))
    obtain ⟨hin', φ, hφ, hφ_snd⟩ := crossing_inertia_M'_eq_bot L σ hm hunr G_E hGE_inj2 𝔮 𝔔'
    obtain ⟨h𝔔Mp, h𝔔Mlo, hinM, hφM, _, _⟩ :=
      splitting_of_subextension (F₀ := M) 𝔮.2.1 𝔮.2.2.1 hin' hφ
    refine ⟨𝔔'.under (𝓞 M), h𝔔Mp, h𝔔Mlo, hinM, φ.restrictNormal M, hφM, ?_⟩
    rw [hgalME_eq φ, hφ_snd]; rfl
  have hclass : ∀ r : Fin n, ∃ ψ : ClassGroup (𝓞 E) →* ℂˣ,
      ∀ (I : (Ideal (𝓞 E))⁰) (hcop : Nat.Coprime (absNorm I.1) m),
        ψ (ClassGroup.mk0 I) = cycChar q_a hn_pos hord_a hgen_a r (u_of I hcop) :=
    fun r => classCharOfDirichlet E hm (by omega) hdvd2n hram_E (cycChar q_a hn_pos hord_a hgen_a r)
  obtain ⟨𝔮, h𝔮_not_bad, h𝔮_u⟩ :=
    exists_deg1_prime_of_cyclic_splitting (E := E) (M := M) hm hn q_a hcard_q hord_a hgen_a
      galME u_of hu_one hu_mul hu_pow hsplit_frob hclass bad
  set p := absNorm 𝔮.1.1
  have hp : p.Prime := 𝔮.2
  have : 𝔮.1.1.IsPrime := 𝔮.1.2.1
  obtain ⟨⟨𝔔', h𝔔'p, h𝔔'lo⟩⟩ := (inferInstance : Nonempty (𝔮.1.1.primesOver (𝓞 M')))
  obtain ⟨_, φ, hφ, hφ_snd⟩ := crossing_inertia_M'_eq_bot L σ hm hunr G_E hGE_inj2 𝔮.1 𝔔'
  have hφ_GE : φ.restrictScalars K ∈ G_E := by
    have hmem : φ.restrictScalars K ∈ IntermediateField.fixingSubgroup E := fun x => φ.commutes x
    rwa [IntermediateField.fixingSubgroup_fixedField] at hmem
  have hφ_q : (QuotientGroup.mk (galCrossingEquiv L σ hm hunr (φ.restrictScalars K)).2 :
      (ZMod m)ˣ ⧸ H) = QuotientGroup.mk a := by
    rw [hφ_snd]
    exact h𝔮_u
  have hφ_L : ∀ x : L, φ (algebraMap L M' x) = algebraMap L M' (σ x) :=
    hGE_cross (φ.restrictScalars K) hφ_GE hφ_q
  let 𝔓_L : Ideal (𝓞 L) := 𝔔'.under (𝓞 L)
  have h𝔔'ne : 𝔔' ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔮.1.2.2.1 𝔔'
  have h𝔓_ne : 𝔓_L ≠ ⊥ := by
    intro hbot
    have : 𝔔'.LiesOver (⊥ : Ideal (𝓞 L)) := ⟨hbot.symm⟩
    exact h𝔔'ne (Ideal.eq_bot_of_liesOver_bot (𝓞 L) 𝔔')
  have hp_mem_L : (p : 𝓞 L) ∈ 𝔓_L := by
    have hp_E : (p : 𝓞 E) ∈ 𝔮.1.1 := Ideal.absNorm_mem 𝔮.1.1
    have hp_M' : (p : 𝓞 M') ∈ 𝔔' := by
      have : algebraMap (𝓞 E) (𝓞 M') (p : 𝓞 E) ∈ 𝔔' := by
        rwa [← Ideal.mem_comap, ← Ideal.under_def, ← Ideal.over_def 𝔔' 𝔮.1.1]
      simpa only [map_natCast] using this
    change algebraMap (𝓞 L) (𝓞 M') (p : 𝓞 L) ∈ 𝔔'
    simpa only [map_natCast] using hp_M'
  have hfrob_L : ∀ x : 𝓞 L, σ • x - x ^ p ∈ 𝔓_L := by
    intro x
    change algebraMap (𝓞 L) (𝓞 M') (σ • x - x ^ p) ∈ 𝔔'
    have hcomm : algebraMap (𝓞 L) (𝓞 M') (σ • x) = φ • (algebraMap (𝓞 L) (𝓞 M') x) := by
      apply Subtype.ext
      change algebraMap L M' (σ (x : L)) = φ (algebraMap L M' (x : L))
      exact (hφ_L (x : L)).symm
    have hcard_p : Nat.card (𝓞 E ⧸ 𝔔'.under (𝓞 E)) = p := by
      rw [← Ideal.over_def 𝔔' 𝔮.1.1]; rfl
    rw [map_sub, map_pow, hcomm, ← hcard_p]
    exact hφ (algebraMap (𝓞 L) (𝓞 M') x)
  exact ⟨p, hp, h𝔮_not_bad, exists_frob_ringHom_of_arithFrob σ hp 𝔓_L inferInstance h𝔓_ne hp_mem_L hfrob_L⟩

end ChebotarevFinish

end Cheb66

/-- Weak Chebotarev Density Theorem over `ℚ` (`OeisA217785.conjecture_4.R1.H1.R1.H2.R1.H1`). -/
theorem OMA.solution : OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H2_R1.H1 := by
  intro L _ _ _ σ bad
  have hord_pos : 0 < orderOf σ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
  by_cases h1 : orderOf σ = 1
  · have hσ1 : σ = 1 := orderOf_eq_one_iff.mp h1
    subst hσ1
    simpa only [one_smul] using Cheb66.chebotarev_order_one L bad
  · exact Cheb66.chebotarev_order_ge_two L σ (by omega) bad

