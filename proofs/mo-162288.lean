import OMAStatements.S_mo_162288
open Complex renaming real_smul → 𝒸,arg → 𝓂,ofReal_re → 𝓈,ofReal_im → 𝓉,sin_arg → 𝓓,cos_arg → 𝓔,mul_re → 𝓠,mul_im → 𝓢,ext → 𝓥,add_re → 𝓬,add_im → 𝓭,re → 𝓱,im → 𝓲,neg_pi_lt_arg → 𝓹,arg_le_pi → 𝓺
open Finset renaming univ → 𝒜,mem_filter → 𝒞,mem_univ → 𝒢,sum_congr → 𝒥,subset_univ → 𝒦,sum_subset → 𝒪,sum_filter_add_sum_filter_not → 𝒬,mem_singleton → 𝒰,mem_insert → 𝒳,sum_pair → 𝒷,smul_sum → 𝒹,sum_eq_zero → 𝒻,sum_eq_zero_iff_of_nonneg → 𝒽,sum_subtype → 𝒿,sum_add_distrib → 𝓃,sum_nonneg → 𝓆,add_sum_erase → 𝓊,exists_min_image → 𝓋,card_insert_le → 𝓏,mem_erase → 𝓐,sum_eq_single → 𝓑,sum_attach → 𝓒,mem_image → 𝓘,ssubset_iff_subset_ne → 𝓜,card_lt_card → 𝓧,sum_insert → 𝓨,sum_image → 𝓪,sum_smul → 𝓫,mul_sum → 𝓯,sum_sub_distrib → 𝓻,sum_singleton → 𝓼,sum_pos' → 𝓽,sum_comm → 𝓾,single_le_sum → 𝓿,one_le_card → 𝔀,induction_on → 𝔁,filter_subset → 𝔂,exists_max_image → 𝔃,eq_of_subset_of_card_le → 𝔄,card_univ → 𝔅,card_image_of_injective → 𝔇,card_image_le → 𝔈,card_filter_le → 𝔉,card_erase_lt_of_mem → 𝔊,card → 𝔍
open Fintype renaming card → 𝓀,linearIndependent_iff → 𝓁,bijective_iff_injective_and_card → 𝓖,exists_pair_of_one_lt_card → 𝓸
open Function renaming Injective → 𝓇,Bijective → 𝓷
open Matrix renaming cons_val_zero → 𝒴,cons_val_one → 𝒶
open Nat renaming mod_eq_of_lt → 𝒲,mod_lt → 𝒵,sub_add_cancel → 𝓍,add_mod → 𝓎,mod_mod → 𝓣,mod_self → 𝓦,mul_le_mul_left → 𝓩,add_mod_right → 𝓮,div_add_mod → 𝓰
open Real renaming sin_pos_of_pos_of_lt_pi → 𝒩,sin → 𝒾,sin_nonneg_of_nonneg_of_le_pi → 𝓌,sin_sub_two_pi → 𝓗,sin_sub → 𝔎
open Set renaming disjoint_left → 𝒯,range → 𝒱,ext_iff → 𝓅,univ → 𝓙,toFinset_card → 𝓚,mem_ofPred_eq → 𝓛,mem_range → 𝓳,mem_image → 𝓴


namespace OMA_mo_162288_proof

open scoped RealInnerProductSpace BigOperators

section ConeBasics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finitely generated convex cone. -/
private def cone {ι : Type*} [Fintype ι] (x : ι → E) : Set E :=
  {v | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ v = ∑ i, c i • x i}

/-- Pointedness of a finitely generated family: no nontrivial nonnegative combination vanishes. -/
private def IsPointed {ι : Type*} [Fintype ι] (x : ι → E) : Prop :=
  ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → (∑ i, c i • x i = 0) → ∀ i, c i = 0

/-- Extremality of a finite family: no generator is a nonnegative combination of the others. -/
private def IsExtreme {ι : Type*} [Fintype ι] (x : ι → E) : Prop :=
  ∀ i : ι, ¬ ∃ c : ι → ℝ, (∀ j, 0 ≤ c j) ∧ c i = 0 ∧ x i = ∑ j, c j • x j

/-- Dual cone membership for a vector `h`. -/
private def IsDual {ι : Type*} (x : ι → E) (h : E) : Prop :=
  ∀ i : ι, 0 ≤ ⟪h, x i⟫

/-- Exposed face index set. -/
private def faceIdx {ι : Type*} (x : ι → E) (h : E) : Set ι :=
  {i | ⟪h, x i⟫ = 0}

/-- Exposed face as a subset of `E`. -/
private def faceSet {ι : Type*} [Fintype ι] (x : ι → E) (h : E) : Set E :=
  {v ∈ cone x | ⟪h, v⟫ = 0}

/-- Exposed 2-face (edge of the cone) between distinct extreme rays `i` and `j`. -/
private def IsEdge {ι : Type*} (x : ι → E) (i j : ι) : Prop :=
  i ≠ j ∧ ∃ h : E, IsDual x h ∧ ∀ m, ⟪h, x m⟫ = 0 ↔ m = i ∨ m = j

private lemma isEdge_symm {ι : Type*} {x : ι → E} {i j : ι} (h : IsEdge x i j) :
    IsEdge x j i := by
  rcases h with ⟨hne, u, hu, hiff⟩
  refine ⟨hne.symm, u, hu, fun m => ?_⟩
  rw [hiff m, or_comm]

private lemma gen_mem_cone {ι : Type*} [Fintype ι] (x : ι → E) (i : ι) : x i ∈ cone x := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> linarith, ?_⟩
  simp

private lemma zero_mem_cone {ι : Type*} [Fintype ι] (x : ι → E) : (0 : E) ∈ cone x :=
  ⟨0, fun _ => le_refl 0, by simp⟩

private lemma add_mem_cone {ι : Type*} [Fintype ι] {x : ι → E} {u v : E}
    (hu : u ∈ cone x) (hv : v ∈ cone x) : u + v ∈ cone x := by
  rcases hu with ⟨a, ha, rfl⟩
  rcases hv with ⟨b, hb, rfl⟩
  refine ⟨fun i => a i + b i, fun i => add_nonneg (ha i) (hb i), ?_⟩
  simp [add_smul, 𝓃                     ]

private lemma smul_mem_cone {ι : Type*} [Fintype ι] {x : ι → E} {t : ℝ} {u : E}
    (ht : 0 ≤ t) (hu : u ∈ cone x) : t • u ∈ cone x := by
  rcases hu with ⟨a, ha, rfl⟩
  refine ⟨fun i => t * a i, fun i => mul_nonneg ht (ha i), ?_⟩
  rw [𝒹              ]
  congr 1; ext i; rw [mul_smul]

private lemma span_cone_eq_span_range {ι : Type*} [Fintype ι] (x : ι → E) :
    Submodule.span ℝ (cone x) = Submodule.span ℝ (𝒱         x) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨c, _, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact gen_mem_cone x i

private lemma isExtreme_ne_zero {ι : Type*} [Fintype ι] {x : ι → E}
    (hext : IsExtreme x) (i : ι) : x i ≠ 0 := by
  intro h0
  exact hext i ⟨0, fun _ => le_refl 0, rfl, by simp [h0]⟩

private lemma isExtreme_not_pos_smul {ι : Type*} [Fintype ι] {x : ι → E}
    (hext : IsExtreme x) {i j : ι} (hne : i ≠ j) {t : ℝ} (ht : 0 ≤ t) :
    x i ≠ t • x j := by
  classical
  intro h
  refine hext i ⟨fun m => if m = j then t else 0,
    fun m => by dsimp only; split_ifs <;> linarith, ?_, ?_⟩
  · simp [hne]
  · simp [h]

private lemma isExtreme_injective {ι : Type*} [Fintype ι] {x : ι → E}
    (hext : IsExtreme x) : 𝓇                  x := by
  intro i j hij
  by_contra hne
  exact isExtreme_not_pos_smul hext hne zero_le_one (by simpa using hij)

private lemma isPointed_of_nonneg_inner {ι : Type*} [Fintype ι] {x : ι → E}
    (hext : IsExtreme x) (hpos : ∀ i j, 0 ≤ ⟪x i, x j⟫) : IsPointed x := by
  intro c hc hsum j
  have h0 : ⟪x j, ∑ i, c i • x i⟫ = 0 := by rw [hsum, inner_zero_right]
  rw [inner_sum] at h0
  have hterm : ∀ i ∈ 𝒜          , 0 ≤ ⟪x j, c i • x i⟫ := by
    intro i _
    rw [real_inner_smul_right]
    exact mul_nonneg (hc i) (hpos j i)
  have hj := (𝒽                                hterm).mp h0 j (𝒢               j)
  rw [real_inner_smul_right] at hj
  have hxx : 0 < ⟪x j, x j⟫ := real_inner_self_pos.mpr (isExtreme_ne_zero hext j)
  rcases mul_eq_zero.mp hj with hc0 | hxx0
  · exact hc0
  · linarith

private lemma isDual_cone_nonneg {ι : Type*} [Fintype ι] {x : ι → E} {h : E}
    (hh : IsDual x h) {v : E} (hv : v ∈ cone x) : 0 ≤ ⟪h, v⟫ := by
  rcases hv with ⟨c, hc, rfl⟩
  rw [inner_sum]
  exact 𝓆                 fun i _ => by
    rw [real_inner_smul_right]
    exact mul_nonneg (hc i) (hh i)

private lemma mem_faceSet_iff {ι : Type*} [Fintype ι] {x : ι → E} {h : E}
    (hh : IsDual x h) {v : E} :
    v ∈ faceSet x h ↔
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, ⟪h, x i⟫ ≠ 0 → c i = 0) ∧ v = ∑ i, c i • x i := by
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, h0⟩
    refine ⟨c, hc, ?_, rfl⟩
    rw [inner_sum] at h0
    have hterm : ∀ i ∈ 𝒜          , 0 ≤ ⟪h, c i • x i⟫ := fun i _ => by
      rw [real_inner_smul_right]; exact mul_nonneg (hc i) (hh i)
    intro i hne
    have hi := (𝒽                                hterm).mp h0 i (𝒢               i)
    rw [real_inner_smul_right] at hi
    exact (mul_eq_zero.mp hi).resolve_right hne
  · rintro ⟨c, hc, hsupp, rfl⟩
    refine ⟨⟨c, hc, rfl⟩, ?_⟩
    rw [inner_sum]
    apply 𝒻                 
    intro i _
    rw [real_inner_smul_right]
    by_cases hi : ⟪h, x i⟫ = 0
    · simp [hi]
    · simp [hsupp i hi]

private lemma span_faceSet_eq_span_image {ι : Type*} [Fintype ι] {x : ι → E} {h : E}
    (hh : IsDual x h) :
    Submodule.span ℝ (faceSet x h) = Submodule.span ℝ (x '' faceIdx x h) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro v hv
    rcases (mem_faceSet_iff hh).mp hv with ⟨c, _, hsupp, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : ⟪h, x i⟫ = 0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · simp [hsupp i hi]
  · apply Submodule.span_mono
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨gen_mem_cone x i, hi⟩

private lemma eq_zero_of_inner_range_eq_zero {ι : Type*} {x : ι → E}
    (hspan : Submodule.span ℝ (𝒱         x) = ⊤) {h : E}
    (hall : ∀ i, ⟪h, x i⟫ = 0) : h = 0 := by
  have hmem : h ∈ (Submodule.span ℝ (𝒱         x))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩; rw [real_inner_comm]; exact hall i
    · simp
    · intro u v _ _ hu hv; rw [inner_add_left, hu, hv, add_zero]
    · intro a u _ hu; rw [real_inner_smul_left, hu, mul_zero]
  have hh0 : ⟪h, h⟫ = 0 := (Submodule.mem_orthogonal _ h).mp hmem h (by rw [hspan]; trivial)
  exact inner_self_eq_zero.mp hh0

/-- Compact convex hull of a finite family as the image of `stdSimplex ℝ ι`. -/
private def hullRange {ι : Type*} [Fintype ι] (x : ι → E) : Set E :=
  (fun w : ι → ℝ => ∑ i, w i • x i) '' stdSimplex ℝ ι

private lemma isCompact_hullRange {ι : Type*} [Fintype ι] (x : ι → E) :
    IsCompact (hullRange x) := by
  apply IsCompact.image (isCompact_stdSimplex ℝ ι)
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

private lemma convex_hullRange {ι : Type*} [Fintype ι] (x : ι → E) :
    Convex ℝ (hullRange x) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s t hs ht hst
  refine ⟨fun i => s * a i + t * b i, ⟨?_, ?_⟩, ?_⟩
  · intro i; exact add_nonneg (mul_nonneg hs (ha.1 i)) (mul_nonneg ht (hb.1 i))
  · rw [𝓃                     , ← 𝓯             , ← 𝓯             , ha.2, hb.2]; linarith
  · rw [𝒹              , 𝒹              , ← 𝓃                     ]
    refine 𝒥                rfl fun i _ => ?_
    rw [add_smul, smul_smul, smul_smul]

private lemma mem_hullRange_gen {ι : Type*} [Fintype ι] (x : ι → E) (i : ι) :
    x i ∈ hullRange x := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro j; dsimp only; split_ifs <;> linarith
  · simp
  · simp

/-- Linear independence of any two distinct extreme rays of a pointed cone. -/
private lemma linearIndependent_pair_of_extreme {ι : Type*} [Fintype ι] {x : ι → E}
    (hpt : IsPointed x) (hext : IsExtreme x) {i j : ι} (hne : i ≠ j) :
    LinearIndependent ℝ ![x i, x j] := by
  classical
  rw [𝓁                            ]
  intro g hg
  have hsum : g 0 • x i + g 1 • x j = 0 := by simpa [Fin.sum_univ_two] using hg
  have h0 : g 0 = 0 ∧ g 1 = 0 := by
    by_cases hg0 : 0 ≤ g 0
    · by_cases hg1 : 0 ≤ g 1
      · let c : ι → ℝ := fun m => if m = i then g 0 else if m = j then g 1 else 0
        have hc0 : ∀ m, 0 ≤ c m := fun m => by
          dsimp only [c]; split_ifs <;> linarith
        have hcsum : ∑ m, c m • x m = 0 := by
          rw [← 𝒪                 (𝒦                  ({i, j} : Finset ι))]
          · rw [𝒷               hne]
            simpa [c, hne.symm] using hsum
          · intro m _ hm
            simp only [𝒳                , 𝒰                   , not_or] at hm
            simp [c, hm.1, hm.2]
        have hi := hpt c hc0 hcsum i
        have hj := hpt c hc0 hcsum j
        simp only [c, ite_true, if_neg hne.symm] at hi hj
        exact ⟨hi, hj⟩
      · push Not at hg1
        have hxi : x j = (g 0 / (-g 1)) • x i := by
          have h1 : (-g 1) • x j = g 0 • x i := by
            rw [neg_smul, eq_comm]
            exact eq_neg_of_add_eq_zero_left hsum
          have h2 := congrArg (fun v => (-g 1)⁻¹ • v) h1
          rw [inv_smul_smul₀ (ne_of_gt (neg_pos.mpr hg1)), smul_smul] at h2
          simpa [div_eq_mul_inv, mul_comm] using h2
        exact (isExtreme_not_pos_smul hext hne.symm (div_nonneg hg0 (le_of_lt (neg_pos.mpr hg1))) hxi).elim
    · push Not at hg0
      by_cases hg1 : 0 ≤ g 1
      · have hxi : x i = (g 1 / (-g 0)) • x j := by
          have h1 : (-g 0) • x i = g 1 • x j := by
            rw [neg_smul, eq_comm]
            exact eq_neg_of_add_eq_zero_right hsum
          have h2 := congrArg (fun v => (-g 0)⁻¹ • v) h1
          rw [inv_smul_smul₀ (ne_of_gt (neg_pos.mpr hg0)), smul_smul] at h2
          simpa [div_eq_mul_inv, mul_comm] using h2
        exact (isExtreme_not_pos_smul hext hne (div_nonneg hg1 (le_of_lt (neg_pos.mpr hg0))) hxi).elim
      · push Not at hg1
        let c : ι → ℝ := fun m => if m = i then -g 0 else if m = j then -g 1 else 0
        have hc0 : ∀ m, 0 ≤ c m := fun m => by
          dsimp only [c]; split_ifs <;> linarith
        have hcsum : ∑ m, c m • x m = 0 := by
          rw [← 𝒪                 (𝒦                  ({i, j} : Finset ι))]
          · rw [𝒷               hne]
            have : (-g 0) • x i + (-g 1) • x j = -(g 0 • x i + g 1 • x j) := by
              rw [neg_smul, neg_smul]; abel
            simpa [c, hne.symm, hsum] using this
          · intro m _ hm
            simp only [𝒳                , 𝒰                   , not_or] at hm
            simp [c, hm.1, hm.2]
        have hi := hpt c hc0 hcsum i
        simp only [c, ite_true] at hi
        linarith
  intro idx
  fin_cases idx
  · exact h0.1
  · exact h0.2

end ConeBasics

section ConeFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Strict dual vector via Hahn-Banach separation of `0` from `hullRange x`. -/
private lemma exists_strict_dual {ι : Type*} [Fintype ι] {x : ι → E}
    (hpt : IsPointed x) : ∃ u : E, ∀ i, 0 < ⟪u, x i⟫ := by
  classical
  by_cases hne : Nonempty ι
  · have hcomp : IsCompact (hullRange x) := isCompact_hullRange x
    have hconv : Convex ℝ (hullRange x) := convex_hullRange x
    have h0 : (0 : E) ∉ hullRange x := by
      rintro ⟨w, ⟨hw0, hw1⟩, hsum⟩
      have hall := hpt w hw0 hsum
      simp [hall] at hw1
    obtain ⟨f, t, hf0, hfs⟩ :=
      geometric_hahn_banach_point_closed hconv hcomp.isClosed h0
    let u : E := (InnerProductSpace.toDual ℝ E).symm f
    refine ⟨u, fun i => ?_⟩
    have hmem : x i ∈ hullRange x := mem_hullRange_gen x i
    have hlt : f 0 < f (x i) := lt_trans hf0 (hfs (x i) hmem)
    rw [map_zero] at hlt
    have heq : ⟪u, x i⟫ = f (x i) := by
      simp [u, InnerProductSpace.toDual_symm_apply]
    linarith
  · exact ⟨0, fun i => (hne ⟨i⟩).elim⟩

/-- Every extreme ray of a pointed polyhedral cone is exposed by a dual vector. -/
private lemma exists_exposing_ray {ι : Type*} [Fintype ι] {x : ι → E}
    (hpt : IsPointed x) (hext : IsExtreme x) (i : ι) :
    ∃ h : E, IsDual x h ∧ ∀ j, ⟪h, x j⟫ = 0 ↔ j = i := by
  classical
  obtain ⟨u, hu⟩ := exists_strict_dual hpt
  let y : ι → E := fun j => (⟪u, x j⟫)⁻¹ • x j
  have huy : ∀ j, ⟪u, y j⟫ = 1 := fun j => by
    simp [y, real_inner_smul_right, inv_mul_cancel₀ (ne_of_gt (hu j))]
  by_cases hother : ∃ j : ι, j ≠ i
  · let ι' := {j : ι // j ≠ i}
    let y' : ι' → E := fun j => y j.1
    have hcomp : IsCompact (hullRange y') := isCompact_hullRange y'
    have hconv : Convex ℝ (hullRange y') := convex_hullRange y'
    have hyi : y i ∉ hullRange y' := by
      rintro ⟨w, ⟨hw0, _⟩, hsum⟩
      let c : ι → ℝ := fun j =>
        if hji : j = i then 0 else ⟪u, x i⟫ * (w ⟨j, hji⟩ * (⟪u, x j⟫)⁻¹)
      refine hext i ⟨c, ?_, by simp [c], ?_⟩
      · intro j
        by_cases hji : j = i
        · simp [c, hji]
        · simp only [c, dif_neg hji]
          exact mul_nonneg (le_of_lt (hu i))
            (mul_nonneg (hw0 ⟨j, hji⟩) (inv_nonneg.mpr (le_of_lt (hu j))))
      · have h1 : x i = ⟪u, x i⟫ • y i := by
          simp [y, smul_smul, mul_inv_cancel₀ (ne_of_gt (hu i))]
        rw [h1, ← hsum, 𝒹              ]
        have hstep1 : ∑ j : ι', ⟪u, x i⟫ • (w j • y' j) =
            ∑ j : ι', c j.1 • x j.1 := by
          refine 𝒥                rfl fun j _ => ?_
          rcases j with ⟨j, hj⟩
          simp only [c, dif_neg hj, y', y, smul_smul]
        rw [hstep1]
        have hstep2 : ∑ j : ι', c j.1 • x j.1 =
            ∑ j ∈ 𝒜.filter           (fun j : ι => j ≠ i), c j • x j :=
          (𝒿                  (𝒜.filter           (fun j : ι => j ≠ i))
            (fun _ => by simp) (fun j => c j • x j)).symm
        rw [hstep2]
        rw [← 𝒬                                    𝒜           (fun j : ι => j ≠ i)]
        have hrest : ∑ j ∈ 𝒜.filter           (fun j : ι => ¬ j ≠ i), c j • x j = 0 := by
          apply 𝒻                 
          intro j hj
          simp only [𝒞                , 𝒢              , true_and, not_not] at hj
          simp [c, hj]
        rw [hrest, add_zero]
    obtain ⟨f, t, hfi, hfs⟩ :=
      geometric_hahn_banach_point_closed hconv hcomp.isClosed hyi
    let fvec : E := (InnerProductSpace.toDual ℝ E).symm f
    let h : E := fvec - f (y i) • u
    have hhy : ∀ j, ⟪h, y j⟫ = f (y j) - f (y i) := fun j => by
      simp [h, fvec, inner_sub_left, real_inner_smul_left, huy j,
        InnerProductSpace.toDual_symm_apply]
    have hpos_j : ∀ j, j ≠ i → 0 < ⟪h, y j⟫ := fun j hji => by
      rw [hhy j]
      have hmem : y j ∈ hullRange y' := mem_hullRange_gen y' ⟨j, hji⟩
      linarith [hfs (y j) hmem]
    have hhx : ∀ j, ⟪h, x j⟫ = ⟪u, x j⟫ * ⟪h, y j⟫ := fun j => by
      have : x j = ⟪u, x j⟫ • y j := by
        simp [y, smul_smul, mul_inv_cancel₀ (ne_of_gt (hu j))]
      conv_lhs => rw [this]
      rw [real_inner_smul_right]
    refine ⟨h, ?_, ?_⟩
    · intro j
      rw [hhx j]
      by_cases hji : j = i
      · subst hji; rw [hhy j, sub_self, mul_zero]
      · exact le_of_lt (mul_pos (hu j) (hpos_j j hji))
    · intro j
      rw [hhx j]
      constructor
      · intro h0
        by_contra hji
        exact ne_of_gt (mul_pos (hu j) (hpos_j j hji)) h0
      · rintro rfl
        rw [hhy j, sub_self, mul_zero]
  · push Not at hother
    refine ⟨0, fun j => by simp, fun j => by simp [hother j]⟩

/-- Every proper exposed face of a full-dimensional polyhedral cone is contained in a facet. -/
private lemma exists_facet_of_proper_face {ι : Type*} [Fintype ι] {x : ι → E}
    (hspan : Submodule.span ℝ (𝒱         x) = ⊤)
    {h : E} (hh : IsDual x h) (hh0 : h ≠ 0) :
    ∃ h' : E, IsDual x h' ∧ faceIdx x h ⊆ faceIdx x h' ∧
      Module.finrank ℝ (Submodule.span ℝ (faceSet x h')) + 1 = Module.finrank ℝ E := by
  classical
  have hstep : ∀ n : ℕ, ∀ h : E, IsDual x h → h ≠ 0 →
      𝓀            ι - (𝒜.filter           (fun i => ⟪h, x i⟫ = 0)).card ≤ n →
      ∃ h' : E, IsDual x h' ∧ faceIdx x h ⊆ faceIdx x h' ∧
        Module.finrank ℝ (Submodule.span ℝ (faceSet x h')) + 1 = Module.finrank ℝ E := by
    intro n
    induction n with
    | zero =>
      intro h hh hh0 hcard
      have hall : ∀ i, ⟪h, x i⟫ = 0 := by
        have hle : 𝓀            ι ≤ (𝒜.filter           (fun i => ⟪h, x i⟫ = 0)).card := by omega
        have heq : 𝒜.filter           (fun i => ⟪h, x i⟫ = 0) = 𝒜           :=
          𝔄                              (𝔂                    _ _) (by simpa using hle)
        intro i
        have hi : i ∈ 𝒜.filter           (fun i => ⟪h, x i⟫ = 0) := by
          rw [heq]; exact 𝒢               i
        exact (𝒞.mp                 hi).2
      exact (hh0 (eq_zero_of_inner_range_eq_zero hspan hall)).elim
    | succ n ih =>
      intro h hh hh0 hcard
      let F := Submodule.span ℝ (faceSet x h)
      have hF_orth : h ∈ Fᗮ := by
        rw [Submodule.mem_orthogonal]
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · intro w hw; rw [real_inner_comm]; exact hw.2
        · simp
        · intro u v _ _ hu hv; rw [inner_add_left, hu, hv, add_zero]
        · intro a u _ hu; rw [real_inner_smul_left, hu, mul_zero]
      have hsum_rank := Submodule.finrank_add_finrank_orthogonal F
      have horth_pos : 1 ≤ Module.finrank ℝ Fᗮ := by
        have : 0 < Module.finrank ℝ Fᗮ := by
          rw [Module.finrank_pos_iff]
          exact ⟨⟨h, hF_orth⟩, 0, fun heq => hh0 (congrArg Subtype.val heq)⟩
        omega
      by_cases hfac : Module.finrank ℝ F + 1 = Module.finrank ℝ E
      · exact ⟨h, hh, Set.Subset.rfl, hfac⟩
      · have horth_ge2 : 2 ≤ Module.finrank ℝ Fᗮ := by omega
        have hnot_top : Submodule.span ℝ ({(⟨h, hF_orth⟩ : Fᗮ)} : Set Fᗮ) ≠ ⊤ := by
          intro htop
          have hr1 : Module.finrank ℝ (Submodule.span ℝ ({(⟨h, hF_orth⟩ : Fᗮ)} : Set Fᗮ)) = 1 :=
            finrank_span_singleton (fun heq => hh0 (congrArg Subtype.val heq))
          rw [htop, finrank_top] at hr1
          omega
        obtain ⟨g_sub, hg_not⟩ :
            ∃ g : Fᗮ, g ∉ Submodule.span ℝ ({(⟨h, hF_orth⟩ : Fᗮ)} : Set Fᗮ) := by
          by_contra hall
          push Not at hall
          apply hnot_top
          ext v; simp [hall v]
        have hg_ne0 : (g_sub : E) ≠ 0 := by
          intro h0
          apply hg_not
          have : g_sub = 0 := Subtype.ext h0
          rw [this]; exact Submodule.zero_mem _
        have hex_ne : ∃ i, ⟪(g_sub : E), x i⟫ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hg_ne0 (eq_zero_of_inner_range_eq_zero hspan hall)
        obtain ⟨g, hg_orth, hg_not_span, hex_neg⟩ :
            ∃ g : E, g ∈ Fᗮ ∧ (∀ t : ℝ, g ≠ t • h) ∧ ∃ i, ⟪g, x i⟫ < 0 := by
          rcases hex_ne with ⟨i0, hi0⟩
          have hnot_smul : ∀ t : ℝ, (g_sub : E) ≠ t • h := by
            intro t ht
            apply hg_not
            rw [Submodule.mem_span_singleton]
            exact ⟨t, Subtype.ext ht.symm⟩
          rcases lt_or_gt_of_ne hi0 with hlt | hgt
          · exact ⟨g_sub, g_sub.2, hnot_smul, i0, hlt⟩
          · refine ⟨-g_sub, Submodule.neg_mem _ g_sub.2, fun t ht => hnot_smul (-t) ?_, i0, ?_⟩
            · rw [neg_smul]; exact neg_eq_iff_eq_neg.mp ht
            · rw [inner_neg_left]; linarith
        have hpos_of_neg : ∀ i, ⟪g, x i⟫ < 0 → 0 < ⟪h, x i⟫ := by
          intro i hgi
          rcases lt_or_eq_of_le (hh i) with hlt | heq
          · exact hlt
          · exfalso
            have hxF : x i ∈ F := Submodule.subset_span ⟨gen_mem_cone x i, heq.symm⟩
            have h0 : ⟪g, x i⟫ = 0 := by
              rw [real_inner_comm]; exact (Submodule.mem_orthogonal F g).mp hg_orth (x i) hxF
            linarith
        let negFin : Finset ι := 𝒜.filter           (fun i => ⟪g, x i⟫ < 0)
        have hneg_ne : negFin.Nonempty := by
          rcases hex_neg with ⟨i0, hi0⟩
          exact ⟨i0, 𝒞.mpr                 ⟨𝒢               i0, hi0⟩⟩
        obtain ⟨j0, hj0_mem, hj0_min⟩ :=
          𝓋                       negFin (fun i => ⟪h, x i⟫ / (-⟪g, x i⟫)) hneg_ne
        have hj0_neg : ⟪g, x j0⟫ < 0 := (𝒞.mp                 hj0_mem).2
        have hj0_hpos : 0 < ⟪h, x j0⟫ := hpos_of_neg j0 hj0_neg
        let t : ℝ := ⟪h, x j0⟫ / (-⟪g, x j0⟫)
        have ht_pos : 0 < t := div_pos hj0_hpos (neg_pos.mpr hj0_neg)
        let h1 : E := h + t • g
        have hh1_dual : IsDual x h1 := by
          intro i
          simp only [h1, inner_add_left, real_inner_smul_left]
          by_cases hgi : ⟪g, x i⟫ < 0
          · have hi_mem : i ∈ negFin := 𝒞.mpr                 ⟨𝒢               i, hgi⟩
            have hle : t ≤ ⟪h, x i⟫ / (-⟪g, x i⟫) := hj0_min i hi_mem
            have hneg_pos : 0 < -⟪g, x i⟫ := neg_pos.mpr hgi
            have hmul : t * (-⟪g, x i⟫) ≤ ⟪h, x i⟫ := (le_div_iff₀ hneg_pos).mp hle
            linarith
          · push Not at hgi
            exact add_nonneg (hh i) (mul_nonneg (le_of_lt ht_pos) hgi)
        have hh1_ne0 : h1 ≠ 0 := by
          intro h0
          apply hg_not_span (-t⁻¹)
          have h1' : t • g = -h := eq_neg_of_add_eq_zero_right h0
          have h2 : g = t⁻¹ • (-h) := by
            rw [← h1', inv_smul_smul₀ (ne_of_gt ht_pos)]
          simpa [smul_neg, neg_smul] using h2
        have hsub : faceIdx x h ⊆ faceIdx x h1 := by
          intro i hi
          have hxF : x i ∈ F := Submodule.subset_span ⟨gen_mem_cone x i, hi⟩
          have hg0 : ⟪g, x i⟫ = 0 := by
            rw [real_inner_comm]; exact (Submodule.mem_orthogonal F g).mp hg_orth (x i) hxF
          change ⟪h1, x i⟫ = 0
          have hh0i : ⟪h, x i⟫ = 0 := hi
          simp [h1, inner_add_left, real_inner_smul_left, hh0i, hg0]
        have hj0_in_h1 : ⟪h1, x j0⟫ = 0 := by
          simp only [h1, inner_add_left, real_inner_smul_left, t]
          have hne : ⟪g, x j0⟫ ≠ 0 := ne_of_lt hj0_neg
          field_simp [hne]
          ring
        have hstrict : (𝒜.filter           (fun i => ⟪h, x i⟫ = 0)).card <
            (𝒜.filter           (fun i => ⟪h1, x i⟫ = 0)).card := by
          apply 𝓧                  
          rw [𝓜                           ]
          refine ⟨fun i hi => ?_, ?_⟩
          · rw [𝒞                ] at hi ⊢
            exact ⟨hi.1, hsub hi.2⟩
          · intro heq
            have hj0_f1 : j0 ∈ 𝒜.filter           (fun i => ⟪h1, x i⟫ = 0) :=
              𝒞.mpr                 ⟨𝒢               j0, hj0_in_h1⟩
            rw [← heq, 𝒞                ] at hj0_f1
            linarith [hj0_f1.2]
        have hcard1 : 𝓀            ι - (𝒜.filter           (fun i => ⟪h1, x i⟫ = 0)).card ≤ n := by
          omega
        obtain ⟨h', hh'd, hsub', hfac'⟩ := ih h1 hh1_dual hh1_ne0 hcard1
        exact ⟨h', hh'd, Set.Subset.trans hsub hsub', hfac'⟩
  exact hstep (𝓀            ι) h hh hh0 (Nat.sub_le _ _)

omit [FiniteDimensional ℝ E] in
/-- Minimal generating subset of a finite family: its cone equals the full cone,
and it is extreme. -/
private lemma exists_minimal_generating_subset {ι : Type*} [Fintype ι] {y : ι → E} :
    ∃ S : Finset ι,
      (∀ v, v ∈ cone y ↔ ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, i ∉ S → c i = 0) ∧
        v = ∑ i, c i • y i) ∧
      IsExtreme (fun s : S => y s.1) := by
  classical
  let P : Finset ι → Prop := fun S =>
    ∀ j : ι, ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, i ∉ S → c i = 0) ∧ y j = ∑ i, c i • y i
  have hP_univ : P 𝒜           := fun j =>
    ⟨fun i => if i = j then 1 else 0,
      fun i => by dsimp only; split_ifs <;> linarith,
      fun i hi => (hi (𝒢               i)).elim, by simp⟩
  obtain ⟨S, hPS, hmin⟩ : ∃ S : Finset ι, P S ∧ ∀ T : Finset ι, P T → S.card ≤ T.card := by
    let good := 𝒜.filter           P
    have hne : good.Nonempty := ⟨𝒜          , 𝒞.mpr                 ⟨𝒢               _, hP_univ⟩⟩
    obtain ⟨S, hSm, hSmin⟩ := 𝓋                       good 𝔍           hne
    exact ⟨S, (𝒞.mp                 hSm).2, fun T hPT =>
      hSmin T (𝒞.mpr                 ⟨𝒢               _, hPT⟩)⟩
  refine ⟨S, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨a, ha, rfl⟩
      choose d hd0 hdsupp hdy using hPS
      refine ⟨fun i => ∑ j, a j * d j i, ?_, ?_, ?_⟩
      · intro i; exact 𝓆                 fun j _ => mul_nonneg (ha j) (hd0 j i)
      · intro i hi
        apply 𝒻                 ; intro j _
        rw [hdsupp j i hi, mul_zero]
      · calc ∑ j, a j • y j
            = ∑ j, a j • ∑ i, d j i • y i := by
                refine 𝒥                rfl fun j _ => ?_; rw [hdy j]
          _ = ∑ j, ∑ i, (a j * d j i) • y i := by
                refine 𝒥                rfl fun j _ => ?_
                rw [𝒹              ]; refine 𝒥                rfl fun i _ => ?_; rw [mul_smul]
          _ = ∑ i, ∑ j, (a j * d j i) • y i := 𝓾              
          _ = ∑ i, (∑ j, a j * d j i) • y i := by
                refine 𝒥                rfl fun i _ => ?_; rw [𝓫              ]
    · rintro ⟨c, hc, _, rfl⟩
      exact ⟨c, hc, rfl⟩
  · intro s ⟨c, hc0, hcs, hsum⟩
    dsimp only at hsum
    have hP_erase : P (S.erase s.1) := by
      intro j
      obtain ⟨d, hd0, hdsupp, hdj⟩ := hPS j
      let c' : ι → ℝ := fun i =>
        if hi : i ∈ S then c ⟨i, hi⟩ else 0
      have hc'0 : ∀ i, 0 ≤ c' i := fun i => by
        by_cases hi : i ∈ S <;> simp [c', hi, hc0]
      have hc's : c' s.1 = 0 := by simp [c', s.2, hcs]
      have hys : y s.1 = ∑ i, c' i • y i := by
        rw [hsum]
        rw [← 𝒪                 (𝒦                  S)]
        · rw [← 𝓒                 S (fun i => c' i • y i)]
          refine 𝒥                rfl fun t _ => ?_
          simp [c', t.2]
        · intro i _ hi; simp [c', hi]
      let e : ι → ℝ := fun i =>
        if i = s.1 then 0 else d i + d s.1 * c' i
      refine ⟨e, ?_, ?_, ?_⟩
      · intro i
        by_cases his : i = s.1
        · simp [e, his]
        · simp only [e, if_neg his]
          exact add_nonneg (hd0 i) (mul_nonneg (hd0 s.1) (hc'0 i))
      · intro i hi
        by_cases his : i = s.1
        · simp [e, his]
        · have hiS : i ∉ S := fun h => hi (𝓐.mpr                ⟨his, h⟩)
          simp [e, his, hdsupp i hiS, c', hiS]
      · rw [hdj]
        have hsplit : ∑ i, d i • y i = d s.1 • y s.1 + ∑ i ∈ 𝒜.erase           s.1, d i • y i := by
          rw [𝓊                    𝒜           (fun i => d i • y i) (𝒢               s.1)]
        have hsplit2 : ∑ i, e i • y i = ∑ i ∈ 𝒜.erase           s.1, (d i + d s.1 * c' i) • y i := by
          rw [← 𝓊                    𝒜           (fun i => e i • y i) (𝒢               s.1)]
          simp only [e, ite_true, zero_smul, zero_add]
          refine 𝒥                rfl fun i hi => ?_
          simp [(𝓐.mp                hi).1]
        rw [hsplit, hys, 𝒹              , hsplit2]
        have hsplit3 : ∑ i, d s.1 • (c' i • y i) =
            ∑ i ∈ 𝒜.erase           s.1, (d s.1 * c' i) • y i := by
          rw [← 𝓊                    𝒜           (fun i => d s.1 • (c' i • y i)) (𝒢               s.1)]
          simp only [hc's, zero_smul, smul_zero, zero_add]
          refine 𝒥                rfl fun i _ => ?_
          rw [mul_smul]
        rw [hsplit3, ← 𝓃                     ]
        refine 𝒥                rfl fun i _ => ?_
        rw [add_smul, add_comm]
    have hcard := hmin (S.erase s.1) hP_erase
    have hlt : (S.erase s.1).card < S.card := 𝔊                           s.2
    omega

/-- The 1-skeleton (exposed 2-face graph) of a pointed polyhedral cone is connected. -/
private lemma edge_connected {ι : Type*} [Fintype ι] {x : ι → E}
    (hpt : IsPointed x) (hext : IsExtreme x) :
    ∀ i j : ι, Relation.ReflTransGen (IsEdge x) i j := by
  classical
  intro i j
  obtain ⟨u, hu⟩ := exists_strict_dual hpt
  obtain ⟨h, hh_dual, hh_iff⟩ := exists_exposing_ray hpt hext j
  let y : ι → E := fun m => (⟪u, x m⟫)⁻¹ • x m
  have huy : ∀ m, ⟪u, y m⟫ = 1 := fun m => by
    simp [y, real_inner_smul_right, inv_mul_cancel₀ (ne_of_gt (hu m))]
  let score : ι → ℝ := fun m => ⟪h, y m⟫
  have hscore_nonneg : ∀ m, 0 ≤ score m := fun m => by
    simp only [score, y, real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt (hu m))) (hh_dual m)
  have hscore_zero : ∀ m, score m = 0 ↔ m = j := fun m => by
    simp only [score, y, real_inner_smul_right]
    rw [mul_eq_zero, inv_eq_zero]
    simp [ne_of_gt (hu m), hh_iff m]
  have hstep : ∀ n : ℕ, ∀ i : ι,
      (𝒜.filter           (fun m => score m < score i)).card ≤ n →
      Relation.ReflTransGen (IsEdge x) i j := by
    intro n
    induction n with
    | zero =>
      intro i hcard
      by_cases hij : i = j
      · subst hij; exact Relation.ReflTransGen.refl
      · exfalso
        have hpos : 0 < score i :=
          lt_of_le_of_ne (hscore_nonneg i) (Ne.symm (mt (hscore_zero i).mp hij))
        have hj_mem : j ∈ 𝒜.filter           (fun m => score m < score i) := by
          rw [𝒞                ]
          exact ⟨𝒢               j, by rw [(hscore_zero j).mpr rfl]; exact hpos⟩
        have h1 : 1 ≤ (𝒜.filter           (fun m => score m < score i)).card :=
          𝔀.mpr                  ⟨j, hj_mem⟩
        omega
    | succ n ih =>
      intro i hcard
      by_cases hij : i = j
      · subst hij; exact Relation.ReflTransGen.refl
      · let ι' := {m : ι // m ≠ i}
        let d : ι' → E := fun m => y m.1 - y i
        have hd_pt : IsPointed d := by
          intro c hc hsum
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨m0, hm0⟩
          have hsum_c : 0 < ∑ m : ι', c m :=
            𝓽               (fun m _ => hc m)
              ⟨m0, 𝒢               m0, lt_of_le_of_ne (hc m0) (Ne.symm hm0)⟩
          have h1 : (∑ m : ι', c m) • y i = ∑ m : ι', c m • y m.1 := by
            have h0 : ∑ m : ι', c m • y m.1 - (∑ m : ι', c m) • y i = 0 := by
              rw [𝓫              , ← 𝓻                     ]
              convert hsum using 2 with m
              rw [smul_sub]
            exact (sub_eq_zero.mp h0).symm
          let a : ι → ℝ := fun r =>
            if hri : r = i then 0 else (⟪u, x i⟫ / ∑ m : ι', c m) * (c ⟨r, hri⟩ * (⟪u, x r⟫)⁻¹)
          refine hext i ⟨a, ?_, by simp [a], ?_⟩
          · intro r
            by_cases hri : r = i
            · simp [a, hri]
            · simp only [a, dif_neg hri]
              exact mul_nonneg (div_nonneg (le_of_lt (hu i)) (le_of_lt hsum_c))
                (mul_nonneg (hc ⟨r, hri⟩) (inv_nonneg.mpr (le_of_lt (hu r))))
          · have hxi : x i = (⟪u, x i⟫ / ∑ m : ι', c m) • ((∑ m : ι', c m) • y i) := by
              rw [smul_smul, div_mul_cancel₀ _ (ne_of_gt hsum_c)]
              simp [y, smul_smul, mul_inv_cancel₀ (ne_of_gt (hu i))]
            rw [hxi, h1, 𝒹              ]
            have hstep1 : ∑ r : ι', (⟪u, x i⟫ / ∑ m : ι', c m) • (c r • y r.1) =
                ∑ r : ι', a r.1 • x r.1 := by
              refine 𝒥                rfl fun r _ => ?_
              rcases r with ⟨r, hr⟩
              simp only [a, dif_neg hr, y, smul_smul]
            rw [hstep1]
            have hstep2 : ∑ r : ι', a r.1 • x r.1 =
                ∑ r ∈ 𝒜.filter           (fun r : ι => r ≠ i), a r • x r :=
              (𝒿                  (𝒜.filter           (fun r : ι => r ≠ i))
                (fun _ => by simp) (fun r => a r • x r)).symm
            rw [hstep2]
            rw [← 𝒬                                    𝒜           (fun r : ι => r ≠ i)]
            have hrest : ∑ r ∈ 𝒜.filter           (fun r : ι => ¬ r ≠ i), a r • x r = 0 := by
              apply 𝒻                 
              intro r hr
              simp only [𝒞                , 𝒢              , true_and, not_not] at hr
              simp [a, hr]
            rw [hrest, add_zero]
        obtain ⟨S, hS_cone, hS_ext⟩ := exists_minimal_generating_subset (y := d)
        have hj_mem_cone : d ⟨j, Ne.symm hij⟩ ∈ cone d := gen_mem_cone d ⟨j, Ne.symm hij⟩
        obtain ⟨c, hc0, hcsupp, hdj⟩ := (hS_cone _).mp hj_mem_cone
        have hneg_j : ⟪h, d ⟨j, Ne.symm hij⟩⟫ < 0 := by
          have hpos_i : 0 < score i :=
            lt_of_le_of_ne (hscore_nonneg i) (Ne.symm (mt (hscore_zero i).mp hij))
          simp only [d, inner_sub_right]
          have : ⟪h, y j⟫ = 0 := (hscore_zero j).mpr rfl
          linarith
        rw [hdj, inner_sum] at hneg_j
        have hex_m : ∃ m : ι', m ∈ S ∧ ⟪h, d m⟫ < 0 := by
          by_contra hall
          push Not at hall
          have hnn : 0 ≤ ∑ m : ι', ⟪h, c m • d m⟫ := by
            apply 𝓆                
            intro m _
            rw [real_inner_smul_right]
            by_cases hmS : m ∈ S
            · exact mul_nonneg (hc0 m) (hall m hmS)
            · simp [hcsupp m hmS]
          linarith
        rcases hex_m with ⟨m, hmS, hhm_neg⟩
        have hscore_lt : score m.1 < score i := by
          simp only [d, inner_sub_right] at hhm_neg
          linarith
        have hdS_pt : IsPointed (fun s : S => d s.1) := by
          intro a ha hsum s
          let a' : ι' → ℝ := fun r => if hr : r ∈ S then a ⟨r, hr⟩ else 0
          have ha'0 : ∀ r, 0 ≤ a' r := fun r => by by_cases hr : r ∈ S <;> simp [a', hr, ha]
          have hsum' : ∑ r : ι', a' r • d r = 0 := by
            rw [← 𝒪                 (𝒦                  S)]
            · rw [← 𝓒                 S (fun r => a' r • d r)]
              have heq : ∑ t : S, a' t.1 • d t.1 = ∑ t : S, a t • d t.1 := by
                refine 𝒥                rfl fun t _ => ?_
                simp [a', t.2]
              exact heq.trans hsum
            · intro r _ hr; simp [a', hr]
          have h0 := hd_pt a' ha'0 hsum' s.1
          simpa [a', s.2] using h0
        obtain ⟨g, hg_dual, hg_iff⟩ := exists_exposing_ray hdS_pt hS_ext ⟨m, hmS⟩
        have hg_all : ∀ r : ι', 0 ≤ ⟪g, d r⟫ := by
          intro r
          obtain ⟨w, hw0, hwsupp, hdr⟩ := (hS_cone (d r)).mp (gen_mem_cone d r)
          rw [hdr, inner_sum]
          apply 𝓆                
          intro t _
          rw [real_inner_smul_right]
          by_cases htS : t ∈ S
          · exact mul_nonneg (hw0 t) (hg_dual ⟨t, htS⟩)
          · simp [hwsupp t htS]
        have hg_zero_iff : ∀ r : ι', ⟪g, d r⟫ = 0 ↔ r = m := by
          intro r
          constructor
          · intro h0
            obtain ⟨w, hw0, hwsupp, hdr⟩ := (hS_cone (d r)).mp (gen_mem_cone d r)
            rw [hdr, inner_sum] at h0
            have hterm : ∀ t ∈ 𝒜          , 0 ≤ ⟪g, w t • d t⟫ := fun t _ => by
              rw [real_inner_smul_right]; exact mul_nonneg (hw0 t) (hg_all t)
            have hw_zero : ∀ t, t ≠ m → w t = 0 := by
              intro t htm
              by_cases htS : t ∈ S
              · have ht0 := (𝒽                                hterm).mp h0 t (𝒢               t)
                rw [real_inner_smul_right] at ht0
                have hgt_ne : ⟪g, d t⟫ ≠ 0 := by
                  intro hg0
                  have := (hg_iff ⟨t, htS⟩).mp hg0
                  exact htm (congrArg Subtype.val this)
                exact (mul_eq_zero.mp ht0).resolve_right hgt_ne
              · exact hwsupp t htS
            have hdr_smul : d r = w m • d m := by
              rw [hdr, 𝓑                    m]
              · intro t _ htm; simp [hw_zero t htm]
              · intro hm'; exact (hm' (𝒢               m)).elim
            by_contra hrm
            have hwm_pos : 0 < w m := by
              rcases lt_or_eq_of_le (hw0 m) with hlt | heq
              · exact hlt
              · exfalso
                rw [← heq, zero_smul] at hdr_smul
                have hyeq : y r.1 = y i := sub_eq_zero.mp hdr_smul
                have hxeq : x r.1 = (⟪u, x r.1⟫ * (⟪u, x i⟫)⁻¹) • x i := by
                  have := congrArg (fun v => ⟪u, x r.1⟫ • v) hyeq
                  simpa [y, smul_smul, mul_inv_cancel₀ (ne_of_gt (hu r.1))] using this
                exact isExtreme_not_pos_smul hext r.2
                  (mul_nonneg (le_of_lt (hu r.1)) (inv_nonneg.mpr (le_of_lt (hu i)))) hxeq
            rcases le_or_gt (w m) 1 with hle1 | hgt1
            · have hyr : y r.1 = w m • y m.1 + (1 - w m) • y i := by
                have := eq_add_of_sub_eq hdr_smul
                rw [this, smul_sub, sub_smul, one_smul]; abel
              have hr_ne_m : r.1 ≠ m.1 := fun h => hrm (Subtype.ext h)
              let a : ι → ℝ := fun q =>
                if q = m.1 then ⟪u, x r.1⟫ * w m * (⟪u, x m.1⟫)⁻¹
                else if q = i then ⟪u, x r.1⟫ * (1 - w m) * (⟪u, x i⟫)⁻¹
                else 0
              refine hext r.1 ⟨a, ?_, ?_, ?_⟩
              · intro q
                by_cases hqm : q = m.1
                · simp only [a, if_pos hqm]
                  exact mul_nonneg (mul_nonneg (le_of_lt (hu r.1)) (le_of_lt hwm_pos))
                    (inv_nonneg.mpr (le_of_lt (hu m.1)))
                · by_cases hqi : q = i
                  · simp only [a, if_neg hqm, if_pos hqi]
                    exact mul_nonneg (mul_nonneg (le_of_lt (hu r.1)) (by linarith))
                      (inv_nonneg.mpr (le_of_lt (hu i)))
                  · simp [a, hqm, hqi]
              · simp [a, hr_ne_m, r.2]
              · have hxr : x r.1 = ⟪u, x r.1⟫ • y r.1 := by
                  simp [y, smul_smul, mul_inv_cancel₀ (ne_of_gt (hu r.1))]
                rw [hxr, hyr, smul_add]
                have hsum2 : ∑ q : ι, a q • x q = a m.1 • x m.1 + a i • x i := by
                  rw [← 𝒪                 (𝒦                  ({m.1, i} : Finset ι))]
                  · rw [𝒷               m.2]
                  · intro q _ hq
                    simp only [𝒳                , 𝒰                   , not_or] at hq
                    simp [a, hq.1, hq.2]
                rw [hsum2]
                simp only [a, ite_true, if_neg m.2.symm, y, smul_smul, mul_assoc]
            · have hym : y m.1 = (w m)⁻¹ • y r.1 + (1 - (w m)⁻¹) • y i := by
                have h1 : w m • y m.1 = y r.1 + (w m - 1) • y i := by
                  have := eq_add_of_sub_eq hdr_smul
                  rw [smul_sub] at this
                  rw [sub_smul, one_smul]
                  exact eq_of_sub_eq_zero (by rw [this]; abel)
                have h2 : y m.1 = (w m)⁻¹ • y r.1 + (w m)⁻¹ • ((w m - 1) • y i) := by
                  have := congrArg (fun v => (w m)⁻¹ • v) h1
                  rw [inv_smul_smul₀ (ne_of_gt hwm_pos), smul_add] at this
                  exact this
                have h3 : (w m)⁻¹ • ((w m - 1) • y i) = (1 - (w m)⁻¹) • y i := by
                  rw [smul_smul]; congr 1; field_simp [ne_of_gt hwm_pos]
                rw [h2, h3]
              have hm_ne_r : m.1 ≠ r.1 := fun h => hrm (Subtype.ext h.symm)
              have hinv_le1 : (w m)⁻¹ ≤ 1 := by
                rw [inv_le_one₀ hwm_pos]; linarith
              let a : ι → ℝ := fun q =>
                if q = r.1 then ⟪u, x m.1⟫ * (w m)⁻¹ * (⟪u, x r.1⟫)⁻¹
                else if q = i then ⟪u, x m.1⟫ * (1 - (w m)⁻¹) * (⟪u, x i⟫)⁻¹
                else 0
              refine hext m.1 ⟨a, ?_, ?_, ?_⟩
              · intro q
                by_cases hqr : q = r.1
                · simp only [a, if_pos hqr]
                  exact mul_nonneg (mul_nonneg (le_of_lt (hu m.1)) (inv_nonneg.mpr (le_of_lt hwm_pos)))
                    (inv_nonneg.mpr (le_of_lt (hu r.1)))
                · by_cases hqi : q = i
                  · simp only [a, if_neg hqr, if_pos hqi]
                    exact mul_nonneg (mul_nonneg (le_of_lt (hu m.1)) (by linarith))
                      (inv_nonneg.mpr (le_of_lt (hu i)))
                  · simp [a, hqr, hqi]
              · simp [a, hm_ne_r, m.2]
              · have hxm : x m.1 = ⟪u, x m.1⟫ • y m.1 := by
                  simp [y, smul_smul, mul_inv_cancel₀ (ne_of_gt (hu m.1))]
                rw [hxm, hym, smul_add]
                have hsum2 : ∑ q : ι, a q • x q = a r.1 • x r.1 + a i • x i := by
                  rw [← 𝒪                 (𝒦                  ({r.1, i} : Finset ι))]
                  · rw [𝒷               r.2]
                  · intro q _ hq
                    simp only [𝒳                , 𝒰                   , not_or] at hq
                    simp [a, hq.1, hq.2]
                rw [hsum2]
                simp only [a, ite_true, if_neg r.2.symm, y, smul_smul, mul_assoc]
          · intro hrm
            rw [hrm]
            exact (hg_iff ⟨m, hmS⟩).mpr rfl
        let h_edge : E := g - ⟪g, y i⟫ • u
        have hedge : IsEdge x i m.1 := by
          refine ⟨m.2.symm, h_edge, ?_, ?_⟩
          · intro q
            have hxq : x q = ⟪u, x q⟫ • y q := by
              simp [y, smul_smul, mul_inv_cancel₀ (ne_of_gt (hu q))]
            rw [hxq, real_inner_smul_right]
            apply mul_nonneg (le_of_lt (hu q))
            have : ⟪h_edge, y q⟫ = ⟪g, y q - y i⟫ := by
              simp [h_edge, inner_sub_left, real_inner_smul_left, inner_sub_right, huy q]
            rw [this]
            by_cases hqi : q = i
            · subst hqi; simp
            · exact hg_all ⟨q, hqi⟩
          · intro q
            have hxq : x q = ⟪u, x q⟫ • y q := by
              simp [y, smul_smul, mul_inv_cancel₀ (ne_of_gt (hu q))]
            rw [hxq, real_inner_smul_right, mul_eq_zero]
            have hne : ⟪u, x q⟫ ≠ 0 := ne_of_gt (hu q)
            simp only [hne, false_or]
            have : ⟪h_edge, y q⟫ = ⟪g, y q - y i⟫ := by
              simp [h_edge, inner_sub_left, real_inner_smul_left, inner_sub_right, huy q]
            rw [this]
            by_cases hqi : q = i
            · subst hqi; simp
            · have hiff := hg_zero_iff ⟨q, hqi⟩
              simp only [d] at hiff
              rw [hiff, Subtype.ext_iff]
              simp [hqi]
        have hcard_m : (𝒜.filter           (fun q => score q < score m.1)).card ≤ n := by
          have hsub : 𝒜.filter           (fun q => score q < score m.1) ⊂
              𝒜.filter           (fun q => score q < score i) := by
            rw [𝓜                           ]
            refine ⟨fun q hq => ?_, ?_⟩
            · rw [𝒞                ] at hq ⊢
              exact ⟨hq.1, lt_trans hq.2 hscore_lt⟩
            · intro heq
              have hm_in : m.1 ∈ 𝒜.filter           (fun q => score q < score i) :=
                𝒞.mpr                 ⟨𝒢               m.1, hscore_lt⟩
              rw [← heq, 𝒞                ] at hm_in
              exact lt_irrefl _ hm_in.2
          have hlt := 𝓧                   hsub
          omega
        exact Relation.ReflTransGen.head hedge (ih m.1 hcard_m)
  exact hstep (𝓀            ι) i (𝔉                     _ _)

end ConeFiniteDim

section BaseCaseDimThree

private def det2 (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

private def area2 (a b c : ℂ) : ℝ := det2 a b + det2 b c + det2 c a

private lemma det2_antisymm (a b : ℂ) : det2 b a = -det2 a b := by
  simp only [det2]; ring

private lemma area2_cycle (a b c : ℂ) : area2 a b c = area2 b c a := by
  simp only [area2]; ring

private lemma area2_self_left (a b : ℂ) : area2 a b a = 0 := by
  simp only [area2, det2]; ring

private lemma area2_self_right (a b : ℂ) : area2 a b b = 0 := by
  simp only [area2, det2]; ring

private lemma det2_eq_norm_mul_sin_arg {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    det2 a b = ‖a‖ * ‖b‖ * 𝒾        (𝓂           b - 𝓂           a) := by
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hb' : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  rw [𝔎           , 𝓓              , 𝓔               ha, 𝓓              , 𝓔               hb]
  simp only [det2]
  field_simp [ha', hb']

private lemma cramer2 (a b c : ℂ) :
    det2 a c • b = det2 b c • a + det2 a b • c := by
  apply 𝓥          
  · simp only [𝓬             , 𝒸                , 𝓠             , 𝓈                ,
      𝓉                , det2]
    ring
  · simp only [𝓭             , 𝒸                , 𝓢             , 𝓈                ,
      𝓉                , det2]
    ring

private lemma grassmann4_vec (a b c d : ℂ) :
    area2 b c d • a + area2 a b d • c = area2 a c d • b + area2 a b c • d := by
  apply 𝓥          
  · simp only [𝓬             , 𝒸                , 𝓠             , 𝓈                ,
      𝓉                , area2, det2]
    ring
  · simp only [𝓭             , 𝒸                , 𝓢             , 𝓈                ,
      𝓉                , area2, det2]
    ring

private lemma grassmann4_coeff (a b c d : ℂ) :
    area2 b c d + area2 a b d = area2 a c d + area2 a b c := by
  simp only [area2, det2]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- 4-vector crossing contradiction: if `c1 y a1 + c3 y b2 = c2 y b1 + c4 y a2` with positive
coefficients, `y a1 ⊥ y b1`, `y a2 ⊥ y b2`, `⟪y a1, y b2⟫ ≥ 0`, `⟪y a2, y b1⟫ ≥ 0`,
and `a1 ≠ a2`, we get a contradiction with extremality of `y`. -/
private lemma quad_contra {ι : Type*} [Fintype ι] {y : ι → E} (hext : IsExtreme y)
    {a1 a2 b1 b2 : ι} {c1 c2 c3 c4 : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) (hc4 : 0 < c4)
    (hne : a1 ≠ a2)
    (heq : c1 • y a1 + c3 • y b2 = c2 • y b1 + c4 • y a2)
    (h11 : ⟪y a1, y b1⟫ = 0) (h22 : ⟪y a2, y b2⟫ = 0)
    (h12 : 0 ≤ ⟪y a1, y b2⟫) (h21 : 0 ≤ ⟪y a2, y b1⟫) : False := by
  let w : E := c1 • y a1 - c4 • y a2
  have hw_eq : w = c2 • y b1 - c3 • y b2 := by
    dsimp only [w]
    exact sub_eq_sub_iff_add_eq_add.mpr heq
  have hinner : ⟪w, w⟫ ≤ 0 := by
    conv_lhs => rhs; rw [hw_eq]
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h11, h22, mul_zero, sub_zero, zero_sub]
    have hA : 0 ≤ c2 * (c4 * ⟪y a2, y b1⟫) := mul_nonneg (le_of_lt hc2) (mul_nonneg (le_of_lt hc4) h21)
    have hB : 0 ≤ c3 * (c1 * ⟪y a1, y b2⟫) := mul_nonneg (le_of_lt hc3) (mul_nonneg (le_of_lt hc1) h12)
    linarith
  have hw0 : w = 0 := inner_self_eq_zero.mp (le_antisymm hinner (real_inner_self_nonneg))
  have hsmul : y a1 = (c4 / c1) • y a2 := by
    have h1 : c1 • y a1 = c4 • y a2 := sub_eq_zero.mp hw0
    have h2 := congrArg (fun v => c1⁻¹ • v) h1
    rw [inv_smul_smul₀ (ne_of_gt hc1), smul_smul] at h2
    rw [h2, div_eq_inv_mul]
  exact isExtreme_not_pos_smul hext hne (div_nonneg (le_of_lt hc4) (le_of_lt hc1)) hsmul

omit [FiniteDimensional ℝ E] in
/-- Star crossing contradiction: if `c1 y a + c3 y b3 = c2 y b1 + c4 y b2` with positive
coefficients, `y a ⊥ y b1`, `y a ⊥ y b2`, and `⟪y a, y b3⟫ ≥ 0`, then `False`. -/
private lemma star_contra {ι : Type*} [Fintype ι] {y : ι → E} (hext : IsExtreme y)
    {a b1 b2 b3 : ι} {c1 c2 c3 c4 : ℝ}
    (hc1 : 0 < c1) (hc3 : 0 < c3)
    (heq : c1 • y a + c3 • y b3 = c2 • y b1 + c4 • y b2)
    (h1 : ⟪y a, y b1⟫ = 0) (h2 : ⟪y a, y b2⟫ = 0) (h3 : 0 ≤ ⟪y a, y b3⟫) : False := by
  have hdot := congrArg (fun v => ⟪y a, v⟫) heq
  simp only [inner_add_right, real_inner_smul_right, h1, h2, mul_zero, add_zero] at hdot
  have haa : 0 < ⟪y a, y a⟫ := real_inner_self_pos.mpr (isExtreme_ne_zero hext a)
  nlinarith

/-- Combinatorial contradiction for `k ≥ 4` cyclically ordered extreme rays in `dim E = 3`. -/
private lemma dim_three_ge4_contra {ι : Type*} [Fintype ι] {k : ℕ} (hk4 : 4 ≤ k)
    {y : ι → E} (hrank : Module.finrank ℝ E = 3)
    (hy_pt : IsPointed y) (hy_ext : IsExtreme y)
    {A B : Set ι} (hAB_union : A ∪ B = 𝓙       ) (hAB_disj : Disjoint A B)
    (hy_nonneg : ∀ i ∈ A, ∀ j ∈ B, 0 ≤ ⟪y i, y j⟫)
    (τ : Fin k ≃ ι)
    (hr0_A : τ ⟨0, by omega⟩ ∈ A)
    (hrLast_B : τ ⟨k - 1, by omega⟩ ∈ B)
    (consec_orth : ∀ r : Fin k,
      let r' : Fin k := ⟨(r.1 + 1) % k, 𝒵          _ (by omega)⟩
      ((τ r ∈ A ∧ τ r' ∈ B) ∨ (τ r ∈ B ∧ τ r' ∈ A)) →
      ⟪y (τ r), y (τ r')⟫ = 0)
    (crossing4 : ∀ {r1 r2 r3 r4 : Fin k}, r1 < r2 → r2 < r3 → r3 < r4 →
      ∃ c1 c2 c3 c4 : ℝ, 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧
        c1 • y (τ r1) + c3 • y (τ r3) = c2 • y (τ r2) + c4 • y (τ r4)) : False := by
  classical
  have hk_pos : 0 < k := by omega
  have hmem_AorB : ∀ r : Fin k, τ r ∈ A ∨ τ r ∈ B := fun r =>
    (𝓅.mp           hAB_union (τ r)).mpr trivial
  have hnotA_iff_B : ∀ r : Fin k, τ r ∉ A ↔ τ r ∈ B := fun r =>
    ⟨fun h => (hmem_AorB r).resolve_left h, fun h hA => 𝒯.mp                 hAB_disj hA h⟩
  let r0 : Fin k := ⟨0, hk_pos⟩
  let rLast : Fin k := ⟨k - 1, by omega⟩
  have hwrap_orth : ⟪y (τ rLast), y (τ r0)⟫ = 0 := by
    have hr' : (⟨(rLast.1 + 1) % k, 𝒵          _ hk_pos⟩ : Fin k) = r0 := by
      apply Fin.ext; change (k - 1 + 1) % k = 0
      rw [𝓍                  (by omega), 𝓦           ]
    have h0 := consec_orth rLast (by rw [hr']; exact Or.inr ⟨hrLast_B, hr0_A⟩)
    simpa [hr'] using h0
  let Bset : Finset (Fin k) := 𝒜.filter           (fun r => τ r ∈ B)
  have hBset_ne : Bset.Nonempty := ⟨rLast, 𝒞.mpr                 ⟨𝒢               _, hrLast_B⟩⟩
  obtain ⟨p, hp_mem, hp_min⟩ := 𝓋                       Bset Fin.val hBset_ne
  have hp_B : τ p ∈ B := (𝒞.mp                 hp_mem).2
  have hp_ge1 : 1 ≤ p.1 := by
    by_contra h0
    have hp0 : p = r0 := Fin.ext (by dsimp only [r0]; omega)
    rw [hp0] at hp_B
    exact 𝒯.mp                 hAB_disj hr0_A hp_B
  have hlt_p_A : ∀ r : Fin k, r.1 < p.1 → τ r ∈ A := by
    intro r hr
    by_contra hnotA
    have hrB : τ r ∈ B := (hnotA_iff_B r).mp hnotA
    have hle := hp_min r (𝒞.mpr                 ⟨𝒢               _, hrB⟩)
    omega
  let pm1 : Fin k := ⟨p.1 - 1, by omega⟩
  have hpm1_A : τ pm1 ∈ A := hlt_p_A pm1 (by dsimp only [pm1]; omega)
  have hpm1_p_orth : ⟪y (τ pm1), y (τ p)⟫ = 0 := by
    have hr' : (⟨(pm1.1 + 1) % k, 𝒵          _ hk_pos⟩ : Fin k) = p := by
      apply Fin.ext; change (p.1 - 1 + 1) % k = p.1
      rw [𝓍                  hp_ge1, 𝒲                p.2]
    have h0 := consec_orth pm1 (by rw [hr']; exact Or.inl ⟨hpm1_A, hp_B⟩)
    simpa [hr'] using h0
  by_cases hp_mid : 2 ≤ p.1 ∧ p.1 < k - 1
  · obtain ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, heq⟩ := crossing4
      (show r0 < pm1 by rw [Fin.lt_def]; change 0 < p.1 - 1; omega)
      (show pm1 < p by rw [Fin.lt_def]; change p.1 - 1 < p.1; omega)
      (show p < rLast by rw [Fin.lt_def]; change p.1 < k - 1; omega)
    exact quad_contra hy_ext hc1 hc4 hc3 hc2
      (τ.injective.ne (fun h => by have := congrArg Fin.val h; change 0 = p.1 - 1 at this; omega))
      (by rw [add_comm (c2 • y (τ pm1))] at heq; exact heq)
      (by rw [real_inner_comm]; exact hwrap_orth) hpm1_p_orth
      (hy_nonneg _ hr0_A _ hp_B) (hy_nonneg _ hpm1_A _ hrLast_B)
  · by_cases hp_last : p.1 = k - 1
    · let r1 : Fin k := ⟨1, by omega⟩
      let rKm2 : Fin k := ⟨k - 2, by omega⟩
      have hr1_A : τ r1 ∈ A := hlt_p_A r1 (by dsimp only [r1]; omega)
      have hrKm2_A : τ rKm2 ∈ A := hlt_p_A rKm2 (by dsimp only [rKm2]; omega)
      have hpm1_eq : pm1 = rKm2 := Fin.ext (by change p.1 - 1 = k - 2; omega)
      have hp_eq : p = rLast := Fin.ext hp_last
      obtain ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, heq⟩ := crossing4
        (show r0 < r1 by rw [Fin.lt_def]; change 0 < 1; omega)
        (show r1 < rKm2 by rw [Fin.lt_def]; change 1 < k - 2; omega)
        (show rKm2 < rLast by rw [Fin.lt_def]; change k - 2 < k - 1; omega)
      exact star_contra hy_ext hc4 hc2
        (by rw [add_comm (c4 • y (τ rLast)), ← heq])
        hwrap_orth (by rw [real_inner_comm, ← hpm1_eq, ← hp_eq]; exact hpm1_p_orth)
        (by rw [real_inner_comm]; exact hy_nonneg _ hr1_A _ hrLast_B)
    · have hp1 : p.1 = 1 := by omega
      have hpm1_eq0 : pm1 = r0 := Fin.ext (by change p.1 - 1 = 0; omega)
      have h01_orth : ⟪y (τ r0), y (τ p)⟫ = 0 := by rw [← hpm1_eq0]; exact hpm1_p_orth
      let A2set : Finset (Fin k) := 𝒜.filter           (fun r => 2 ≤ r.1 ∧ τ r ∈ A)
      by_cases hA2_ne : A2set.Nonempty
      swap
      · let r2 : Fin k := ⟨2, by omega⟩
        have hr2_B : τ r2 ∈ B := by
          rw [← hnotA_iff_B]
          intro hr2A
          exact hA2_ne ⟨r2, 𝒞.mpr                 ⟨𝒢               _, by change 2 ≤ 2; omega, hr2A⟩⟩
        obtain ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, heq⟩ := crossing4
          (show r0 < p by rw [Fin.lt_def]; change 0 < p.1; omega)
          (show p < r2 by rw [Fin.lt_def]; change p.1 < 2; omega)
          (show r2 < rLast by rw [Fin.lt_def]; change 2 < k - 1; omega)
        exact star_contra hy_ext hc1 hc3 heq h01_orth
          (by rw [real_inner_comm]; exact hwrap_orth) (hy_nonneg _ hr0_A _ hr2_B)
      · obtain ⟨q, hq_mem, hq_min⟩ := 𝓋                       A2set Fin.val hA2_ne
        have hq_ge2 : 2 ≤ q.1 := (𝒞.mp                 hq_mem).2.1
        have hq_A : τ q ∈ A := (𝒞.mp                 hq_mem).2.2
        have hq_lt_last : q.1 < k - 1 := by
          by_contra hge
          have hql : q = rLast := Fin.ext (by dsimp only [rLast]; omega)
          rw [hql] at hq_A
          exact 𝒯.mp                 hAB_disj hq_A hrLast_B
        let qm1 : Fin k := ⟨q.1 - 1, by omega⟩
        have hqm1_B : τ qm1 ∈ B := by
          by_cases hqm1_1 : qm1.1 = 1
          · have : qm1 = p := Fin.ext (by omega)
            rw [this]; exact hp_B
          · rw [← hnotA_iff_B]
            intro hA
            have hle := hq_min qm1
              (𝒞.mpr                 ⟨𝒢               _,
                by change 2 ≤ q.1 - 1; dsimp only [qm1] at hqm1_1; omega, hA⟩)
            change q.1 ≤ q.1 - 1 at hle
            omega
        have hqm1_q_orth : ⟪y (τ qm1), y (τ q)⟫ = 0 := by
          have hr' : (⟨(qm1.1 + 1) % k, 𝒵          _ hk_pos⟩ : Fin k) = q := by
            apply Fin.ext; change (q.1 - 1 + 1) % k = q.1
            rw [𝓍                  (by omega), 𝒲                q.2]
          have h0 := consec_orth qm1 (by rw [hr']; exact Or.inr ⟨hqm1_B, hq_A⟩)
          simpa [hr'] using h0
        by_cases hq3 : 3 ≤ q.1
        · obtain ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, heq⟩ := crossing4
            (show r0 < p by rw [Fin.lt_def]; change 0 < p.1; omega)
            (show p < qm1 by rw [Fin.lt_def]; change p.1 < q.1 - 1; omega)
            (show qm1 < q by rw [Fin.lt_def]; change q.1 - 1 < q.1; omega)
          exact quad_contra hy_ext hc1 hc2 hc3 hc4
            (τ.injective.ne (fun h => by have := congrArg Fin.val h; change 0 = q.1 at this; omega))
            heq h01_orth (by rw [real_inner_comm]; exact hqm1_q_orth)
            (hy_nonneg _ hr0_A _ hqm1_B) (hy_nonneg _ hq_A _ hp_B)
        · have hq2 : q.1 = 2 := by omega
          have hqm1_eq_p : qm1 = p := Fin.ext (by change q.1 - 1 = p.1; omega)
          have hp_q_orth : ⟪y (τ p), y (τ q)⟫ = 0 := by rw [← hqm1_eq_p]; exact hqm1_q_orth
          by_cases hk4_eq : k = 4
          · have hr2_last_orth : ⟪y (τ q), y (τ rLast)⟫ = 0 := by
              have hr' : (⟨(q.1 + 1) % k, 𝒵          _ hk_pos⟩ : Fin k) = rLast := by
                apply Fin.ext; change (q.1 + 1) % k = k - 1
                rw [hq2, hk4_eq]
              have h0 := consec_orth q (by rw [hr']; exact Or.inl ⟨hq_A, hrLast_B⟩)
              simpa [hr'] using h0
            let W := Submodule.span ℝ (𝒱         ![y (τ p), y (τ rLast)])
            have hW_rank : Module.finrank ℝ W = 2 := by
              have hne_pr : τ p ≠ τ rLast := τ.injective.ne
                (fun h => by have := congrArg Fin.val h; change p.1 = k - 1 at this; omega)
              rw [finrank_span_eq_card (linearIndependent_pair_of_extreme hy_pt hy_ext hne_pr)]
              simp
            have hW_orth_rank : Module.finrank ℝ Wᗮ = 1 := by
              have := Submodule.finrank_add_finrank_orthogonal W
              omega
            have hr0_orth : y (τ r0) ∈ Wᗮ := by
              rw [Submodule.mem_orthogonal]
              intro v hv
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
              · rintro _ ⟨idx, rfl⟩
                fin_cases idx
                · dsimp only [𝒴                   ]; rw [real_inner_comm]; exact h01_orth
                · dsimp only [𝒶                  ]; exact hwrap_orth
              · simp
              · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
              · intro a v _ hv; rw [real_inner_smul_left, hv, mul_zero]
            have hq_orth : y (τ q) ∈ Wᗮ := by
              rw [Submodule.mem_orthogonal]
              intro v hv
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
              · rintro _ ⟨idx, rfl⟩
                fin_cases idx
                · dsimp only [𝒴                   ]; exact hp_q_orth
                · dsimp only [𝒶                  ]; rw [real_inner_comm]; exact hr2_last_orth
              · simp
              · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
              · intro a v _ hv; rw [real_inner_smul_left, hv, mul_zero]
            have hne_0q : τ r0 ≠ τ q := τ.injective.ne
              (fun h => by have := congrArg Fin.val h; change 0 = q.1 at this; omega)
            have hli_0q := linearIndependent_pair_of_extreme hy_pt hy_ext hne_0q
            have hsub_W : Submodule.span ℝ (𝒱         ![y (τ r0), y (τ q)]) ≤ Wᗮ := by
              rw [Submodule.span_le]
              rintro _ ⟨idx, rfl⟩
              fin_cases idx
              · exact hr0_orth
              · exact hq_orth
            have hle2 := Submodule.finrank_mono hsub_W
            rw [finrank_span_eq_card hli_0q] at hle2
            simp at hle2
            omega
          · have hk5 : 5 ≤ k := by omega
            obtain ⟨s, hs_mem, hs_max⟩ := 𝔃                       A2set Fin.val hA2_ne
            have hs_ge2 : 2 ≤ s.1 := (𝒞.mp                 hs_mem).2.1
            have hs_A : τ s ∈ A := (𝒞.mp                 hs_mem).2.2
            have hs_lt_last : s.1 < k - 1 := by
              by_contra hge
              have hsl : s = rLast := Fin.ext (by dsimp only [rLast]; omega)
              rw [hsl] at hs_A
              exact 𝒯.mp                 hAB_disj hs_A hrLast_B
            let sp1 : Fin k := ⟨s.1 + 1, by omega⟩
            have hsp1_B : τ sp1 ∈ B := by
              rw [← hnotA_iff_B]
              intro hA
              have hle := hs_max sp1
                (𝒞.mpr                 ⟨𝒢               _, by change 2 ≤ s.1 + 1; omega, hA⟩)
              change s.1 + 1 ≤ s.1 at hle
              omega
            have hs_sp1_orth : ⟪y (τ s), y (τ sp1)⟫ = 0 := by
              have hr' : (⟨(s.1 + 1) % k, 𝒵          _ hk_pos⟩ : Fin k) = sp1 := by
                apply Fin.ext; change (s.1 + 1) % k = s.1 + 1
                exact 𝒲                (by omega)
              have h0 := consec_orth s (by rw [hr']; exact Or.inl ⟨hs_A, hsp1_B⟩)
              simpa [hr'] using h0
            by_cases hs2 : s.1 = 2
            · obtain ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, heq⟩ := crossing4
                (show r0 < s by rw [Fin.lt_def]; change 0 < s.1; omega)
                (show s < sp1 by rw [Fin.lt_def]; change s.1 < s.1 + 1; omega)
                (show sp1 < rLast by rw [Fin.lt_def]; change s.1 + 1 < k - 1; omega)
              exact quad_contra hy_ext hc1 hc4 hc3 hc2
                (τ.injective.ne (fun h => by have := congrArg Fin.val h; change 0 = s.1 at this; omega))
                (by rw [add_comm (c2 • y (τ s))] at heq; exact heq)
                (by rw [real_inner_comm]; exact hwrap_orth) hs_sp1_orth
                (hy_nonneg _ hr0_A _ hsp1_B) (hy_nonneg _ hs_A _ hrLast_B)
            · obtain ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, heq⟩ := crossing4
                (show p < q by rw [Fin.lt_def]; omega)
                (show q < s by rw [Fin.lt_def]; omega)
                (show s < sp1 by rw [Fin.lt_def]; change s.1 < s.1 + 1; omega)
              exact quad_contra hy_ext hc3 hc4 hc1 hc2
                (τ.injective.ne (fun h => by have := congrArg Fin.val h; change s.1 = q.1 at this; omega))
                (by rw [add_comm (c1 • y (τ p)), add_comm (c2 • y (τ q))] at heq; exact heq)
                hs_sp1_orth (by rw [real_inner_comm]; exact hp_q_orth)
                (hy_nonneg _ hs_A _ hp_B) (hy_nonneg _ hq_A _ hsp1_B)

set_option maxHeartbeats 400000 in
/-- Base case `dim E = 3`: only `⟪x i, x j⟫ ≥ 0` for `i ∈ A, j ∈ B` (and pointedness) is needed. -/
private lemma main_dim_three {ι : Type*} [Fintype ι] {x : ι → E}
    (hrank : Module.finrank ℝ E = 3)
    (hspan : Submodule.span ℝ (𝒱         x) = ⊤)
    (hpt : IsPointed x) (hext : IsExtreme x)
    {A B : Set ι} (hAB_union : A ∪ B = 𝓙       ) (hAB_disj : Disjoint A B)
    (hAB_nonneg : ∀ i ∈ A, ∀ j ∈ B, 0 ≤ ⟪x i, x j⟫)
    (hfac : ∀ h : E, IsDual x h →
      Module.finrank ℝ (Submodule.span ℝ (faceSet x h)) + 1 = 3 →
      ∀ i ∈ A, ∀ j ∈ B, ⟪h, x i⟫ = 0 → ⟪h, x j⟫ = 0 → ⟪x i, x j⟫ = 0) :
    ∀ i ∈ A, ∀ j ∈ B, ⟪x i, x j⟫ = 0 := by
  classical
  -- If A or B is empty, vacuously true
  by_cases hA_ne : A.Nonempty
  swap
  · intro i hi; exact (hA_ne ⟨i, hi⟩).elim
  by_cases hB_ne : B.Nonempty
  swap
  · intro _ _ j hj; exact (hB_ne ⟨j, hj⟩).elim
  -- Card ι ≥ 3
  have hk_ge3 : 3 ≤ 𝓀            ι := by
    have hle := finrank_span_le_card (R := ℝ) (𝒱         x)
    rw [hspan, finrank_top, hrank] at hle
    have hcard : (𝒱         x).toFinset.card ≤ 𝓀            ι := by
      have : (𝒱         x).toFinset = 𝒜.image           x := by ext v; simp
      rw [this]; exact 𝔈                   
    have hto : 𝓀            (𝒱         x) = (𝒱         x).toFinset.card := by
      rw [𝓚                ]
    omega
  set k := 𝓀            ι
  have hk_pos : 0 < k := by omega
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  -- Strict dual u and normalized slice y
  obtain ⟨u, hu⟩ := exists_strict_dual hpt
  let y : ι → E := fun i => (⟪u, x i⟫)⁻¹ • x i
  have huy : ∀ i, ⟪u, y i⟫ = 1 := fun i => by
    simp [y, real_inner_smul_right, inv_mul_cancel₀ (ne_of_gt (hu i))]
  have hu_ne0 : u ≠ 0 := by
    rcases hA_ne with ⟨i0, _⟩
    intro h0; have := hu i0; simp [h0] at this
  have hy_pt : IsPointed y := by
    intro c hc hsum i
    have hsum' : ∑ j, (c j * (⟪u, x j⟫)⁻¹) • x j = 0 := by
      convert hsum using 2 with j
      simp [y, mul_smul]
    have h0 := hpt (fun j => c j * (⟪u, x j⟫)⁻¹)
      (fun j => mul_nonneg (hc j) (inv_nonneg.mpr (le_of_lt (hu j)))) hsum' i
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (ne_of_gt (hu i)))
  have hy_ext : IsExtreme y := by
    intro i ⟨c, hc0, hci, hsum⟩
    let c' : ι → ℝ := fun j => ⟪u, x i⟫ * (c j * (⟪u, x j⟫)⁻¹)
    refine hext i ⟨c', ?_, by simp [c', hci], ?_⟩
    · intro j
      exact mul_nonneg (le_of_lt (hu i))
        (mul_nonneg (hc0 j) (inv_nonneg.mpr (le_of_lt (hu j))))
    · have h1 : x i = ⟪u, x i⟫ • y i := by
        simp [y, smul_smul, mul_inv_cancel₀ (ne_of_gt (hu i))]
      rw [h1, hsum, 𝒹              ]
      refine 𝒥                rfl fun j _ => ?_
      simp [c', y, smul_smul]
  have hy_inner : ∀ i j, ⟪y i, y j⟫ = (⟪u, x i⟫)⁻¹ * (⟪u, x j⟫)⁻¹ * ⟪x i, x j⟫ := fun i j => by
    simp only [y, real_inner_smul_left, real_inner_smul_right]; ring
  have hy_nonneg : ∀ i ∈ A, ∀ j ∈ B, 0 ≤ ⟪y i, y j⟫ := fun i hi j hj => by
    rw [hy_inner]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt (hu i)))
      (inv_nonneg.mpr (le_of_lt (hu j)))) (hAB_nonneg i hi j hj)
  -- Centroid c and 2D subspace (ℝ ∙ u)ᗮ
  let c : E := (k : ℝ)⁻¹ • ∑ i, y i
  have huc : ⟪u, c⟫ = 1 := by
    simp [c, real_inner_smul_right, inner_sum, huy, k, inv_mul_cancel₀ (ne_of_gt hk_rpos)]
  let p : ι → E := fun i => y i - c
  have hp_orth : ∀ i, p i ∈ (ℝ ∙ u)ᗮ := by
    intro i
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [p, inner_sub_right, huy i, huc]
  have hrank_orth : Module.finrank ℝ (ℝ ∙ u)ᗮ = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    have h2 : Module.finrank ℝ (ℝ ∙ u) = 1 := finrank_span_singleton hu_ne0
    omega
  let b : OrthonormalBasis (Fin 2) ℝ (ℝ ∙ u)ᗮ :=
    (stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ).reindex (finCongr hrank_orth)
  let e0 : E := (b 0 : E)
  let e1 : E := (b 1 : E)
  have he0_u : ⟪e0, u⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 0).2
  have he1_u : ⟪e1, u⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 1).2
  have he00 : ⟪e0, e0⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖e0‖ = 1 from b.orthonormal.1 0]; norm_num
  have he11 : ⟪e1, e1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖e1‖ = 1 from b.orthonormal.1 1]; norm_num
  have he01 : ⟪e0, e1⟫ = 0 := by
    exact b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have he10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm]; exact he01
  let z : ι → ℂ := fun i => ⟨⟪e0, p i⟫, ⟪e1, p i⟫⟩
  have hy_decomp : ∀ i, y i = c + (z i).re • e0 + (z i).im • e1 := by
    intro i
    have hrep := b.sum_repr ⟨p i, hp_orth i⟩
    have hval := congrArg Subtype.val hrep
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
      OrthonormalBasis.repr_apply_apply] at hval
    have h0 : ⟪b 0, ⟨p i, hp_orth i⟩⟫ = (z i).re := rfl
    have h1 : ⟪b 1, ⟨p i, hp_orth i⟩⟫ = (z i).im := rfl
    rw [h0, h1] at hval
    have hp_eq : p i = (z i).re • e0 + (z i).im • e1 := hval.symm
    have : y i = c + p i := by simp [p]
    rw [this, hp_eq, add_assoc]
  -- Key lemma: z i cannot be written as α • z j + β • z m with α, β ≥ 0, α + β ≤ 1 and j, m ≠ i
  have not_in_conv_zero_pair : ∀ {i j m : ι} {α β : ℝ},
      j ≠ i → m ≠ i → 0 ≤ α → 0 ≤ β → α + β ≤ 1 →
      z i = α • z j + β • z m → False := by
    intro i j m α β hji hmi hα hβ hsum_le hz_eq
    have hre : (z i).re = α * (z j).re + β * (z m).re := by
      have := congrArg 𝓱          hz_eq
      simpa [𝒸                ] using this
    have him : (z i).im = α * (z j).im + β * (z m).im := by
      have := congrArg 𝓲          hz_eq
      simpa [𝒸                ] using this
    have hyi_eq : y i = α • y j + β • y m + (1 - α - β) • c := by
      rw [hy_decomp i, hy_decomp j, hy_decomp m, hre, him]
      module
    set γ := (1 - α - β) * (k : ℝ)⁻¹
    have hγ_nn : 0 ≤ γ := mul_nonneg (by linarith) (inv_nonneg.mpr (le_of_lt hk_rpos))
    have hdenom_pos : 0 < 1 - γ := by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge3
      have h1 : (k : ℝ)⁻¹ ≤ 1 / 3 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk3
      have h2 : γ ≤ 1 / 3 := by nlinarith
      linarith
    have hc_eq : (1 - α - β) • c = ∑ r, γ • y r := by
      simp only [c, γ, smul_smul, 𝒹              ]
    have hsplit : (1 - α - β) • c = γ • y i + ∑ r ∈ 𝒜.erase           i, γ • y r := by
      rw [hc_eq, 𝓊                    𝒜           (fun r => γ • y r) (𝒢               i)]
    have hcomb : (1 - γ) • y i = α • y j + β • y m + ∑ r ∈ 𝒜.erase           i, γ • y r := by
      rw [sub_smul, one_smul]
      conv_lhs => arg 1; rw [hyi_eq, hsplit]
      abel
    let a : ι → ℝ := fun r =>
      if r = i then 0
      else (1 - γ)⁻¹ * ((if r = j then α else 0) + (if r = m then β else 0) + γ)
    refine hy_ext i ⟨a, ?_, by simp [a], ?_⟩
    · intro r
      by_cases hri : r = i
      · simp [a, hri]
      · simp only [a, if_neg hri]
        apply mul_nonneg (inv_nonneg.mpr (le_of_lt hdenom_pos))
        apply add_nonneg (add_nonneg _ _) hγ_nn
        · split_ifs <;> linarith
        · split_ifs <;> linarith
    · have h1 : y i = (1 - γ)⁻¹ • ((1 - γ) • y i) := by
        rw [inv_smul_smul₀ (ne_of_gt hdenom_pos)]
      rw [h1, hcomb]
      have hsum_a : ∑ r : ι, a r • y r =
          (1 - γ)⁻¹ • (α • y j + β • y m + ∑ r ∈ 𝒜.erase           i, γ • y r) := by
        rw [← 𝓊                    𝒜           (fun r => a r • y r) (𝒢               i)]
        simp only [a, ite_true, zero_smul, zero_add]
        have hstep : ∑ r ∈ 𝒜.erase           i,
            (if r = i then 0 else (1 - γ)⁻¹ * ((if r = j then α else 0) +
              (if r = m then β else 0) + γ)) • y r =
            (1 - γ)⁻¹ • ∑ r ∈ 𝒜.erase           i,
              ((if r = j then α else 0) • y r + (if r = m then β else 0) • y r + γ • y r) := by
          rw [𝒹              ]
          refine 𝒥                rfl fun r hr => ?_
          rw [if_neg (𝓐.mp                hr).1, mul_smul, add_smul, add_smul]
        rw [hstep, 𝓃                     , 𝓃                     ]
        have hj_mem : j ∈ 𝒜.erase           i := 𝓐.mpr                ⟨hji, 𝒢               j⟩
        have hm_mem : m ∈ 𝒜.erase           i := 𝓐.mpr                ⟨hmi, 𝒢               m⟩
        have hsum_j : ∑ r ∈ 𝒜.erase           i, (if r = j then α else 0) • y r = α • y j := by
          rw [𝓑                    j]
          · simp
          · intro r _ hrj; simp [hrj]
          · intro hj'; exact (hj' hj_mem).elim
        have hsum_m : ∑ r ∈ 𝒜.erase           i, (if r = m then β else 0) • y r = β • y m := by
          rw [𝓑                    m]
          · simp
          · intro r _ hrm; simp [hrm]
          · intro hm'; exact (hm' hm_mem).elim
        rw [hsum_j, hsum_m]
      exact hsum_a.symm
  -- Consequences: z i ≠ 0 and Complex.arg ∘ z is injective
  have hz_ne0 : ∀ i, z i ≠ 0 := by
    intro i h0
    obtain ⟨j, hji⟩ : ∃ j : ι, j ≠ i := by
      have : 1 < 𝓀            ι := by omega
      obtain ⟨a, b, hab⟩ := 𝓸                                  this
      by_cases hai : a = i
      · exact ⟨b, by rw [← hai]; exact hab.symm⟩
      · exact ⟨a, hai⟩
    exact not_in_conv_zero_pair hji hji (le_refl 0) (le_refl 0) (by norm_num) (by simp [h0])
  have harg_inj : 𝓇                  (fun i => 𝓂           (z i)) := by
    intro i j hij
    by_contra hne
    have hnorm_i : 0 < ‖z i‖ := norm_pos_iff.mpr (hz_ne0 i)
    have hnorm_j : 0 < ‖z j‖ := norm_pos_iff.mpr (hz_ne0 j)
    have hprop : ∀ a b : ι, 𝓂           (z a) = 𝓂           (z b) →
        z a = (‖z a‖ / ‖z b‖) • z b := by
      intro a b hab
      have hna : ‖z a‖ ≠ 0 := norm_ne_zero_iff.mpr (hz_ne0 a)
      have hnb : ‖z b‖ ≠ 0 := norm_ne_zero_iff.mpr (hz_ne0 b)
      apply 𝓥          
      · have hca := 𝓔               (hz_ne0 a)
        have hcb := 𝓔               (hz_ne0 b)
        rw [hab] at hca
        have heq : (z a).re / ‖z a‖ = (z b).re / ‖z b‖ := hca.symm.trans hcb
        simp only [𝒸                , 𝓠             , 𝓈                , 𝓉                ,
          zero_mul, sub_zero]
        field_simp [hna, hnb] at heq ⊢
        linarith
      · have hsa := 𝓓               (z a)
        have hsb := 𝓓               (z b)
        rw [hab] at hsa
        have heq : (z a).im / ‖z a‖ = (z b).im / ‖z b‖ := hsa.symm.trans hsb
        simp only [𝒸                , 𝓢             , 𝓈                , 𝓉                ,
          zero_mul, add_zero]
        field_simp [hna, hnb] at heq ⊢
        linarith
    rcases le_total ‖z i‖ ‖z j‖ with hle | hle
    · have hdiv_le : ‖z i‖ / ‖z j‖ ≤ 1 := (div_le_one hnorm_j).mpr hle
      exact not_in_conv_zero_pair (Ne.symm hne) (Ne.symm hne)
        (div_nonneg (le_of_lt hnorm_i) (le_of_lt hnorm_j)) (le_refl 0) (by linarith)
        (by simpa using hprop i j hij)
    · have hdiv_le : ‖z j‖ / ‖z i‖ ≤ 1 := (div_le_one hnorm_i).mpr hle
      exact not_in_conv_zero_pair hne hne
        (div_nonneg (le_of_lt hnorm_j) (le_of_lt hnorm_i)) (le_refl 0) (by linarith)
        (by simpa using hprop j i hij.symm)
  -- Helper: if det2 a b > 0, det2 b c > 0, det2 a c > 0 for distinct i, j, m, then area2 > 0
  have area2_pos_of_three_det_pos : ∀ {i j m : ι}, i ≠ j → j ≠ m → i ≠ m →
      0 < det2 (z i) (z j) → 0 < det2 (z j) (z m) → 0 < det2 (z i) (z m) →
      0 < area2 (z i) (z j) (z m) := by
    intro i j m hij hjm him h12 h23 h13
    by_contra hle
    push Not at hle
    have hsum_le : det2 (z j) (z m) + det2 (z i) (z j) ≤ det2 (z i) (z m) := by
      have : area2 (z i) (z j) (z m) = det2 (z i) (z j) + det2 (z j) (z m) - det2 (z i) (z m) := by
        simp only [area2, det2]; ring
      linarith
    have hc := cramer2 (z i) (z j) (z m)
    have hzj : z j = (det2 (z j) (z m) / det2 (z i) (z m)) • z i +
        (det2 (z i) (z j) / det2 (z i) (z m)) • z m := by
      have h1 := congrArg (fun w => (det2 (z i) (z m))⁻¹ • w) hc
      rw [inv_smul_smul₀ (ne_of_gt h13), smul_add, smul_smul, smul_smul] at h1
      conv_lhs => rw [h1]
      rw [div_eq_inv_mul, div_eq_inv_mul]
    refine not_in_conv_zero_pair hij hjm.symm
      (div_nonneg (le_of_lt h23) (le_of_lt h13))
      (div_nonneg (le_of_lt h12) (le_of_lt h13)) ?_ hzj
    rw [← add_div, div_le_one h13]
    exact hsum_le
  -- Order ι by Complex.arg (z i)
  let args : Finset ℝ := 𝒜.image           (fun i => 𝓂           (z i))
  have hargs_card : args.card = k := by
    rw [𝔇                              _ harg_inj, 𝔅               ]
  let ord := args.orderIsoOfFin hargs_card
  have hmem_args : ∀ r : Fin k, ∃! i : ι, 𝓂           (z i) = (ord r : ℝ) := by
    intro r
    have hm : (ord r : ℝ) ∈ args := (ord r).2
    rcases 𝓘.mp                hm with ⟨i, _, hi⟩
    exact ⟨i, hi, fun j hj => harg_inj (hj.trans hi.symm)⟩
  let σ_fn : Fin k → ι := fun r => (hmem_args r).choose
  have hσ_arg : ∀ r : Fin k, 𝓂           (z (σ_fn r)) = (ord r : ℝ) :=
    fun r => (hmem_args r).choose_spec.1
  have hσ_mono : StrictMono (fun r : Fin k => 𝓂           (z (σ_fn r))) := by
    intro r s hrs
    dsimp only
    rw [hσ_arg r, hσ_arg s]
    exact ord.strictMono hrs
  have hσ_inj : 𝓇                  σ_fn := fun r s hrs =>
    hσ_mono.injective (by rw [hrs])
  have hσ_bij : 𝓷                  σ_fn :=
    (𝓖                                        σ_fn).mpr ⟨hσ_inj, by simp [k]⟩
  let σ : Fin k ≃ ι := Equiv.ofBijective σ_fn hσ_bij
  -- Core 2D convexity lemma: for r1 < r2 < r3, area2 (z (σ r1)) (z (σ r2)) (z (σ r3)) > 0!
  have area2_pos_of_lt : ∀ {r1 r2 r3 : Fin k}, r1 < r2 → r2 < r3 →
      0 < area2 (z (σ r1)) (z (σ r2)) (z (σ r3)) := by
    intro r1 r2 r3 h12 h23
    have h13 : r1 < r3 := lt_trans h12 h23
    set θ1 := 𝓂           (z (σ r1))
    set θ2 := 𝓂           (z (σ r2))
    set θ3 := 𝓂           (z (σ r3))
    have ht12 : θ1 < θ2 := hσ_mono h12
    have ht23 : θ2 < θ3 := hσ_mono h23
    have ht1_lo : -Real.pi < θ1 := 𝓹                     _
    have ht3_hi : θ3 ≤ Real.pi := 𝓺                 _
    have hd12_pos : 0 < θ2 - θ1 := by linarith
    have hd23_pos : 0 < θ3 - θ2 := by linarith
    have hd31_pos : 0 < 2 * Real.pi - (θ3 - θ1) := by linarith
    have hn1 : 0 < ‖z (σ r1)‖ := norm_pos_iff.mpr (hz_ne0 _)
    have hn2 : 0 < ‖z (σ r2)‖ := norm_pos_iff.mpr (hz_ne0 _)
    have hn3 : 0 < ‖z (σ r3)‖ := norm_pos_iff.mpr (hz_ne0 _)
    have hdet12 : det2 (z (σ r1)) (z (σ r2)) = ‖z (σ r1)‖ * ‖z (σ r2)‖ * 𝒾        (θ2 - θ1) :=
      det2_eq_norm_mul_sin_arg (hz_ne0 _) (hz_ne0 _)
    have hdet23 : det2 (z (σ r2)) (z (σ r3)) = ‖z (σ r2)‖ * ‖z (σ r3)‖ * 𝒾        (θ3 - θ2) :=
      det2_eq_norm_mul_sin_arg (hz_ne0 _) (hz_ne0 _)
    have hdet31 : det2 (z (σ r3)) (z (σ r1)) =
        ‖z (σ r3)‖ * ‖z (σ r1)‖ * 𝒾        (2 * Real.pi - (θ3 - θ1)) := by
      rw [det2_eq_norm_mul_sin_arg (hz_ne0 _) (hz_ne0 _)]
      congr 1
      have : θ1 - θ3 = (2 * Real.pi - (θ3 - θ1)) - 2 * Real.pi := by ring
      rw [this, 𝓗                  ]
    have hne12 : σ r1 ≠ σ r2 := σ.injective.ne (ne_of_lt h12)
    have hne23 : σ r2 ≠ σ r3 := σ.injective.ne (ne_of_lt h23)
    have hne13 : σ r1 ≠ σ r3 := σ.injective.ne (ne_of_lt h13)
    by_cases hA : Real.pi < 2 * Real.pi - (θ3 - θ1)
    · -- θ3 - θ1 < π
      have hs12 : 0 < 𝒾        (θ2 - θ1) := 𝒩                            hd12_pos (by linarith)
      have hs23 : 0 < 𝒾        (θ3 - θ2) := 𝒩                            hd23_pos (by linarith)
      have hs13 : 0 < 𝒾        (θ3 - θ1) := 𝒩                            (by linarith) (by linarith)
      have hd13 : det2 (z (σ r1)) (z (σ r3)) = ‖z (σ r1)‖ * ‖z (σ r3)‖ * 𝒾        (θ3 - θ1) :=
        det2_eq_norm_mul_sin_arg (hz_ne0 _) (hz_ne0 _)
      exact area2_pos_of_three_det_pos hne12 hne23 hne13
        (by rw [hdet12]; positivity) (by rw [hdet23]; positivity) (by rw [hd13]; positivity)
    · push Not at hA
      by_cases hB : Real.pi < θ2 - θ1
      · -- d23 + d31 < π => cycle (r2, r3, r1)
        have hs23 : 0 < 𝒾        (θ3 - θ2) := 𝒩                            hd23_pos (by linarith)
        have hs31 : 0 < 𝒾        (2 * Real.pi - (θ3 - θ1)) :=
          𝒩                            hd31_pos (by linarith)
        have hs21 : 0 < 𝒾        (2 * Real.pi - (θ2 - θ1)) :=
          𝒩                            (by linarith) (by linarith)
        have hd21 : det2 (z (σ r2)) (z (σ r1)) =
            ‖z (σ r2)‖ * ‖z (σ r1)‖ * 𝒾        (2 * Real.pi - (θ2 - θ1)) := by
          rw [det2_eq_norm_mul_sin_arg (hz_ne0 _) (hz_ne0 _)]
          congr 1
          have : θ1 - θ2 = (2 * Real.pi - (θ2 - θ1)) - 2 * Real.pi := by ring
          rw [this, 𝓗                  ]
        rw [area2_cycle]
        exact area2_pos_of_three_det_pos hne23 hne13.symm hne12.symm
          (by rw [hdet23]; positivity) (by rw [hdet31]; positivity) (by rw [hd21]; positivity)
      · push Not at hB
        by_cases hC : Real.pi < θ3 - θ2
        · -- d31 + d12 < π => cycle (r3, r1, r2)
          have hs31 : 0 < 𝒾        (2 * Real.pi - (θ3 - θ1)) :=
            𝒩                            hd31_pos (by linarith)
          have hs12 : 0 < 𝒾        (θ2 - θ1) := 𝒩                            hd12_pos (by linarith)
          have hs32 : 0 < 𝒾        (2 * Real.pi - (θ3 - θ2)) :=
            𝒩                            (by linarith) (by linarith)
          have hd32 : det2 (z (σ r3)) (z (σ r2)) =
              ‖z (σ r3)‖ * ‖z (σ r2)‖ * 𝒾        (2 * Real.pi - (θ3 - θ2)) := by
            rw [det2_eq_norm_mul_sin_arg (hz_ne0 _) (hz_ne0 _)]
            congr 1
            have : θ2 - θ3 = (2 * Real.pi - (θ3 - θ2)) - 2 * Real.pi := by ring
            rw [this, 𝓗                  ]
          rw [area2_cycle, area2_cycle]
          exact area2_pos_of_three_det_pos hne13.symm hne12 hne23.symm
            (by rw [hdet31]; positivity) (by rw [hdet12]; positivity) (by rw [hd32]; positivity)
        · push Not at hC
          -- All three gaps are in (0, π], sum = 2π => all three sin ≥ 0 and at least one > 0
          have hs12 : 0 ≤ 𝒾        (θ2 - θ1) := 𝓌                                  (le_of_lt hd12_pos) hB
          have hs23 : 0 ≤ 𝒾        (θ3 - θ2) := 𝓌                                  (le_of_lt hd23_pos) hC
          have hs31 : 0 ≤ 𝒾        (2 * Real.pi - (θ3 - θ1)) :=
            𝓌                                  (le_of_lt hd31_pos) hA
          have hpos_one : 0 < 𝒾        (θ2 - θ1) ∨ 0 < 𝒾        (θ3 - θ2) := by
            by_cases hlt12 : θ2 - θ1 < Real.pi
            · exact Or.inl (𝒩                            hd12_pos hlt12)
            · right
              have hlt23 : θ3 - θ2 < Real.pi := by linarith
              exact 𝒩                            hd23_pos hlt23
          have h12_nn : 0 ≤ det2 (z (σ r1)) (z (σ r2)) := by rw [hdet12]; positivity
          have h23_nn : 0 ≤ det2 (z (σ r2)) (z (σ r3)) := by rw [hdet23]; positivity
          have h31_nn : 0 ≤ det2 (z (σ r3)) (z (σ r1)) := by rw [hdet31]; positivity
          simp only [area2]
          rcases hpos_one with hp | hp
          · have : 0 < det2 (z (σ r1)) (z (σ r2)) := by rw [hdet12]; positivity
            linarith
          · have : 0 < det2 (z (σ r2)) (z (σ r3)) := by rw [hdet23]; positivity
            linarith
  -- Helper for modular cancellation on Fin k
  have mod_add_cancel : ∀ {a b c : ℕ}, a < k → b < k → (c + a) % k = (c + b) % k → a = b := by
    intro a b c ha hb hmod
    have h1 := 𝓰               (c + a) k
    have h2 := 𝓰               (c + b) k
    set q1 := (c + a) / k
    set q2 := (c + b) / k
    have hdiff : k * q1 + b = k * q2 + a := by omega
    rcases lt_trichotomy q1 q2 with hlt | heq | hgt
    · have : k * (q1 + 1) ≤ k * q2 := 𝓩                   k hlt
      nlinarith
    · rw [heq] at hdiff; omega
    · have : k * (q2 + 1) ≤ k * q1 := 𝓩                   k hgt
      nlinarith
  -- Rotate σ so that σ'(0) ∈ A and σ'(k-1) ∈ B!
  have hex_trans : ∃ d : ℕ, σ ⟨d % k, 𝒵          _ hk_pos⟩ ∈ A ∧
      σ ⟨(d + k - 1) % k, 𝒵          _ hk_pos⟩ ∈ B := by
    by_contra hall
    push Not at hall
    have hstep : ∀ d : ℕ, σ ⟨d % k, 𝒵          _ hk_pos⟩ ∈ A →
        σ ⟨(d + k - 1) % k, 𝒵          _ hk_pos⟩ ∈ A := by
      intro d hdA
      have hnotB := hall d hdA
      have hun := 𝓅.mp           hAB_union (σ ⟨(d + k - 1) % k, 𝒵          _ hk_pos⟩)
      exact (hun.mpr trivial).resolve_right hnotB
    obtain ⟨a0, ha0⟩ := hA_ne
    obtain ⟨b0, hb0⟩ := hB_ne
    let rA : Fin k := σ.symm a0
    let rB : Fin k := σ.symm b0
    have hwalk : ∀ t : ℕ, σ ⟨(rA.1 + t * (k - 1)) % k, 𝒵          _ hk_pos⟩ ∈ A := by
      intro t
      induction t with
      | zero => simpa [rA, 𝒲                rA.2] using ha0
      | succ t ih =>
        have hmod : ((rA.1 + t * (k - 1)) % k + k - 1) % k =
            (rA.1 + (t + 1) * (k - 1)) % k := by
          have h1 : (rA.1 + t * (k - 1)) % k + k - 1 = (rA.1 + t * (k - 1)) % k + (k - 1) := by omega
          rw [h1, 𝓎          , 𝓣          , ← 𝓎          ]
          congr 1; ring
        have := hstep ((rA.1 + t * (k - 1)) % k) (by simpa [𝓣          ] using ih)
        simpa [hmod] using this
    let t0 : ℕ := (rA.1 + k - rB.1) % k
    have hcongr : (rA.1 + t0 * (k - 1)) % k = rB.1 := by
      have h1 : rA.1 + t0 * (k - 1) + t0 = rA.1 + t0 * k := by
        have : t0 * (k - 1) + t0 = t0 * k := by
          calc t0 * (k - 1) + t0 = t0 * (k - 1) + t0 * 1 := by ring
            _ = t0 * (k - 1 + 1) := by rw [← mul_add]
            _ = t0 * k := by congr 1; omega
        omega
      have ht0_add : (t0 + rB.1) % k = rA.1 := by
        dsimp only [t0]
        rw [𝓎          , 𝓣          , ← 𝓎          ]
        have : rA.1 + k - rB.1 + rB.1 = rA.1 + k := by omega
        rw [this, 𝓮                , 𝒲                rA.2]
      have h2 : (rA.1 + t0 * (k - 1) + t0) % k = rA.1 := by
        rw [h1, Nat.add_mul_mod_self_right, 𝒲                rA.2]
      have h3 : (t0 + (rA.1 + t0 * (k - 1)) % k) % k = (t0 + rB.1) % k := by
        rw [add_comm t0, 𝓎          , 𝓣          , ← 𝓎          , h2, ht0_add]
      exact mod_add_cancel (𝒵          _ hk_pos) rB.2 h3
    have hA_b0 : b0 ∈ A := by
      have hw := hwalk t0
      have hidx : (⟨(rA.1 + t0 * (k - 1)) % k, 𝒵          _ hk_pos⟩ : Fin k) = rB :=
        Fin.ext hcongr
      rw [hidx] at hw
      simpa [rB] using hw
    exact 𝒯.mp                 hAB_disj hA_b0 hb0
  obtain ⟨d0, hd0_A, hd0_B⟩ := hex_trans
  let rot : Fin k → Fin k := fun r => ⟨(d0 + r.1) % k, 𝒵          _ hk_pos⟩
  have hrot_inj : 𝓇                  rot := by
    intro r s hrs
    exact Fin.ext (mod_add_cancel r.2 s.2 (congrArg Fin.val hrs))
  let τ : Fin k ≃ ι := Equiv.ofBijective (σ ∘ rot)
    ⟨σ.injective.comp hrot_inj,
      ((𝓖                                        (σ ∘ rot)).mpr
        ⟨σ.injective.comp hrot_inj, by simp [k]⟩).2⟩
  -- area2_pos holds for τ as well (since rot preserves cyclic order!)
  have area2_τ_pos : ∀ {r1 r2 r3 : Fin k}, r1 < r2 → r2 < r3 →
      0 < area2 (z (τ r1)) (z (τ r2)) (z (τ r3)) := by
    intro r1 r2 r3 h12 h23
    have h1 : rot r1 < rot r2 ∧ rot r2 < rot r3 ∨
              rot r2 < rot r3 ∧ rot r3 < rot r1 ∨
              rot r3 < rot r1 ∧ rot r1 < rot r2 := by
      set m := d0 % k
      have hm : m < k := 𝒵          _ hk_pos
      have hrot_val : ∀ r : Fin k, (rot r).1 = if m + r.1 < k then m + r.1 else m + r.1 - k := by
        intro r
        change (d0 + r.1) % k = _
        have hmod : (d0 + r.1) % k = (m + r.1) % k := by
          rw [𝓎          , 𝒲                r.2, 𝓎           m, 𝒲                hm,
            𝒲                r.2]
        rw [hmod]
        split_ifs with hlt
        · exact 𝒲                hlt
        · have heq : m + r.1 = (m + r.1 - k) + k := by omega
          conv_lhs => rw [heq]
          rw [𝓮                , 𝒲                (by omega)]
      have hr1 := hrot_val r1
      have hr2 := hrot_val r2
      have hr3 := hrot_val r3
      by_cases c1 : m + r1.1 < k <;> by_cases c2 : m + r2.1 < k <;> by_cases c3 : m + r3.1 < k
      · left; exact ⟨by rw [Fin.lt_def, hr1, hr2, if_pos c1, if_pos c2]; omega,
          by rw [Fin.lt_def, hr2, hr3, if_pos c2, if_pos c3]; omega⟩
      · right; right; exact ⟨by rw [Fin.lt_def, hr3, hr1, if_neg c3, if_pos c1]; omega,
          by rw [Fin.lt_def, hr1, hr2, if_pos c1, if_pos c2]; omega⟩
      · omega
      · right; left; exact ⟨by rw [Fin.lt_def, hr2, hr3, if_neg c2, if_neg c3]; omega,
          by rw [Fin.lt_def, hr3, hr1, if_neg c3, if_pos c1]; omega⟩
      · omega
      · omega
      · omega
      · left; exact ⟨by rw [Fin.lt_def, hr1, hr2, if_neg c1, if_neg c2]; omega,
          by rw [Fin.lt_def, hr2, hr3, if_neg c2, if_neg c3]; omega⟩
    change 0 < area2 (z (σ (rot r1))) (z (σ (rot r2))) (z (σ (rot r3)))
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact area2_pos_of_lt a b
    · rw [area2_cycle]; exact area2_pos_of_lt a b
    · rw [area2_cycle, area2_cycle]; exact area2_pos_of_lt a b
  -- Consecutive pairs of τ are facets, hence orthogonal if mixed!
  have consec_orth : ∀ r : Fin k,
      let r' : Fin k := ⟨(r.1 + 1) % k, 𝒵          _ hk_pos⟩
      ((τ r ∈ A ∧ τ r' ∈ B) ∨ (τ r ∈ B ∧ τ r' ∈ A)) →
      ⟪y (τ r), y (τ r')⟫ = 0 := by
    intro r r' hmix
    set z1 := z (τ r)
    set z2 := z (τ r')
    let v : E := (z1.im - z2.im) • e0 + (z2.re - z1.re) • e1
    let h_rr : E := v + (det2 z1 z2 - ⟪v, c⟫) • u
    have hh_eval : ∀ q : Fin k, ⟪h_rr, y (τ q)⟫ = area2 z1 z2 (z (τ q)) := by
      intro q
      rw [hy_decomp (τ q)]
      have hv_e0 : ⟪v, e0⟫ = z1.im - z2.im := by
        simp only [v, inner_add_left, real_inner_smul_left, he00, he10]; ring
      have hv_e1 : ⟪v, e1⟫ = z2.re - z1.re := by
        simp only [v, inner_add_left, real_inner_smul_left, he01, he11]; ring
      have hu_e0 : ⟪u, e0⟫ = 0 := by rw [real_inner_comm]; exact he0_u
      have hu_e1 : ⟪u, e1⟫ = 0 := by rw [real_inner_comm]; exact he1_u
      simp only [h_rr, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, huc, hu_e0, hu_e1, hv_e0, hv_e1, area2, det2]
      ring
    have harea_pos : ∀ q : Fin k, q ≠ r → q ≠ r' → 0 < area2 z1 z2 (z (τ q)) := by
      intro q hqr hqr'
      by_cases hr_last : r.1 + 1 < k
      · have hr'_val : r'.1 = r.1 + 1 := 𝒲                hr_last
        by_cases hlt : r' < q
        · exact area2_τ_pos (by rw [Fin.lt_def, hr'_val]; omega) hlt
        · push Not at hlt
          have hqr_lt : q < r := by
            have h1 : q.1 ≠ r.1 := fun h => hqr (Fin.ext h)
            have h2 : q.1 ≠ r.1 + 1 := fun h => hqr' (Fin.ext (by rw [hr'_val]; exact h))
            rw [Fin.le_def, hr'_val] at hlt
            rw [Fin.lt_def]; omega
          rw [area2_cycle, area2_cycle]
          exact area2_τ_pos hqr_lt (by rw [Fin.lt_def, hr'_val]; omega)
      · have hr_val : r.1 = k - 1 := by omega
        have hr'_val : r'.1 = 0 := by
          change (r.1 + 1) % k = 0
          rw [hr_val, 𝓍                  (by omega), 𝓦           ]
        have h1 : r' < q := by
          have : q.1 ≠ 0 := fun h => hqr' (Fin.ext (by rw [hr'_val]; exact h))
          rw [Fin.lt_def, hr'_val]; omega
        have h2 : q < r := by
          have : q.1 ≠ k - 1 := fun h => hqr (Fin.ext (by rw [hr_val]; exact h))
          rw [Fin.lt_def, hr_val]; omega
        rw [area2_cycle]
        exact area2_τ_pos h1 h2
    have hh_dual_x : IsDual x h_rr := by
      intro i
      have hxi : x i = ⟪u, x i⟫ • y i := by
        simp [y, smul_smul, mul_inv_cancel₀ (ne_of_gt (hu i))]
      rw [hxi, real_inner_smul_right]
      apply mul_nonneg (le_of_lt (hu i))
      have hi : i = τ (τ.symm i) := (τ.apply_symm_apply i).symm
      rw [hi, hh_eval]
      by_cases h1 : τ.symm i = r
      · rw [h1]; exact le_of_eq (area2_self_left z1 z2).symm
      · by_cases h2 : τ.symm i = r'
        · rw [h2]; exact le_of_eq (area2_self_right z1 z2).symm
        · exact le_of_lt (harea_pos _ h1 h2)
    have hh_iff_x : ∀ i, ⟪h_rr, x i⟫ = 0 ↔ i = τ r ∨ i = τ r' := by
      intro i
      have hxi : x i = ⟪u, x i⟫ • y i := by
        simp [y, smul_smul, mul_inv_cancel₀ (ne_of_gt (hu i))]
      rw [hxi, real_inner_smul_right, mul_eq_zero]
      simp only [ne_of_gt (hu i), false_or]
      have hi : i = τ (τ.symm i) := (τ.apply_symm_apply i).symm
      conv_lhs => rw [hi, hh_eval]
      constructor
      · intro h0
        by_contra hnot
        push Not at hnot
        have hne1 : τ.symm i ≠ r := fun h => hnot.1 (by rw [← h, τ.apply_symm_apply])
        have hne2 : τ.symm i ≠ r' := fun h => hnot.2 (by rw [← h, τ.apply_symm_apply])
        linarith [harea_pos _ hne1 hne2]
      · rintro (rfl | rfl)
        · rw [Equiv.symm_apply_apply]; exact area2_self_left z1 z2
        · rw [Equiv.symm_apply_apply]; exact area2_self_right z1 z2
    have hrr'_ne : τ r ≠ τ r' := by
      intro heq
      have hval := congrArg Fin.val (τ.injective heq)
      change r.1 = (r.1 + 1) % k at hval
      by_cases hlt : r.1 + 1 < k
      · rw [𝒲                hlt] at hval; omega
      · have hr_val : r.1 = k - 1 := by omega
        rw [hr_val, 𝓍                  (by omega), 𝓦           ] at hval; omega
    have hface_rank : Module.finrank ℝ (Submodule.span ℝ (faceSet x h_rr)) + 1 = 3 := by
      rw [span_faceSet_eq_span_image hh_dual_x]
      have himg : x '' faceIdx x h_rr = 𝒱         ![x (τ r), x (τ r')] := by
        ext v
        simp only [𝓴            , faceIdx, 𝓛                , 𝓳            , Fin.exists_fin_two,
          𝒴                   , 𝒶                  ]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rcases (hh_iff_x i).mp hi with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨τ r, (hh_iff_x _).mpr (Or.inl rfl), rfl⟩
          · exact ⟨τ r', (hh_iff_x _).mpr (Or.inr rfl), rfl⟩
      rw [himg]
      have hli := linearIndependent_pair_of_extreme hpt hext hrr'_ne
      rw [finrank_span_eq_card hli]
      simp
    have hxr0 : ⟪h_rr, x (τ r)⟫ = 0 := (hh_iff_x _).mpr (Or.inl rfl)
    have hxr'0 : ⟪h_rr, x (τ r')⟫ = 0 := (hh_iff_x _).mpr (Or.inr rfl)
    rw [hy_inner]
    rcases hmix with ⟨hrA, hr'B⟩ | ⟨hrB, hr'A⟩
    · rw [hfac h_rr hh_dual_x hface_rank _ hrA _ hr'B hxr0 hxr'0, mul_zero]
    · rw [real_inner_comm (x (τ r')) (x (τ r)),
        hfac h_rr hh_dual_x hface_rank _ hr'A _ hrB hxr'0 hxr0, mul_zero]
  -- 4-point crossing relation for τ
  have crossing4 : ∀ {r1 r2 r3 r4 : Fin k}, r1 < r2 → r2 < r3 → r3 < r4 →
      ∃ c1 c2 c3 c4 : ℝ, 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧
        c1 • y (τ r1) + c3 • y (τ r3) = c2 • y (τ r2) + c4 • y (τ r4) := by
    intro r1 r2 r3 r4 h12 h23 h34
    set z1 := z (τ r1)
    set z2 := z (τ r2)
    set z3 := z (τ r3)
    set z4 := z (τ r4)
    refine ⟨area2 z2 z3 z4, area2 z1 z3 z4, area2 z1 z2 z4, area2 z1 z2 z3,
      area2_τ_pos h23 h34, area2_τ_pos (lt_trans h12 h23) h34,
      area2_τ_pos h12 (lt_trans h23 h34), area2_τ_pos h12 h23, ?_⟩
    have hc := grassmann4_coeff z1 z2 z3 z4
    have hv := grassmann4_vec z1 z2 z3 z4
    have hre : area2 z2 z3 z4 * z1.re + area2 z1 z2 z4 * z3.re =
        area2 z1 z3 z4 * z2.re + area2 z1 z2 z3 * z4.re := by
      have := congrArg 𝓱          hv
      simpa [𝒸                ] using this
    have him : area2 z2 z3 z4 * z1.im + area2 z1 z2 z4 * z3.im =
        area2 z1 z3 z4 * z2.im + area2 z1 z2 z3 * z4.im := by
      have := congrArg 𝓲          hv
      simpa [𝒸                ] using this
    rw [hy_decomp (τ r1), hy_decomp (τ r2), hy_decomp (τ r3), hy_decomp (τ r4)]
    have hre_e0 : (area2 z2 z3 z4 * z1.re + area2 z1 z2 z4 * z3.re) • e0 =
        (area2 z1 z3 z4 * z2.re + area2 z1 z2 z3 * z4.re) • e0 := by rw [hre]
    have him_e1 : (area2 z2 z3 z4 * z1.im + area2 z1 z2 z4 * z3.im) • e1 =
        (area2 z1 z3 z4 * z2.im + area2 z1 z2 z3 * z4.im) • e1 := by rw [him]
    have hc_c : (area2 z2 z3 z4 + area2 z1 z2 z4) • c =
        (area2 z1 z3 z4 + area2 z1 z2 z3) • c := by rw [hc]
    calc area2 z2 z3 z4 • (c + z1.re • e0 + z1.im • e1) +
            area2 z1 z2 z4 • (c + z3.re • e0 + z3.im • e1)
        = (area2 z2 z3 z4 + area2 z1 z2 z4) • c +
          (area2 z2 z3 z4 * z1.re + area2 z1 z2 z4 * z3.re) • e0 +
          (area2 z2 z3 z4 * z1.im + area2 z1 z2 z4 * z3.im) • e1 := by module
      _ = (area2 z1 z3 z4 + area2 z1 z2 z3) • c +
          (area2 z1 z3 z4 * z2.re + area2 z1 z2 z3 * z4.re) • e0 +
          (area2 z1 z3 z4 * z2.im + area2 z1 z2 z3 * z4.im) • e1 := by
            rw [hc_c, hre_e0, him_e1]
      _ = area2 z1 z3 z4 • (c + z2.re • e0 + z2.im • e1) +
          area2 z1 z2 z3 • (c + z4.re • e0 + z4.im • e1) := by module
  -- Now split: k = 3 vs k ≥ 4!
  by_cases hk3 : k = 3
  · intro i hi j hj
    have hne : i ≠ j := fun h => 𝒯.mp                 hAB_disj hi (h ▸ hj)
    let r1 := τ.symm i
    let r2 := τ.symm j
    have hr_ne : r1 ≠ r2 := fun h => hne (by simpa [r1, r2] using congrArg τ h)
    have hconsec : (r1.1 + 1) % k = r2.1 ∨ (r2.1 + 1) % k = r1.1 := by
      set a := r1.1
      set b := r2.1
      have h1 : a < 3 := by omega
      have h2 : b < 3 := by omega
      have h3 : a ≠ b := fun h => hr_ne (Fin.ext h)
      rw [hk3]; omega
    have hy0 : ⟪y i, y j⟫ = 0 := by
      rcases hconsec with h12 | h21
      · have hr' : (⟨(r1.1 + 1) % k, 𝒵          _ hk_pos⟩ : Fin k) = r2 := Fin.ext h12
        have h0 := consec_orth r1 (by rw [hr']; exact Or.inl ⟨by simpa [r1] using hi, by simpa [r2] using hj⟩)
        simpa [hr', r1, r2] using h0
      · have hr' : (⟨(r2.1 + 1) % k, 𝒵          _ hk_pos⟩ : Fin k) = r1 := Fin.ext h21
        have h0 := consec_orth r2 (by rw [hr']; exact Or.inr ⟨by simpa [r2] using hj, by simpa [r1] using hi⟩)
        rw [real_inner_comm]
        simpa [hr', r1, r2] using h0
    rw [hy_inner] at hy0
    have hinv1 : (⟪u, x i⟫)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (hu i))
    have hinv2 : (⟪u, x j⟫)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (hu j))
    exact (mul_eq_zero.mp hy0).resolve_left (mul_ne_zero hinv1 hinv2)
  · exfalso
    have hk4 : 4 ≤ k := by omega
    have hr0_A : τ ⟨0, by omega⟩ ∈ A := by
      have hEq : τ ⟨0, by omega⟩ = σ ⟨d0 % k, 𝒵          _ hk_pos⟩ :=
        congrArg σ (Fin.ext (by change (d0 + 0) % k = d0 % k; simp))
      rw [hEq]; exact hd0_A
    have hrLast_B : τ ⟨k - 1, by omega⟩ ∈ B := by
      have hEq : τ ⟨k - 1, by omega⟩ = σ ⟨(d0 + k - 1) % k, 𝒵          _ hk_pos⟩ :=
        congrArg σ (Fin.ext (by change (d0 + (k - 1)) % k = (d0 + k - 1) % k; congr 1; omega))
      rw [hEq]; exact hd0_B
    exact dim_three_ge4_contra hk4 hrank hy_pt hy_ext hAB_union hAB_disj hy_nonneg τ
      hr0_A hrLast_B consec_orth crossing4

end BaseCaseDimThree

section InductionStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- An extreme ray lying in the linear span of two distinct extreme rays of a pointed cone
must equal one of them. -/
private lemma eq_or_eq_of_mem_span_pair {ι : Type*} [Fintype ι] {x : ι → E}
    (hpt : IsPointed x) (hext : IsExtreme x) {i j r : ι} (hij : i ≠ j)
    (hmem : x r ∈ Submodule.span ℝ (𝒱         ![x i, x j])) : r = i ∨ r = j := by
  classical
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hri, hrj⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, hc⟩
  simp only [Fin.sum_univ_two, 𝒴                   , 𝒶                  ] at hc
  -- c 0 • x i + c 1 • x j = x r
  have hsum : c 0 • x i + c 1 • x j = x r := hc
  -- Check signs of c 0 and c 1
  by_cases hc0 : 0 ≤ c 0
  · by_cases hc1 : 0 ≤ c 1
    · -- Expresses x r as nonneg combination of x i, x j
      let a : ι → ℝ := fun m => if m = i then c 0 else if m = j then c 1 else 0
      refine hext r ⟨a, fun m => by dsimp only [a]; split_ifs <;> linarith,
        by simp [a, hri, hrj], ?_⟩
      rw [← 𝒪                 (𝒦                  ({i, j} : Finset ι))]
      · rw [𝒷               hij]
        simpa [a, hij.symm] using hsum.symm
      · intro m _ hm
        simp only [𝒳                , 𝒰                   , not_or] at hm
        simp [a, hm.1, hm.2]
    · push Not at hc1
      -- (-c 1) • x j + x r = c 0 • x i; if c 0 = 0 contradicts hpt, if c 0 > 0 contradicts hext i!
      have heq1 : (-c 1) • x j + x r = c 0 • x i := by
        rw [neg_smul, ← hsum]; abel
      rcases lt_or_eq_of_le hc0 with hc0_pos | hc0_zero
      · let a : ι → ℝ := fun m =>
          if m = j then (-c 1) / c 0 else if m = r then (c 0)⁻¹ else 0
        refine hext i ⟨a, fun m => by
            dsimp only [a]; split_ifs
            · exact div_nonneg (le_of_lt (neg_pos.mpr hc1)) (le_of_lt hc0_pos)
            · exact inv_nonneg.mpr (le_of_lt hc0_pos)
            · exact le_refl 0,
          by simp [a, hij, hri.symm], ?_⟩
        rw [← 𝒪                 (𝒦                  ({j, r} : Finset ι))]
        · rw [𝒷               hrj.symm]
          have h2 := congrArg (fun v => (c 0)⁻¹ • v) heq1
          rw [inv_smul_smul₀ (ne_of_gt hc0_pos), smul_add, smul_smul] at h2
          simp only [a, ite_true, if_neg hrj, div_eq_inv_mul]
          exact h2.symm
        · intro m _ hm
          simp only [𝒳                , 𝒰                   , not_or] at hm
          simp [a, hm.1, hm.2]
      · rw [← hc0_zero, zero_smul] at heq1
        let a : ι → ℝ := fun m => if m = j then -c 1 else if m = r then 1 else 0
        have ha0 : ∀ m, 0 ≤ a m := fun m => by dsimp only [a]; split_ifs <;> linarith
        have hsum0 : ∑ m, a m • x m = 0 := by
          rw [← 𝒪                 (𝒦                  ({j, r} : Finset ι))]
          · rw [𝒷               hrj.symm]
            simpa [a, hrj] using heq1
          · intro m _ hm
            simp only [𝒳                , 𝒰                   , not_or] at hm
            simp [a, hm.1, hm.2]
        have hr0 := hpt a ha0 hsum0 r
        simp [a, hrj] at hr0
  · push Not at hc0
    by_cases hc1 : 0 ≤ c 1
    · have heq1 : (-c 0) • x i + x r = c 1 • x j := by
        rw [neg_smul, ← hsum]; abel
      rcases lt_or_eq_of_le hc1 with hc1_pos | hc1_zero
      · let a : ι → ℝ := fun m =>
          if m = i then (-c 0) / c 1 else if m = r then (c 1)⁻¹ else 0
        refine hext j ⟨a, fun m => by
            dsimp only [a]; split_ifs
            · exact div_nonneg (le_of_lt (neg_pos.mpr hc0)) (le_of_lt hc1_pos)
            · exact inv_nonneg.mpr (le_of_lt hc1_pos)
            · exact le_refl 0,
          by simp [a, hij.symm, hrj.symm], ?_⟩
        rw [← 𝒪                 (𝒦                  ({i, r} : Finset ι))]
        · rw [𝒷               hri.symm]
          have h2 := congrArg (fun v => (c 1)⁻¹ • v) heq1
          rw [inv_smul_smul₀ (ne_of_gt hc1_pos), smul_add, smul_smul] at h2
          simp only [a, ite_true, if_neg hri, div_eq_inv_mul]
          exact h2.symm
        · intro m _ hm
          simp only [𝒳                , 𝒰                   , not_or] at hm
          simp [a, hm.1, hm.2]
      · rw [← hc1_zero, zero_smul] at heq1
        let a : ι → ℝ := fun m => if m = i then -c 0 else if m = r then 1 else 0
        have ha0 : ∀ m, 0 ≤ a m := fun m => by dsimp only [a]; split_ifs <;> linarith
        have hsum0 : ∑ m, a m • x m = 0 := by
          rw [← 𝒪                 (𝒦                  ({i, r} : Finset ι))]
          · rw [𝒷               hri.symm]
            simpa [a, hri] using heq1
          · intro m _ hm
            simp only [𝒳                , 𝒰                   , not_or] at hm
            simp [a, hm.1, hm.2]
        have hr0 := hpt a ha0 hsum0 r
        simp [a, hri] at hr0
    · push Not at hc1
      -- (-c 0) • x i + (-c 1) • x j + x r = 0 contradicts hpt!
      have heq0 : (-c 0) • x i + (-c 1) • x j + x r = 0 := by
        rw [neg_smul, neg_smul, ← hsum]; abel
      let a : ι → ℝ := fun m =>
        if m = i then -c 0 else if m = j then -c 1 else if m = r then 1 else 0
      have ha0 : ∀ m, 0 ≤ a m := fun m => by dsimp only [a]; split_ifs <;> linarith
      have hsum0 : ∑ m, a m • x m = 0 := by
        rw [← 𝒪                 (𝒦                  ({i, j, r} : Finset ι))]
        · rw [𝓨                 (by simp [hij, hri.symm]), 𝒷               hrj.symm]
          simp only [a, ite_true, if_neg hij.symm, if_neg hri, if_neg hrj, one_smul]
          rw [← add_assoc]; exact heq0
        · intro m _ hm
          simp only [𝒳                , 𝒰                   , not_or] at hm
          simp [a, hm.1, hm.2.1, hm.2.2]
      have hr0 := hpt a ha0 hsum0 r
      simp [a, hri, hrj] at hr0

/-- Any exposed 2-face (edge) has `finrank = 2` and therefore (when `3 ≤ dim E`) lies in a facet,
so its endpoints are orthogonal if they lie in `A` and `B`. -/
private lemma inner_eq_zero_of_isEdge {ι : Type*} [Fintype ι] {x : ι → E}
    (hrank3 : 3 ≤ Module.finrank ℝ E)
    (hspan : Submodule.span ℝ (𝒱         x) = ⊤)
    (hpt : IsPointed x) (hext : IsExtreme x)
    {A B : Set ι}
    (hfac : ∀ h : E, IsDual x h →
      Module.finrank ℝ (Submodule.span ℝ (faceSet x h)) + 1 = Module.finrank ℝ E →
      ∀ i ∈ A, ∀ j ∈ B, ⟪h, x i⟫ = 0 → ⟪h, x j⟫ = 0 → ⟪x i, x j⟫ = 0)
    {i j : ι} (hedge : IsEdge x i j) (hi : i ∈ A) (hj : j ∈ B) :
    ⟪x i, x j⟫ = 0 := by
  rcases hedge with ⟨hne, h, hh_dual, hh_iff⟩
  have hface_rank : Module.finrank ℝ (Submodule.span ℝ (faceSet x h)) = 2 := by
    rw [span_faceSet_eq_span_image hh_dual]
    have himg : x '' faceIdx x h = 𝒱         ![x i, x j] := by
      ext v
      simp only [𝓴            , faceIdx, 𝓛                , 𝓳            , Fin.exists_fin_two,
        𝒴                   , 𝒶                  ]
      constructor
      · rintro ⟨m, hm, rfl⟩
        rcases (hh_iff m).mp hm with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨i, (hh_iff i).mpr (Or.inl rfl), rfl⟩
        · exact ⟨j, (hh_iff j).mpr (Or.inr rfl), rfl⟩
    rw [himg, finrank_span_eq_card (linearIndependent_pair_of_extreme hpt hext hne)]
    simp
  have hh0 : h ≠ 0 := by
    intro h0
    have hcone : faceSet x h = cone x := by ext v; simp [faceSet, h0]
    rw [hcone, span_cone_eq_span_range, hspan, finrank_top] at hface_rank
    omega
  obtain ⟨h', hh'_dual, hsub, hfac'⟩ := exists_facet_of_proper_face hspan hh_dual hh0
  have hi' : ⟪h', x i⟫ = 0 := hsub ((hh_iff i).mpr (Or.inl rfl))
  have hj' : ⟪h', x j⟫ = 0 := hsub ((hh_iff j).mpr (Or.inr rfl))
  exact hfac h' hh'_dual hfac' i hi j hj hi' hj'

omit [FiniteDimensional ℝ E] in
/-- Helper: large `M • h + g` exposes `{i, j}` from an exposed face `faceIdx x h` where
`⟪g, x i⟫ = ⟪g, x j⟫ = 0` and `⟪g, x r⟫ > 0` for all `r ∈ faceIdx x h \ {i, j}`. -/
private lemma isEdge_of_face_perturb {ι : Type*} [Fintype ι] {x : ι → E}
    {i j : ι} (hne : i ≠ j) {h g : E} (hh : IsDual x h)
    (hhi : ⟪h, x i⟫ = 0) (hhj : ⟪h, x j⟫ = 0)
    (hgi : ⟪g, x i⟫ = 0) (hgj : ⟪g, x j⟫ = 0)
    (hg_pos : ∀ r, ⟪h, x r⟫ = 0 → r ≠ i → r ≠ j → 0 < ⟪g, x r⟫) :
    IsEdge x i j := by
  classical
  let outFin : Finset ι := 𝒜.filter           (fun r => ⟪h, x r⟫ ≠ 0)
  let M : ℝ := 1 + ∑ r ∈ outFin, (|⟪g, x r⟫| + 1) / ⟪h, x r⟫
  have hM_bound : ∀ r ∈ outFin, (|⟪g, x r⟫| + 1) / ⟪h, x r⟫ < M := by
    intro r hr
    have hterm_le : (|⟪g, x r⟫| + 1) / ⟪h, x r⟫ ≤
        ∑ q ∈ outFin, (|⟪g, x q⟫| + 1) / ⟪h, x q⟫ := by
      refine 𝓿                    (f := fun q => (|⟪g, x q⟫| + 1) / ⟪h, x q⟫) ?_ hr
      intro q hq
      have hpos : 0 < ⟪h, x q⟫ :=
        lt_of_le_of_ne (hh q) (Ne.symm (𝒞.mp                 hq).2)
      exact div_nonneg (by positivity) (le_of_lt hpos)
    linarith
  let h' : E := M • h + g
  have hh'_pos_out : ∀ r, ⟪h, x r⟫ ≠ 0 → 0 < ⟪h', x r⟫ := by
    intro r hr
    have hpos : 0 < ⟪h, x r⟫ := lt_of_le_of_ne (hh r) (Ne.symm hr)
    have hlt := hM_bound r (𝒞.mpr                 ⟨𝒢               r, hr⟩)
    have hmul : |⟪g, x r⟫| + 1 < M * ⟪h, x r⟫ := (div_lt_iff₀ hpos).mp hlt
    have habs : -|⟪g, x r⟫| ≤ ⟪g, x r⟫ := neg_abs_le _
    simp only [h', inner_add_left, real_inner_smul_left]
    linarith
  refine ⟨hne, h', ?_, ?_⟩
  · intro r
    by_cases hr : ⟪h, x r⟫ = 0
    · simp only [h', inner_add_left, real_inner_smul_left, hr, mul_zero, zero_add]
      by_cases hri : r = i
      · subst hri; exact le_of_eq hgi.symm
      · by_cases hrj : r = j
        · subst hrj; exact le_of_eq hgj.symm
        · exact le_of_lt (hg_pos r hr hri hrj)
    · exact le_of_lt (hh'_pos_out r hr)
  · intro r
    constructor
    · intro h0
      by_contra hnot
      push Not at hnot
      by_cases hr : ⟪h, x r⟫ = 0
      · simp only [h', inner_add_left, real_inner_smul_left, hr, mul_zero, zero_add] at h0
        linarith [hg_pos r hr hnot.1 hnot.2]
      · linarith [hh'_pos_out r hr]
    · rintro (rfl | rfl)
      · simp [h', inner_add_left, real_inner_smul_left, hhi, hgi]
      · simp [h', inner_add_left, real_inner_smul_left, hhj, hgj]

/-- Main inductive theorem: for any finite-dimensional real inner product space `E` of dimension
`d ≥ 3` and any full-dimensional pointed polyhedral cone `cone x` with extreme rays `x` partitioned
into `A ∪ B` such that `⟪x i, x j⟫ ≥ 0` on `A × B` and `⟪x i, x j⟫ = 0` on every mixed facet,
we have `⟪x i, x j⟫ = 0` for all `i ∈ A, j ∈ B`. -/
private lemma main_general :
    ∀ d : ℕ, 3 ≤ d →
      ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = d →
      ∀ (ι : Type*) [Fintype ι] (x : ι → E),
      Submodule.span ℝ (𝒱         x) = ⊤ →
      IsPointed x → IsExtreme x →
      ∀ (A B : Set ι),
      A ∪ B = 𝓙        → Disjoint A B →
      (∀ i ∈ A, ∀ j ∈ B, 0 ≤ ⟪x i, x j⟫) →
      (∀ h : E, IsDual x h →
        Module.finrank ℝ (Submodule.span ℝ (faceSet x h)) + 1 = d →
        ∀ i ∈ A, ∀ j ∈ B, ⟪h, x i⟫ = 0 → ⟪h, x j⟫ = 0 → ⟪x i, x j⟫ = 0) →
      ∀ i ∈ A, ∀ j ∈ B, ⟪x i, x j⟫ = 0 := by
  intro d
  induction d with
  | zero => intro h3; omega
  | succ d ih =>
    intro hd E _ _ _ hrank ι _ x hspan hpt hext A B hAB_union hAB_disj hAB_nonneg hfac
    by_cases hd3 : d + 1 = 3
    · exact main_dim_three (hrank.trans hd3) hspan hpt hext hAB_union hAB_disj hAB_nonneg
        (fun h hh hfr => hfac h hh (by rw [hd3]; exact hfr))
    · classical
      have hd_ge3 : 3 ≤ d := by omega
      have hrank4 : 4 ≤ Module.finrank ℝ E := by omega
      have hfac_E : ∀ h : E, IsDual x h →
          Module.finrank ℝ (Submodule.span ℝ (faceSet x h)) + 1 = Module.finrank ℝ E →
          ∀ i ∈ A, ∀ j ∈ B, ⟪h, x i⟫ = 0 → ⟪h, x j⟫ = 0 → ⟪x i, x j⟫ = 0 := by
        intro h hh hfr; exact hfac h hh (by rw [← hrank]; exact hfr)
      -- Empty A or B is vacuous
      by_cases hA_ne : A.Nonempty
      swap
      · intro i hi; exact (hA_ne ⟨i, hi⟩).elim
      by_cases hB_ne : B.Nonempty
      swap
      · intro _ _ j hj; exact (hB_ne ⟨j, hj⟩).elim
      -- Helper: link properties and IH application at ANY extreme ray v ∈ ι
      -- (works symmetrically for v ∈ A or v ∈ B by passing P, Q as the partition with v ∈ P!)
      have link_step : ∀ (P Q : Set ι),
          P ∪ Q = 𝓙        → Disjoint P Q →
          (∀ i ∈ P, ∀ j ∈ Q, 0 ≤ ⟪x i, x j⟫) →
          (∀ h : E, IsDual x h →
            Module.finrank ℝ (Submodule.span ℝ (faceSet x h)) + 1 = Module.finrank ℝ E →
            ∀ i ∈ P, ∀ j ∈ Q, ⟪h, x i⟫ = 0 → ⟪h, x j⟫ = 0 → ⟪x i, x j⟫ = 0) →
          ∀ (v : ι), v ∈ P →
          (∀ p ∈ P, ∀ q ∈ Q, IsEdge x v p → IsEdge x v q → IsEdge x p q) ∧
          (∀ q1 ∈ Q, ∀ q2 ∈ Q, IsEdge x v q1 → IsEdge x v q2 →
            Relation.ReflTransGen (fun r s => r ∈ Q ∧ s ∈ Q ∧ IsEdge x v r ∧ IsEdge x v s ∧
              IsEdge x r s) q1 q2) := by
        intro P Q hPQ_union hPQ_disj hPQ_nonneg hfac_PQ v hvP
        have hv_ne0 : x v ≠ 0 := isExtreme_ne_zero hext v
        let Ev : Submodule ℝ E := (ℝ ∙ x v)ᗮ
        have hEv_rank : Module.finrank ℝ Ev = d := by
          have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x v)
          have h2 : Module.finrank ℝ (ℝ ∙ x v) = 1 := finrank_span_singleton hv_ne0
          change Module.finrank ℝ (ℝ ∙ x v)ᗮ = d
          omega
        let π : E →L[ℝ] Ev := Submodule.orthogonalProjectionOnto Ev
        have hπ_inner : ∀ (g : Ev) (w : E), ⟪g, π w⟫ = ⟪(g : E), w⟫ := fun g w => by
          have hsub : w - (π w : E) ∈ Evᗮ := Submodule.sub_starProjection_mem_orthogonal w
          have h0 : ⟪(g : E), w - (π w : E)⟫ = 0 :=
            (Submodule.mem_orthogonal Ev _).mp hsub g g.2
          rw [inner_sub_right] at h0
          change ⟪(g : E), (π w : E)⟫ = ⟪(g : E), w⟫
          linarith
        have hπ_self : ∀ g : Ev, ⟪g, π (x v)⟫ = 0 := fun g => by
          rw [hπ_inner, real_inner_comm]
          exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp g.2
        have hπ_xv0 : π (x v) = 0 := inner_self_eq_zero.mp (hπ_self (π (x v)))
        -- Projection formula: w = (⟪x v, w⟫ / ‖x v‖²) • x v + (π w : E)
        have hdecomp_v : ∀ w : E,
            w = (⟪x v, w⟫ / ⟪x v, x v⟫) • x v + (π w : E) := by
          intro w
          have hsub : w - (π w : E) ∈ Evᗮ := Submodule.sub_starProjection_mem_orthogonal w
          have hEv_orth : Evᗮ = ℝ ∙ x v := Submodule.orthogonal_orthogonal (ℝ ∙ x v)
          rw [hEv_orth, Submodule.mem_span_singleton] at hsub
          rcases hsub with ⟨t, ht⟩
          have hdot : ⟪x v, t • x v⟫ = ⟪x v, w⟫ := by
            rw [ht, inner_sub_right]
            have h0 : ⟪x v, (π w : E)⟫ = 0 :=
              Submodule.mem_orthogonal_singleton_iff_inner_right.mp (π w).2
            linarith
          rw [real_inner_smul_right] at hdot
          have hvv : ⟪x v, x v⟫ ≠ 0 := ne_of_gt (real_inner_self_pos.mpr hv_ne0)
          have ht_eq : t = ⟪x v, w⟫ / ⟪x v, x v⟫ := by
            field_simp [hvv]; linarith
          rw [← ht_eq, ht]; abel
        -- Pointedness of z_all : {m // m ≠ v} → Ev
        let ι' := {m : ι // m ≠ v}
        let z_all : ι' → Ev := fun m => π (x m.1)
        have hz_pt : IsPointed z_all := by
          intro c hc hsum m
          have hval : π (∑ r : ι', c r • x r.1) = 0 := by
            rw [map_sum]
            convert hsum using 2 with r
            rw [map_smul]
          have hmem_span : ∑ r : ι', c r • x r.1 ∈ ℝ ∙ x v := by
            have h1 := hdecomp_v (∑ r : ι', c r • x r.1)
            rw [hval, Submodule.coe_zero, add_zero] at h1
            rw [Submodule.mem_span_singleton]
            exact ⟨⟪x v, ∑ r : ι', c r • x r.1⟫ / ⟪x v, x v⟫, h1.symm⟩
          rw [Submodule.mem_span_singleton] at hmem_span
          rcases hmem_span with ⟨t, ht⟩
          by_cases ht_pos : 0 < t
          · exfalso
            let a : ι → ℝ := fun r => if hrv : r = v then 0 else t⁻¹ * c ⟨r, hrv⟩
            refine hext v ⟨a, fun r => by
                dsimp only [a]; split_ifs with hrv
                · exact le_refl 0
                · exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)) (hc _),
              by simp [a], ?_⟩
            have h1 : x v = t⁻¹ • (∑ r : ι', c r • x r.1) := by
              rw [← ht, inv_smul_smul₀ (ne_of_gt ht_pos)]
            rw [h1, 𝒹              ]
            have hstep1 : ∑ r : ι', t⁻¹ • (c r • x r.1) = ∑ r : ι', a r.1 • x r.1 := by
              refine 𝒥                rfl fun r _ => ?_
              rcases r with ⟨r, hr⟩; simp only [a, dif_neg hr, smul_smul]
            rw [hstep1]
            have hstep2 : ∑ r : ι', a r.1 • x r.1 =
                ∑ r ∈ 𝒜.filter           (fun r : ι => r ≠ v), a r • x r :=
              (𝒿                  (𝒜.filter           (fun r : ι => r ≠ v))
                (fun _ => by simp) (fun r => a r • x r)).symm
            rw [hstep2, ← 𝒬                                    𝒜           (fun r : ι => r ≠ v)]
            have hrest : ∑ r ∈ 𝒜.filter           (fun r : ι => ¬ r ≠ v), a r • x r = 0 := by
              apply 𝒻                 ; intro r hr
              simp only [𝒞                , 𝒢              , true_and, not_not] at hr
              simp [a, hr]
            rw [hrest, add_zero]
          · push Not at ht_pos
            let a : ι → ℝ := fun r => if hrv : r = v then -t else c ⟨r, hrv⟩
            have ha0 : ∀ r, 0 ≤ a r := fun r => by
              dsimp only [a]; split_ifs with hrv
              · linarith
              · exact hc _
            have hsum_a : ∑ r : ι, a r • x r = 0 := by
              rw [← 𝒬                                    𝒜           (fun r : ι => r ≠ v)]
              have hpart1 : ∑ r ∈ 𝒜.filter           (fun r : ι => r ≠ v), a r • x r =
                  ∑ r : ι', c r • x r.1 := by
                rw [𝒿                  (p := fun r : ι => r ≠ v)
                  (𝒜.filter           (fun r : ι => r ≠ v))
                  (fun _ => by simp) (fun r => a r • x r)]
                refine 𝒥                rfl fun r _ => ?_
                rcases r with ⟨r, hr⟩; simp [a, hr]
              have hpart2 : ∑ r ∈ 𝒜.filter           (fun r : ι => ¬ r ≠ v), a r • x r =
                  (-t) • x v := by
                have hfilt : 𝒜.filter           (fun r : ι => ¬ r ≠ v) = {v} := by
                  ext r; simp
                rw [hfilt, 𝓼                   ]; simp [a]
              rw [hpart1, hpart2, ← ht, neg_smul, add_neg_cancel]
            have h0 := hpt a ha0 hsum_a m.1
            simpa [a, m.2] using h0
        -- Extract minimal generating subset S of z_all, and prove every m ∈ S satisfies IsEdge x v m.1
        obtain ⟨S, hS_cone, hS_ext⟩ := exists_minimal_generating_subset (y := z_all)
        have hS_pt : IsPointed (fun s : S => z_all s.1) := by
          intro c hc hsum s
          let c' : ι' → ℝ := fun r => if hr : r ∈ S then c ⟨r, hr⟩ else 0
          have hc'0 : ∀ r, 0 ≤ c' r := fun r => by by_cases hr : r ∈ S <;> simp [c', hr, hc]
          have hsum' : ∑ r : ι', c' r • z_all r = 0 := by
            rw [← 𝒪                 (𝒦                  S)]
            · rw [← 𝓒                 S (fun r => c' r • z_all r)]
              have heq : ∑ t : S, c' t.1 • z_all t.1 = ∑ t : S, c t • z_all t.1 := by
                refine 𝒥                rfl fun t _ => ?_; simp [c', t.2]
              exact heq.trans hsum
            · intro r _ hr; simp [c', hr]
          simpa [c', s.2] using hz_pt c' hc'0 hsum' s.1
        have hS_edge : ∀ m ∈ S, IsEdge x v m.1 := by
          intro m hmS
          obtain ⟨g, hg_dual, hg_iff⟩ := exists_exposing_ray hS_pt hS_ext ⟨m, hmS⟩
          refine ⟨m.2.symm, (g : E), ?_, ?_⟩
          · intro r
            rw [← hπ_inner g (x r)]
            by_cases hrv : r = v
            · subst hrv; rw [hπ_xv0, inner_zero_right]
            · obtain ⟨c, hc0, hcsupp, hzr⟩ := (hS_cone (z_all ⟨r, hrv⟩)).mp (gen_mem_cone z_all ⟨r, hrv⟩)
              change 0 ≤ ⟪g, z_all ⟨r, hrv⟩⟫
              rw [hzr, inner_sum]
              apply 𝓆                ; intro t _
              rw [real_inner_smul_right]
              by_cases htS : t ∈ S
              · exact mul_nonneg (hc0 t) (hg_dual ⟨t, htS⟩)
              · simp [hcsupp t htS]
          · intro r
            rw [← hπ_inner g (x r)]
            constructor
            · intro h0
              by_cases hrv : r = v
              · exact Or.inl hrv
              · right
                obtain ⟨c, hc0, hcsupp, hzr⟩ := (hS_cone (z_all ⟨r, hrv⟩)).mp (gen_mem_cone z_all ⟨r, hrv⟩)
                change ⟪g, z_all ⟨r, hrv⟩⟫ = 0 at h0
                rw [hzr, inner_sum] at h0
                have hg_all : ∀ t : ι', 0 ≤ ⟪g, z_all t⟫ := by
                  intro t
                  obtain ⟨w, hw0, hwsupp, hzt⟩ := (hS_cone (z_all t)).mp (gen_mem_cone z_all t)
                  rw [hzt, inner_sum]
                  apply 𝓆                ; intro q _
                  rw [real_inner_smul_right]
                  by_cases hqS : q ∈ S
                  · exact mul_nonneg (hw0 q) (hg_dual ⟨q, hqS⟩)
                  · simp [hwsupp q hqS]
                have hterm : ∀ t ∈ 𝒜          , 0 ≤ ⟪g, c t • z_all t⟫ := fun t _ => by
                  rw [real_inner_smul_right]; exact mul_nonneg (hc0 t) (hg_all t)
                have hc_zero : ∀ t : ι', t ≠ m → c t = 0 := by
                  intro t htm
                  by_cases htS : t ∈ S
                  · have ht0 := (𝒽                                hterm).mp h0 t (𝒢               t)
                    rw [real_inner_smul_right] at ht0
                    have hgt_ne : ⟪g, z_all t⟫ ≠ 0 := by
                      intro hg0; exact htm (congrArg Subtype.val ((hg_iff ⟨t, htS⟩).mp hg0))
                    exact (mul_eq_zero.mp ht0).resolve_right hgt_ne
                  · exact hcsupp t htS
                have hzr_smul : π (x r) = c m • π (x m.1) := by
                  change z_all ⟨r, hrv⟩ = c m • z_all m
                  rw [hzr, 𝓑                    m]
                  · intro t _ htm; simp [hc_zero t htm]
                  · intro hm'; exact (hm' (𝒢               m)).elim
                have hxr_span : x r ∈ Submodule.span ℝ (𝒱         ![x v, x m.1]) := by
                  have hd1 := hdecomp_v (x r)
                  have hd2 := hdecomp_v (x m.1)
                  have hval : (π (x r) : E) = c m • (π (x m.1) : E) := congrArg Subtype.val hzr_smul
                  have hπm : (π (x m.1) : E) = x m.1 - (⟪x v, x m.1⟫ / ⟪x v, x v⟫) • x v := by
                    exact eq_sub_of_add_eq' hd2.symm
                  rw [hval, hπm] at hd1
                  rw [Submodule.mem_span_range_iff_exists_fun]
                  refine ⟨![⟪x v, x r⟫ / ⟪x v, x v⟫ - c m * (⟪x v, x m.1⟫ / ⟪x v, x v⟫), c m], ?_⟩
                  simp only [Fin.sum_univ_two, 𝒴                   , 𝒶                  ]
                  conv_rhs => rw [hd1]
                  module
                rcases eq_or_eq_of_mem_span_pair hpt hext m.2.symm hxr_span with h1 | h2
                · exact (hrv h1).elim
                · exact h2
            · rintro (rfl | rfl)
              · rw [hπ_xv0, inner_zero_right]
              · exact (hg_iff ⟨m, hmS⟩).mpr rfl
        -- Define the link family yv on Nbr = {m // IsEdge x v m}
        let Nbr := {m : ι // IsEdge x v m}
        let yv : Nbr → Ev := fun m => π (x m.1)
        -- Every π (x r) lies in cone yv
        have hπ_mem_cone : ∀ r : ι, π (x r) ∈ cone yv := by
          intro r
          by_cases hrv : r = v
          · subst hrv; rw [hπ_xv0]; exact zero_mem_cone yv
          · obtain ⟨c, hc0, hcsupp, hzr⟩ := (hS_cone (z_all ⟨r, hrv⟩)).mp (gen_mem_cone z_all ⟨r, hrv⟩)
            refine ⟨fun m => if hm : (⟨m.1, m.2.1.symm⟩ : ι') ∈ S then c ⟨m.1, m.2.1.symm⟩ else 0,
              fun m => by dsimp only; split_ifs <;> [exact hc0 _; exact le_refl 0], ?_⟩
            change z_all ⟨r, hrv⟩ = _
            rw [hzr]
            have hS_sub : ∀ t ∈ S, IsEdge x v t.1 := hS_edge
            -- Rewrite both sums over S
            have hlhs : ∑ t : ι', c t • z_all t = ∑ t ∈ S, c t • z_all t := by
              rw [← 𝒪                 (𝒦                  S)]
              intro t _ ht; simp [hcsupp t ht]
            rw [hlhs]
            let emb : {t : ι' // t ∈ S} → Nbr := fun t => ⟨t.1.1, hS_sub t.1 t.2⟩
            have hemb_inj : 𝓇                  emb := by
              intro a b hab
              apply Subtype.ext; apply Subtype.ext
              exact congrArg (fun m : Nbr => m.1) hab
            rw [← 𝓒                 S (fun t => c t • z_all t)]
            have hrhs : ∑ m : Nbr, (if hm : (⟨m.1, m.2.1.symm⟩ : ι') ∈ S then
                c ⟨m.1, m.2.1.symm⟩ else 0) • yv m =
                ∑ m ∈ 𝒜.image           emb, (if hm : (⟨m.1, m.2.1.symm⟩ : ι') ∈ S then
                  c ⟨m.1, m.2.1.symm⟩ else 0) • yv m := by
              rw [← 𝒪                 (𝒦                  _)]
              intro m _ hm_not
              have hnotS : (⟨m.1, m.2.1.symm⟩ : ι') ∉ S := by
                intro hmemS
                apply hm_not
                rw [𝓘               ]
                exact ⟨⟨⟨m.1, m.2.1.symm⟩, hmemS⟩, 𝒢               _, Subtype.ext rfl⟩
              simp [hnotS]
            rw [hrhs, 𝓪                (fun a _ b _ hab => hemb_inj hab)]
            refine 𝒥                rfl fun t _ => ?_
            rcases t with ⟨⟨t, ht1⟩, ht2⟩
            have htS : (⟨t, ht1⟩ : ι') ∈ S := ht2
            simp only [emb, yv, z_all, dif_pos htS]
        -- Properties of yv: span = ⊤, IsPointed, IsExtreme
        have hyv_span : Submodule.span ℝ (𝒱         yv) = ⊤ := by
          rw [← span_cone_eq_span_range]
          apply eq_top_iff.mpr
          intro w _
          have hw_span : (w : E) ∈ Submodule.span ℝ (𝒱         x) := by rw [hspan]; trivial
          have hw_π : π (w : E) = w := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w
          rw [← hw_π]
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw_span
          · rintro _ ⟨r, rfl⟩; exact Submodule.subset_span (hπ_mem_cone r)
          · simp
          · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
          · intro t a _ ha; rw [map_smul]; exact Submodule.smul_mem _ t ha
        have hyv_pt : IsPointed yv := by
          intro c hc hsum m
          let c' : ι' → ℝ := fun r => if hr : IsEdge x v r.1 then c ⟨r.1, hr⟩ else 0
          have hc'0 : ∀ r, 0 ≤ c' r := fun r => by dsimp only [c']; split_ifs <;> [exact hc _; exact le_refl 0]
          have hsum' : ∑ r : ι', c' r • z_all r = 0 := by
            let emb : Nbr → ι' := fun q => ⟨q.1, q.2.1.symm⟩
            have hemb_inj : 𝓇                  emb := fun a b hab =>
              Subtype.ext (congrArg (fun r : ι' => r.1) hab)
            rw [← 𝒪                 (𝒦                  (𝒜.image           emb))]
            · rw [𝓪                (fun a _ b _ hab => hemb_inj hab)]
              have heq : ∑ q : Nbr, c' (emb q) • z_all (emb q) = ∑ q : Nbr, c q • yv q := by
                refine 𝒥                rfl fun q _ => ?_
                rcases q with ⟨q, hq⟩
                simp only [c', emb, dif_pos hq, yv, z_all]
              exact heq.trans hsum
            · intro r _ hr_not
              have hnotE : ¬ IsEdge x v r.1 := by
                intro hE; apply hr_not; rw [𝓘               ]
                exact ⟨⟨r.1, hE⟩, 𝒢               _, Subtype.ext rfl⟩
              simp [c', hnotE]
          have h0 := hz_pt c' hc'0 hsum' ⟨m.1, m.2.1.symm⟩
          simpa [c', m.2] using h0
        have hyv_ext : IsExtreme yv := by
          intro m ⟨c, hc0, hcm, hsum⟩
          rcases m.2 with ⟨hne, h, hh_dual, hh_iff⟩
          have hh_Ev : h ∈ Ev := by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
            exact (hh_iff v).mpr (Or.inl rfl)
          let h_sub : Ev := ⟨h, hh_Ev⟩
          have h0 : ⟪h_sub, yv m⟫ = 0 := by
            rw [hπ_inner]; exact (hh_iff m.1).mpr (Or.inr rfl)
          rw [hsum, inner_sum] at h0
          have hterm : ∀ q ∈ 𝒜          , 0 ≤ ⟪h_sub, c q • yv q⟫ := fun q _ => by
            rw [real_inner_smul_right, hπ_inner]; exact mul_nonneg (hc0 q) (hh_dual q.1)
          have hc_all0 : ∀ q : Nbr, c q = 0 := by
            intro q
            by_cases hqm : q = m
            · subst hqm; exact hcm
            · have hq0 := (𝒽                                hterm).mp h0 q (𝒢               q)
              rw [real_inner_smul_right, hπ_inner] at hq0
              have hpos : ⟪h, x q.1⟫ ≠ 0 := by
                intro hz
                rcases (hh_iff q.1).mp hz with hqv | hqm'
                · exact q.2.1 hqv.symm
                · exact hqm (Subtype.ext hqm')
              exact (mul_eq_zero.mp hq0).resolve_right hpos
          have hyvm0 : yv m = 0 := by rw [hsum]; simp [hc_all0]
          have hd := hdecomp_v (x m.1)
          rw [show (π (x m.1) : E) = 0 from congrArg Subtype.val hyvm0, add_zero] at hd
          have hli := linearIndependent_pair_of_extreme hpt hext hne
          rw [𝓁                            ] at hli
          have h0' := hli ![⟪x v, x m.1⟫ / ⟪x v, x v⟫, -1] (by
            simp only [Fin.sum_univ_two, 𝒴                   , 𝒶                  ,
              neg_smul, one_smul]
            rw [← hd, add_neg_cancel]) 1
          simp at h0'
        -- Partition of Nbr induced by P, Q
        let NbrP : Set Nbr := {m | m.1 ∈ P}
        let NbrQ : Set Nbr := {m | m.1 ∈ Q}
        have hNPQ_union : NbrP ∪ NbrQ = 𝓙        := by
          ext m; simp only [Set.mem_union, 𝓛                , Set.mem_univ, iff_true, NbrP, NbrQ]
          exact (𝓅.mp           hPQ_union m.1).mpr trivial
        have hNPQ_disj : Disjoint NbrP NbrQ := by
          rw [𝒯                ]; intro m hmP hmQ
          exact 𝒯.mp                 hPQ_disj hmP hmQ
        -- For q ∈ NbrQ, x q.1 ⊥ x v, so (yv q : E) = x q.1!
        have hQ_orth_v : ∀ q : Nbr, q ∈ NbrQ → ⟪x v, x q.1⟫ = 0 := fun q hq =>
          inner_eq_zero_of_isEdge (by omega) hspan hpt hext hfac_PQ q.2 hvP hq
        have hyv_Q_eq : ∀ q : Nbr, q ∈ NbrQ → (yv q : E) = x q.1 := fun q hq => by
          have hd := hdecomp_v (x q.1)
          rw [hQ_orth_v q hq, zero_div, zero_smul, zero_add] at hd
          exact hd.symm
        have hyv_inner_PQ : ∀ p ∈ NbrP, ∀ q ∈ NbrQ, ⟪yv p, yv q⟫ = ⟪x p.1, x q.1⟫ := by
          intro p _ q hq
          change ⟪(yv p : E), (yv q : E)⟫ = ⟪x p.1, x q.1⟫
          rw [hyv_Q_eq q hq]
          have hd := hdecomp_v (x p.1)
          have h1 : ⟪x p.1, x q.1⟫ = ⟪(⟪x v, x p.1⟫ / ⟪x v, x v⟫) • x v + (π (x p.1) : E), x q.1⟫ := by
            conv_lhs => rw [hd]
          rw [h1, inner_add_left, real_inner_smul_left, hQ_orth_v q hq, mul_zero, zero_add]
        -- Facet lifting from Ev to E
        have hfac_yv : ∀ h_sub : Ev, IsDual yv h_sub →
            Module.finrank ℝ (Submodule.span ℝ (faceSet yv h_sub)) + 1 = d →
            ∀ p ∈ NbrP, ∀ q ∈ NbrQ, ⟪h_sub, yv p⟫ = 0 → ⟪h_sub, yv q⟫ = 0 →
            ⟪yv p, yv q⟫ = 0 := by
          intro h_sub hh_dual hh_rank p hp q hq hhp hhq
          have hh_dual_E : IsDual x (h_sub : E) := by
            intro r
            rw [← hπ_inner h_sub (x r)]
            exact isDual_cone_nonneg hh_dual (hπ_mem_cone r)
          have hh_xv0 : ⟪(h_sub : E), x v⟫ = 0 := by
            rw [← hπ_inner, hπ_xv0, inner_zero_right]
          -- Show finrank (span (faceSet x h_sub)) + 1 = finrank E
          let F_sub := Submodule.span ℝ (faceSet yv h_sub)
          let F_E := Submodule.span ℝ (faceSet x (h_sub : E))
          have hF_eq : F_E = (ℝ ∙ x v) ⊔ F_sub.map Ev.subtype := by
            apply le_antisymm
            · rw [Submodule.span_le]
              intro w hw
              have hπw_mem : π w ∈ faceSet yv h_sub := by
                refine ⟨?_, by rw [hπ_inner]; exact hw.2⟩
                rcases hw.1 with ⟨c, hc0, rfl⟩
                rw [map_sum]
                have hterm : ∀ r : ι, c r • π (x r) ∈ cone yv := fun r =>
                  smul_mem_cone (hc0 r) (hπ_mem_cone r)
                -- Finite sum of elements in cone yv is in cone yv
                have hsum_cone : ∀ s : Finset ι, ∑ r ∈ s, c r • π (x r) ∈ cone yv := by
                  intro s
                  induction s using 𝔁                   with
                  | empty => simpa using zero_mem_cone yv
                  | insert a s ha ihs =>
                    rw [𝓨                 ha]; exact add_mem_cone (hterm a) ihs
                simpa [map_smul] using hsum_cone 𝒜          
              rw [hdecomp_v w]
              exact Submodule.add_mem _
                (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
                (Submodule.mem_sup_right ⟨π w, Submodule.subset_span hπw_mem, rfl⟩)
            · refine sup_le ?_ ?_
              · rw [Submodule.span_singleton_le_iff_mem]
                exact Submodule.subset_span ⟨gen_mem_cone x v, hh_xv0⟩
              · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
                intro w hw
                change (w : E) ∈ F_E
                rcases (mem_faceSet_iff hh_dual).mp hw with ⟨c, hc0, hcsupp, rfl⟩
                rw [Submodule.coe_sum]
                refine Submodule.sum_mem _ fun m _ => ?_
                by_cases hm : ⟪h_sub, yv m⟫ = 0
                · rw [Submodule.coe_smul_of_tower]
                  apply Submodule.smul_mem
                  have hm_in : x m.1 ∈ F_E :=
                    Submodule.subset_span ⟨gen_mem_cone x m.1, by rw [← hπ_inner]; exact hm⟩
                  have hv_in : x v ∈ F_E := Submodule.subset_span ⟨gen_mem_cone x v, hh_xv0⟩
                  have hπm : (yv m : E) = x m.1 - (⟪x v, x m.1⟫ / ⟪x v, x v⟫) • x v :=
                    eq_sub_of_add_eq' (hdecomp_v (x m.1)).symm
                  rw [hπm]
                  exact Submodule.sub_mem _ hm_in (Submodule.smul_mem _ _ hv_in)
                · simp [hcsupp m hm]
          have hdisj_sup : Disjoint (ℝ ∙ x v) (F_sub.map Ev.subtype) := by
            rw [Submodule.disjoint_def]
            intro w hw1 hw2
            rcases hw2 with ⟨u, _, rfl⟩
            have h1 : ⟪(u : E), (u : E)⟫ = 0 := by
              rw [Submodule.mem_span_singleton] at hw1
              rcases hw1 with ⟨t, ht⟩
              have ht' : (u : E) = t • x v := ht.symm
              rw [ht', real_inner_smul_left]
              have h0 : ⟪x v, (u : E)⟫ = 0 :=
                Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2
              rw [← ht', h0, mul_zero]
            exact inner_self_eq_zero.mp h1
          have hFE_rank : Module.finrank ℝ F_E + 1 = Module.finrank ℝ E := by
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ x v) (F_sub.map Ev.subtype)
            rw [hdisj_sup.eq_bot, finrank_bot, add_zero] at h1
            have h2 : Module.finrank ℝ (ℝ ∙ x v) = 1 := finrank_span_singleton hv_ne0
            have h3 : Module.finrank ℝ (F_sub.map Ev.subtype) = Module.finrank ℝ F_sub :=
              Submodule.finrank_map_subtype_eq Ev F_sub
            have h4 : Module.finrank ℝ F_sub + 1 = d := hh_rank
            rw [hF_eq, h1, h2, h3]; omega
          rw [hyv_inner_PQ p hp q hq]
          exact hfac_PQ (h_sub : E) hh_dual_E hFE_rank p.1 hp q.1 hq
            (by rw [← hπ_inner]; exact hhp) (by rw [← hπ_inner]; exact hhq)
        -- APPLY INDUCTION HYPOTHESIS to yv in Ev (dimension d ≥ 3)!!
        have hyv_orth : ∀ p ∈ NbrP, ∀ q ∈ NbrQ, ⟪yv p, yv q⟫ = 0 :=
          ih hd_ge3 Ev hEv_rank Nbr yv hyv_span hyv_pt hyv_ext NbrP NbrQ
            hNPQ_union hNPQ_disj (fun p hp q hq => by rw [hyv_inner_PQ p hp q hq]; exact hPQ_nonneg p.1 hp q.1 hq)
            hfac_yv
        -- Subspaces WP = span(yv '' NbrP) and WQ = span(yv '' NbrQ) in Ev are orthogonal!
        let WP : Submodule ℝ Ev := Submodule.span ℝ (yv '' NbrP)
        let WQ : Submodule ℝ Ev := Submodule.span ℝ (yv '' NbrQ)
        have hWP_WQ_orth : ∀ u ∈ WP, ∀ w ∈ WQ, ⟪u, w⟫ = 0 := by
          intro u hu w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨p, hp, rfl⟩
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
            · rintro _ ⟨q, hq, rfl⟩; exact hyv_orth p hp q hq
            · simp
            · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
            · intro t a _ ha; rw [real_inner_smul_right, ha, mul_zero]
          · simp
          · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
          · intro t a _ ha; rw [real_inner_smul_left, ha, mul_zero]
        -- Helper to extract WP/WQ restricted families
        let yP : {p : Nbr // p ∈ NbrP} → WP := fun p => ⟨yv p.1, Submodule.subset_span ⟨p.1, p.2, rfl⟩⟩
        let yQ : {q : Nbr // q ∈ NbrQ} → WQ := fun q => ⟨yv q.1, Submodule.subset_span ⟨q.1, q.2, rfl⟩⟩
        have hyP_pt : IsPointed yP := by
          intro c hc hsum p
          let c' : Nbr → ℝ := fun r => if hr : r ∈ NbrP then c ⟨r, hr⟩ else 0
          have hc'0 : ∀ r, 0 ≤ c' r := fun r => by dsimp only [c']; split_ifs <;> [exact hc _; exact le_refl 0]
          have hsum' : ∑ r : Nbr, c' r • yv r = 0 := by
            have hval : ∑ r : {p : Nbr // p ∈ NbrP}, c r • yv r.1 = 0 := by
              have := congrArg Subtype.val hsum
              simpa [yP] using this
            rw [← 𝒬                                    𝒜           (fun r : Nbr => r ∈ NbrP)]
            have hpart1 : ∑ r ∈ 𝒜.filter           (fun r : Nbr => r ∈ NbrP), c' r • yv r = 0 := by
              rw [𝒿                  (p := fun r : Nbr => r ∈ NbrP)
                (𝒜.filter           (fun r : Nbr => r ∈ NbrP))
                (fun _ => by simp) (fun r => c' r • yv r)]
              convert hval using 2 with r; rcases r with ⟨r, hr⟩; simp [c', hr]
            have hpart2 : ∑ r ∈ 𝒜.filter           (fun r : Nbr => r ∉ NbrP), c' r • yv r = 0 := by
              apply 𝒻                 ; intro r hr
              simp [c', (𝒞.mp                 hr).2]
            rw [hpart1, hpart2, add_zero]
          simpa [c', p.2] using hyv_pt c' hc'0 hsum' p.1
        have hyP_ext : IsExtreme yP := by
          intro p ⟨c, hc0, hcp, hsum⟩
          have hval : yv p.1 = ∑ r : {p : Nbr // p ∈ NbrP}, c r • yv r.1 := by
            have := congrArg Subtype.val hsum; simpa [yP] using this
          let c' : Nbr → ℝ := fun r => if hr : r ∈ NbrP then c ⟨r, hr⟩ else 0
          refine hyv_ext p.1 ⟨c', fun r => by dsimp only [c']; split_ifs <;> [exact hc0 _; exact le_refl 0],
            by simp [c', p.2, hcp], ?_⟩
          rw [hval, ← 𝒬                                    𝒜           (fun r : Nbr => r ∈ NbrP)]
          have hpart1 : ∑ r ∈ 𝒜.filter           (fun r : Nbr => r ∈ NbrP), c' r • yv r =
              ∑ r : {p : Nbr // p ∈ NbrP}, c r • yv r.1 := by
            rw [𝒿                  (p := fun r : Nbr => r ∈ NbrP)
              (𝒜.filter           (fun r : Nbr => r ∈ NbrP))
              (fun _ => by simp) (fun r => c' r • yv r)]
            refine 𝒥                rfl fun r _ => ?_; rcases r with ⟨r, hr⟩; simp [c', hr]
          have hpart2 : ∑ r ∈ 𝒜.filter           (fun r : Nbr => r ∉ NbrP), c' r • yv r = 0 := by
            apply 𝒻                 ; intro r hr; simp [c', (𝒞.mp                 hr).2]
          rw [hpart1, hpart2, add_zero]
        have hyQ_pt : IsPointed yQ := by
          intro c hc hsum q
          let c' : Nbr → ℝ := fun r => if hr : r ∈ NbrQ then c ⟨r, hr⟩ else 0
          have hc'0 : ∀ r, 0 ≤ c' r := fun r => by dsimp only [c']; split_ifs <;> [exact hc _; exact le_refl 0]
          have hsum' : ∑ r : Nbr, c' r • yv r = 0 := by
            have hval : ∑ r : {q : Nbr // q ∈ NbrQ}, c r • yv r.1 = 0 := by
              have := congrArg Subtype.val hsum; simpa [yQ] using this
            rw [← 𝒬                                    𝒜           (fun r : Nbr => r ∈ NbrQ)]
            have hpart1 : ∑ r ∈ 𝒜.filter           (fun r : Nbr => r ∈ NbrQ), c' r • yv r = 0 := by
              rw [𝒿                  (p := fun r : Nbr => r ∈ NbrQ)
                (𝒜.filter           (fun r : Nbr => r ∈ NbrQ))
                (fun _ => by simp) (fun r => c' r • yv r)]
              convert hval using 2 with r; rcases r with ⟨r, hr⟩; simp [c', hr]
            have hpart2 : ∑ r ∈ 𝒜.filter           (fun r : Nbr => r ∉ NbrQ), c' r • yv r = 0 := by
              apply 𝒻                 ; intro r hr; simp [c', (𝒞.mp                 hr).2]
            rw [hpart1, hpart2, add_zero]
          simpa [c', q.2] using hyv_pt c' hc'0 hsum' q.1
        have hyQ_ext : IsExtreme yQ := by
          intro q ⟨c, hc0, hcq, hsum⟩
          have hval : yv q.1 = ∑ r : {q : Nbr // q ∈ NbrQ}, c r • yv r.1 := by
            have := congrArg Subtype.val hsum; simpa [yQ] using this
          let c' : Nbr → ℝ := fun r => if hr : r ∈ NbrQ then c ⟨r, hr⟩ else 0
          refine hyv_ext q.1 ⟨c', fun r => by dsimp only [c']; split_ifs <;> [exact hc0 _; exact le_refl 0],
            by simp [c', q.2, hcq], ?_⟩
          rw [hval, ← 𝒬                                    𝒜           (fun r : Nbr => r ∈ NbrQ)]
          have hpart1 : ∑ r ∈ 𝒜.filter           (fun r : Nbr => r ∈ NbrQ), c' r • yv r =
              ∑ r : {q : Nbr // q ∈ NbrQ}, c r • yv r.1 := by
            rw [𝒿                  (p := fun r : Nbr => r ∈ NbrQ)
              (𝒜.filter           (fun r : Nbr => r ∈ NbrQ))
              (fun _ => by simp) (fun r => c' r • yv r)]
            refine 𝒥                rfl fun r _ => ?_; rcases r with ⟨r, hr⟩; simp [c', hr]
          have hpart2 : ∑ r ∈ 𝒜.filter           (fun r : Nbr => r ∉ NbrQ), c' r • yv r = 0 := by
            apply 𝒻                 ; intro r hr; simp [c', (𝒞.mp                 hr).2]
          rw [hpart1, hpart2, add_zero]
        -- NOW PROVE BOTH CLAIMS OF link_step!
        constructor
        · -- Claim 1 (Neighbor Transfer): p ∈ P, q ∈ Q, IsEdge x v p, IsEdge x v q → IsEdge x p q
          intro p hp q hq hep heq
          have hpq_ne : p ≠ q := fun h => 𝒯.mp                 hPQ_disj hp (h ▸ hq)
          obtain ⟨h1, hh1_dual, hh1_iff⟩ := exists_exposing_ray hyP_pt hyP_ext ⟨⟨p, hep⟩, hp⟩
          obtain ⟨h2, hh2_dual, hh2_iff⟩ := exists_exposing_ray hyQ_pt hyQ_ext ⟨⟨q, heq⟩, hq⟩
          let h_ev : Ev := (h1 : Ev) + (h2 : Ev)
          have hh_ev_dual : IsDual yv h_ev := by
            intro m
            simp only [h_ev, inner_add_left]
            rcases (𝓅.mp           hNPQ_union m).mpr trivial with hmP | hmQ
            · have h20 : ⟪(h2 : Ev), yv m⟫ = 0 := by
                rw [real_inner_comm]; exact hWP_WQ_orth (yv m) (Submodule.subset_span ⟨m, hmP, rfl⟩) (h2 : Ev) h2.2
              rw [h20, add_zero]; exact hh1_dual ⟨m, hmP⟩
            · have h10 : ⟪(h1 : Ev), yv m⟫ = 0 :=
                hWP_WQ_orth (h1 : Ev) h1.2 (yv m) (Submodule.subset_span ⟨m, hmQ, rfl⟩)
              rw [h10, zero_add]; exact hh2_dual ⟨m, hmQ⟩
          have hh_ev_iff : ∀ m : Nbr, ⟪h_ev, yv m⟫ = 0 ↔ m = ⟨p, hep⟩ ∨ m = ⟨q, heq⟩ := by
            intro m
            simp only [h_ev, inner_add_left]
            rcases (𝓅.mp           hNPQ_union m).mpr trivial with hmP | hmQ
            · have h20 : ⟪(h2 : Ev), yv m⟫ = 0 := by
                rw [real_inner_comm]; exact hWP_WQ_orth (yv m) (Submodule.subset_span ⟨m, hmP, rfl⟩) (h2 : Ev) h2.2
              rw [h20, add_zero]
              have hiff := hh1_iff ⟨m, hmP⟩
              constructor
              · intro h0; exact Or.inl (congrArg Subtype.val (hiff.mp h0))
              · rintro (rfl | rfl)
                · exact hiff.mpr rfl
                · exact (𝒯.mp                 hPQ_disj hmP hq).elim
            · have h10 : ⟪(h1 : Ev), yv m⟫ = 0 :=
                hWP_WQ_orth (h1 : Ev) h1.2 (yv m) (Submodule.subset_span ⟨m, hmQ, rfl⟩)
              rw [h10, zero_add]
              have hiff := hh2_iff ⟨m, hmQ⟩
              constructor
              · intro h0; exact Or.inr (congrArg Subtype.val (hiff.mp h0))
              · rintro (rfl | rfl)
                · exact (𝒯.mp                 hPQ_disj hp hmQ).elim
                · exact hiff.mpr rfl
          let hE : E := (h_ev : E)
          have hhE_dual : IsDual x hE := fun r => by
            rw [← hπ_inner h_ev (x r)]; exact isDual_cone_nonneg hh_ev_dual (hπ_mem_cone r)
          have hhE_v : ⟪hE, x v⟫ = 0 := by rw [← hπ_inner h_ev, hπ_xv0, inner_zero_right]
          have hhE_p : ⟪hE, x p⟫ = 0 := by
            rw [← hπ_inner h_ev]; exact (hh_ev_iff ⟨p, hep⟩).mpr (Or.inl rfl)
          have hhE_q : ⟪hE, x q⟫ = 0 := by
            rw [← hπ_inner h_ev]; exact (hh_ev_iff ⟨q, heq⟩).mpr (Or.inr rfl)
          -- Every r with ⟪hE, x r⟫ = 0 has x r ∈ span {x v, x p, x q}
          have hmem_span3 : ∀ r : ι, ⟪hE, x r⟫ = 0 →
              ∃ c1 c2 c3 : ℝ, x r = c1 • x v + c2 • x p + c3 • x q := by
            intro r hr0
            have hπr_face : π (x r) ∈ faceSet yv h_ev :=
              ⟨hπ_mem_cone r, by rw [hπ_inner]; exact hr0⟩
            rcases (mem_faceSet_iff hh_ev_dual).mp hπr_face with ⟨c, _, hcsupp, hsum⟩
            have hsum2 : π (x r) = c ⟨p, hep⟩ • yv ⟨p, hep⟩ + c ⟨q, heq⟩ • yv ⟨q, heq⟩ := by
              rw [hsum, ← 𝒪                 (𝒦                  ({⟨p, hep⟩, ⟨q, heq⟩} : Finset Nbr))]
              · rw [𝒷               (fun h => hpq_ne (congrArg Subtype.val h))]
              · intro m _ hm
                simp only [𝒳                , 𝒰                   , not_or] at hm
                have hne0 : ⟪h_ev, yv m⟫ ≠ 0 := fun h0 => by
                  rcases (hh_ev_iff m).mp h0 with rfl | rfl <;> [exact hm.1 rfl; exact hm.2 rfl]
                simp [hcsupp m hne0]
            have hval := congrArg Subtype.val hsum2
            simp only [Submodule.coe_add, Submodule.coe_smul_of_tower] at hval
            have hdv := hdecomp_v (x r)
            have hdp : (yv ⟨p, hep⟩ : E) = x p - (⟪x v, x p⟫ / ⟪x v, x v⟫) • x v :=
              eq_sub_of_add_eq' (hdecomp_v (x p)).symm
            have hdq : (yv ⟨q, heq⟩ : E) = x q := hyv_Q_eq ⟨q, heq⟩ hq
            rw [hval, hdp, hdq] at hdv
            refine ⟨⟪x v, x r⟫ / ⟪x v, x v⟫ - c ⟨p, hep⟩ * (⟪x v, x p⟫ / ⟪x v, x v⟫),
              c ⟨p, hep⟩, c ⟨q, heq⟩, ?_⟩
            conv_lhs => rw [hdv]
            module
          -- hE ≠ 0 because span (faceSet x hE) ≤ span {x v, x p, x q} has finrank ≤ 3 < 4 ≤ finrank E
          have hhE_ne0 : hE ≠ 0 := by
            intro h0
            have hle3 : Module.finrank ℝ (Submodule.span ℝ (faceSet x hE)) ≤ 3 := by
              rw [span_faceSet_eq_span_image hhE_dual]
              have hsub : Submodule.span ℝ (x '' faceIdx x hE) ≤
                  Submodule.span ℝ ({x v, x p, x q} : Set E) := by
                rw [Submodule.span_le]
                rintro _ ⟨r, hr, rfl⟩
                rcases hmem_span3 r hr with ⟨c1, c2, c3, hxr⟩
                rw [hxr]
                exact Submodule.add_mem _ (Submodule.add_mem _
                  (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              have h1 := Submodule.finrank_mono hsub
              have h2 := finrank_span_le_card (R := ℝ) ({x v, x p, x q} : Set E)
              have h3 : ({x v, x p, x q} : Set E).toFinset.card ≤ 3 := by
                calc ({x v, x p, x q} : Set E).toFinset.card
                    = ({x v, x p, x q} : Finset E).card := by congr; ext w; simp
                  _ ≤ 3 := by
                    calc ({x v, x p, x q} : Finset E).card ≤ ({x p, x q} : Finset E).card + 1 := 𝓏                     _ _
                      _ ≤ ({x q} : Finset E).card + 1 + 1 := by linarith [𝓏                     (x p) {x q}]
                      _ = 3 := by simp
              have h4 : 𝓀            ({x v, x p, x q} : Set E) = ({x v, x p, x q} : Set E).toFinset.card :=
                (𝓚                 _).symm
              omega
            have hcone : faceSet x hE = cone x := by ext w; simp [faceSet, h0]
            rw [hcone, span_cone_eq_span_range, hspan, finrank_top] at hle3
            omega
          -- Extend face hE to a facet of x, so all P-rays in faceIdx x hE are ⊥ all Q-rays in faceIdx x hE!
          obtain ⟨hf, hhf_dual, hhf_sub, hhf_rank⟩ := exists_facet_of_proper_face hspan hhE_dual hhE_ne0
          have hface_orth : ∀ i ∈ P, ∀ j ∈ Q, ⟪hE, x i⟫ = 0 → ⟪hE, x j⟫ = 0 → ⟪x i, x j⟫ = 0 :=
            fun i hi j hj hi0 hj0 => hfac_PQ hf hhf_dual hhf_rank i hi j hj (hhf_sub hi0) (hhf_sub hj0)
          have hvp_q0 : ⟪x v, x q⟫ = 0 := hface_orth v hvP q hq hhE_v hhE_q
          have hp_q0 : ⟪x p, x q⟫ = 0 := hface_orth p hp q hq hhE_p hhE_q
          -- Therefore faceIdx x hE = {v, p, q}!
          have hface_only : ∀ r : ι, ⟪hE, x r⟫ = 0 → r = v ∨ r = p ∨ r = q := by
            intro r hr0
            rcases hmem_span3 r hr0 with ⟨c1, c2, c3, hxr⟩
            rcases (𝓅.mp           hPQ_union r).mpr trivial with hrP | hrQ
            · -- r ∈ P => x r ⊥ x q => c3 = 0 => x r ∈ span {x v, x p} => r = v ∨ r = p
              have hrq0 : ⟪x r, x q⟫ = 0 := hface_orth r hrP q hq hr0 hhE_q
              have hdot : c3 * ⟪x q, x q⟫ = 0 := by
                have := congrArg (fun w => ⟪w, x q⟫) hxr
                simp only [hrq0, inner_add_left, real_inner_smul_left, hvp_q0, hp_q0,
                  mul_zero, add_zero, zero_add] at this
                exact this.symm
              have hc3 : c3 = 0 := (mul_eq_zero.mp hdot).resolve_right
                (ne_of_gt (real_inner_self_pos.mpr (isExtreme_ne_zero hext q)))
              rw [hc3, zero_smul, add_zero] at hxr
              have hmem2 : x r ∈ Submodule.span ℝ (𝒱         ![x v, x p]) := by
                rw [Submodule.mem_span_range_iff_exists_fun]
                exact ⟨![c1, c2], by simp [Fin.sum_univ_two, hxr]⟩
              rcases eq_or_eq_of_mem_span_pair hpt hext hep.1 hmem2 with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
            · -- r ∈ Q => x r ⊥ x v, x p => c1 • x v + c2 • x p = 0 => x r = c3 • x q => r = q
              have hrv0 : ⟪x v, x r⟫ = 0 := hface_orth v hvP r hrQ hhE_v hr0
              have hrp0 : ⟪x p, x r⟫ = 0 := hface_orth p hp r hrQ hhE_p hr0
              let w1 : E := c1 • x v + c2 • x p
              have hw1_0 : ⟪w1, w1⟫ = 0 := by
                have h1 : ⟪w1, x r⟫ = 0 := by
                  simp [w1, inner_add_left, real_inner_smul_left, hrv0, hrp0]
                have h2 : ⟪w1, x q⟫ = 0 := by
                  simp [w1, inner_add_left, real_inner_smul_left, hvp_q0, hp_q0]
                have h3 : w1 = x r - c3 • x q := eq_sub_of_add_eq hxr.symm
                conv_lhs => rhs; rw [h3]
                rw [inner_sub_right, real_inner_smul_right, h1, h2, mul_zero, sub_zero]
              have hw1 : c1 • x v + c2 • x p = 0 := inner_self_eq_zero.mp hw1_0
              rw [hw1, zero_add] at hxr
              right; right
              by_contra hrq
              have hli := linearIndependent_pair_of_extreme hpt hext hrq
              rw [𝓁                            ] at hli
              have h0' := hli ![1, -c3] (by
                simp only [Fin.sum_univ_two, 𝒴                   , 𝒶                  ,
                  one_smul, neg_smul]
                rw [hxr, add_neg_cancel]) 0
              simp at h0'
          -- Perturb hE by g1 = x v - (⟪x v, x p⟫ / ⟪x p, x p⟫) • x p!
          let g1 : E := x v - (⟪x v, x p⟫ / ⟪x p, x p⟫) • x p
          have hpp : ⟪x p, x p⟫ ≠ 0 := ne_of_gt (real_inner_self_pos.mpr (isExtreme_ne_zero hext p))
          have hg1_p : ⟪g1, x p⟫ = 0 := by
            simp only [g1, inner_sub_left, real_inner_smul_left]
            field_simp [hpp]; ring
          have hg1_q : ⟪g1, x q⟫ = 0 := by
            simp [g1, inner_sub_left, real_inner_smul_left, hvp_q0, hp_q0]
          have hg1_v : 0 < ⟪g1, x v⟫ := by
            have hg1_ne0 : g1 ≠ 0 := by
              intro h0
              have hli := linearIndependent_pair_of_extreme hpt hext hep.1
              rw [𝓁                            ] at hli
              have h0' := hli ![1, -(⟪x v, x p⟫ / ⟪x p, x p⟫)] (by
                simp only [Fin.sum_univ_two, 𝒴                   , 𝒶                  ,
                  one_smul, neg_smul]
                rw [← sub_eq_add_neg]; exact h0) 0
              simp at h0'
            have heq_norm : ⟪g1, x v⟫ = ⟪g1, g1⟫ := by
              conv_rhs => simp only [g1, inner_sub_right, real_inner_smul_right, hg1_p, mul_zero, sub_zero]
            rw [heq_norm]
            exact real_inner_self_pos.mpr hg1_ne0
          refine isEdge_of_face_perturb hpq_ne hhE_dual hhE_p hhE_q hg1_p hg1_q ?_
          intro r hr0 hrp hrq
          rcases hface_only r hr0 with rfl | rfl | rfl
          · exact hg1_v
          · exact (hrp rfl).elim
          · exact (hrq rfl).elim
        · -- Claim 2 (Inner-cone connectivity): Q-neighbors of v are connected by IsEdge x within NbrQ!
          intro q1 hq1 q2 hq2 heq1 heq2
          -- Apply edge_connected to yQ in WQ!
          have hconn := edge_connected hyQ_pt hyQ_ext ⟨⟨q1, heq1⟩, hq1⟩ ⟨⟨q2, heq2⟩, hq2⟩
          -- Lift each IsEdge yQ step to IsEdge x!
          have hstep_lift : ∀ a b : {q : Nbr // q ∈ NbrQ}, IsEdge yQ a b → IsEdge x a.1.1 b.1.1 := by
            intro a b ⟨hab_ne, h1, hh1_dual, hh1_iff⟩
            have hab_val_ne : a.1.1 ≠ b.1.1 := fun h => hab_ne (Subtype.ext (Subtype.ext h))
            obtain ⟨h2, hh2_pos⟩ := exists_strict_dual hyP_pt
            let h_ev : Ev := (h1 : Ev) + (h2 : Ev)
            have hh_ev_dual : IsDual yv h_ev := by
              intro m
              simp only [h_ev, inner_add_left]
              rcases (𝓅.mp           hNPQ_union m).mpr trivial with hmP | hmQ
              · have h10 : ⟪(h1 : Ev), yv m⟫ = 0 := by
                  rw [real_inner_comm]; exact hWP_WQ_orth (yv m) (Submodule.subset_span ⟨m, hmP, rfl⟩) (h1 : Ev) h1.2
                rw [h10, zero_add]; exact le_of_lt (hh2_pos ⟨m, hmP⟩)
              · have h20 : ⟪(h2 : Ev), yv m⟫ = 0 :=
                  hWP_WQ_orth (h2 : Ev) h2.2 (yv m) (Submodule.subset_span ⟨m, hmQ, rfl⟩)
                rw [h20, add_zero]; exact hh1_dual ⟨m, hmQ⟩
            have hh_ev_iff : ∀ m : Nbr, ⟪h_ev, yv m⟫ = 0 ↔ m = a.1 ∨ m = b.1 := by
              intro m
              simp only [h_ev, inner_add_left]
              rcases (𝓅.mp           hNPQ_union m).mpr trivial with hmP | hmQ
              · have h10 : ⟪(h1 : Ev), yv m⟫ = 0 := by
                  rw [real_inner_comm]; exact hWP_WQ_orth (yv m) (Submodule.subset_span ⟨m, hmP, rfl⟩) (h1 : Ev) h1.2
                rw [h10, zero_add]
                constructor
                · intro h0
                  have hpos : 0 < ⟪(h2 : Ev), yv m⟫ := hh2_pos ⟨m, hmP⟩
                  linarith
                · rintro (rfl | rfl)
                  · exact (𝒯.mp                 hPQ_disj hmP a.2).elim
                  · exact (𝒯.mp                 hPQ_disj hmP b.2).elim
              · have h20 : ⟪(h2 : Ev), yv m⟫ = 0 :=
                  hWP_WQ_orth (h2 : Ev) h2.2 (yv m) (Submodule.subset_span ⟨m, hmQ, rfl⟩)
                rw [h20, add_zero]
                have hiff := hh1_iff ⟨m, hmQ⟩
                constructor
                · intro h0
                  rcases hiff.mp h0 with hma | hmb
                  · exact Or.inl (congrArg Subtype.val hma)
                  · exact Or.inr (congrArg Subtype.val hmb)
                · rintro (rfl | rfl)
                  · exact hiff.mpr (Or.inl rfl)
                  · exact hiff.mpr (Or.inr rfl)
            let hE : E := (h_ev : E)
            have hhE_dual : IsDual x hE := fun r => by
              rw [← hπ_inner h_ev (x r)]; exact isDual_cone_nonneg hh_ev_dual (hπ_mem_cone r)
            have hhE_v : ⟪hE, x v⟫ = 0 := by rw [← hπ_inner h_ev, hπ_xv0, inner_zero_right]
            have hhE_a : ⟪hE, x a.1.1⟫ = 0 := by
              rw [← hπ_inner h_ev]; exact (hh_ev_iff a.1).mpr (Or.inl rfl)
            have hhE_b : ⟪hE, x b.1.1⟫ = 0 := by
              rw [← hπ_inner h_ev]; exact (hh_ev_iff b.1).mpr (Or.inr rfl)
            have hmem_span3 : ∀ r : ι, ⟪hE, x r⟫ = 0 →
                ∃ c1 c2 c3 : ℝ, x r = c1 • x v + c2 • x a.1.1 + c3 • x b.1.1 := by
              intro r hr0
              have hπr_face : π (x r) ∈ faceSet yv h_ev :=
                ⟨hπ_mem_cone r, by rw [hπ_inner]; exact hr0⟩
              rcases (mem_faceSet_iff hh_ev_dual).mp hπr_face with ⟨c, _, hcsupp, hsum⟩
              have hsum2 : π (x r) = c a.1 • yv a.1 + c b.1 • yv b.1 := by
                rw [hsum, ← 𝒪                 (𝒦                  ({a.1, b.1} : Finset Nbr))]
                · rw [𝒷               (fun h => hab_val_ne (congrArg Subtype.val h))]
                · intro m _ hm
                  simp only [𝒳                , 𝒰                   , not_or] at hm
                  have hne0 : ⟪h_ev, yv m⟫ ≠ 0 := fun h0 => by
                    rcases (hh_ev_iff m).mp h0 with rfl | rfl <;> [exact hm.1 rfl; exact hm.2 rfl]
                  simp [hcsupp m hne0]
              have hval := congrArg Subtype.val hsum2
              simp only [Submodule.coe_add, Submodule.coe_smul_of_tower] at hval
              have hdv := hdecomp_v (x r)
              rw [hval, hyv_Q_eq a.1 a.2, hyv_Q_eq b.1 b.2] at hdv
              refine ⟨⟪x v, x r⟫ / ⟪x v, x v⟫, c a.1, c b.1, ?_⟩
              conv_lhs => rw [hdv]
              module
            have hhE_ne0 : hE ≠ 0 := by
              intro h0
              have hle3 : Module.finrank ℝ (Submodule.span ℝ (faceSet x hE)) ≤ 3 := by
                rw [span_faceSet_eq_span_image hhE_dual]
                have hsub : Submodule.span ℝ (x '' faceIdx x hE) ≤
                    Submodule.span ℝ ({x v, x a.1.1, x b.1.1} : Set E) := by
                  rw [Submodule.span_le]
                  rintro _ ⟨r, hr, rfl⟩
                  rcases hmem_span3 r hr with ⟨c1, c2, c3, hxr⟩
                  rw [hxr]
                  exact Submodule.add_mem _ (Submodule.add_mem _
                    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
                    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                have h1 := Submodule.finrank_mono hsub
                have h2 := finrank_span_le_card (R := ℝ) ({x v, x a.1.1, x b.1.1} : Set E)
                have h3 : ({x v, x a.1.1, x b.1.1} : Set E).toFinset.card ≤ 3 := by
                  calc ({x v, x a.1.1, x b.1.1} : Set E).toFinset.card
                      = ({x v, x a.1.1, x b.1.1} : Finset E).card := by congr; ext w; simp
                    _ ≤ 3 := by
                      calc ({x v, x a.1.1, x b.1.1} : Finset E).card
                          ≤ ({x a.1.1, x b.1.1} : Finset E).card + 1 := 𝓏                     _ _
                        _ ≤ ({x b.1.1} : Finset E).card + 1 + 1 := by
                            linarith [𝓏                     (x a.1.1) {x b.1.1}]
                        _ = 3 := by simp
                have h4 : 𝓀            ({x v, x a.1.1, x b.1.1} : Set E) =
                    ({x v, x a.1.1, x b.1.1} : Set E).toFinset.card := (𝓚                 _).symm
                omega
              have hcone : faceSet x hE = cone x := by ext w; simp [faceSet, h0]
              rw [hcone, span_cone_eq_span_range, hspan, finrank_top] at hle3
              omega
            obtain ⟨hf, hhf_dual, hhf_sub, hhf_rank⟩ := exists_facet_of_proper_face hspan hhE_dual hhE_ne0
            have hface_orth : ∀ i ∈ P, ∀ j ∈ Q, ⟪hE, x i⟫ = 0 → ⟪hE, x j⟫ = 0 → ⟪x i, x j⟫ = 0 :=
              fun i hi j hj hi0 hj0 => hfac_PQ hf hhf_dual hhf_rank i hi j hj (hhf_sub hi0) (hhf_sub hj0)
            have hva0 : ⟪x v, x a.1.1⟫ = 0 := hface_orth v hvP a.1.1 a.2 hhE_v hhE_a
            have hvb0 : ⟪x v, x b.1.1⟫ = 0 := hface_orth v hvP b.1.1 b.2 hhE_v hhE_b
            have hface_only : ∀ r : ι, ⟪hE, x r⟫ = 0 → r = v ∨ r = a.1.1 ∨ r = b.1.1 := by
              intro r hr0
              rcases hmem_span3 r hr0 with ⟨c1, c2, c3, hxr⟩
              rcases (𝓅.mp           hPQ_union r).mpr trivial with hrP | hrQ
              · -- r ∈ P => x r ⊥ x a, x b => c2 • x a + c3 • x b = 0 => x r = c1 • x v => r = v
                have hra0 : ⟪x r, x a.1.1⟫ = 0 := hface_orth r hrP a.1.1 a.2 hr0 hhE_a
                have hrb0 : ⟪x r, x b.1.1⟫ = 0 := hface_orth r hrP b.1.1 b.2 hr0 hhE_b
                let w2 : E := c2 • x a.1.1 + c3 • x b.1.1
                have hw2_0 : ⟪w2, w2⟫ = 0 := by
                  have h1 : ⟪w2, x r⟫ = 0 := by
                    simp [w2, inner_add_left, real_inner_smul_left,
                      real_inner_comm (x r) (x a.1.1), real_inner_comm (x r) (x b.1.1), hra0, hrb0]
                  have h2 : ⟪w2, x v⟫ = 0 := by
                    simp [w2, inner_add_left, real_inner_smul_left,
                      real_inner_comm (x v) (x a.1.1), real_inner_comm (x v) (x b.1.1), hva0, hvb0]
                  have h3 : w2 = x r - c1 • x v := eq_sub_of_add_eq' (by rw [← add_assoc]; exact hxr.symm)
                  conv_lhs => rhs; rw [h3]
                  rw [inner_sub_right, real_inner_smul_right, h1, h2, mul_zero, sub_zero]
                have hw2 : c2 • x a.1.1 + c3 • x b.1.1 = 0 := inner_self_eq_zero.mp hw2_0
                rw [add_assoc, hw2, add_zero] at hxr
                left
                by_contra hrv
                have hli := linearIndependent_pair_of_extreme hpt hext hrv
                rw [𝓁                            ] at hli
                have h0' := hli ![1, -c1] (by
                  simp only [Fin.sum_univ_two, 𝒴                   , 𝒶                  ,
                    one_smul, neg_smul]
                  rw [hxr, add_neg_cancel]) 0
                simp at h0'
              · -- r ∈ Q => x r ⊥ x v => c1 = 0 => x r ∈ span {x a, x b} => r = a ∨ r = b
                have hrv0 : ⟪x v, x r⟫ = 0 := hface_orth v hvP r hrQ hhE_v hr0
                have hdot : c1 * ⟪x v, x v⟫ = 0 := by
                  have := congrArg (fun w => ⟪x v, w⟫) hxr
                  simp only [hrv0, inner_add_right, real_inner_smul_right, hva0, hvb0,
                    mul_zero, add_zero] at this
                  exact this.symm
                have hc1 : c1 = 0 := (mul_eq_zero.mp hdot).resolve_right
                  (ne_of_gt (real_inner_self_pos.mpr hv_ne0))
                rw [hc1, zero_smul, zero_add] at hxr
                have hmem2 : x r ∈ Submodule.span ℝ (𝒱         ![x a.1.1, x b.1.1]) := by
                  rw [Submodule.mem_span_range_iff_exists_fun]
                  exact ⟨![c2, c3], by simp [Fin.sum_univ_two, hxr]⟩
                rcases eq_or_eq_of_mem_span_pair hpt hext hab_val_ne hmem2 with h1 | h2
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr h2)
            -- Perturb hE by g1 = x v!
            refine isEdge_of_face_perturb hab_val_ne hhE_dual hhE_a hhE_b hva0 hvb0 ?_
            intro r hr0 hra hrb
            rcases hface_only r hr0 with rfl | rfl | rfl
            · exact real_inner_self_pos.mpr hv_ne0
            · exact (hra rfl).elim
            · exact (hrb rfl).elim
          -- Induct along hconn to get ReflTransGen in ι!
          have hlift_path : ∀ {a b : {q : Nbr // q ∈ NbrQ}},
              Relation.ReflTransGen (IsEdge yQ) a b →
              Relation.ReflTransGen (fun r s => r ∈ Q ∧ s ∈ Q ∧ IsEdge x v r ∧ IsEdge x v s ∧
                IsEdge x r s) a.1.1 b.1.1 := by
            intro a b hpath
            induction hpath with
            | refl => exact Relation.ReflTransGen.refl
            | @tail b' c' _ hstep ihp =>
              exact Relation.ReflTransGen.tail ihp ⟨b'.2, c'.2, b'.1.2, c'.1.2, hstep_lift b' c' hstep⟩
          exact hlift_path hconn
      -- Symmetrized versions of link_step for A and B!
      have hAB_symm_union : B ∪ A = 𝓙        := by rw [Set.union_comm]; exact hAB_union
      have hAB_symm_disj : Disjoint B A := hAB_disj.symm
      have hAB_symm_nonneg : ∀ i ∈ B, ∀ j ∈ A, 0 ≤ ⟪x i, x j⟫ := fun i hi j hj => by
        rw [real_inner_comm]; exact hAB_nonneg j hj i hi
      have hfac_BA : ∀ h : E, IsDual x h →
          Module.finrank ℝ (Submodule.span ℝ (faceSet x h)) + 1 = Module.finrank ℝ E →
          ∀ i ∈ B, ∀ j ∈ A, ⟪h, x i⟫ = 0 → ⟪h, x j⟫ = 0 → ⟪x i, x j⟫ = 0 :=
        fun h hh hfr i hi j hj hi0 hj0 => by
          rw [real_inner_comm]; exact hfac_E h hh hfr j hj i hi hj0 hi0
      have transfer_A : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, IsEdge x a a' → IsEdge x a b → IsEdge x a' b :=
        fun a ha a' ha' b hb hea heb =>
          (link_step A B hAB_union hAB_disj hAB_nonneg hfac_E a ha).1 a' ha' b hb hea heb
      have transfer_B : ∀ b ∈ B, ∀ b' ∈ B, ∀ a ∈ A, IsEdge x b b' → IsEdge x b a → IsEdge x b' a :=
        fun b hb b' hb' a ha heb hea =>
          (link_step B A hAB_symm_union hAB_symm_disj hAB_symm_nonneg hfac_BA b hb).1 b' hb' a ha heb hea
      -- Find a mixed edge (a0, b0) using edge_connected!
      obtain ⟨a_init, ha_init⟩ := hA_ne
      obtain ⟨b_init, hb_init⟩ := hB_ne
      have hex_mixed_edge : ∃ a0 ∈ A, ∃ b0 ∈ B, IsEdge x a0 b0 := by
        have hpath := edge_connected hpt hext a_init b_init
        have hfind : ∀ {u w : ι}, Relation.ReflTransGen (IsEdge x) u w →
            u ∈ A → w ∈ B → ∃ a0 ∈ A, ∃ b0 ∈ B, IsEdge x a0 b0 := by
          intro u w hp
          induction hp with
          | refl => intro huA huB; exact (𝒯.mp                 hAB_disj huA huB).elim
          | @tail y z _ hyz ihp =>
            intro huA hzB
            rcases (𝓅.mp           hAB_union y).mpr trivial with hyA | hyB
            · exact ⟨y, hyA, z, hzB, hyz⟩
            · exact ihp huA hyB
        exact hfind hpath ha_init hb_init
      obtain ⟨a0, ha0A, b0, hb0B, he_a0b0⟩ := hex_mixed_edge
      -- Define A0 = A-neighbors of b0 and B0 = B-neighbors of a0
      let A0 : Set ι := {a | a ∈ A ∧ IsEdge x b0 a}
      let B0 : Set ι := {b | b ∈ B ∧ IsEdge x a0 b}
      have ha0_in_A0 : a0 ∈ A0 := ⟨ha0A, isEdge_symm he_a0b0⟩
      have hb0_in_B0 : b0 ∈ B0 := ⟨hb0B, he_a0b0⟩
      -- Every a ∈ A0 has the exact same B-neighbors as a0 (namely B0)
      have hA0_nbrB : ∀ a ∈ A0, ∀ b ∈ B, IsEdge x a b ↔ b ∈ B0 := by
        intro a ⟨haA, heb0a⟩
        have hpath := (link_step B A hAB_symm_union hAB_symm_disj hAB_symm_nonneg hfac_BA b0 hb0B).2
          a0 ha0A a haA (isEdge_symm he_a0b0) heb0a
        have hsame : ∀ {u w : ι},
            Relation.ReflTransGen (fun r s => r ∈ A ∧ s ∈ A ∧ IsEdge x b0 r ∧ IsEdge x b0 s ∧
              IsEdge x r s) u w →
            ∀ b ∈ B, IsEdge x u b ↔ IsEdge x w b := by
          intro u w hp
          induction hp with
          | refl => intro b _; exact Iff.rfl
          | @tail y z _ hstep ihp =>
            rcases hstep with ⟨hyA, hzA, _, _, hyz⟩
            intro b hb
            rw [ihp b hb]
            exact ⟨fun hyb => transfer_A y hyA z hzA b hb hyz hyb,
              fun hzb => transfer_A z hzA y hyA b hb (isEdge_symm hyz) hzb⟩
        intro b hb
        exact (hsame hpath b hb).symm.trans ⟨fun h => ⟨hb, h⟩, fun h => h.2⟩
      -- Symmetrically, every b ∈ B0 has the exact same A-neighbors as b0 (namely A0)
      have hB0_nbrA : ∀ b ∈ B0, ∀ a ∈ A, IsEdge x b a ↔ a ∈ A0 := by
        intro b ⟨hbB, hea0b⟩
        have hpath := (link_step A B hAB_union hAB_disj hAB_nonneg hfac_E a0 ha0A).2
          b0 hb0B b hbB he_a0b0 hea0b
        have hsame : ∀ {u w : ι},
            Relation.ReflTransGen (fun r s => r ∈ B ∧ s ∈ B ∧ IsEdge x a0 r ∧ IsEdge x a0 s ∧
              IsEdge x r s) u w →
            ∀ a ∈ A, IsEdge x u a ↔ IsEdge x w a := by
          intro u w hp
          induction hp with
          | refl => intro a _; exact Iff.rfl
          | @tail y z _ hstep ihp =>
            rcases hstep with ⟨hyB, hzB, _, _, hyz⟩
            intro a ha
            rw [ihp a ha]
            exact ⟨fun hya => transfer_B y hyB z hzB a ha hyz hya,
              fun hza => transfer_B z hzB y hyB a ha (isEdge_symm hyz) hza⟩
        intro a ha
        exact (hsame hpath a ha).symm.trans ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩
      -- S = A0 ∪ B0 is closed under IsEdge x!
      have hS_closed : ∀ u w : ι, u ∈ A0 ∪ B0 → IsEdge x u w → w ∈ A0 ∪ B0 := by
        intro u w hu huw
        rcases hu with huA0 | huB0
        · rcases (𝓅.mp           hAB_union w).mpr trivial with hwA | hwB
          · left
            have hub0 : IsEdge x u b0 := (hA0_nbrB u huA0 b0 hb0B).mpr hb0_in_B0
            have hwb0 : IsEdge x w b0 := transfer_A u huA0.1 w hwA b0 hb0B huw hub0
            exact ⟨hwA, isEdge_symm hwb0⟩
          · right
            exact (hA0_nbrB u huA0 w hwB).mp huw
        · rcases (𝓅.mp           hAB_union w).mpr trivial with hwA | hwB
          · left
            exact (hB0_nbrA u huB0 w hwA).mp huw
          · right
            have hua0 : IsEdge x u a0 := (hB0_nbrA u huB0 a0 ha0A).mpr ha0_in_A0
            have hwa0 : IsEdge x w a0 := transfer_B u huB0.1 w hwB a0 ha0A huw hua0
            exact ⟨hwB, isEdge_symm hwa0⟩
      -- By edge_connected, every vertex lies in A0 ∪ B0!
      have hall_in_S : ∀ r : ι, r ∈ A0 ∪ B0 := by
        intro r
        have hpath := edge_connected hpt hext a0 r
        have hwalk : ∀ {u w : ι}, Relation.ReflTransGen (IsEdge x) u w →
            u ∈ A0 ∪ B0 → w ∈ A0 ∪ B0 := by
          intro u w hp
          induction hp with
          | refl => exact id
          | tail _ hstep ihp => intro hu; exact hS_closed _ _ (ihp hu) hstep
        exact hwalk hpath (Or.inl ha0_in_A0)
      -- Therefore every i ∈ A and j ∈ B satisfy IsEdge x i j, hence ⟪x i, x j⟫ = 0!
      intro i hi j hj
      have hi_A0 : i ∈ A0 := by
        rcases hall_in_S i with hiA0 | hiB0
        · exact hiA0
        · exact (𝒯.mp                 hAB_disj hi hiB0.1).elim
      have hj_B0 : j ∈ B0 := by
        rcases hall_in_S j with hjA0 | hjB0
        · exact (𝒯.mp                 hAB_disj hjA0.1 hj).elim
        · exact hjB0
      have hij_edge : IsEdge x i j := (hA0_nbrB i hi_A0 j hj).mpr hj_B0
      exact inner_eq_zero_of_isEdge (by omega) hspan hpt hext hfac_E hij_edge hi hj

end InductionStep

end OMA_mo_162288_proof

theorem OMA.solution : type_of% @OMA.S_mo_162288.main := by
  intro d k x A B hdim hext_orig hnonneg hAB_union hAB_disj hfac_orig
  classical
  -- Restrict to the inner product subspace W = span ℝ (ConeGen x)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (OMA.S_mo_162288.ConeGen x)
  have hx_mem_W : ∀ i : Fin k, x i ∈ W := fun i => by
    apply Submodule.subset_span
    refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> linarith, ?_⟩
    simp
  let xW : Fin k → W := fun i => ⟨x i, hx_mem_W i⟩
  have hxW_inner : ∀ i j : Fin k, @inner ℝ W _ (xW i) (xW j) = @inner ℝ _ _ (x i) (x j) :=
    fun _ _ => rfl
  have hxW_span : Submodule.span ℝ (𝒱         xW) = ⊤ := by
    apply eq_top_iff.mpr
    intro v _
    have hv : (v : EuclideanSpace ℝ (Fin d)) ∈ Submodule.span ℝ (OMA.S_mo_162288.ConeGen x) := v.2
    have hmap : (Submodule.span ℝ (𝒱         xW)).map W.subtype = W := by
      rw [Submodule.map_span]
      have himg : W.subtype '' 𝒱         xW = 𝒱         x := by
        ext w; simp [xW]
      rw [himg]
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hx_mem_W i
      · rw [Submodule.span_le]
        rintro _ ⟨c, _, rfl⟩
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hv_in : (v : EuclideanSpace ℝ (Fin d)) ∈ (Submodule.span ℝ (𝒱         xW)).map W.subtype := by
      rw [hmap]; exact v.2
    rcases hv_in with ⟨u, hu, huv⟩
    have : u = v := Subtype.ext huv
    rwa [← this]
  have hxW_ext : OMA_mo_162288_proof.IsExtreme xW := by
    intro i ⟨c, hc0, hci, hsum⟩
    refine hext_orig i ⟨c, hc0, hci, ?_⟩
    have hval := congrArg Subtype.val hsum
    simpa [xW] using hval
  have hxW_pt : OMA_mo_162288_proof.IsPointed xW :=
    OMA_mo_162288_proof.isPointed_of_nonneg_inner hxW_ext (fun i j => by rw [hxW_inner]; exact hnonneg i j)
  have hxW_fac : ∀ h : W, OMA_mo_162288_proof.IsDual xW h →
      Module.finrank ℝ (Submodule.span ℝ (OMA_mo_162288_proof.faceSet xW h)) + 1 =
        Module.finrank ℝ W →
      ∀ i ∈ A, ∀ j ∈ B, @inner ℝ W _ h (xW i) = 0 → @inner ℝ W _ h (xW j) = 0 →
      @inner ℝ W _ (xW i) (xW j) = 0 := by
    intro h hh_dual hh_rank i hi j hj hi0 hj0
    let F : Set (EuclideanSpace ℝ (Fin d)) :=
      {v ∈ OMA.S_mo_162288.ConeGen x | @inner ℝ _ _ (h : EuclideanSpace ℝ (Fin d)) v = 0}
    have hF_isFacet : OMA.S_mo_162288.IsFacet x F := by
      refine ⟨(h : EuclideanSpace ℝ (Fin d)), ?_, rfl, ?_⟩
      · rintro v ⟨c, hc0, rfl⟩
        rw [inner_sum]
        apply 𝓆                ; intro m _
        rw [real_inner_smul_right]
        exact mul_nonneg (hc0 m) (hh_dual m)
      · have hmapF : (Submodule.span ℝ (OMA_mo_162288_proof.faceSet xW h)).map W.subtype =
            Submodule.span ℝ F := by
          rw [Submodule.map_span]
          congr 1
          ext v
          constructor
          · rintro ⟨w, ⟨⟨c, hc0, rfl⟩, hw0⟩, rfl⟩
            refine ⟨⟨c, hc0, by simp [xW]⟩, ?_⟩
            simpa [xW] using hw0
          · rintro ⟨⟨c, hc0, rfl⟩, hv0⟩
            refine ⟨∑ m, c m • xW m, ⟨⟨c, hc0, rfl⟩, ?_⟩, by simp [xW]⟩
            simpa [xW] using hv0
        have hr : Module.finrank ℝ (Submodule.span ℝ F) =
            Module.finrank ℝ (Submodule.span ℝ (OMA_mo_162288_proof.faceSet xW h)) := by
          rw [← hmapF]
          exact Submodule.finrank_map_subtype_eq W (Submodule.span ℝ (OMA_mo_162288_proof.faceSet xW h))
        rw [hr]
        exact hh_rank
    have hxi_F : x i ∈ F := ⟨⟨fun m => if m = i then 1 else 0,
      fun m => by dsimp only; split_ifs <;> linarith, by simp⟩, hi0⟩
    have hxj_F : x j ∈ F := ⟨⟨fun m => if m = j then 1 else 0,
      fun m => by dsimp only; split_ifs <;> linarith, by simp⟩, hj0⟩
    exact hfac_orig F hF_isFacet i hi j hj hxi_F hxj_F
  intro i hi j hj
  exact OMA_mo_162288_proof.main_general (Module.finrank ℝ W) hdim W rfl (Fin k) xW
    hxW_span hxW_pt hxW_ext A B hAB_union hAB_disj
    (fun a _ b _ => hnonneg a b) hxW_fac i hi j hj

