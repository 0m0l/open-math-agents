import OMAStatements.S_oeis_a013640
open Finset renaming mem_filter → 𝒜,mem_image → 𝒞,mem_image_of_mem → 𝒢,univ → 𝒥,mem_univ → 𝒦,mem_erase → 𝒩,mem_insert_self → 𝒪,mem_insert_of_mem → 𝒬,mem_union → 𝒯,card_image_of_injective → 𝒰,mem_insert → 𝒱,card_union_of_disjoint → 𝒲,disjoint_left → 𝒴,sum_congr → 𝒵,le_max' → 𝒶,mem_powersetCard → 𝒷,sum_add_distrib → 𝒸,eq_empty_iff_forall_notMem → 𝒹,mem_range → 𝒻,card_pos → 𝒽,sum_const → 𝒾,card_insert_of_notMem → 𝒿,card_image_of_injOn → 𝓁,eq_univ_iff_forall → 𝓅,card_eq_zero → 𝓇,mem_map → 𝓈,mem_coe → 𝓉,sum_insert → 𝓎,card_univ → 𝓒,mem_Icc → 𝓗,mem_union_right → 𝓘,not_nonempty_iff_eq_empty → 𝓙,sum_apply → 𝓛,filter_subset → 𝓢,notMem_empty → 𝓥,range → 𝓦,card_attach → 𝓩,sum_lt_sum → 𝓮,mem_attach → 𝓯,coe_subset → 𝓰,card_erase_of_mem → 𝓱,prod_ne_zero_iff → 𝓵,max'_mem → 𝓷,card_map → 𝓸,card_singleton → 𝓹,subset_insert → 𝓼,convexHull_eq → 𝓽,card_le_card → 𝓾,mem_product → 𝓿,sum_subset → 𝔁,card_empty → 𝔂,eq_of_subset_of_card_le → 𝔄,sum_mul → 𝔈,min'_le → 𝔉,prod_mul_distrib → 𝔏,mem_union_left → 𝔑,mem_singleton → 𝔓,erase_insert → 𝔖,card_range → 𝔘,smul_sum → 𝔚,prod_pos → 𝔛,min'_mem → 𝔜,sum_map → 𝔟,mul_sum → 𝔡,Icc → 𝔢,sum_range_succ' → 𝕆,sum_range_succ → 𝕊,sum_ite_eq' → 𝕌,sum_ite_eq → 𝕍,sum_fin_eq_sum_range → 𝕎,ssubset_iff_subset_ne → 𝕏,prod_union → 𝕐,prod_insert → 𝕒,prod_eq_zero → 𝕓,prod_const → 𝕔,prod_congr → 𝕕,one_le_card → 𝕖,mem_biUnion → 𝕗,insert_erase → 𝕘,induction_on → 𝕙,image_id → 𝕚,fold_max_le → 𝕛,filter_singleton → 𝕝,filter_insert → 𝕞,exists_subset_card_eq → 𝕟,erase_eq_of_notMem → 𝕠,coe_image → 𝕡,coe_empty → 𝕢,card_powersetCard → 𝕣,card_lt_card → 𝕤,card_insert_le → 𝕥,card_filter_le → 𝕦,card_biUnion → 𝕧
open Finset.Subset renaming antisymm → 𝔅,rfl → 𝔤
open Fintype renaming card_fin → 𝓐,card_coe → 𝓑,card → 𝓶,equivFinOfCardEq → 𝔹
open Function renaming Injective → 𝓋
open List renaming getD_eq_getElem → 𝒳,getD_cons_succ → 𝓂,replicate → 𝓊,getElem_replicate → 𝓌,getD_cons_zero → 𝓔,getElem_mem → 𝓠,mem_cons_of_mem → 𝓣,mem_replicate → 𝓫,mem_cons_self → 𝓬,mem_cons → 𝓳,take_of_length_le → 𝔒,getD_eq_default → 𝔗,getElem_take → 𝔙,getElem_map → 𝔞,range → 𝔦,take_add_one → 𝕨,sum_cons → 𝕩,sum_append → 𝕪,mem_of_mem_take → 𝕫,mem_map → 𝕬,length_cons → 𝕭,getElem_range → 𝕮,getElem?_eq_getElem → 𝕯,foldl_cons → 𝕰
open Matrix renaming vandermonde → 𝓨,vecMul → 𝔍,zero_vecMul → 𝔾,vecMul_vecMul → 𝕀,vecMul_one → 𝕁,vandermonde_apply → 𝕂,isUnit_iff_isUnit_det → 𝕃,det_vandermonde_ne_zero_iff → 𝕄
open Nat renaming lt_succ_self → 𝓀,cast_injective → 𝓍,succ_ne_zero → 𝓓,zero_lt_one → 𝓖,add_sub_cancel → 𝓭,cast_lt → 𝓲,lt_succ_of_le → 𝓴,choose → 𝓺,even_or_odd → 𝓻,cast_pos → 𝔔,card_Icc → 𝔣,cast_le → 𝔥
open Polynomial renaming C → 𝓃,eval_mul → 𝓆,X → 𝓏,eval_prod → 𝓚,natDegree_X_sub_C → 𝓜,eval_C → 𝓧,natDegree_C_mul_le → 𝔀,natDegree_prod_le → 𝔃,monic_X_sub_C → 𝔇,eval_sub → 𝔎,eval_X → 𝔐,natDegree_sum_le → 𝔨,natDegree_sub_le → 𝔩,natDegree_prod_of_monic → 𝔪,natDegree_mul_le → 𝔫,natDegree_mul → 𝔬,natDegree_X_pow → 𝔭,monic_prod_of_monic → 𝔮,mem_roots → 𝔯,eval_zero → 𝔰,eval_pow → 𝔱,eval_finsetSum → 𝔲,eval_eq_sum_range' → 𝔳,dvd_iff_isRoot → 𝔴,card_roots' → 𝔵,IsRoot → 𝔶
open Set renaming range → 𝓪,not_nonempty_iff_eq_empty → 𝔊,InjOn → 𝔧


open OMA.S_oeis_a013640
open scoped BigOperators

namespace OMA.P_oeis_a013640

/-! ## Section 1: Affine and convex hull helpers in `Fin d → ℝ` -/

abbrev Euc (d : ℕ) := Fin d → ℝ

/-- Convert a linear functional on `Fin d → ℝ` to a continuous linear functional (`StrongDual`). -/
noncomputable def toDual {d : ℕ} (f : Euc d →ₗ[ℝ] ℝ) : StrongDual ℝ (Euc d) :=
  f.toContinuousLinearMap

lemma convexHull_le_of_forall_le {d : ℕ} {V : Finset (Euc d)}
    (l : StrongDual ℝ (Euc d)) (M : ℝ) (hM : ∀ v ∈ V, l v ≤ M) :
    ∀ x ∈ convexHull ℝ (V : Set (Euc d)), l x ≤ M := by
  have hconv : Convex ℝ {x : Euc d | l x ≤ M} := by
    intro x hx y hy a b ha hb hab
    have hx' : l x ≤ M := hx
    have hy' : l y ≤ M := hy
    show l (a • x + b • y) ≤ M
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc a * l x + b * l y ≤ a * M + b * M :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = (a + b) * M := by ring
      _ = M := by rw [hab, one_mul]
  have hsub : (V : Set (Euc d)) ⊆ {x : Euc d | l x ≤ M} := by
    intro v hv; exact hM v hv
  exact convexHull_min hsub hconv

/-- For a finite point set `V` and functional `l` bounded above by `M` on `V`, if the tight set
`S = {v ∈ V | l v = M}` is nonempty, then `l.toExposed (convexHull ℝ V) = convexHull ℝ S`. -/
lemma toExposed_convexHull_eq {d : ℕ} {V : Finset (Euc d)}
    (l : StrongDual ℝ (Euc d)) (M : ℝ) (hM : ∀ v ∈ V, l v ≤ M)
    (S : Finset (Euc d)) (hS_def : ∀ v ∈ V, v ∈ S ↔ l v = M)
    (hS_sub : S ⊆ V) (hS_ne : S.Nonempty) :
    l.toExposed (convexHull ℝ (V : Set (Euc d))) = convexHull ℝ (S : Set (Euc d)) := by
  ext x
  constructor
  · rintro ⟨hxP, hxMax⟩
    obtain ⟨w₀, hw₀⟩ := hS_ne
    have hw₀P : w₀ ∈ convexHull ℝ (V : Set (Euc d)) := subset_convexHull ℝ _ (hS_sub hw₀)
    have hlw₀ : l w₀ = M := (hS_def w₀ (hS_sub hw₀)).mp hw₀
    have hlx_ge : M ≤ l x := by rw [← hlw₀]; exact hxMax w₀ hw₀P
    have hlx_le : l x ≤ M := convexHull_le_of_forall_le l M hM x hxP
    have hlx : l x = M := le_antisymm hlx_le hlx_ge
    rw [𝓽                   ] at hxP ⊢
    obtain ⟨w, hw0, hw1, hwx⟩ := hxP
    have hzero : ∀ v ∈ V, v ∉ S → w v = 0 := by
      intro v hv hvS
      have hlt : l v < M := lt_of_le_of_ne (hM v hv) (fun heq => hvS ((hS_def v hv).mpr heq))
      by_contra hne
      have hpos : 0 < w v := lt_of_le_of_ne (hw0 v hv) (Ne.symm hne)
      have hsum_lt : ∑ u ∈ V, w u * l u < ∑ u ∈ V, w u * M := by
        apply 𝓮                
        · intro u hu; exact mul_le_mul_of_nonneg_left (hM u hu) (hw0 u hu)
        · exact ⟨v, hv, mul_lt_mul_of_pos_left hlt hpos⟩
      rw [← 𝔈             , hw1, one_mul] at hsum_lt
      have hl_eq : l x = ∑ u ∈ V, w u * l u := by
        rw [← hwx, V.centerMass_eq_of_sum_1 id hw1, map_sum]
        refine 𝒵                rfl fun u _ => ?_
        rw [map_smul, smul_eq_mul, id_eq]
      linarith
    refine ⟨w, fun v hv => hw0 v (hS_sub hv), ?_, ?_⟩
    · rw [← hw1]
      exact 𝔁                 hS_sub (fun v hv hvS => hzero v hv hvS)
    · rw [← hwx, V.centerMass_eq_of_sum_1 id hw1,
          S.centerMass_eq_of_sum_1 id (by rw [← hw1]; exact 𝔁                 hS_sub hzero)]
      exact 𝔁                 hS_sub (fun v hv hvS => by simp [hzero v hv hvS])
  · intro hxS
    have hxP : x ∈ convexHull ℝ (V : Set (Euc d)) :=
      convexHull_mono (𝓰.mpr                 hS_sub) hxS
    have hlx : l x = M := by
      have h1 : l x ≤ M := convexHull_le_of_forall_le l M hM x hxP
      have h2 : (-l) x ≤ -M := convexHull_le_of_forall_le (-l) (-M)
        (fun v hv => by simp [(hS_def v (hS_sub hv)).mp hv]) x hxS
      simp only [neg_apply, neg_le_neg_iff] at h2
      exact le_antisymm h1 h2
    exact ⟨hxP, fun y hy => by rw [hlx]; exact convexHull_le_of_forall_le l M hM y hy⟩

/-- If `S ⊆ V` is strictly separated by `l` (`l = M` on `S`, `l < M` on `V \ S`), then
`convexHull ℝ S ∩ V = S`. -/
lemma convexHull_inter_eq_of_exposed {d : ℕ} {V S : Finset (Euc d)}
    (l : StrongDual ℝ (Euc d)) (M : ℝ)
    (_hS_sub : S ⊆ V) (hS_eq : ∀ v ∈ S, l v = M) (hS_lt : ∀ v ∈ V, v ∉ S → l v < M) :
    ∀ v ∈ V, v ∈ convexHull ℝ (S : Set (Euc d)) ↔ v ∈ S := by
  intro v hv
  constructor
  · intro hvS
    have hle : (-l) v ≤ -M := convexHull_le_of_forall_le (-l) (-M)
      (fun u hu => by simp [hS_eq u hu]) v hvS
    simp only [neg_apply, neg_le_neg_iff] at hle
    by_contra hvnot
    linarith [hS_lt v hv hvnot]
  · intro hvS
    exact subset_convexHull ℝ _ hvS

/-- The affine dimension of the convex hull of a nonempty affinely independent `Finset` is
`S.card - 1`. -/
lemma finrank_affineSpan_convexHull_of_affineIndependent {d : ℕ} (S : Finset (Euc d))
    (hne : S.Nonempty) (hind : AffineIndependent ℝ ((↑) : S → Euc d)) :
    Module.finrank ℝ (affineSpan ℝ (convexHull ℝ (S : Set (Euc d)))).direction = S.card - 1 := by
  rw [affineSpan_convexHull, direction_affineSpan]
  have hrange : (S : Set (Euc d)) = 𝓪         ((↑) : S → Euc d) := by
    ext x; simp
  rw [hrange]
  have hcard : 𝓶            S = S.card := 𝓑                S
  have hpos : 0 < S.card := hne.card_pos
  have h1 : 𝓶            S = (S.card - 1) + 1 := by omega
  exact hind.finrank_vectorSpan h1

/-- If `I : Finset (Euc d)` is affinely independent and nonempty, then any target function
`g : Euc d → ℝ` can be interpolated on `I` by an affine functional `x ↦ ψ x + b`. -/
lemma exists_affine_interp {d : ℕ} (I : Finset (Euc d)) (hne : I.Nonempty)
    (hind : AffineIndependent ℝ ((↑) : I → Euc d)) (g : Euc d → ℝ) :
    ∃ (ψ : StrongDual ℝ (Euc d)) (b : ℝ), ∀ v ∈ I, ψ v + b = g v := by
  obtain ⟨v₀, hv₀⟩ := hne
  let i₀ : I := ⟨v₀, hv₀⟩
  have hlin : LinearIndependent ℝ (fun j : {j : I // j ≠ i₀} => (j.1 : Euc d) - v₀) := by
    have h := (affineIndependent_iff_linearIndependent_vsub ℝ ((↑) : I → Euc d) i₀).mp hind
    simpa [vsub_eq_sub, i₀] using h
  let W := Submodule.span ℝ (𝓪         (fun j : {j : I // j ≠ i₀} => (j.1 : Euc d) - v₀))
  let B : Module.Basis {j : I // j ≠ i₀} ℝ W := Module.Basis.span hlin
  let fW : W →ₗ[ℝ] ℝ := B.constr ℝ (fun j => g j.1 - g v₀)
  obtain ⟨f, hf⟩ := fW.exists_extend
  refine ⟨toDual f, g v₀ - f v₀, ?_⟩
  intro v hv
  show f v + (g v₀ - f v₀) = g v
  by_cases hvv₀ : v = v₀
  · subst hvv₀; ring
  · let j : {j : I // j ≠ i₀} := ⟨⟨v, hv⟩, fun h => hvv₀ (congrArg Subtype.val h)⟩
    have hmem : v - v₀ ∈ W := Submodule.subset_span ⟨j, rfl⟩
    have hB : B j = ⟨v - v₀, hmem⟩ := Module.Basis.span_apply hlin j
    have hval : f (v - v₀) = g v - g v₀ := by
      have h1 : f (W.subtype ⟨v - v₀, hmem⟩) = fW ⟨v - v₀, hmem⟩ :=
        LinearMap.congr_fun hf ⟨v - v₀, hmem⟩
      simp only [Submodule.coe_subtype] at h1
      rw [h1, ← hB, Module.Basis.constr_basis]
    rw [map_sub] at hval
    linarith

/-- If a submodule `W` of `Euc d` is proper (`W ≠ ⊤`), there exists a nonzero continuous linear
functional vanishing on `W`. -/
lemma exists_dual_eq_zero_on_proper {d : ℕ} {W : Submodule ℝ (Euc d)} (hW : W ≠ ⊤) :
    ∃ ψ : StrongDual ℝ (Euc d), ψ ≠ 0 ∧ ∀ x ∈ W, ψ x = 0 := by
  have hnt : Nontrivial (Euc d ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hW
  obtain ⟨q, hq⟩ := exists_ne (0 : Euc d ⧸ W)
  have hli : LinearIndependent ℝ (fun _ : Unit => q) := linearIndependent_unique_iff.mpr hq
  let L := Submodule.span ℝ (𝓪         (fun _ : Unit => q))
  let BL : Module.Basis Unit ℝ L := Module.Basis.span hli
  let φL : L →ₗ[ℝ] ℝ := BL.constr ℝ (fun _ => (1 : ℝ))
  obtain ⟨φ, hφext⟩ := φL.exists_extend
  have hφq : φ q = 1 := by
    have hmem : q ∈ L := Submodule.subset_span ⟨(), rfl⟩
    have hB : BL () = ⟨q, hmem⟩ := Module.Basis.span_apply hli ()
    have h1 : φ (L.subtype ⟨q, hmem⟩) = φL ⟨q, hmem⟩ := LinearMap.congr_fun hφext ⟨q, hmem⟩
    simp only [Submodule.coe_subtype] at h1
    rw [h1, ← hB, Module.Basis.constr_basis]
  let f : Euc d →ₗ[ℝ] ℝ := φ.comp W.mkQ
  refine ⟨toDual f, ?_, ?_⟩
  · intro hzero
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W q
    have h0 : f x = 0 := by
      have := congrArg (fun g : StrongDual ℝ (Euc d) => g x) hzero
      simpa [toDual] using this
    change φ (W.mkQ x) = 0 at h0
    rw [Submodule.mkQ_apply] at h0
    linarith
  · intro x hx
    change φ (W.mkQ x) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hx, map_zero]

/-- Two linear functionals that are constant on an affinely independent set `I` of size `d` in
`Euc d` (with the second nonzero) define proportional affine functionals. -/
lemma hyperplane_functional_proportional {d : ℕ} (hd : 0 < d) (I : Finset (Euc d))
    (hcard : I.card = d) (hind : AffineIndependent ℝ ((↑) : I → Euc d))
    (l₁ l₂ : StrongDual ℝ (Euc d)) (c₁ c₂ : ℝ)
    (h₁ : ∀ v ∈ I, l₁ v = c₁) (h₂ : ∀ v ∈ I, l₂ v = c₂) (hl₂ : l₂ ≠ 0) :
    ∃ α : ℝ, ∀ x : Euc d, l₁ x - c₁ = α * (l₂ x - c₂) := by
  have hne : I.Nonempty := 𝒽.mp               (by omega)
  obtain ⟨v₀, hv₀⟩ := hne
  let W : Submodule ℝ (Euc d) := vectorSpan ℝ (I : Set (Euc d))
  have hW_dim : Module.finrank ℝ W = d - 1 := by
    have hrange : (I : Set (Euc d)) = 𝓪         ((↑) : I → Euc d) := by ext x; simp
    have h1 : 𝓶            I = (d - 1) + 1 := by rw [𝓑               , hcard]; omega
    rw [show W = vectorSpan ℝ (𝓪         ((↑) : I → Euc d)) by rw [← hrange]]
    exact hind.finrank_vectorSpan h1
  have hW_ker1 : W ≤ LinearMap.ker l₁.toLinearMap := by
    show vectorSpan ℝ (I : Set (Euc d)) ≤ _
    rw [vectorSpan_def, Submodule.span_le]
    rintro z ⟨a, ha, b, hb, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub,
      map_sub, h₁ a ha, h₁ b hb, sub_self]
  have hW_ker2 : W ≤ LinearMap.ker l₂.toLinearMap := by
    show vectorSpan ℝ (I : Set (Euc d)) ≤ _
    rw [vectorSpan_def, Submodule.span_le]
    rintro z ⟨a, ha, b, hb, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub,
      map_sub, h₂ a ha, h₂ b hb, sub_self]
  have hker2_ne : LinearMap.ker l₂.toLinearMap ≠ ⊤ := by
    intro htop
    apply hl₂
    ext x
    have hx : x ∈ LinearMap.ker l₂.toLinearMap := by rw [htop]; trivial
    simpa using hx
  have hker2_dim : Module.finrank ℝ (LinearMap.ker l₂.toLinearMap) = d - 1 := by
    have hr := LinearMap.finrank_range_add_finrank_ker l₂.toLinearMap
    have hE : Module.finrank ℝ (Euc d) = d := Module.finrank_fin_fun ℝ
    have hrange_pos : 0 < Module.finrank ℝ (LinearMap.range l₂.toLinearMap) := by
      have hne0 : LinearMap.range l₂.toLinearMap ≠ ⊥ := by
        intro hbot
        apply hl₂; ext x
        have : l₂ x ∈ LinearMap.range l₂.toLinearMap := ⟨x, rfl⟩
        rw [hbot] at this; simpa using this
      exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne0)
    have hrange_le : Module.finrank ℝ (LinearMap.range l₂.toLinearMap) ≤ 1 := by
      calc Module.finrank ℝ (LinearMap.range l₂.toLinearMap)
          ≤ Module.finrank ℝ ℝ := Submodule.finrank_le _
        _ = 1 := Module.finrank_self ℝ
    omega
  have hW_eq_ker2 : W = LinearMap.ker l₂.toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq hW_ker2 (by omega)
  have hker2_le_ker1 : LinearMap.ker l₂.toLinearMap ≤ LinearMap.ker l₁.toLinearMap := by
    rw [← hW_eq_ker2]; exact hW_ker1
  -- Pick u with l₂ u ≠ 0
  have hexu : ∃ u : Euc d, l₂ u ≠ 0 := by
    by_contra h
    push Not at h
    exact hl₂ (ContinuousLinearMap.ext h)
  obtain ⟨u, hu⟩ := hexu
  refine ⟨l₁ u / l₂ u, fun x => ?_⟩
  have hdiff : x - v₀ - ((l₂ (x - v₀)) / l₂ u) • u ∈ LinearMap.ker l₂.toLinearMap := by
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul, smul_eq_mul]
    field_simp [hu]
    ring
  have h1z : l₁ (x - v₀ - ((l₂ (x - v₀)) / l₂ u) • u) = 0 := hker2_le_ker1 hdiff
  simp only [map_sub, map_smul, smul_eq_mul, h₁ v₀ hv₀, h₂ v₀ hv₀] at h1z
  have h2eq : l₁ x - c₁ = (l₂ x - c₂) / l₂ u * l₁ u := by linarith
  rw [h2eq]; ring

/-! ## Section 2: `SimplicialPolytopeH` (simultaneous V-rep and H-rep) -/

/-- A full-dimensional simplicial convex polytope in `ℝ^d` equipped with its vertices `V`,
facet vertex sets `Facets`, supporting facet functionals `fn` / `rhs`, and an interior point `x₀`. -/
structure SimplicialPolytopeH (d : ℕ) where
  V : Finset (Euc d)
  Facets : Finset (Finset (Euc d))
  fn : Finset (Euc d) → StrongDual ℝ (Euc d)
  rhs : Finset (Euc d) → ℝ
  x₀ : Euc d
  facets_nonempty : Facets.Nonempty
  facet_sub : ∀ I ∈ Facets, I ⊆ V
  facet_card : ∀ I ∈ Facets, I.card = d
  facet_indep : ∀ I ∈ Facets, AffineIndependent ℝ ((↑) : I → Euc d)
  facet_eq : ∀ I ∈ Facets, ∀ v ∈ I, fn I v = rhs I
  facet_lt : ∀ I ∈ Facets, ∀ v ∈ V, v ∉ I → fn I v < rhs I
  hrep : convexHull ℝ (V : Set (Euc d)) = {x : Euc d | ∀ I ∈ Facets, fn I x ≤ rhs I}
  x₀_lt : ∀ I ∈ Facets, fn I x₀ < rhs I

namespace SimplicialPolytopeH

variable {d : ℕ} (P : SimplicialPolytopeH d)

def poly : Set (Euc d) := convexHull ℝ (P.V : Set (Euc d))

lemma x₀_mem : P.x₀ ∈ P.poly := by
  rw [poly, P.hrep]
  intro I hI
  exact le_of_lt (P.x₀_lt I hI)

lemma poly_nonempty : P.poly.Nonempty := ⟨P.x₀, P.x₀_mem⟩

lemma fn_le_on_V {I : Finset (Euc d)} (hI : I ∈ P.Facets) : ∀ v ∈ P.V, P.fn I v ≤ P.rhs I := by
  intro v hv
  by_cases hvI : v ∈ I
  · exact le_of_eq (P.facet_eq I hI v hvI)
  · exact le_of_lt (P.facet_lt I hI v hv hvI)

lemma affineSpan_eq_top : affineSpan ℝ P.poly = ⊤ := by
  rw [eq_top_iff]
  intro y _
  -- For small ε > 0, x₀ + ε • (y - x₀) ∈ P.poly
  let u := y - P.x₀
  have hpos : ∀ I ∈ P.Facets, 0 < P.rhs I - P.fn I P.x₀ :=
    fun I hI => sub_pos.mpr (P.x₀_lt I hI)
  -- Choose ε > 0 so that ε * |fn I u| ≤ rhs I - fn I x₀ for all I ∈ Facets
  have hex : ∃ ε : ℝ, 0 < ε ∧ ∀ I ∈ P.Facets, P.fn I (P.x₀ + ε • u) ≤ P.rhs I := by
    let B := P.Facets.image (fun I => (|P.fn I u| + 1) / (P.rhs I - P.fn I P.x₀))
    have hBne : B.Nonempty := P.facets_nonempty.image _
    let M := B.max' hBne
    have hMpos : 0 < M := by
      obtain ⟨I₀, hI₀⟩ := P.facets_nonempty
      have hmem : (|P.fn I₀ u| + 1) / (P.rhs I₀ - P.fn I₀ P.x₀) ∈ B :=
        𝒢                       _ hI₀
      have h1 : 0 < (|P.fn I₀ u| + 1) / (P.rhs I₀ - P.fn I₀ P.x₀) :=
        div_pos (by positivity) (hpos I₀ hI₀)
      exact lt_of_lt_of_le h1 (𝒶              B _ hmem)
    refine ⟨1 / M, one_div_pos.mpr hMpos, fun I hI => ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    have hle : (|P.fn I u| + 1) / (P.rhs I - P.fn I P.x₀) ≤ M :=
      𝒶              B _ (𝒢                       _ hI)
    have hsub := hpos I hI
    have hmul : |P.fn I u| + 1 ≤ M * (P.rhs I - P.fn I P.x₀) :=
      (div_le_iff₀ hsub).mp hle
    have hdiv : (1 / M) * P.fn I u ≤ P.rhs I - P.fn I P.x₀ := by
      have h1 : P.fn I u ≤ |P.fn I u| + 1 := le_trans (le_abs_self _) (by linarith)
      have h2 : P.fn I u ≤ M * (P.rhs I - P.fn I P.x₀) := le_trans h1 hmul
      rw [one_div, inv_mul_le_iff₀ hMpos]
      exact h2
    linarith
  obtain ⟨ε, hε, hmem⟩ := hex
  have hz : P.x₀ + ε • u ∈ P.poly := by
    rw [poly, P.hrep]; exact hmem
  have hx₀_span : P.x₀ ∈ affineSpan ℝ P.poly := subset_affineSpan ℝ _ P.x₀_mem
  have hz_span : P.x₀ + ε • u ∈ affineSpan ℝ P.poly := subset_affineSpan ℝ _ hz
  have hu_dir : u ∈ (affineSpan ℝ P.poly).direction := by
    have h1 : (P.x₀ + ε • u) -ᵥ P.x₀ ∈ (affineSpan ℝ P.poly).direction :=
      AffineSubspace.vsub_mem_direction hz_span hx₀_span
    have h2 : ε • u ∈ (affineSpan ℝ P.poly).direction := by simpa [vsub_eq_sub] using h1
    have h3 := (affineSpan ℝ P.poly).direction.smul_mem ε⁻¹ h2
    rwa [inv_smul_smul₀ (ne_of_gt hε)] at h3
  have hy : y = u +ᵥ P.x₀ := by simp [u, vadd_eq_add]
  rw [hy]
  exact AffineSubspace.vadd_mem_of_mem_direction hu_dir hx₀_span

lemma finrank_eq : Module.finrank ℝ (affineSpan ℝ P.poly).direction = d := by
  rw [P.affineSpan_eq_top, AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]

/-- Every nonempty subset `S` of a facet `I ∈ P.Facets` defines an exposed face `convexHull ℝ S`
of `P`, with `convexHull ℝ S ∩ P.V = S`. -/
lemma sub_facet_exposed (_hd : 0 < d) {I S : Finset (Euc d)} (hI : I ∈ P.Facets)
    (hSI : S ⊆ I) (hSne : S.Nonempty) :
    ∃ (l : StrongDual ℝ (Euc d)) (M : ℝ),
      (∀ v ∈ S, l v = M) ∧
      (∀ v ∈ P.V, v ∉ S → l v < M) ∧
      l.toExposed P.poly = convexHull ℝ (S : Set (Euc d)) := by
  have hIne : I.Nonempty := hSne.mono hSI
  classical
  obtain ⟨ψ, b, hψ⟩ := exists_affine_interp I hIne (P.facet_indep I hI)
    (fun v => if v ∈ S then (0 : ℝ) else (-1 : ℝ))
  -- Choose ε > 0 small enough that for all v ∈ V \ I, fn I v + ε * (ψ v + b) < rhs I
  have hex : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ P.V, v ∉ I →
      P.fn I v + ε * (ψ v + b) < P.rhs I := by
    let U := P.V.filter (fun v => v ∉ I)
    by_cases hU : U.Nonempty
    · let B := U.image (fun v => (|ψ v + b| + 1) / (P.rhs I - P.fn I v))
      let M := B.max' (hU.image _)
      have hMpos : 0 < M := by
        obtain ⟨v₀, hv₀⟩ := hU
        have hv₀V : v₀ ∈ P.V := (𝒜.mp                 hv₀).1
        have hv₀I : v₀ ∉ I := (𝒜.mp                 hv₀).2
        have hpos : 0 < P.rhs I - P.fn I v₀ := sub_pos.mpr (P.facet_lt I hI v₀ hv₀V hv₀I)
        exact lt_of_lt_of_le (div_pos (by positivity) hpos)
          (𝒶              B _ (𝒢                       _ hv₀))
      refine ⟨1 / (2 * M), by positivity, fun v hv hvI => ?_⟩
      have hvU : v ∈ U := 𝒜.mpr                 ⟨hv, hvI⟩
      have hpos : 0 < P.rhs I - P.fn I v := sub_pos.mpr (P.facet_lt I hI v hv hvI)
      have hle : (|ψ v + b| + 1) / (P.rhs I - P.fn I v) ≤ M :=
        𝒶              B _ (𝒢                       _ hvU)
      have hmul : |ψ v + b| + 1 ≤ M * (P.rhs I - P.fn I v) := (div_le_iff₀ hpos).mp hle
      have h1 : ψ v + b ≤ M * (P.rhs I - P.fn I v) :=
        le_trans (le_trans (le_abs_self _) (by linarith)) hmul
      have h2 : (1 / (2 * M)) * (ψ v + b) < P.rhs I - P.fn I v := by
        calc (1 / (2 * M)) * (ψ v + b)
            ≤ (1 / (2 * M)) * (M * (P.rhs I - P.fn I v)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (P.rhs I - P.fn I v) / 2 := by field_simp [ne_of_gt hMpos]
          _ < P.rhs I - P.fn I v := by linarith
      linarith
    · refine ⟨1, zero_lt_one, fun v hv hvI => False.elim (hU ⟨v, 𝒜.mpr                 ⟨hv, hvI⟩⟩)⟩
  obtain ⟨ε, hε, hlt_out⟩ := hex
  let l : StrongDual ℝ (Euc d) := P.fn I + ε • ψ
  let M : ℝ := P.rhs I - ε * b
  have hS_eq : ∀ v ∈ S, l v = M := by
    intro v hv
    have hvI : v ∈ I := hSI hv
    have h1 := hψ v hvI
    simp only [hv, ↓reduceIte] at h1
    change P.fn I v + ε * ψ v = P.rhs I - ε * b
    rw [P.facet_eq I hI v hvI]
    nlinarith
  have hS_lt : ∀ v ∈ P.V, v ∉ S → l v < M := by
    intro v hv hvS
    change P.fn I v + ε * ψ v < P.rhs I - ε * b
    by_cases hvI : v ∈ I
    · have h1 := hψ v hvI
      simp only [hvS, ↓reduceIte] at h1
      rw [P.facet_eq I hI v hvI]
      nlinarith
    · linarith [hlt_out v hv hvI]
  have hle_V : ∀ v ∈ P.V, l v ≤ M := fun v hv =>
    if h : v ∈ S then le_of_eq (hS_eq v h) else le_of_lt (hS_lt v hv h)
  refine ⟨l, M, hS_eq, hS_lt, ?_⟩
  exact toExposed_convexHull_eq l M hle_V S
    (fun v hv => ⟨hS_eq v, fun heq => by by_contra h; linarith [hS_lt v hv h]⟩)
    (hSI.trans (P.facet_sub I hI)) hSne

/-- Every nonempty proper exposed face `F` of `P` is `convexHull ℝ S` for some nonempty `S ⊆ I`
with `I ∈ P.Facets`. -/
lemma exposed_proper_sub_facet {F : Set (Euc d)} (hExp : IsExposed ℝ P.poly F)
    (hFne : F.Nonempty) (hFproper : F ≠ P.poly) :
    ∃ S : Finset (Euc d), S.Nonempty ∧ (∃ I ∈ P.Facets, S ⊆ I) ∧
      F = convexHull ℝ (S : Set (Euc d)) := by
  obtain ⟨l, rfl⟩ := hExp hFne
  have hVne : P.V.Nonempty := by
    by_contra h
    rw [𝓙                               ] at h
    have hpe : P.poly = ∅ := by simp [poly, h]
    exact hFne.ne_empty (Set.subset_eq_empty (ContinuousLinearMap.toExposed.isExposed.subset) hpe)
  -- M = max of l on V
  let M := (P.V.image l).max' (hVne.image _)
  have hM : ∀ v ∈ P.V, l v ≤ M := fun v hv =>
    𝒶              _ _ (𝒢                       _ hv)
  let S := P.V.filter (fun v => l v = M)
  have hSne : S.Nonempty := by
    have hmem : M ∈ P.V.image l := 𝓷               _ _
    obtain ⟨v, hv, hlv⟩ := 𝒞.mp                hmem
    exact ⟨v, 𝒜.mpr                 ⟨hv, hlv⟩⟩
  have hF_eq : l.toExposed P.poly = convexHull ℝ (S : Set (Euc d)) :=
    toExposed_convexHull_eq l M hM S (fun v hv => by simp [S, hv]) (𝓢                    _ _) hSne
  -- Show l x₀ < M
  have hlx₀_lt : l P.x₀ < M := by
    have hle : l P.x₀ ≤ M := convexHull_le_of_forall_le l M hM P.x₀ P.x₀_mem
    refine lt_of_le_of_ne hle ?_
    intro heq
    -- If l x₀ = M, then since x₀ is strictly interior, l must be 0, contradicting F ≠ P.poly
    have hl0 : l = 0 := by
      ext u
      -- For small ε > 0, x₀ + ε • u ∈ P.poly and x₀ - ε • u ∈ P.poly
      have hpos : ∀ I ∈ P.Facets, 0 < P.rhs I - P.fn I P.x₀ :=
        fun I hI => sub_pos.mpr (P.x₀_lt I hI)
      let B := P.Facets.image (fun I => (|P.fn I u| + 1) / (P.rhs I - P.fn I P.x₀))
      let K := B.max' (P.facets_nonempty.image _)
      have hKpos : 0 < K := by
        obtain ⟨I₀, hI₀⟩ := P.facets_nonempty
        exact lt_of_lt_of_le (div_pos (by positivity) (hpos I₀ hI₀))
          (𝒶              B _ (𝒢                       _ hI₀))
      have hmem_pm : ∀ s : ℝ, |s| ≤ 1 / K → P.x₀ + s • u ∈ P.poly := by
        intro s hs
        rw [poly, P.hrep]
        intro I hI
        rw [map_add, map_smul, smul_eq_mul]
        have hleI : (|P.fn I u| + 1) / (P.rhs I - P.fn I P.x₀) ≤ K :=
          𝒶              B _ (𝒢                       _ hI)
        have hmul : |P.fn I u| + 1 ≤ K * (P.rhs I - P.fn I P.x₀) :=
          (div_le_iff₀ (hpos I hI)).mp hleI
        have h1 : s * P.fn I u ≤ |s| * |P.fn I u| := by
          rw [← abs_mul]; exact le_abs_self _
        have h2 : |s| * |P.fn I u| ≤ (1 / K) * (K * (P.rhs I - P.fn I P.x₀)) := by
          apply mul_le_mul hs (by linarith) (abs_nonneg _) (by positivity)
        have h3 : (1 / K) * (K * (P.rhs I - P.fn I P.x₀)) = P.rhs I - P.fn I P.x₀ := by
          field_simp [ne_of_gt hKpos]
        linarith
      have hplus := convexHull_le_of_forall_le l M hM (P.x₀ + (1 / K) • u)
        (hmem_pm (1 / K) (by rw [abs_of_pos (one_div_pos.mpr hKpos)]))
      have hminus := convexHull_le_of_forall_le l M hM (P.x₀ + (-(1 / K)) • u)
        (hmem_pm (-(1 / K)) (by rw [abs_neg, abs_of_pos (one_div_pos.mpr hKpos)]))
      rw [map_add, map_smul, smul_eq_mul, heq] at hplus hminus
      have h1 : (1 / K) * l u ≤ 0 := by linarith
      have h2 : -(1 / K) * l u ≤ 0 := by linarith
      have hposK : (0 : ℝ) < 1 / K := one_div_pos.mpr hKpos
      have hlu_le : l u ≤ 0 := nonpos_of_mul_nonpos_right h1 hposK
      have hlu_ge : 0 ≤ l u := by nlinarith
      exact le_antisymm hlu_le hlu_ge
    apply hFproper
    ext x
    simp [hl0]
  -- Let y = barycenter of S
  let y : Euc d := (S.card : ℝ)⁻¹ • ∑ v ∈ S, v
  have hScard_pos : (0 : ℝ) < S.card := 𝔔.mpr            hSne.card_pos
  have hyS : y ∈ convexHull ℝ (S : Set (Euc d)) := by
    rw [𝓽                   ]
    refine ⟨fun _ => (S.card : ℝ)⁻¹, fun _ _ => by positivity, ?_, ?_⟩
    · rw [𝒾               , nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hScard_pos)]
    · rw [S.centerMass_eq_of_sum_1 id
        (by rw [𝒾               , nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hScard_pos)])]
      simp only [y, id_eq, 𝔚              ]
  have hyP : y ∈ P.poly := convexHull_mono (𝓰.mpr                 (𝓢                    _ _)) hyS
  have hly : l y = M := by
    have h1 : y ∈ l.toExposed P.poly := by rw [hF_eq]; exact hyS
    obtain ⟨v₀, hv₀⟩ := hSne
    have hv₀P : v₀ ∈ P.poly := subset_convexHull ℝ _ ((𝒜.mp                 hv₀).1)
    have hlv₀ : l v₀ = M := (𝒜.mp                 hv₀).2
    exact le_antisymm (convexHull_le_of_forall_le l M hM y hyP) (by rw [← hlv₀]; exact h1.2 v₀ hv₀P)
  -- There must exist I ∈ P.Facets with fn I y = rhs I
  have hexI : ∃ I ∈ P.Facets, P.fn I y = P.rhs I := by
    by_contra hall
    push Not at hall
    have hlt_all : ∀ I ∈ P.Facets, P.fn I y < P.rhs I := by
      intro I hI
      have hle : P.fn I y ≤ P.rhs I := by
        rw [poly, P.hrep] at hyP; exact hyP I hI
      exact lt_of_le_of_ne hle (hall I hI)
    -- Push y slightly away from x₀: y + ε • (y - x₀) ∈ P.poly for small ε > 0
    let u := y - P.x₀
    let B := P.Facets.image (fun I => (|P.fn I u| + 1) / (P.rhs I - P.fn I y))
    let K := B.max' (P.facets_nonempty.image _)
    have hKpos : 0 < K := by
      obtain ⟨I₀, hI₀⟩ := P.facets_nonempty
      exact lt_of_lt_of_le (div_pos (by positivity) (sub_pos.mpr (hlt_all I₀ hI₀)))
        (𝒶              B _ (𝒢                       _ hI₀))
    have hzP : y + (1 / K) • u ∈ P.poly := by
      rw [poly, P.hrep]
      intro I hI
      have hsmul : P.fn I ((1 / K) • u) = (1 / K) * P.fn I u := by rw [map_smul, smul_eq_mul]
      rw [map_add, hsmul]
      have hposI : 0 < P.rhs I - P.fn I y := sub_pos.mpr (hlt_all I hI)
      have hleI : (|P.fn I u| + 1) / (P.rhs I - P.fn I y) ≤ K :=
        𝒶              B _ (𝒢                       _ hI)
      have hmul : |P.fn I u| + 1 ≤ K * (P.rhs I - P.fn I y) := (div_le_iff₀ hposI).mp hleI
      have h1 : P.fn I u ≤ K * (P.rhs I - P.fn I y) :=
        le_trans (le_trans (le_abs_self _) (by linarith)) hmul
      have h2 : (1 / K) * P.fn I u ≤ P.rhs I - P.fn I y := by
        rw [one_div, inv_mul_le_iff₀ hKpos]; exact h1
      linarith
    have hlz_le : l (y + (1 / K) • u) ≤ M := convexHull_le_of_forall_le l M hM _ hzP
    have hlsmul : l ((1 / K) • u) = (1 / K) * l u := by rw [map_smul, smul_eq_mul]
    rw [map_add, hlsmul, hly] at hlz_le
    have hlu : l u = M - l P.x₀ := by simp [u, map_sub, hly]
    rw [hlu] at hlz_le
    have hposK : (0 : ℝ) < 1 / K := one_div_pos.mpr hKpos
    have hposdiff : 0 < M - l P.x₀ := sub_pos.mpr hlx₀_lt
    nlinarith
  obtain ⟨I, hI, hIy⟩ := hexI
  -- Since y is the barycenter of S and fn I v ≤ rhs I on S, every v ∈ S has fn I v = rhs I, so S ⊆ I
  have hSI : S ⊆ I := by
    intro v hv
    by_contra hvI
    have hvV : v ∈ P.V := (𝒜.mp                 hv).1
    have hlt : P.fn I v < P.rhs I := P.facet_lt I hI v hvV hvI
    have hsum_lt : ∑ u ∈ S, P.fn I u < ∑ _u ∈ S, P.rhs I := by
      apply 𝓮                
      · intro u hu; exact P.fn_le_on_V hI u (𝒜.mp                 hu).1
      · exact ⟨v, hv, hlt⟩
    have hcent : P.fn I y = (S.card : ℝ)⁻¹ * ∑ u ∈ S, P.fn I u := by
      simp only [y, map_smul, map_sum, smul_eq_mul]
    rw [𝒾               , nsmul_eq_mul] at hsum_lt
    have : P.fn I y < P.rhs I := by
      rw [hcent]
      calc (S.card : ℝ)⁻¹ * ∑ u ∈ S, P.fn I u
          < (S.card : ℝ)⁻¹ * ((S.card : ℝ) * P.rhs I) :=
            mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hScard_pos)
        _ = P.rhs I := by field_simp [ne_of_gt hScard_pos]
    linarith
  exact ⟨S, hSne, ⟨I, hI, hSI⟩, hF_eq⟩

lemma isSimplicialPolytope : IsSimplicialPolytope d P.poly := by
  refine ⟨⟨P.V, rfl⟩, P.poly_nonempty, P.finrank_eq, ?_⟩
  intro F hExp hFproper
  by_cases hFne : F.Nonempty
  · obtain ⟨S, _, ⟨I, hI, hSI⟩, rfl⟩ := P.exposed_proper_sub_facet hExp hFne hFproper
    have hind : AffineIndependent ℝ ((↑) : S → Euc d) :=
      (P.facet_indep I hI).comp_embedding
        ⟨fun x : S => (⟨x.1, hSI x.2⟩ : I),
          fun a b h => Subtype.ext (congrArg (fun z : I => (z : Euc d)) h)⟩
    exact ⟨S, hind, rfl⟩
  · rw [𝔊                            ] at hFne
    subst hFne
    refine ⟨∅, ?_, by simp⟩
    exact affineIndependent_of_subsingleton ℝ _

/-- The `Finset` of `s`-element subsets of `V` contained in at least one facet of `P`. -/
noncomputable def subFaces (s : ℕ) : Finset (Finset (Euc d)) :=
  (P.V.powersetCard s).filter (fun S => ∃ I ∈ P.Facets, S ⊆ I)

/-- For every `k < d`, `P` has face count `(P.subFaces (k + 1)).card` in dimension `k`. -/
lemma hasFaceCount (hd : 0 < d) {k : ℕ} (hk : k < d) :
    HasFaceCount P.poly k (P.subFaces (k + 1)).card := by
  classical
  let imgFn : Finset (Euc d) → Set (Euc d) := fun S => convexHull ℝ (S : Set (Euc d))
  refine ⟨(P.subFaces (k + 1)).image imgFn, ?_, ?_⟩
  · ext F
    simp only [𝕡               , Set.mem_image, 𝓉             , subFaces, 𝒜                ,
      𝒷                      , kFaces, Set.mem_ofPred_eq, imgFn]
    constructor
    · rintro ⟨S, ⟨⟨_, hScard⟩, ⟨I, hI, hSI⟩⟩, rfl⟩
      have hSne : S.Nonempty := 𝒽.mp               (by omega)
      obtain ⟨l, M, _, _, hExp⟩ := P.sub_facet_exposed hd hI hSI hSne
      have hind : AffineIndependent ℝ ((↑) : S → Euc d) :=
        (P.facet_indep I hI).comp_embedding
          ⟨fun x : S => (⟨x.1, hSI x.2⟩ : I),
            fun a b h => Subtype.ext (congrArg (fun z : I => (z : Euc d)) h)⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [← hExp]; exact ContinuousLinearMap.toExposed.isExposed
      · obtain ⟨v, hv⟩ := hSne; exact ⟨v, subset_convexHull ℝ _ hv⟩
      · rw [finrank_affineSpan_convexHull_of_affineIndependent S hSne hind, hScard]; omega
    · rintro ⟨hExp, hFne, hFdim⟩
      have hFproper : F ≠ P.poly := by
        intro heq; rw [heq, P.finrank_eq] at hFdim; omega
      obtain ⟨S, hSne, ⟨I, hI, hSI⟩, rfl⟩ := P.exposed_proper_sub_facet hExp hFne hFproper
      have hind : AffineIndependent ℝ ((↑) : S → Euc d) :=
        (P.facet_indep I hI).comp_embedding
          ⟨fun x : S => (⟨x.1, hSI x.2⟩ : I),
            fun a b h => Subtype.ext (congrArg (fun z : I => (z : Euc d)) h)⟩
      have hdim := finrank_affineSpan_convexHull_of_affineIndependent S hSne hind
      have hScard : S.card = k + 1 := by
        have hpos := hSne.card_pos; omega
      exact ⟨S, ⟨⟨hSI.trans (P.facet_sub I hI), hScard⟩, ⟨I, hI, hSI⟩⟩, rfl⟩
  · apply 𝓁                         
    intro S₁ hS₁ S₂ hS₂ heq
    simp only [𝓉             , subFaces, 𝒜                , 𝒷                      ] at hS₁ hS₂
    obtain ⟨⟨hS₁V, hS₁c⟩, ⟨I₁, hI₁, hS₁I⟩⟩ := hS₁
    obtain ⟨⟨hS₂V, hS₂c⟩, ⟨I₂, hI₂, hS₂I⟩⟩ := hS₂
    obtain ⟨l₁, M₁, h1eq, h1lt, _⟩ :=
      P.sub_facet_exposed hd hI₁ hS₁I (𝒽.mp               (by omega))
    obtain ⟨l₂, M₂, h2eq, h2lt, _⟩ :=
      P.sub_facet_exposed hd hI₂ hS₂I (𝒽.mp               (by omega))
    ext v
    constructor
    · intro hv1
      have hvV : v ∈ P.V := hS₁V hv1
      have hv_hull : v ∈ convexHull ℝ (S₂ : Set (Euc d)) := by
        change v ∈ imgFn S₂; rw [← heq]; exact subset_convexHull ℝ _ hv1
      exact (convexHull_inter_eq_of_exposed l₂ M₂ hS₂V h2eq h2lt v hvV).mp hv_hull
    · intro hv2
      have hvV : v ∈ P.V := hS₂V hv2
      have hv_hull : v ∈ convexHull ℝ (S₁ : Set (Euc d)) := by
        change v ∈ imgFn S₁; rw [heq]; exact subset_convexHull ℝ _ hv2
      exact (convexHull_inter_eq_of_exposed l₁ M₁ hS₁V h1eq h1lt v hvV).mp hv_hull

end SimplicialPolytopeH

/-! ## Section 3: One-step stacking on a facet and `m`-fold iteration -/

/-- An affine functional `x ↦ l x + c` that vanishes on a set whose affine span is `⊤` vanishes
everywhere. -/
lemma affine_eq_zero_of_span_top {d : ℕ} {S : Set (Euc d)} (hspan : affineSpan ℝ S = ⊤)
    (l : StrongDual ℝ (Euc d)) (c : ℝ) (hS : ∀ x ∈ S, l x + c = 0) :
    ∀ x : Euc d, l x + c = 0 := by
  have hSne : S.Nonempty := by
    by_contra h
    rw [𝔊                            ] at h
    subst h
    simp at hspan
  obtain ⟨x₀, hx₀⟩ := hSne
  have hW : vectorSpan ℝ S = ⊤ := by
    rw [← direction_affineSpan, hspan, AffineSubspace.direction_top]
  have hker : ∀ z ∈ vectorSpan ℝ S, l z = 0 := by
    intro z hz
    have hle : vectorSpan ℝ S ≤ LinearMap.ker l.toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro w ⟨a, ha, b, hb, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub,
        map_sub]
      linarith [hS a ha, hS b hb]
    exact hle hz
  intro x
  have hx : l (x - x₀) = 0 := hker (x - x₀) (by rw [hW]; trivial)
  rw [map_sub] at hx
  linarith [hS x₀ hx₀]

/-- Extending an affinely independent set `F` by a point `z` strictly off a hyperplane containing
`F` preserves affine independence. -/
lemma affineIndependent_insert_of_hyperplane {d : ℕ} {F : Finset (Euc d)}
    (hind : AffineIndependent ℝ ((↑) : F → Euc d))
    (l : StrongDual ℝ (Euc d)) (c : ℝ) (hF : ∀ v ∈ F, l v = c)
    (z : Euc d) (hz : l z ≠ c) :
    AffineIndependent ℝ (Subtype.val : ↥(insert z F) → Euc d) := by
  have hzF : z ∉ F := fun h => hz (hF z h)
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_comb i
  have hcomb : ∑ x : ↥(insert z F), w x • (x.1 : Euc d) = 0 := by
    rw [← 𝒥.weightedVSub_eq_linear_combination           hw_sum]
    exact hw_comb
  let iz : ↥(insert z F) := ⟨z, 𝒪                      z F⟩
  let emb : F ↪ ↥(insert z F) :=
    ⟨fun v => ⟨v.1, 𝒬                        v.2⟩,
     fun _ _ h => Subtype.ext (congrArg (fun u : ↥(insert z F) => (u : Euc d)) h)⟩
  have hiz_not : iz ∉ 𝒥.map           emb := by
    simp only [𝓈             , 𝒦              , true_and, not_exists]
    intro v heq
    have hval : (v : Euc d) = z := congrArg Subtype.val heq
    exact hzF (hval ▸ v.2)
  have huniv : (𝒥           : Finset ↥(insert z F)) = insert iz (𝒥.map           emb) := by
    ext ⟨x, hx⟩
    simp only [𝒦              , 𝒱                , 𝓈             , true_and, true_iff]
    rcases 𝒱.mp                 hx with rfl | hxF
    · left; rfl
    · right; exact ⟨⟨x, hxF⟩, rfl⟩
  have hsum_split : w iz + ∑ v : F, w (emb v) = 0 := by
    rw [← hw_sum, huniv, 𝓎                 hiz_not, 𝔟             ]
  have hcomb_split : w iz • z + ∑ v : F, w (emb v) • (v.1 : Euc d) = 0 := by
    rw [← hcomb, huniv, 𝓎                 hiz_not, 𝔟             ]
    rfl
  have hl_app : l (w iz • z + ∑ v : F, w (emb v) • (v.1 : Euc d)) = 0 := by
    rw [hcomb_split, map_zero]
  rw [map_add, map_smul, smul_eq_mul, map_sum] at hl_app
  have hl_F : ∑ v : F, l (w (emb v) • (v.1 : Euc d)) = (∑ v : F, w (emb v)) * c := by
    rw [𝔈             ]
    refine 𝒵                rfl fun v _ => ?_
    rw [map_smul, smul_eq_mul, hF v.1 v.2]
  rw [hl_F] at hl_app
  have hwz : w iz = 0 := by
    have hsum_eq : ∑ v : F, w (emb v) = -w iz := by linarith
    rw [hsum_eq] at hl_app
    have hprod : w iz * (l z - c) = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hz)
  by_cases hiz : i = iz
  · rw [hiz]; exact hwz
  · have hiF : i.1 ∈ F := by
      rcases 𝒱.mp                 i.2 with h | h
      · exact False.elim (hiz (Subtype.ext h))
      · exact h
    let wF : F → ℝ := fun v => w (emb v)
    have hwF_sum : ∑ v : F, wF v = 0 := by
      show ∑ v : F, w (emb v) = 0; linarith
    have hwF_comb : 𝒥.weightedVSub           ((↑) : F → Euc d) wF = 0 := by
      rw [𝒥.weightedVSub_eq_linear_combination           hwF_sum]
      simpa [wF, hwz] using hcomb_split
    rw [affineIndependent_iff_of_fintype] at hind
    exact hind wF hwF_sum hwF_comb ⟨i.1, hiF⟩

set_option maxHeartbeats 800000 in
/-- One-step stacking on a facet of a `SimplicialPolytopeH d` (`2 ≤ d`). -/
lemma stack_step {d : ℕ} (hd : 2 ≤ d) (P : SimplicialPolytopeH d) :
    ∃ P' : SimplicialPolytopeH d,
      (∀ k : ℕ, k < d - 1 →
        (P'.subFaces (k + 1)).card = (P.subFaces (k + 1)).card + 𝓺          d k) ∧
      (P'.subFaces d).card = (P.subFaces d).card + (d - 1) := by
  classical
  obtain ⟨F₀, hF₀⟩ := P.facets_nonempty
  have hF₀_card : F₀.card = d := P.facet_card F₀ hF₀
  have hF₀_ne : F₀.Nonempty := 𝒽.mp               (by omega)
  have hF₀_sub : F₀ ⊆ P.V := P.facet_sub F₀ hF₀
  have hF₀_ind : AffineIndependent ℝ ((↑) : F₀ → Euc d) := P.facet_indep F₀ hF₀
  have hd_pos : (0 : ℝ) < d := 𝔔.mpr            (by omega)
  -- Barycenter b₀ of F₀
  let b₀ : Euc d := (d : ℝ)⁻¹ • ∑ v ∈ F₀, v
  have hb₀_F₀ : P.fn F₀ b₀ = P.rhs F₀ := by
    simp only [b₀, map_smul, map_sum, smul_eq_mul]
    rw [𝒵                rfl (fun v hv => P.facet_eq F₀ hF₀ v hv)]
    rw [𝒾               , hF₀_card, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hd_pos),
      one_mul]
  have hb₀_other : ∀ I ∈ P.Facets, I ≠ F₀ → P.fn I b₀ < P.rhs I := by
    intro I hI hne
    have hex : ∃ v ∈ F₀, v ∉ I := by
      by_contra hall
      push Not at hall
      have hsub : F₀ ⊆ I := hall
      have heq : F₀ = I := 𝔄                              hsub (by rw [P.facet_card I hI, hF₀_card])
      exact hne heq.symm
    obtain ⟨v₀, hv₀F, hv₀I⟩ := hex
    have hsum_lt : ∑ v ∈ F₀, P.fn I v < ∑ _v ∈ F₀, P.rhs I := by
      apply 𝓮                
      · intro v hv; exact P.fn_le_on_V hI v (hF₀_sub hv)
      · exact ⟨v₀, hv₀F, P.facet_lt I hI v₀ (hF₀_sub hv₀F) hv₀I⟩
    rw [𝒾               , hF₀_card, nsmul_eq_mul] at hsum_lt
    simp only [b₀, map_smul, map_sum, smul_eq_mul]
    calc (d : ℝ)⁻¹ * ∑ v ∈ F₀, P.fn I v
        < (d : ℝ)⁻¹ * ((d : ℝ) * P.rhs I) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hd_pos)
      _ = P.rhs I := by field_simp [ne_of_gt hd_pos]
  -- S₀ = insert P.x₀ F₀ is an affine basis of Euc d
  let S₀ : Finset (Euc d) := insert P.x₀ F₀
  have hx₀F₀ : P.x₀ ∉ F₀ := fun h => ne_of_lt (P.x₀_lt F₀ hF₀) (P.facet_eq F₀ hF₀ P.x₀ h)
  have hS₀_card : S₀.card = d + 1 := by
    rw [𝒿                            hx₀F₀, hF₀_card]
  have hS₀_ind : AffineIndependent ℝ ((↑) : S₀ → Euc d) :=
    affineIndependent_insert_of_hyperplane hF₀_ind (P.fn F₀) (P.rhs F₀)
      (P.facet_eq F₀ hF₀) P.x₀ (ne_of_lt (P.x₀_lt F₀ hF₀))
  have hS₀_span : affineSpan ℝ (S₀ : Set (Euc d)) = ⊤ := by
    have hdir : (affineSpan ℝ (S₀ : Set (Euc d))).direction = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [direction_affineSpan]
      have hrange : (S₀ : Set (Euc d)) = 𝓪         ((↑) : S₀ → Euc d) := by ext x; simp
      rw [hrange, hS₀_ind.finrank_vectorSpan (by rw [𝓑               , hS₀_card]),
        Module.finrank_fin_fun]
    rw [eq_top_iff]
    intro y _
    have hy : y - P.x₀ ∈ (affineSpan ℝ (S₀ : Set (Euc d))).direction := by rw [hdir]; trivial
    have h1 := AffineSubspace.vadd_mem_of_mem_direction hy
      (subset_affineSpan ℝ _ (𝒪                      P.x₀ F₀))
    simpa [vadd_eq_add] using h1
  -- Barycentric coordinate functionals μ u (x) = μ_lin u x + μ_const u for u ∈ S₀
  have hμ_ex : ∀ u : Euc d, ∃ (l : StrongDual ℝ (Euc d)) (c : ℝ),
      ∀ v ∈ S₀, l v + c = if v = u then 1 else 0 := by
    intro u
    exact exists_affine_interp S₀ ⟨P.x₀, 𝒪                      _ _⟩ hS₀_ind
      (fun v => if v = u then 1 else 0)
  let μ_lin : Euc d → StrongDual ℝ (Euc d) := fun u => (hμ_ex u).choose
  let μ_const : Euc d → ℝ := fun u => (hμ_ex u).choose_spec.choose
  have hμ_spec : ∀ u, ∀ v ∈ S₀, μ_lin u v + μ_const u = if v = u then 1 else 0 :=
    fun u => (hμ_ex u).choose_spec.choose_spec
  let μ : Euc d → Euc d → ℝ := fun u x => μ_lin u x + μ_const u
  -- Identity 1: ∑ u ∈ S₀, μ u x = 1 for all x
  have hμ_sum1 : ∀ x : Euc d, ∑ u ∈ S₀, μ u x = 1 := by
    let L : StrongDual ℝ (Euc d) := ∑ u ∈ S₀, μ_lin u
    let C : ℝ := (∑ u ∈ S₀, μ_const u) - 1
    have hL_app : ∀ x, L x = ∑ u ∈ S₀, μ_lin u x := fun x => by
      simp [L]
    have h0 := affine_eq_zero_of_span_top hS₀_span L C (by
      intro v hv
      have hv' : v ∈ S₀ := 𝓉.mp              hv
      rw [hL_app v]
      have h1 : ∑ u ∈ S₀, (μ_lin u v + μ_const u) = 1 := by
        rw [𝒵                rfl (fun u _ => hμ_spec u v hv')]
        simp [hv']
      rw [𝒸                     ] at h1
      linarith)
    intro x
    have hx := h0 x
    rw [hL_app x] at hx
    simp only [μ, 𝒸                     ]
    linarith
  -- Identity 2: ∑ u ∈ S₀, (μ u x) • u = x for all x
  have hμ_repro : ∀ x : Euc d, ∑ u ∈ S₀, (μ u x) • u = x := by
    intro x
    ext i
    let proj_i : StrongDual ℝ (Euc d) := ContinuousLinearMap.proj i
    let L : StrongDual ℝ (Euc d) := (∑ u ∈ S₀, (u i) • μ_lin u) - proj_i
    let C : ℝ := ∑ u ∈ S₀, (u i) * μ_const u
    have hL_app : ∀ z, L z = (∑ u ∈ S₀, u i * μ_lin u z) - z i := fun z => by
      simp [L, proj_i]
    have h0 := affine_eq_zero_of_span_top hS₀_span L C (by
      intro v hv
      have hv' : v ∈ S₀ := 𝓉.mp              hv
      rw [hL_app v]
      have h1 : ∑ u ∈ S₀, u i * (μ_lin u v + μ_const u) = v i := by
        rw [𝒵                rfl (fun u _ => by rw [hμ_spec u v hv'])]
        simp [hv']
      simp only [mul_add, 𝒸                     ] at h1
      linarith)
    have hx := h0 x
    rw [hL_app x] at hx
    simp only [𝓛               , Pi.smul_apply, smul_eq_mul, μ]
    have hsum : ∑ u ∈ S₀, (μ_lin u x + μ_const u) * u i =
        (∑ u ∈ S₀, u i * μ_lin u x) + (∑ u ∈ S₀, u i * μ_const u) := by
      rw [← 𝒸                     ]
      refine 𝒵                rfl fun u _ => by ring
    linarith
  -- Identity 3: μ P.x₀ x = (P.rhs F₀ - P.fn F₀ x) / (P.rhs F₀ - P.fn F₀ P.x₀)
  have hD_pos : 0 < P.rhs F₀ - P.fn F₀ P.x₀ := sub_pos.mpr (P.x₀_lt F₀ hF₀)
  have hμ_x₀ : ∀ x : Euc d, μ P.x₀ x = (P.rhs F₀ - P.fn F₀ x) / (P.rhs F₀ - P.fn F₀ P.x₀) := by
    let D := P.rhs F₀ - P.fn F₀ P.x₀
    let L : StrongDual ℝ (Euc d) := μ_lin P.x₀ + D⁻¹ • P.fn F₀
    let C : ℝ := μ_const P.x₀ - D⁻¹ * P.rhs F₀
    have h0 := affine_eq_zero_of_span_top hS₀_span L C (by
      intro v hv
      change (μ_lin P.x₀ v + D⁻¹ * P.fn F₀ v) + (μ_const P.x₀ - D⁻¹ * P.rhs F₀) = 0
      have h1 := hμ_spec P.x₀ v hv
      rcases 𝒱.mp                 hv with rfl | hvF
      · simp only [↓reduceIte] at h1
        have hDne : D ≠ 0 := ne_of_gt hD_pos
        have h2 : D⁻¹ * P.fn F₀ P.x₀ - D⁻¹ * P.rhs F₀ = -1 := by
          have : P.fn F₀ P.x₀ - P.rhs F₀ = -D := by simp [D]
          calc D⁻¹ * P.fn F₀ P.x₀ - D⁻¹ * P.rhs F₀
              = D⁻¹ * (P.fn F₀ P.x₀ - P.rhs F₀) := by ring
            _ = D⁻¹ * (-D) := by rw [this]
            _ = -(D⁻¹ * D) := by ring
            _ = -1 := by rw [inv_mul_cancel₀ hDne]
        linarith
      · have hvne : v ≠ P.x₀ := fun h => hx₀F₀ (h ▸ hvF)
        simp only [hvne, ↓reduceIte] at h1
        rw [P.facet_eq F₀ hF₀ v hvF]
        linarith)
    intro x
    have hx := h0 x
    change (μ_lin P.x₀ x + D⁻¹ * P.fn F₀ x) + (μ_const P.x₀ - D⁻¹ * P.rhs F₀) = 0 at hx
    simp only [μ, div_eq_inv_mul]
    have h1 : μ_lin P.x₀ x + μ_const P.x₀ = D⁻¹ * (P.rhs F₀ - P.fn F₀ x) := by linarith
    exact h1
  -- Choose ε > 0 satisfying both strict inequality conditions
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧
      (∀ I ∈ P.Facets, I ≠ F₀ → P.fn I (b₀ + ε • (b₀ - P.x₀)) < P.rhs I) ∧
      (∀ u ∈ F₀, ∀ v ∈ P.V, v ∉ F₀ → 0 < ε * μ u v + ((1 + ε) / d) * μ P.x₀ v) := by
    -- Bound 1 from facets ≠ F₀
    have hε1 : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
        ∀ I ∈ P.Facets, I ≠ F₀ → P.fn I (b₀ + ε • (b₀ - P.x₀)) < P.rhs I := by
      let U := P.Facets.erase F₀
      by_cases hU : U.Nonempty
      · let B := U.image (fun I => (|P.fn I (b₀ - P.x₀)| + 1) / (P.rhs I - P.fn I b₀))
        let K := B.max' (hU.image _)
        have hKpos : 0 < K := by
          obtain ⟨I₀, hI₀⟩ := hU
          have hI₀' := 𝒩.mp                hI₀
          exact lt_of_lt_of_le (div_pos (by positivity) (sub_pos.mpr (hb₀_other I₀ hI₀'.2 hI₀'.1)))
            (𝒶              B _ (𝒢                       _ hI₀))
        refine ⟨1 / (2 * K), by positivity, fun ε hε hεle I hI hIne => ?_⟩
        have hIU : I ∈ U := 𝒩.mpr                ⟨hIne, hI⟩
        have hposI : 0 < P.rhs I - P.fn I b₀ := sub_pos.mpr (hb₀_other I hI hIne)
        have hleI : (|P.fn I (b₀ - P.x₀)| + 1) / (P.rhs I - P.fn I b₀) ≤ K :=
          𝒶              B _ (𝒢                       _ hIU)
        have hmul : |P.fn I (b₀ - P.x₀)| + 1 ≤ K * (P.rhs I - P.fn I b₀) :=
          (div_le_iff₀ hposI).mp hleI
        have hsmul : P.fn I (b₀ + ε • (b₀ - P.x₀)) = P.fn I b₀ + ε * P.fn I (b₀ - P.x₀) := by
          rw [map_add]; congr 1; rw [map_smul, smul_eq_mul]
        rw [hsmul]
        have h1 : P.fn I (b₀ - P.x₀) ≤ K * (P.rhs I - P.fn I b₀) :=
          le_trans (le_trans (le_abs_self _) (by linarith)) hmul
        have h2 : ε * P.fn I (b₀ - P.x₀) < P.rhs I - P.fn I b₀ := by
          by_cases hsign : 0 ≤ P.fn I (b₀ - P.x₀)
          · calc ε * P.fn I (b₀ - P.x₀)
                ≤ (1 / (2 * K)) * (K * (P.rhs I - P.fn I b₀)) :=
                  mul_le_mul hεle h1 hsign (by positivity)
              _ = (P.rhs I - P.fn I b₀) / 2 := by field_simp [ne_of_gt hKpos]
              _ < P.rhs I - P.fn I b₀ := by linarith
          · push Not at hsign
            nlinarith
        linarith
      · refine ⟨1, zero_lt_one, fun _ _ _ I hI hIne =>
          False.elim (hU ⟨I, 𝒩.mpr                ⟨hIne, hI⟩⟩)⟩
    -- Bound 2 from pairs (u, v) ∈ F₀ × (P.V \ F₀)
    have hε2 : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₂ →
        ∀ u ∈ F₀, ∀ v ∈ P.V, v ∉ F₀ → 0 < ε * μ u v + ((1 + ε) / d) * μ P.x₀ v := by
      let W := F₀ ×ˢ (P.V.filter (fun v => v ∉ F₀))
      by_cases hW : W.Nonempty
      · let B := W.image (fun p => (|μ p.1 p.2| + 1) / (μ P.x₀ p.2 / d))
        let K := B.max' (hW.image _)
        have hμpos : ∀ p ∈ W, 0 < μ P.x₀ p.2 / d := by
          intro p hp
          have hp2 := 𝒜.mp                 (𝓿.mp                  hp).2
          rw [hμ_x₀]
          exact div_pos (div_pos (sub_pos.mpr (P.facet_lt F₀ hF₀ p.2 hp2.1 hp2.2)) hD_pos) hd_pos
        have hKpos : 0 < K := by
          obtain ⟨p₀, hp₀⟩ := hW
          exact lt_of_lt_of_le (div_pos (by positivity) (hμpos p₀ hp₀))
            (𝒶              B _ (𝒢                       _ hp₀))
        refine ⟨1 / (2 * K), by positivity, fun ε hε hεle u hu v hv hvF => ?_⟩
        have hpW : (u, v) ∈ W := 𝓿.mpr                  ⟨hu, 𝒜.mpr                 ⟨hv, hvF⟩⟩
        have hposp : 0 < μ P.x₀ v / d := hμpos (u, v) hpW
        have hlep : (|μ u v| + 1) / (μ P.x₀ v / d) ≤ K :=
          𝒶              B _ (𝒢                       _ hpW)
        have hmul : |μ u v| + 1 ≤ K * (μ P.x₀ v / d) := (div_le_iff₀ hposp).mp hlep
        have h1 : -μ u v ≤ K * (μ P.x₀ v / d) :=
          le_trans (le_trans (neg_le_abs _) (by linarith)) hmul
        have h2 : ε * (-μ u v) < μ P.x₀ v / d := by
          by_cases hsign : 0 ≤ -μ u v
          · calc ε * (-μ u v)
                ≤ (1 / (2 * K)) * (K * (μ P.x₀ v / d)) :=
                  mul_le_mul hεle h1 hsign (by positivity)
              _ = (μ P.x₀ v / d) / 2 := by field_simp [ne_of_gt hKpos]
              _ < μ P.x₀ v / d := by linarith
          · push Not at hsign
            nlinarith
        have h3 : μ P.x₀ v / d < ((1 + ε) / d) * μ P.x₀ v := by
          have hμv_pos : 0 < μ P.x₀ v := by
            rw [hμ_x₀]; exact div_pos (sub_pos.mpr (P.facet_lt F₀ hF₀ v hv hvF)) hD_pos
          have : (1 : ℝ) / d < (1 + ε) / d := div_lt_div_of_pos_right (by linarith) hd_pos
          calc μ P.x₀ v / d = (1 / d) * μ P.x₀ v := by ring
            _ < ((1 + ε) / d) * μ P.x₀ v := mul_lt_mul_of_pos_right this hμv_pos
        linarith
      · refine ⟨1, zero_lt_one, fun _ _ _ u hu v hv hvF =>
          False.elim (hW ⟨(u, v), 𝓿.mpr                  ⟨hu, 𝒜.mpr                 ⟨hv, hvF⟩⟩⟩)⟩
    obtain ⟨ε₁, hε₁, h1⟩ := hε1
    obtain ⟨ε₂, hε₂, h2⟩ := hε2
    exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
      h1 _ (lt_min hε₁ hε₂) (min_le_left _ _),
      h2 _ (lt_min hε₁ hε₂) (min_le_right _ _)⟩
  obtain ⟨ε, hε, hw_other, hΛ_pos_out⟩ := hε_ex
  -- Define new vertex w and new facets G u
  let w : Euc d := b₀ + ε • (b₀ - P.x₀)
  have hw_F₀ : P.rhs F₀ < P.fn F₀ w := by
    have h1 : P.fn F₀ w = P.rhs F₀ + ε * (P.rhs F₀ - P.fn F₀ P.x₀) := by
      simp only [w, map_add, map_smul, map_sub, smul_eq_mul, hb₀_F₀]
    rw [h1]; nlinarith
  have hw_not_V : w ∉ P.V := fun hv => not_lt_of_ge (P.fn_le_on_V hF₀ w hv) hw_F₀
  have hw_not_F₀ : w ∉ F₀ := fun hv => hw_not_V (hF₀_sub hv)
  -- Barycentric coordinates of w in S₀
  have hμ_x₀_w : μ P.x₀ w = -ε := by
    rw [hμ_x₀]
    have h1 : P.fn F₀ w = P.rhs F₀ + ε * (P.rhs F₀ - P.fn F₀ P.x₀) := by
      simp only [w, map_add, map_smul, map_sub, smul_eq_mul, hb₀_F₀]
    rw [h1]
    have hDne : P.rhs F₀ - P.fn F₀ P.x₀ ≠ 0 := ne_of_gt hD_pos
    field_simp [hDne]
    ring
  have hμ_u_w : ∀ u ∈ F₀, μ u w = (1 + ε) / d := by
    intro u hu
    -- Note w = (-ε) • x₀ + ∑ v ∈ F₀, ((1+ε)/d) • v
    have hw_exp : w = (-ε) • P.x₀ + ∑ v ∈ F₀, ((1 + ε) / d) • v := by
      ext i
      simp only [w, b₀, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, 𝓛               , smul_eq_mul]
      rw [← 𝔡             ]
      ring
    -- Apply μ u (affine map with sum of weights 1!)
    have hsumw : (-ε) + ∑ _v ∈ F₀, ((1 + ε) / d : ℝ) = 1 := by
      rw [𝒾               , hF₀_card, nsmul_eq_mul]
      field_simp [ne_of_gt hd_pos]; ring
    have hlin_w : μ_lin u w = (-ε) * μ_lin u P.x₀ + ∑ v ∈ F₀, ((1 + ε) / d) * μ_lin u v := by
      conv_lhs => rw [hw_exp]
      rw [map_add, map_smul, smul_eq_mul, map_sum]
      congr 1
      refine 𝒵                rfl fun v _ => by rw [map_smul, smul_eq_mul]
    have hfull : μ u w = (-ε) * μ u P.x₀ + ∑ v ∈ F₀, ((1 + ε) / d) * μ u v := by
      simp only [μ, hlin_w]
      have hconst : μ_const u = (-ε) * μ_const u + ∑ _v ∈ F₀, ((1 + ε) / d) * μ_const u := by
        rw [← 𝔈             , ← add_mul, hsumw, one_mul]
      conv_lhs => rw [hconst]
      simp only [mul_add, 𝒸                     ]
      ring
    rw [hfull]
    have h0x : μ u P.x₀ = 0 := by
      have h := hμ_spec u P.x₀ (𝒪                      _ _)
      have hne : P.x₀ ≠ u := fun heq => hx₀F₀ (heq ▸ hu)
      simp only [hne, ↓reduceIte] at h
      exact h
    rw [h0x, mul_zero, zero_add]
    have hsum_u : ∑ v ∈ F₀, ((1 + ε) / d) * μ u v = (1 + ε) / d := by
      have hcongr : ∀ v ∈ F₀, ((1 + ε) / d) * μ u v = if v = u then (1 + ε) / d else 0 := by
        intro v hv
        have h := hμ_spec u v (𝒬                        hv)
        change μ u v = if v = u then 1 else 0 at h
        rw [h]; split_ifs <;> ring
      rw [𝒵                rfl hcongr, 𝕌                  F₀ u]
      simp [hu]
    exact hsum_u
  -- Define new facet functionals for G u = insert w (F₀.erase u)
  let G : Euc d → Finset (Euc d) := fun u => insert w (F₀.erase u)
  let c_coeff : ℝ := (1 + ε) / (ε * d)
  let Λ : Euc d → Euc d → ℝ := fun u x => μ u x + c_coeff * μ P.x₀ x
  let Λw : Euc d → ℝ := fun x => -(1 / ε) * μ P.x₀ x
  let fnG : Euc d → StrongDual ℝ (Euc d) := fun u => -(μ_lin u + c_coeff • μ_lin P.x₀)
  let rhsG : Euc d → ℝ := fun u => μ_const u + c_coeff * μ_const P.x₀
  have hfnG_sub : ∀ u x, fnG u x - rhsG u = -Λ u x := by
    intro u x
    change -(μ_lin u x + c_coeff * μ_lin P.x₀ x) - (μ_const u + c_coeff * μ_const P.x₀) =
      -((μ_lin u x + μ_const u) + c_coeff * (μ_lin P.x₀ x + μ_const P.x₀))
    ring
  -- Check Λ sum and reproduction
  have hΛ_sum1 : ∀ x : Euc d, Λw x + ∑ u ∈ F₀, Λ u x = 1 := by
    intro x
    have h1 := hμ_sum1 x
    rw [𝓎                 hx₀F₀] at h1
    simp only [Λ, Λw, 𝒸                     , 𝒾               , hF₀_card, nsmul_eq_mul, c_coeff]
    have hcoeff : -(1 / ε) * μ P.x₀ x + (d : ℝ) * ((1 + ε) / (ε * d) * μ P.x₀ x) = μ P.x₀ x := by
      field_simp [ne_of_gt hε, ne_of_gt hd_pos]; ring
    linarith
  have hΛ_repro : ∀ x : Euc d, Λw x • w + ∑ u ∈ F₀, Λ u x • u = x := by
    intro x
    have h1 := hμ_repro x
    rw [𝓎                 hx₀F₀] at h1
    have hsum_F₀ : ∑ u ∈ F₀, Λ u x • u =
        (∑ u ∈ F₀, μ u x • u) + (c_coeff * μ P.x₀ x) • ∑ u ∈ F₀, u := by
      rw [𝔚              , ← 𝒸                     ]
      refine 𝒵                rfl fun u _ => by simp only [Λ, add_smul]
    rw [hsum_F₀]
    have hwb : Λw x • w + (c_coeff * μ P.x₀ x) • ∑ u ∈ F₀, u = μ P.x₀ x • P.x₀ := by
      ext i
      simp only [w, Λw, b₀, c_coeff, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, 𝓛               ,
        smul_eq_mul]
      field_simp [ne_of_gt hε, ne_of_gt hd_pos]
      ring
    calc Λw x • w + (∑ u ∈ F₀, μ u x • u + (c_coeff * μ P.x₀ x) • ∑ u ∈ F₀, u)
        = (Λw x • w + (c_coeff * μ P.x₀ x) • ∑ u ∈ F₀, u) + ∑ u ∈ F₀, μ u x • u := by abel
      _ = μ P.x₀ x • P.x₀ + ∑ u ∈ F₀, μ u x • u := by rw [hwb]
      _ = x := h1
  -- Injectivity of G on F₀ and disjointness from P.Facets.erase F₀
  have hG_inj : 𝔧         G F₀ := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    have hmem : u₁ ∈ G u₂ := 𝒬                        (𝒩.mpr                ⟨hne, hu₁⟩)
    rw [← heq] at hmem
    rcases 𝒱.mp                 hmem with h | h
    · exact hw_not_F₀ (h ▸ hu₁)
    · exact (𝒩.mp                h).1 rfl
  have hG_not_old : ∀ u ∈ F₀, G u ∉ P.Facets := by
    intro u _ hmem
    have hwG : w ∈ G u := 𝒪                      _ _
    exact hw_not_V (P.facet_sub (G u) hmem hwG)
  -- Build P' : SimplicialPolytopeH d
  let V' : Finset (Euc d) := insert w P.V
  let Facets' : Finset (Finset (Euc d)) := (P.Facets.erase F₀) ∪ (F₀.image G)
  let fn' : Finset (Euc d) → StrongDual ℝ (Euc d) := fun I =>
    if h : ∃ u ∈ F₀, I = G u then fnG h.choose else P.fn I
  let rhs' : Finset (Euc d) → ℝ := fun I =>
    if h : ∃ u ∈ F₀, I = G u then rhsG h.choose else P.rhs I
  have hfn'_G : ∀ u ∈ F₀, fn' (G u) = fnG u ∧ rhs' (G u) = rhsG u := by
    intro u hu
    have hex : ∃ u' ∈ F₀, G u = G u' := ⟨u, hu, rfl⟩
    have hu_eq : hex.choose = u := hG_inj hex.choose_spec.1 hu hex.choose_spec.2.symm
    simp only [fn', rhs', dif_pos hex, hu_eq, and_self]
  have hfn'_old : ∀ I ∈ P.Facets.erase F₀, fn' I = P.fn I ∧ rhs' I = P.rhs I := by
    intro I hI
    have hnot : ¬ ∃ u ∈ F₀, I = G u := by
      rintro ⟨u, hu, rfl⟩
      exact hG_not_old u hu (𝒩.mp                hI).2
    simp only [fn', rhs', dif_neg hnot, and_self]
  -- Check Λ values on G u and on V' \ G u and on x₀
  have hΛ_eq_zero : ∀ u ∈ F₀, ∀ v ∈ G u, Λ u v = 0 := by
    intro u hu v hv
    rcases 𝒱.mp                 hv with rfl | hvE
    · simp only [Λ, hμ_u_w u hu, hμ_x₀_w, c_coeff]
      field_simp [ne_of_gt hε, ne_of_gt hd_pos]; ring
    · have hvF := (𝒩.mp                hvE).2
      have hvu := (𝒩.mp                hvE).1
      have h1 : μ u v = 0 := by
        have h := hμ_spec u v (𝒬                        hvF)
        simp only [hvu, ↓reduceIte] at h; exact h
      have h2 : μ P.x₀ v = 0 := by
        have h := hμ_spec P.x₀ v (𝒬                        hvF)
        have hne : v ≠ P.x₀ := fun heq => hx₀F₀ (heq ▸ hvF)
        simp only [hne, ↓reduceIte] at h; exact h
      simp [Λ, h1, h2]
  have hΛ_pos_V' : ∀ u ∈ F₀, ∀ v ∈ V', v ∉ G u → 0 < Λ u v := by
    intro u hu v hv hvG
    have hvw : v ≠ w := fun heq => hvG (heq ▸ 𝒪                      _ _)
    have hvV : v ∈ P.V := (𝒱.mp                 hv).resolve_left hvw
    by_cases hvF : v ∈ F₀
    · have hvu : v = u := by
        by_contra hne
        exact hvG (𝒬                        (𝒩.mpr                ⟨hne, hvF⟩))
      subst hvu
      have h1 : μ v v = 1 := by
        have h := hμ_spec v v (𝒬                        hvF)
        simp only [↓reduceIte] at h; exact h
      have h2 : μ P.x₀ v = 0 := by
        have h := hμ_spec P.x₀ v (𝒬                        hvF)
        have hne : v ≠ P.x₀ := fun heq => hx₀F₀ (heq ▸ hvF)
        simp only [hne, ↓reduceIte] at h; exact h
      simp [Λ, h1, h2]
    · have hpos := hΛ_pos_out u hu v hvV hvF
      have hmul : ε * Λ u v = ε * μ u v + ((1 + ε) / d) * μ P.x₀ v := by
        simp only [Λ, c_coeff]; field_simp [ne_of_gt hε, ne_of_gt hd_pos]
      have hpos' : 0 < ε * Λ u v := by rw [hmul]; exact hpos
      exact pos_of_mul_pos_right hpos' (le_of_lt hε)
  have hΛ_pos_x₀ : ∀ u ∈ F₀, 0 < Λ u P.x₀ := by
    intro u hu
    have h1 : μ u P.x₀ = 0 := by
      have h := hμ_spec u P.x₀ (𝒪                      _ _)
      have hne : P.x₀ ≠ u := fun heq => hx₀F₀ (heq ▸ hu)
      simp only [hne, ↓reduceIte] at h; exact h
    have h2 : μ P.x₀ P.x₀ = 1 := by
      have h := hμ_spec P.x₀ P.x₀ (𝒪                      _ _)
      simp only [↓reduceIte] at h; exact h
    simp only [Λ, h1, h2, zero_add, mul_one, c_coeff]
    positivity
  -- Verify all fields of SimplicialPolytopeH d for P'
  have hP'_facets_ne : Facets'.Nonempty := by
    obtain ⟨u, hu⟩ := hF₀_ne
    exact ⟨G u, 𝓘                      _ (𝒢                       G hu)⟩
  have hP'_sub : ∀ I ∈ Facets', I ⊆ V' := by
    intro I hI
    rcases 𝒯.mp                hI with hOld | hNew
    · exact (P.facet_sub I (𝒩.mp                hOld).2).trans (𝓼                    w P.V)
    · obtain ⟨u, _, rfl⟩ := 𝒞.mp                hNew
      intro v hv
      rcases 𝒱.mp                 hv with rfl | hvE
      · exact 𝒪                      _ _
      · exact 𝒬                        (hF₀_sub (𝒩.mp                hvE).2)
  have hP'_card : ∀ I ∈ Facets', I.card = d := by
    intro I hI
    rcases 𝒯.mp                hI with hOld | hNew
    · exact P.facet_card I (𝒩.mp                hOld).2
    · obtain ⟨u, hu, rfl⟩ := 𝒞.mp                hNew
      have hwnot : w ∉ F₀.erase u := fun h => hw_not_F₀ (𝒩.mp                h).2
      rw [𝒿                            hwnot, 𝓱                        hu, hF₀_card]
      omega
  have hP'_indep : ∀ I ∈ Facets', AffineIndependent ℝ ((↑) : I → Euc d) := by
    intro I hI
    rcases 𝒯.mp                hI with hOld | hNew
    · exact P.facet_indep I (𝒩.mp                hOld).2
    · obtain ⟨u, _, rfl⟩ := 𝒞.mp                hNew
      have hindE : AffineIndependent ℝ (Subtype.val : ↥(F₀.erase u) → Euc d) :=
        hF₀_ind.comp_embedding
          ⟨fun x : ↥(F₀.erase u) => (⟨x.1, (𝒩.mp                x.2).2⟩ : F₀),
            fun a b h => Subtype.ext (congrArg (fun z : F₀ => (z : Euc d)) h)⟩
      exact affineIndependent_insert_of_hyperplane hindE (P.fn F₀) (P.rhs F₀)
        (fun v hv => P.facet_eq F₀ hF₀ v (𝒩.mp                hv).2) w (ne_of_gt hw_F₀)
  have hP'_eq : ∀ I ∈ Facets', ∀ v ∈ I, fn' I v = rhs' I := by
    intro I hI v hv
    rcases 𝒯.mp                hI with hOld | hNew
    · rw [(hfn'_old I hOld).1, (hfn'_old I hOld).2]
      exact P.facet_eq I (𝒩.mp                hOld).2 v hv
    · obtain ⟨u, hu, rfl⟩ := 𝒞.mp                hNew
      rw [(hfn'_G u hu).1, (hfn'_G u hu).2]
      linarith [hfnG_sub u v, hΛ_eq_zero u hu v hv]
  have hP'_lt : ∀ I ∈ Facets', ∀ v ∈ V', v ∉ I → fn' I v < rhs' I := by
    intro I hI v hv hvI
    rcases 𝒯.mp                hI with hOld | hNew
    · rw [(hfn'_old I hOld).1, (hfn'_old I hOld).2]
      have hOld' := 𝒩.mp                hOld
      rcases 𝒱.mp                 hv with rfl | hvV
      · exact hw_other I hOld'.2 hOld'.1
      · exact P.facet_lt I hOld'.2 v hvV hvI
    · obtain ⟨u, hu, rfl⟩ := 𝒞.mp                hNew
      rw [(hfn'_G u hu).1, (hfn'_G u hu).2]
      linarith [hfnG_sub u v, hΛ_pos_V' u hu v hv hvI]
  have hP'_x₀ : ∀ I ∈ Facets', fn' I P.x₀ < rhs' I := by
    intro I hI
    rcases 𝒯.mp                hI with hOld | hNew
    · rw [(hfn'_old I hOld).1, (hfn'_old I hOld).2]
      exact P.x₀_lt I (𝒩.mp                hOld).2
    · obtain ⟨u, hu, rfl⟩ := 𝒞.mp                hNew
      rw [(hfn'_G u hu).1, (hfn'_G u hu).2]
      linarith [hfnG_sub u P.x₀, hΛ_pos_x₀ u hu]
  have hP'_hrep : convexHull ℝ (V' : Set (Euc d)) = {x : Euc d | ∀ I ∈ Facets', fn' I x ≤ rhs' I} := by
    ext x
    constructor
    · intro hx I hI
      refine convexHull_le_of_forall_le (fn' I) (rhs' I) ?_ x hx
      intro v hv
      by_cases hvI : v ∈ I
      · exact le_of_eq (hP'_eq I hI v hvI)
      · exact le_of_lt (hP'_lt I hI v hv hvI)
    · intro hx
      by_cases hF₀x : P.fn F₀ x ≤ P.rhs F₀
      · have hxP : x ∈ P.poly := by
          rw [SimplicialPolytopeH.poly, P.hrep]
          intro I hI
          by_cases hIF : I = F₀
          · subst hIF; exact hF₀x
          · have hOld : I ∈ P.Facets.erase F₀ := 𝒩.mpr                ⟨hIF, hI⟩
            have hmem : I ∈ Facets' := 𝔑                     _ hOld
            have hle := hx I hmem
            rwa [(hfn'_old I hOld).1, (hfn'_old I hOld).2] at hle
        exact convexHull_mono (𝓰.mpr                 (𝓼                    w P.V)) hxP
      · push Not at hF₀x
        -- x lies in the new simplex conv(insert w F₀) ⊆ conv(V')
        have hΛw_pos : 0 < Λw x := by
          simp only [Λw, hμ_x₀]
          have hnum : P.rhs F₀ - P.fn F₀ x < 0 := sub_neg.mpr hF₀x
          have hfrac : (P.rhs F₀ - P.fn F₀ x) / (P.rhs F₀ - P.fn F₀ P.x₀) < 0 :=
            div_neg_of_neg_of_pos hnum hD_pos
          have hneg : -(1 / ε) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hε)
          exact mul_pos_of_neg_of_neg hneg hfrac
        have hΛu_nonneg : ∀ u ∈ F₀, 0 ≤ Λ u x := by
          intro u hu
          have hmem : G u ∈ Facets' := 𝓘                      _ (𝒢                       G hu)
          have hle := hx (G u) hmem
          rw [(hfn'_G u hu).1, (hfn'_G u hu).2] at hle
          linarith [hfnG_sub u x]
        have hx_simp : x ∈ convexHull ℝ ((insert w F₀ : Finset (Euc d)) : Set (Euc d)) := by
          rw [𝓽                   ]
          let wt : Euc d → ℝ := fun v => if v = w then Λw x else Λ v x
          have hwt0 : ∀ v ∈ insert w F₀, 0 ≤ wt v := by
            intro v hv
            rcases 𝒱.mp                 hv with rfl | hvF
            · simp [wt, le_of_lt hΛw_pos]
            · have hne : v ≠ w := fun heq => hw_not_F₀ (heq ▸ hvF)
              simp [wt, hne, hΛu_nonneg v hvF]
          have hwt1 : ∑ v ∈ insert w F₀, wt v = 1 := by
            rw [𝓎                 hw_not_F₀]
            have h1 : ∑ v ∈ F₀, wt v = ∑ v ∈ F₀, Λ v x :=
              𝒵                rfl fun v hv => by
                have hne : v ≠ w := fun heq => hw_not_F₀ (heq ▸ hv)
                simp [wt, hne]
            rw [h1]
            simp only [wt, ↓reduceIte]
            exact hΛ_sum1 x
          refine ⟨wt, hwt0, hwt1, ?_⟩
          rw [(insert w F₀).centerMass_eq_of_sum_1 id hwt1, 𝓎                 hw_not_F₀]
          have h1 : ∑ v ∈ F₀, wt v • id v = ∑ v ∈ F₀, Λ v x • v :=
            𝒵                rfl fun v hv => by
              have hne : v ≠ w := fun heq => hw_not_F₀ (heq ▸ hv)
              simp [wt, hne]
          rw [h1]
          simp only [wt, ↓reduceIte, id_eq]
          exact hΛ_repro x
        have hsub : (insert w F₀ : Finset (Euc d)) ⊆ V' := by
          intro v hv
          rcases 𝒱.mp                 hv with rfl | hvF
          · exact 𝒪                      _ _
          · exact 𝒬                        (hF₀_sub hvF)
        exact convexHull_mono (𝓰.mpr                 hsub) hx_simp
  let P' : SimplicialPolytopeH d :=
    { V := V'
      Facets := Facets'
      fn := fn'
      rhs := rhs'
      x₀ := P.x₀
      facets_nonempty := hP'_facets_ne
      facet_sub := hP'_sub
      facet_card := hP'_card
      facet_indep := hP'_indep
      facet_eq := hP'_eq
      facet_lt := hP'_lt
      hrep := hP'_hrep
      x₀_lt := hP'_x₀ }
  -- Count subFaces of P' vs P
  have hcount : ∀ k : ℕ, k < d →
      (P'.subFaces (k + 1)).card =
        ((P.subFaces (k + 1)).erase F₀).card + 𝓺          d k := by
    intro k hk
    let A := (P'.subFaces (k + 1)).filter (fun S => w ∉ S)
    let B := (P'.subFaces (k + 1)).filter (fun S => w ∈ S)
    have hsplit : (P'.subFaces (k + 1)).card = A.card + B.card := by
      have hunion : A ∪ B = P'.subFaces (k + 1) := by
        ext S; simp only [A, B, 𝒯               , 𝒜                ]; tauto
      have hdisj : Disjoint A B := by
        rw [𝒴                   ]
        intro S hSA hSB
        exact (𝒜.mp                 hSA).2 (𝒜.mp                 hSB).2
      rw [← hunion, 𝒲                             hdisj]
    have hA_eq : A = (P.subFaces (k + 1)).erase F₀ := by
      ext S
      simp only [A, SimplicialPolytopeH.subFaces, 𝒜                , 𝒷                      ,
        𝒩               , P', V', Facets']
      constructor
      · rintro ⟨⟨⟨hSV', hScard⟩, ⟨I, hI, hSI⟩⟩, hwS⟩
        have hSV : S ⊆ P.V := fun v hv => (𝒱.mp                 (hSV' hv)).resolve_left (fun heq => hwS (heq ▸ hv))
        have hSF₀ : S ≠ F₀ := by
          intro rfl
          rcases 𝒯.mp                hI with hOld | hNew
          · have hOld' := 𝒩.mp                hOld
            have heq := 𝔄                              hSI (by rw [P.facet_card I hOld'.2, hF₀_card])
            exact hOld'.1 heq.symm
          · obtain ⟨u, hu, rfl⟩ := 𝒞.mp                hNew
            have huG : u ∈ G u := hSI hu
            rcases 𝒱.mp                 huG with h | h
            · exact hw_not_F₀ (h ▸ hu)
            · exact (𝒩.mp                h).1 rfl
        refine ⟨hSF₀, ⟨hSV, hScard⟩, ?_⟩
        rcases 𝒯.mp                hI with hOld | hNew
        · exact ⟨I, (𝒩.mp                hOld).2, hSI⟩
        · obtain ⟨u, _, rfl⟩ := 𝒞.mp                hNew
          refine ⟨F₀, hF₀, fun v hv => ?_⟩
          rcases 𝒱.mp                 (hSI hv) with rfl | hvE
          · exact False.elim (hwS hv)
          · exact (𝒩.mp                hvE).2
      · rintro ⟨hSF₀, ⟨hSV, hScard⟩, ⟨I, hI, hSI⟩⟩
        have hwS : w ∉ S := fun hw => hw_not_V (hSV hw)
        refine ⟨⟨⟨hSV.trans (𝓼                    _ _), hScard⟩, ?_⟩, hwS⟩
        by_cases hIF : I = F₀
        · rw [hIF] at hSI
          have hex : ∃ u ∈ F₀, u ∉ S := by
            by_contra hall; push Not at hall
            exact hSF₀ (𝔅                      hSI hall)
          obtain ⟨u, huF, huS⟩ := hex
          refine ⟨G u, 𝓘                      _ (𝒢                       G huF), fun v hv => ?_⟩
          exact 𝒬                        (𝒩.mpr                ⟨fun heq => huS (heq ▸ hv), hSI hv⟩)
        · exact ⟨I, 𝔑                     _ (𝒩.mpr                ⟨hIF, hI⟩), hSI⟩
    have hB_eq : B = (F₀.powersetCard k).image (fun T => insert w T) := by
      ext S
      simp only [B, SimplicialPolytopeH.subFaces, 𝒜                , 𝒷                      ,
        𝒞               , P', V', Facets']
      constructor
      · rintro ⟨⟨⟨_, hScard⟩, ⟨I, hI, hSI⟩⟩, hwS⟩
        rcases 𝒯.mp                hI with hOld | hNew
        · exact False.elim (hw_not_V (P.facet_sub I (𝒩.mp                hOld).2 (hSI hwS)))
        · obtain ⟨u, _, rfl⟩ := 𝒞.mp                hNew
          refine ⟨S.erase w, ⟨?_, ?_⟩, 𝕘                   hwS⟩
          · intro v hv
            have hv' := 𝒩.mp                hv
            rcases 𝒱.mp                 (hSI hv'.2) with h | h
            · exact False.elim (hv'.1 h)
            · exact (𝒩.mp                h).2
          · rw [𝓱                        hwS, hScard]; omega
      · rintro ⟨T, ⟨hTF, hTcard⟩, rfl⟩
        have hwT : w ∉ T := fun hw => hw_not_F₀ (hTF hw)
        have hex : ∃ u ∈ F₀, u ∉ T := by
          by_contra hall; push Not at hall
          have hle := 𝓾                   hall
          rw [hF₀_card, hTcard] at hle; omega
        obtain ⟨u, huF, huT⟩ := hex
        refine ⟨⟨⟨?_, ?_⟩, ⟨G u, 𝓘                      _ (𝒢                       G huF), ?_⟩⟩,
          𝒪                      _ _⟩
        · intro v hv
          rcases 𝒱.mp                 hv with rfl | hvT
          · exact 𝒪                      _ _
          · exact 𝒬                        (hF₀_sub (hTF hvT))
        · rw [𝒿                            hwT, hTcard]
        · intro v hv
          rcases 𝒱.mp                 hv with rfl | hvT
          · exact 𝒪                      _ _
          · exact 𝒬                        (𝒩.mpr                ⟨fun heq => huT (heq ▸ hvT), hTF hvT⟩)
    have hB_card : B.card = 𝓺          d k := by
      rw [hB_eq, 𝓁                         , 𝕣                       , hF₀_card]
      intro T₁ hT₁ T₂ hT₂ heq
      have hT₁F : T₁ ⊆ F₀ := (𝒷.mp                       hT₁).1
      have hT₂F : T₂ ⊆ F₀ := (𝒷.mp                       hT₂).1
      have hw₁ : w ∉ T₁ := fun hw => hw_not_F₀ (hT₁F hw)
      have hw₂ : w ∉ T₂ := fun hw => hw_not_F₀ (hT₂F hw)
      have h := congrArg (fun S => S.erase w) heq
      simpa [𝔖                   hw₁, 𝔖                   hw₂] using h
    rw [hsplit, hA_eq, hB_card]
  refine ⟨P', ?_, ?_⟩
  · intro k hk
    rw [hcount k (by omega)]
    have hF₀_not : F₀ ∉ P.subFaces (k + 1) := by
      simp only [SimplicialPolytopeH.subFaces, 𝒜                , 𝒷                      ,
        hF₀_card]
      rintro ⟨⟨_, hcard⟩, _⟩; omega
    rw [𝕠                         hF₀_not]
  · have hcount_top := hcount (d - 1) (by omega)
    have hd1 : d - 1 + 1 = d := by omega
    rw [hd1] at hcount_top
    have hF₀_mem : F₀ ∈ P.subFaces d := by
      simp only [SimplicialPolytopeH.subFaces, 𝒜                , 𝒷                      ]
      exact ⟨⟨hF₀_sub, hF₀_card⟩, ⟨F₀, hF₀, 𝔤                ⟩⟩
    have hcard_pos : 1 ≤ (P.subFaces d).card := 𝕖.mpr                  ⟨F₀, hF₀_mem⟩
    have hchoose : 𝓺          d (d - 1) = d := by
      cases d with
      | zero => omega
      | succ m => simp
    rw [hcount_top, 𝓱                        hF₀_mem, hchoose]
    omega

/-- Iterating `stack_step` `m` times shifts `f_k` by `m * C(d, k)` for `k < d - 1` and `f_{d-1}`
by `m * (d - 1)`. -/
lemma stack_iter {d : ℕ} (hd : 2 ≤ d) (P : SimplicialPolytopeH d) (m : ℕ) :
    ∃ Pm : SimplicialPolytopeH d,
      (∀ k : ℕ, k < d - 1 →
        (Pm.subFaces (k + 1)).card = (P.subFaces (k + 1)).card + m * 𝓺          d k) ∧
      (Pm.subFaces d).card = (P.subFaces d).card + m * (d - 1) := by
  induction m with
  | zero =>
    exact ⟨P, fun _ _ => by simp, by simp⟩
  | succ m ih =>
    obtain ⟨Pm, hlow, htop⟩ := ih
    obtain ⟨Pm', hlow', htop'⟩ := stack_step hd Pm
    refine ⟨Pm', ?_, ?_⟩
    · intro k hk
      rw [hlow' k hk, hlow k hk]
      ring
    · rw [htop', htop]
      ring

/-! ## Section 4: Cyclic polytope `C(n, d)` and Gale face characterization -/

/-- The moment curve `t ↦ (t, t^2, ..., t^d)` in `ℝ^d`. -/
def moment (d : ℕ) (t : ℝ) : Euc d := fun j => t ^ (j.val + 1)

lemma moment_inj {d : ℕ} (hd : 0 < d) : 𝓋                  (moment d) := by
  intro t₁ t₂ h
  have h0 := congrFun h ⟨0, hd⟩
  simpa [moment] using h0

/-- Any `m ≤ d + 1` distinct points on the `d`-dimensional moment curve are affinely independent. -/
lemma moment_affineIndependent_fin {d m : ℕ} (hm : m ≤ d + 1) (t : Fin m → ℝ)
    (hinj : 𝓋                  t) :
    AffineIndependent ℝ (fun i : Fin m => moment d (t i)) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_comb
  have hcomb : ∑ i : Fin m, w i • moment d (t i) = 0 := by
    rw [← 𝒥.weightedVSub_eq_linear_combination           hw_sum]
    exact hw_comb
  have hvm : 𝔍             w (𝓨                  t) = 0 := by
    ext j
    simp only [𝔍            , dotProduct, 𝕂                       , Pi.zero_apply]
    cases hj : j.val with
    | zero =>
      simpa using hw_sum
    | succ k =>
      have hk : k < d := by omega
      have hcoord := congrFun hcomb ⟨k, hk⟩
      simp only [𝓛               , Pi.smul_apply, smul_eq_mul, Pi.zero_apply, moment] at hcoord
      exact hcoord
  have hdet : (𝓨                  t).det ≠ 0 :=
    𝕄.mpr                                  hinj
  have hunit : IsUnit (𝓨                  t) :=
    (𝕃                            _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨M, hM⟩ := hunit
  have hinv : 𝓨                  t * (↑M⁻¹ : Matrix (Fin m) (Fin m) ℝ) = 1 := by
    rw [← hM]; exact Units.mul_inv M
  have hw0 : w = 0 := by
    have h1 := congrArg (fun v => 𝔍             v (↑M⁻¹ : Matrix (Fin m) (Fin m) ℝ)) hvm
    rw [𝕀                   , hinv, 𝕁                , 𝔾                 ] at h1
    exact h1
  intro i
  exact congrFun hw0 i

/-- Any subset `I : Finset (Fin n)` of size `≤ d + 1` maps via `i ↦ moment d i` to an affinely
independent set in `ℝ^d`. -/
lemma moment_finset_affineIndependent {d n : ℕ} (_hd : 0 < d) (I : Finset (Fin n))
    (hcard : I.card ≤ d + 1) :
    AffineIndependent ℝ (Subtype.val : ↥(I.image (fun i : Fin n => moment d (i : ℝ))) → Euc d) := by
  classical
  let e : Fin I.card ≃ I := (𝔹                        (𝓑                I)).symm
  let t : Fin I.card → ℝ := fun k => ((e k).1 : ℝ)
  have ht_inj : 𝓋                  t := by
    intro a b h
    have hnat : ((e a).1 : ℕ) = ((e b).1 : ℕ) := 𝓍                  h
    exact e.injective (Subtype.ext (Fin.ext hnat))
  have hind := moment_affineIndependent_fin hcard t ht_inj
  -- Equivalence between Fin I.card and ↥(I.image (fun i => moment d i))
  let φ : ↥(I.image (fun i : Fin n => moment d (i : ℝ))) → Fin I.card := fun x =>
    e.symm ⟨(𝒞.mp                x.2).choose, (𝒞.mp                x.2).choose_spec.1⟩
  have hφ_eq : ∀ x, moment d (t (φ x)) = x.1 := by
    intro x
    simp only [φ, t, Equiv.apply_symm_apply]
    exact (𝒞.mp                x.2).choose_spec.2
  have hφ_inj : 𝓋                  φ := by
    intro x y h
    apply Subtype.ext
    rw [← hφ_eq x, ← hφ_eq y, h]
  have hcomp := hind.comp_embedding ⟨φ, hφ_inj⟩
  convert hcomp using 1
  ext x j
  exact congrFun (hφ_eq x).symm j

/-- Linear functional corresponding to the non-constant terms of a polynomial `p`. -/
noncomputable def polyDual (d : ℕ) (p : Polynomial ℝ) : StrongDual ℝ (Euc d) :=
  toDual
    { toFun := fun x => ∑ j : Fin d, p.coeff (j.val + 1) * x j
      map_add' := fun x y => by
        simp only [Pi.add_apply, mul_add, 𝒸                     ]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, 𝔡             ]
        refine 𝒵                rfl fun j _ => by ring }

lemma poly_eval_eq_polyDual {d : ℕ} (p : Polynomial ℝ) (hdeg : p.natDegree ≤ d) (t : ℝ) :
    p.eval t = p.coeff 0 + polyDual d p (moment d t) := by
  rw [𝔳                             (𝓴                 hdeg), 𝕆                     ]
  simp only [pow_zero, mul_one, polyDual, toDual, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, moment]
  rw [add_comm, 𝕎                          ]
  congr 1
  refine 𝒵                rfl fun k hk => ?_
  have hkd : k < d := 𝒻.mp                hk
  simp [hkd]

/-- Polynomial `M - l (moment d t)` of degree `≤ d`. -/
noncomputable def dualPoly (d : ℕ) (l : StrongDual ℝ (Euc d)) (M : ℝ) : Polynomial ℝ :=
  𝓃            M - ∑ j : Fin d, 𝓃            (l (Pi.single j 1)) * 𝓏            ^ (j.val + 1)

lemma dualPoly_natDegree_le {d : ℕ} (l : StrongDual ℝ (Euc d)) (M : ℝ) :
    (dualPoly d l M).natDegree ≤ d := by
  unfold dualPoly
  refine le_trans (𝔩                           _ _) (max_le ?_ ?_)
  · simp
  · refine le_trans (𝔨                           _ _) ?_
    rw [𝕛                 ]
    refine ⟨Nat.zero_le d, fun j _ => ?_⟩
    refine le_trans (𝔀                             _ _) ?_
    rw [𝔭                         ]
    omega

lemma dualPoly_eval {d : ℕ} (l : StrongDual ℝ (Euc d)) (M : ℝ) (t : ℝ) :
    (dualPoly d l M).eval t = M - l (moment d t) := by
  unfold dualPoly
  rw [𝔎                  , 𝓧                , 𝔲                        ]
  congr 1
  have hmom : moment d t = ∑ j : Fin d, (t ^ (j.val + 1)) • Pi.single j (1 : ℝ) := by
    ext k
    simp only [moment, 𝓛               , Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero]
    rw [𝕍                 𝒥           k]
    simp
  conv_rhs => rw [hmom]
  rw [map_sum]
  refine 𝒵                rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, 𝓆                  , 𝓧                , 𝔱                  ,
    𝔐                , mul_comm]

/-! ### Interior odd runs and Gale's criterion -/

def inT {n : ℕ} (T : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ hk : k < n, ⟨k, hk⟩ ∈ T

def isInteriorRun {n : ℕ} (T : Finset (Fin n)) (a b : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b + 1 < n ∧
  ¬ inT T (a - 1) ∧
  (∀ k, a ≤ k → k ≤ b → inT T k) ∧
  ¬ inT T (b + 1)

def isInteriorOddStart {n : ℕ} (T : Finset (Fin n)) (a : Fin n) : Prop :=
  ∃ b : ℕ, isInteriorRun T a.val b ∧ Odd (b - a.val + 1)

noncomputable def interiorOddLefts {n : ℕ} (T : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact 𝒥.filter           (fun a => isInteriorOddStart T a)

noncomputable def interiorOddRuns {n : ℕ} (T : Finset (Fin n)) : ℕ :=
  (interiorOddLefts T).card

lemma mem_interiorOddLefts {n : ℕ} {T : Finset (Fin n)} {a : Fin n} :
    a ∈ interiorOddLefts T ↔ isInteriorOddStart T a := by
  classical
  simp [interiorOddLefts]

lemma isInteriorRun_unique_end {n : ℕ} {T : Finset (Fin n)} {a b₁ b₂ : ℕ}
    (h₁ : isInteriorRun T a b₁) (h₂ : isInteriorRun T a b₂) : b₁ = b₂ := by
  have hab₁ := h₁.2.1
  have hab₂ := h₂.2.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₁.2.2.2.2.2 (h₂.2.2.2.2.1 (b₁ + 1) (by omega) hlt)
  · exact h₂.2.2.2.2.2 (h₁.2.2.2.2.1 (b₂ + 1) (by omega) hgt)

lemma interiorOddLefts_subset {n : ℕ} (T : Finset (Fin n)) : interiorOddLefts T ⊆ T := by
  intro a ha
  obtain ⟨b, hrun, _⟩ := mem_interiorOddLefts.mp ha
  obtain ⟨_, hmem⟩ := hrun.2.2.2.2.1 a.val le_rfl hrun.2.1
  exact hmem

/-- For any two indices `j₁ < j₂` not in `T`, the total count of elements of `T` and of
`interiorOddLefts T` strictly between `j₁` and `j₂` is even. -/
lemma even_between_nonmem {n : ℕ} (T : Finset (Fin n)) :
    ∀ m : ℕ, ∀ j₁ j₂ : Fin n, j₁.val < j₂.val → j₂.val - j₁.val = m →
      j₁ ∉ T → j₂ ∉ T →
      Even ((T.filter (fun i => j₁ < i ∧ i < j₂)).card +
            ((interiorOddLefts T).filter (fun i => j₁ < i ∧ i < j₂)).card) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro j₁ j₂ hlt hdiff hj₁ hj₂
    by_cases hstep : j₁.val + 1 = j₂.val
    · have h1 : T.filter (fun i => j₁ < i ∧ i < j₂) = ∅ := by
        ext i; simp only [𝒜                , 𝓥                  , iff_false, not_and]
        intro _ h1 h2; have : j₁.val < i.val := h1; have : i.val < j₂.val := h2; omega
      have h2 : (interiorOddLefts T).filter (fun i => j₁ < i ∧ i < j₂) = ∅ := by
        ext i; simp only [𝒜                , 𝓥                  , iff_false, not_and]
        intro _ h1 h2; have : j₁.val < i.val := h1; have : i.val < j₂.val := h2; omega
      rw [h1, h2]; simp
    · have hj1_lt : j₁.val + 1 < n := by omega
      let a : Fin n := ⟨j₁.val + 1, hj1_lt⟩
      have ha_val : a.val = j₁.val + 1 := rfl
      by_cases haT : a ∉ T
      · have hfilt1 : T.filter (fun i => j₁ < i ∧ i < j₂) = T.filter (fun i => a < i ∧ i < j₂) := by
          ext i; simp only [𝒜                ]
          constructor
          · rintro ⟨hiT, h1, h2⟩
            refine ⟨hiT, ?_, h2⟩
            have hne : i ≠ a := fun heq => haT (heq ▸ hiT)
            have : i.val ≠ j₁.val + 1 := fun hv => hne (Fin.ext hv)
            have : j₁.val < i.val := h1
            show a.val < i.val; omega
          · rintro ⟨hiT, h1, h2⟩
            exact ⟨hiT, lt_trans (show j₁ < a from 𝓀                _) h1, h2⟩
        have hfilt2 : (interiorOddLefts T).filter (fun i => j₁ < i ∧ i < j₂) =
            (interiorOddLefts T).filter (fun i => a < i ∧ i < j₂) := by
          ext i; simp only [𝒜                ]
          constructor
          · rintro ⟨hiL, h1, h2⟩
            refine ⟨hiL, ?_, h2⟩
            have hiT : i ∈ T := interiorOddLefts_subset T hiL
            have hne : i ≠ a := fun heq => haT (heq ▸ hiT)
            have : i.val ≠ j₁.val + 1 := fun hv => hne (Fin.ext hv)
            have : j₁.val < i.val := h1
            show a.val < i.val; omega
          · rintro ⟨hiL, h1, h2⟩
            exact ⟨hiL, lt_trans (show j₁ < a from 𝓀                _) h1, h2⟩
        rw [hfilt1, hfilt2]
        exact ih (j₂.val - a.val) (by omega) a j₂ (by omega) rfl haT hj₂
      · push Not at haT
        -- Find the first index c > a with c ∉ T (exists because j₂ ∉ T and a < j₂)
        let bad := 𝒥.filter           (fun c : Fin n => a < c ∧ c ∉ T)
        have hbad_ne : bad.Nonempty := ⟨j₂, 𝒜.mpr                 ⟨𝒦               _, by show a.val < j₂.val; omega, hj₂⟩⟩
        let c := bad.min' hbad_ne
        have hc_mem := 𝒜.mp                 (𝔜               bad hbad_ne)
        have hac : a.val < c.val := hc_mem.2.1
        have hcT : c ∉ T := hc_mem.2.2
        have hcj₂ : c ≤ j₂ := 𝔉              bad j₂ (𝒜.mpr                 ⟨𝒦               _, by show a.val < j₂.val; omega, hj₂⟩)
        have hcj₂_val : c.val ≤ j₂.val := hcj₂
        let b : ℕ := c.val - 1
        have hb_val : b = c.val - 1 := rfl
        have hrun : isInteriorRun T a.val b := by
          refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
          · rintro ⟨hk, hmem⟩
            have heq : (⟨a.val - 1, hk⟩ : Fin n) = j₁ := Fin.ext (by show a.val - 1 = j₁.val; omega)
            exact hj₁ (heq ▸ hmem)
          · intro k hka hkb
            have hkn : k < n := by omega
            refine ⟨hkn, ?_⟩
            by_cases hkeq : k = a.val
            · have : (⟨k, hkn⟩ : Fin n) = a := Fin.ext hkeq
              rwa [this]
            · by_contra hkT
              have hkbad : (⟨k, hkn⟩ : Fin n) ∈ bad :=
                𝒜.mpr                 ⟨𝒦               _, by show a.val < k; omega, hkT⟩
              have hle := 𝔉              bad ⟨k, hkn⟩ hkbad
              have : c.val ≤ k := hle
              omega
          · rintro ⟨hk, hmem⟩
            have heq : (⟨b + 1, hk⟩ : Fin n) = c := Fin.ext (by show b + 1 = c.val; omega)
            exact hcT (heq ▸ hmem)
        -- Split both filter sets into {i < c} and {c < i < j₂}
        have hT_split : (T.filter (fun i => j₁ < i ∧ i < j₂)).card =
            (T.filter (fun i => j₁ < i ∧ i < c)).card + (T.filter (fun i => c < i ∧ i < j₂)).card := by
          have hunion : T.filter (fun i => j₁ < i ∧ i < j₂) =
              T.filter (fun i => j₁ < i ∧ i < c) ∪ T.filter (fun i => c < i ∧ i < j₂) := by
            ext i; simp only [𝒯               , 𝒜                ]
            constructor
            · rintro ⟨hiT, h1, h2⟩
              have hne : i ≠ c := fun heq => hcT (heq ▸ hiT)
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · left; exact ⟨hiT, h1, hlt'⟩
              · right; exact ⟨hiT, hgt', h2⟩
            · rintro (⟨hiT, h1, h2⟩ | ⟨hiT, h1, h2⟩)
              · exact ⟨hiT, h1, lt_of_lt_of_le h2 hcj₂⟩
              · exact ⟨hiT, lt_trans (lt_trans (show j₁ < a from 𝓀                _) hc_mem.2.1) h1, h2⟩
          rw [hunion, 𝒲                            ]
          rw [𝒴                   ]
          intro i h1 h2
          exact lt_asymm (𝒜.mp                 h1).2.2 (𝒜.mp                 h2).2.1
        have hL_split : ((interiorOddLefts T).filter (fun i => j₁ < i ∧ i < j₂)).card =
            ((interiorOddLefts T).filter (fun i => j₁ < i ∧ i < c)).card +
            ((interiorOddLefts T).filter (fun i => c < i ∧ i < j₂)).card := by
          have hunion : (interiorOddLefts T).filter (fun i => j₁ < i ∧ i < j₂) =
              (interiorOddLefts T).filter (fun i => j₁ < i ∧ i < c) ∪
              (interiorOddLefts T).filter (fun i => c < i ∧ i < j₂) := by
            ext i; simp only [𝒯               , 𝒜                ]
            constructor
            · rintro ⟨hiL, h1, h2⟩
              have hne : i ≠ c := fun heq => hcT (heq ▸ interiorOddLefts_subset T hiL)
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · left; exact ⟨hiL, h1, hlt'⟩
              · right; exact ⟨hiL, hgt', h2⟩
            · rintro (⟨hiL, h1, h2⟩ | ⟨hiL, h1, h2⟩)
              · exact ⟨hiL, h1, lt_of_lt_of_le h2 hcj₂⟩
              · exact ⟨hiL, lt_trans (lt_trans (show j₁ < a from 𝓀                _) hc_mem.2.1) h1, h2⟩
          rw [hunion, 𝒲                            ]
          rw [𝒴                   ]
          intro i h1 h2
          exact lt_asymm (𝒜.mp                 h1).2.2 (𝒜.mp                 h2).2.1
        -- Count T in (j₁, c): exactly b - a + 1 elements
        have hT_left_card : (T.filter (fun i => j₁ < i ∧ i < c)).card = b - a.val + 1 := by
          have hbij : T.filter (fun i => j₁ < i ∧ i < c) =
              (𝔢          a.val b).attach.image (fun k => (⟨k.1, by have := (𝓗.mp              k.2).2; omega⟩ : Fin n)) := by
            ext i
            simp only [𝒜                , 𝒞               , 𝓯                , true_and, Subtype.exists]
            constructor
            · rintro ⟨_, h1, h2⟩
              have h1' : j₁.val < i.val := h1
              have h2' : i.val < c.val := h2
              exact ⟨i.val, 𝓗.mpr              ⟨by omega, by omega⟩, Fin.ext rfl⟩
            · rintro ⟨k, hk, rfl⟩
              have hk' := 𝓗.mp              hk
              obtain ⟨_, hmem⟩ := hrun.2.2.2.2.1 k hk'.1 hk'.2
              exact ⟨hmem, by show j₁.val < k; omega, by show k < c.val; omega⟩
          rw [hbij, 𝒰                             , 𝓩                 , 𝔣           ]
          · omega
          · intro x y h; exact Subtype.ext (congrArg Fin.val h)
        -- Count interiorOddLefts T in (j₁, c): 1 if Odd (b - a + 1), else 0
        have hL_left_card : ((interiorOddLefts T).filter (fun i => j₁ < i ∧ i < c)).card =
            if Odd (b - a.val + 1) then 1 else 0 := by
          have hsub_a : ∀ i, i ∈ (interiorOddLefts T).filter (fun i => j₁ < i ∧ i < c) ↔
              i = a ∧ Odd (b - a.val + 1) := by
            intro i
            simp only [𝒜                , mem_interiorOddLefts, isInteriorOddStart]
            constructor
            · rintro ⟨⟨b', hb', hodd'⟩, h1, h2⟩
              have h1' : j₁.val < i.val := h1
              have h2' : i.val < c.val := h2
              have hia : i = a := by
                by_contra hne
                have hgt : a.val < i.val := by
                  have : i.val ≠ a.val := fun hv => hne (Fin.ext hv)
                  omega
                exact hb'.2.2.2.1 (hrun.2.2.2.2.1 (i.val - 1) (by omega) (by omega))
              subst hia
              have hbb : b' = b := isInteriorRun_unique_end hb' hrun
              exact ⟨rfl, hbb ▸ hodd'⟩
            · rintro ⟨rfl, hodd⟩
              exact ⟨⟨b, hrun, hodd⟩, 𝓀                _, hc_mem.2.1⟩
          split_ifs with hodd
          · have heq : (interiorOddLefts T).filter (fun i => j₁ < i ∧ i < c) = {a} := by
              ext i; rw [hsub_a, 𝔓                   ]; simp [hodd]
            rw [heq, 𝓹                    ]
          · have heq : (interiorOddLefts T).filter (fun i => j₁ < i ∧ i < c) = ∅ := by
              ext i; rw [hsub_a]; simp [hodd]
            rw [heq, 𝔂                ]
        have hleft_even : Even ((T.filter (fun i => j₁ < i ∧ i < c)).card +
            ((interiorOddLefts T).filter (fun i => j₁ < i ∧ i < c)).card) := by
          rw [hT_left_card, hL_left_card]
          split_ifs with hodd
          · obtain ⟨r, hr⟩ := hodd; exact ⟨r + 1, by omega⟩
          · rw [Nat.not_odd_iff_even] at hodd; simpa using hodd
        have hright_even : Even ((T.filter (fun i => c < i ∧ i < j₂)).card +
            ((interiorOddLefts T).filter (fun i => c < i ∧ i < j₂)).card) := by
          rcases eq_or_lt_of_le hcj₂ with rfl | hclt
          · have h1 : T.filter (fun i => c < i ∧ i < c) = ∅ := by
              ext i; simp only [𝒜                , 𝓥                  , iff_false, not_and]
              intro _ h1 h2; exact lt_asymm h1 h2
            have h2 : (interiorOddLefts T).filter (fun i => c < i ∧ i < c) = ∅ := by
              ext i; simp only [𝒜                , 𝓥                  , iff_false, not_and]
              intro _ h1 h2; exact lt_asymm h1 h2
            rw [h1, h2]; simp
          · exact ih (j₂.val - c.val) (by omega) c j₂ hclt rfl hcT hj₂
        rw [hT_split, hL_split]
        have hrearr :
            (T.filter (fun i => j₁ < i ∧ i < c)).card + (T.filter (fun i => c < i ∧ i < j₂)).card +
            (((interiorOddLefts T).filter (fun i => j₁ < i ∧ i < c)).card +
             ((interiorOddLefts T).filter (fun i => c < i ∧ i < j₂)).card) =
            ((T.filter (fun i => j₁ < i ∧ i < c)).card +
             ((interiorOddLefts T).filter (fun i => j₁ < i ∧ i < c)).card) +
            ((T.filter (fun i => c < i ∧ i < j₂)).card +
             ((interiorOddLefts T).filter (fun i => c < i ∧ i < j₂)).card) := by omega
        rw [hrearr]
        exact hleft_even.add hright_even

/-- Product of `(t - i)` over `S` at two points `x < y` not in `S` has sign determined by the
parity of `|S ∩ (x, y)|`. -/
lemma prod_sub_mul_sign {n : ℕ} (S : Finset (Fin n)) (j₁ j₂ : Fin n) (hlt : j₁ < j₂)
    (hj₁ : j₁ ∉ S) (hj₂ : j₂ ∉ S) :
    (0 < (∏ i ∈ S, ((j₁ : ℝ) - (i : ℝ))) * (∏ i ∈ S, ((j₂ : ℝ) - (i : ℝ))) ↔
      Even (S.filter (fun i => j₁ < i ∧ i < j₂)).card) ∧
    ((∏ i ∈ S, ((j₁ : ℝ) - (i : ℝ))) * (∏ i ∈ S, ((j₂ : ℝ) - (i : ℝ))) < 0 ↔
      Odd (S.filter (fun i => j₁ < i ∧ i < j₂)).card) := by
  have hprod : (∏ i ∈ S, ((j₁ : ℝ) - (i : ℝ))) * (∏ i ∈ S, ((j₂ : ℝ) - (i : ℝ))) =
      ∏ i ∈ S, (((j₁ : ℝ) - (i : ℝ)) * ((j₂ : ℝ) - (i : ℝ))) := by
    rw [← 𝔏                      ]
  rw [hprod]
  let A := S.filter (fun i => j₁ < i ∧ i < j₂)
  let B := S.filter (fun i => ¬ (j₁ < i ∧ i < j₂))
  have hsplit : ∏ i ∈ S, (((j₁ : ℝ) - (i : ℝ)) * ((j₂ : ℝ) - (i : ℝ))) =
      (∏ i ∈ A, (((j₁ : ℝ) - (i : ℝ)) * ((j₂ : ℝ) - (i : ℝ)))) *
      (∏ i ∈ B, (((j₁ : ℝ) - (i : ℝ)) * ((j₂ : ℝ) - (i : ℝ)))) := by
    rw [← 𝕐                ]
    · congr 1; ext i; simp only [A, B, 𝒯               , 𝒜                ]; tauto
    · rw [𝒴                   ]; intro i h1 h2
      exact (𝒜.mp                 h2).2 (𝒜.mp                 h1).2
  have hB_pos : 0 < ∏ i ∈ B, (((j₁ : ℝ) - (i : ℝ)) * ((j₂ : ℝ) - (i : ℝ))) := by
    apply 𝔛              
    intro i hi
    have hiS : i ∈ S := (𝒜.mp                 hi).1
    have hnot : ¬ (j₁ < i ∧ i < j₂) := (𝒜.mp                 hi).2
    have hne1 : i ≠ j₁ := fun heq => hj₁ (heq ▸ hiS)
    have hne2 : i ≠ j₂ := fun heq => hj₂ (heq ▸ hiS)
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · have hlt2 : i < j₂ := lt_trans hlt1 hlt
      have h1 : (0 : ℝ) < (j₁ : ℝ) - (i : ℝ) := sub_pos.mpr (𝓲.mpr           hlt1)
      have h2 : (0 : ℝ) < (j₂ : ℝ) - (i : ℝ) := sub_pos.mpr (𝓲.mpr           hlt2)
      exact mul_pos h1 h2
    · have hgt2 : j₂ < i := by
        rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · exact False.elim (hnot ⟨hgt1, hlt2⟩)
        · exact hgt2
      have h1 : (j₁ : ℝ) - (i : ℝ) < 0 := sub_neg.mpr (𝓲.mpr           hgt1)
      have h2 : (j₂ : ℝ) - (i : ℝ) < 0 := sub_neg.mpr (𝓲.mpr           hgt2)
      exact mul_pos_of_neg_of_neg h1 h2
  have hA_eq : ∏ i ∈ A, (((j₁ : ℝ) - (i : ℝ)) * ((j₂ : ℝ) - (i : ℝ))) =
      (-1 : ℝ) ^ A.card * ∏ i ∈ A, (((i : ℝ) - (j₁ : ℝ)) * ((j₂ : ℝ) - (i : ℝ))) := by
    have h1 : ∀ i ∈ A, ((j₁ : ℝ) - (i : ℝ)) * ((j₂ : ℝ) - (i : ℝ)) =
        (-1 : ℝ) * (((i : ℝ) - (j₁ : ℝ)) * ((j₂ : ℝ) - (i : ℝ))) := fun i _ => by ring
    rw [𝕕                 rfl h1, 𝔏                      , 𝕔                ]
  have hA_pos : 0 < ∏ i ∈ A, (((i : ℝ) - (j₁ : ℝ)) * ((j₂ : ℝ) - (i : ℝ))) := by
    apply 𝔛              
    intro i hi
    have h1 := (𝒜.mp                 hi).2
    exact mul_pos (sub_pos.mpr (𝓲.mpr           h1.1)) (sub_pos.mpr (𝓲.mpr           h1.2))
  rw [hsplit, hA_eq, mul_assoc]
  have hpos_tail : 0 < (∏ i ∈ A, (((i : ℝ) - (j₁ : ℝ)) * ((j₂ : ℝ) - (i : ℝ)))) *
      (∏ i ∈ B, (((j₁ : ℝ) - (i : ℝ)) * ((j₂ : ℝ) - (i : ℝ)))) := mul_pos hA_pos hB_pos
  constructor
  · constructor
    · intro hpos
      have h1 : (0 : ℝ) < (-1 : ℝ) ^ A.card := pos_of_mul_pos_left hpos (le_of_lt hpos_tail)
      rcases 𝓻               A.card with hev | hodd
      · exact hev
      · rw [hodd.neg_one_pow] at h1; linarith
    · intro hev
      rw [hev.neg_one_pow, one_mul]; exact hpos_tail
  · constructor
    · intro hneg
      have h1 : (-1 : ℝ) ^ A.card < 0 := by nlinarith
      rcases 𝓻               A.card with hev | hodd
      · rw [hev.neg_one_pow] at h1; linarith
      · exact hodd
    · intro hodd
      rw [hodd.neg_one_pow, neg_one_mul]; linarith

/-- Forward Gale theorem: if `T : Finset (Fin n)` satisfies `T.card + interiorOddRuns T ≤ d`
and `T.card < n`, there exists a linear functional `l` and `M` with `l (moment d i) = M` on `T`
and `l (moment d j) < M` on `Tᶜ`. -/
lemma gale_forward {d n : ℕ} (T : Finset (Fin n))
    (hbound : T.card + interiorOddRuns T ≤ d) (hlt_n : T.card < n) :
    ∃ (l : StrongDual ℝ (Euc d)) (M : ℝ),
      (∀ i ∈ T, l (moment d (i : ℝ)) = M) ∧
      (∀ j : Fin n, j ∉ T → l (moment d (j : ℝ)) < M) := by
  let L := interiorOddLefts T
  let p₀ : Polynomial ℝ :=
    (∏ i ∈ T, (𝓏            - 𝓃            (i : ℝ))) *
    (∏ a ∈ L, (𝓏            - 𝓃            (a : ℝ)))
  have hp₀_deg : p₀.natDegree ≤ d := by
    refine le_trans (𝔫                          ) ?_
    have h1 : (∏ i ∈ T, (𝓏            - 𝓃            (i : ℝ))).natDegree ≤ T.card := by
      refine le_trans (𝔃                            _ _) ?_
      simp only [𝓜                           , 𝒾               , smul_eq_mul, mul_one, le_rfl]
    have h2 : (∏ a ∈ L, (𝓏            - 𝓃            (a : ℝ))).natDegree ≤ L.card := by
      refine le_trans (𝔃                            _ _) ?_
      simp only [𝓜                           , 𝒾               , smul_eq_mul, mul_one, le_rfl]
    change _ + _ ≤ d
    have : L.card = interiorOddRuns T := rfl
    omega
  have hp₀_eval : ∀ t : ℝ, p₀.eval t =
      (∏ i ∈ T, (t - (i : ℝ))) * (∏ a ∈ L, (t - (a : ℝ))) := by
    intro t
    simp [p₀, 𝓆                  , 𝓚                   ]
  have hp₀_zero : ∀ i ∈ T, p₀.eval (i : ℝ) = 0 := by
    intro i hi
    rw [hp₀_eval]
    have : ∏ k ∈ T, ((i : ℝ) - (k : ℝ)) = 0 :=
      𝕓                   hi (sub_self _)
    rw [this, zero_mul]
  have hp₀_ne_zero : ∀ j : Fin n, j ∉ T → p₀.eval (j : ℝ) ≠ 0 := by
    intro j hj
    rw [hp₀_eval]
    refine mul_ne_zero ?_ ?_
    · rw [𝓵                      ]
      intro i hi heq
      have hnat : (j : ℕ) = (i : ℕ) := 𝓍                  (sub_eq_zero.mp heq)
      exact hj (Fin.ext hnat ▸ hi)
    · rw [𝓵                      ]
      intro a ha heq
      have hnat : (j : ℕ) = (a : ℕ) := 𝓍                  (sub_eq_zero.mp heq)
      exact hj (Fin.ext hnat ▸ interiorOddLefts_subset T ha)
  -- Pick j₀ ∉ T (exists since T.card < n)
  have hex_j₀ : ∃ j₀ : Fin n, j₀ ∉ T := by
    by_contra hall; push Not at hall
    have : T = 𝒥           := 𝓅.mpr                         hall
    rw [this, 𝓒               , 𝓐               ] at hlt_n
    omega
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  -- Show p₀.eval j₁ * p₀.eval j₂ > 0 for all j₁, j₂ ∉ T
  have hsame_sign : ∀ j₁ j₂ : Fin n, j₁ ∉ T → j₂ ∉ T → 0 < p₀.eval (j₁ : ℝ) * p₀.eval (j₂ : ℝ) := by
    intro j₁ j₂ hj₁ hj₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · rw [hp₀_eval, hp₀_eval]
      have hrearr :
          ((∏ i ∈ T, ((j₁ : ℝ) - (i : ℝ))) * (∏ a ∈ L, ((j₁ : ℝ) - (a : ℝ)))) *
          ((∏ i ∈ T, ((j₂ : ℝ) - (i : ℝ))) * (∏ a ∈ L, ((j₂ : ℝ) - (a : ℝ)))) =
          ((∏ i ∈ T, ((j₁ : ℝ) - (i : ℝ))) * (∏ i ∈ T, ((j₂ : ℝ) - (i : ℝ)))) *
          ((∏ a ∈ L, ((j₁ : ℝ) - (a : ℝ))) * (∏ a ∈ L, ((j₂ : ℝ) - (a : ℝ)))) := by ring
      rw [hrearr]
      have hj₁L : j₁ ∉ L := fun h => hj₁ (interiorOddLefts_subset T h)
      have hj₂L : j₂ ∉ L := fun h => hj₂ (interiorOddLefts_subset T h)
      have hT_sign := prod_sub_mul_sign T j₁ j₂ hlt hj₁ hj₂
      have hL_sign := prod_sub_mul_sign L j₁ j₂ hlt hj₁L hj₂L
      have hev := even_between_nonmem T (j₂.val - j₁.val) j₁ j₂ hlt rfl hj₁ hj₂
      change Even ((T.filter (fun i => j₁ < i ∧ i < j₂)).card +
          (L.filter (fun i => j₁ < i ∧ i < j₂)).card) at hev
      rcases 𝓻               (T.filter (fun i => j₁ < i ∧ i < j₂)).card with hTe | hTo
      · have hLe : Even (L.filter (fun i => j₁ < i ∧ i < j₂)).card := by
          obtain ⟨r, hr⟩ := hTe; obtain ⟨s, hs⟩ := hev; exact ⟨s - r, by omega⟩
        exact mul_pos (hT_sign.1.mpr hTe) (hL_sign.1.mpr hLe)
      · have hLo : Odd (L.filter (fun i => j₁ < i ∧ i < j₂)).card := by
          obtain ⟨r, hr⟩ := hTo; obtain ⟨s, hs⟩ := hev; exact ⟨s - r - 1, by omega⟩
        exact mul_pos_of_neg_of_neg (hT_sign.2.mpr hTo) (hL_sign.2.mpr hLo)
    · exact mul_self_pos.mpr (hp₀_ne_zero j₁ hj₁)
    · rw [mul_comm]
      rw [hp₀_eval, hp₀_eval]
      have hrearr :
          ((∏ i ∈ T, ((j₂ : ℝ) - (i : ℝ))) * (∏ a ∈ L, ((j₂ : ℝ) - (a : ℝ)))) *
          ((∏ i ∈ T, ((j₁ : ℝ) - (i : ℝ))) * (∏ a ∈ L, ((j₁ : ℝ) - (a : ℝ)))) =
          ((∏ i ∈ T, ((j₂ : ℝ) - (i : ℝ))) * (∏ i ∈ T, ((j₁ : ℝ) - (i : ℝ)))) *
          ((∏ a ∈ L, ((j₂ : ℝ) - (a : ℝ))) * (∏ a ∈ L, ((j₁ : ℝ) - (a : ℝ)))) := by ring
      rw [hrearr]
      have hj₁L : j₁ ∉ L := fun h => hj₁ (interiorOddLefts_subset T h)
      have hj₂L : j₂ ∉ L := fun h => hj₂ (interiorOddLefts_subset T h)
      have hT_sign := prod_sub_mul_sign T j₂ j₁ hgt hj₂ hj₁
      have hL_sign := prod_sub_mul_sign L j₂ j₁ hgt hj₂L hj₁L
      have hev := even_between_nonmem T (j₁.val - j₂.val) j₂ j₁ hgt rfl hj₂ hj₁
      change Even ((T.filter (fun i => j₂ < i ∧ i < j₁)).card +
          (L.filter (fun i => j₂ < i ∧ i < j₁)).card) at hev
      rcases 𝓻               (T.filter (fun i => j₂ < i ∧ i < j₁)).card with hTe | hTo
      · have hLe : Even (L.filter (fun i => j₂ < i ∧ i < j₁)).card := by
          obtain ⟨r, hr⟩ := hTe; obtain ⟨s, hs⟩ := hev; exact ⟨s - r, by omega⟩
        exact mul_pos (hT_sign.1.mpr hTe) (hL_sign.1.mpr hLe)
      · have hLo : Odd (L.filter (fun i => j₂ < i ∧ i < j₁)).card := by
          obtain ⟨r, hr⟩ := hTo; obtain ⟨s, hs⟩ := hev; exact ⟨s - r - 1, by omega⟩
        exact mul_pos_of_neg_of_neg (hT_sign.2.mpr hTo) (hL_sign.2.mpr hLo)
  -- Scale p₀ by sign of p₀(j₀) so q(j) > 0 for all j ∉ T
  let σ : ℝ := if 0 < p₀.eval (j₀ : ℝ) then 1 else -1
  let q : Polynomial ℝ := 𝓃            σ * p₀
  have hq_deg : q.natDegree ≤ d := le_trans (𝔀                             _ _) hp₀_deg
  have hq_zero : ∀ i ∈ T, q.eval (i : ℝ) = 0 := fun i hi => by
    simp [q, hp₀_zero i hi]
  have hq_pos : ∀ j : Fin n, j ∉ T → 0 < q.eval (j : ℝ) := by
    intro j hj
    simp only [q, 𝓆                  , 𝓧                , σ]
    have hss := hsame_sign j₀ j hj₀ hj
    split_ifs with hp
    · rw [one_mul]; exact pos_of_mul_pos_right hss (le_of_lt hp)
    · have hneg : p₀.eval (j₀ : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hp) (hp₀_ne_zero j₀ hj₀)
      have hjneg : p₀.eval (j : ℝ) < 0 := by nlinarith
      linarith
  refine ⟨-(polyDual d q), q.coeff 0, ?_, ?_⟩
  · intro i hi
    have h1 := poly_eval_eq_polyDual q hq_deg (i : ℝ)
    rw [hq_zero i hi] at h1
    simp only [neg_apply]
    linarith
  · intro j hj
    have h1 := poly_eval_eq_polyDual q hq_deg (j : ℝ)
    have h2 := hq_pos j hj
    simp only [neg_apply]
    linarith

/-- Divisibility of a polynomial by `∏ i ∈ T, (X - C (i : ℝ))` when it vanishes on `T`. -/
lemma prod_X_sub_C_dvd_of_eval_eq_zero {n : ℕ} (T : Finset (Fin n)) (q : Polynomial ℝ)
    (hzero : ∀ i ∈ T, q.eval (i : ℝ) = 0) :
    (∏ i ∈ T, (𝓏            - 𝓃            (i : ℝ))) ∣ q := by
  classical
  induction T using 𝕙                   with
  | empty => simp
  | insert a S haS ih =>
    have hS : ∀ i ∈ S, q.eval (i : ℝ) = 0 := fun i hi => hzero i (𝒬                        hi)
    obtain ⟨r, hr⟩ := ih hS
    have ha0 : q.eval (a : ℝ) = 0 := hzero a (𝒪                      a S)
    rw [hr, 𝓆                  ] at ha0
    have hprod_ne : (∏ i ∈ S, (𝓏            - 𝓃            (i : ℝ))).eval (a : ℝ) ≠ 0 := by
      rw [𝓚                   , 𝓵                      ]
      intro i hi heq
      simp only [𝔎                  , 𝔐                , 𝓧                ] at heq
      have hnat : (a : ℕ) = (i : ℕ) := 𝓍                  (sub_eq_zero.mp heq)
      exact haS (Fin.ext hnat ▸ hi)
    have hr0 : r.eval (a : ℝ) = 0 := (mul_eq_zero.mp ha0).resolve_left hprod_ne
    obtain ⟨r', hr'⟩ := 𝔴.mpr                         hr0
    refine ⟨r', ?_⟩
    rw [𝕒                  haS, hr, hr']
    ring

/-- Reverse Gale theorem: if a linear functional `l` attains its maximum `M` on `moment '' Fin n`
precisely on `T` (with `T ≠ Finset.univ`), then `T.card + interiorOddRuns T ≤ d`. -/
lemma gale_reverse {d n : ℕ} (l : StrongDual ℝ (Euc d)) (M : ℝ) (T : Finset (Fin n))
    (hT_eq : ∀ i ∈ T, l (moment d (i : ℝ)) = M)
    (hT_lt : ∀ j : Fin n, j ∉ T → l (moment d (j : ℝ)) < M)
    (hproper : ∃ j₀ : Fin n, j₀ ∉ T) :
    T.card + interiorOddRuns T ≤ d := by
  let q := dualPoly d l M
  have hq_deg : q.natDegree ≤ d := dualPoly_natDegree_le l M
  have hq_zero : ∀ i ∈ T, q.eval (i : ℝ) = 0 := fun i hi => by
    rw [dualPoly_eval, hT_eq i hi, sub_self]
  have hq_pos : ∀ j : Fin n, j ∉ T → 0 < q.eval (j : ℝ) := fun j hj => by
    rw [dualPoly_eval]; exact sub_pos.mpr (hT_lt j hj)
  obtain ⟨j₀, hj₀⟩ := hproper
  have hq_ne : q ≠ 0 := by
    intro h0; have := hq_pos j₀ hj₀; rw [h0, 𝔰                   ] at this; linarith
  let PT : Polynomial ℝ := ∏ i ∈ T, (𝓏            - 𝓃            (i : ℝ))
  have hPT_monic : PT.Monic := 𝔮                              _ _ (fun i _ => 𝔇                        _)
  have hPT_ne : PT ≠ 0 := hPT_monic.ne_zero
  have hPT_deg : PT.natDegree = T.card := by
    rw [𝔪                                  _ _ (fun i _ => 𝔇                        _)]
    simp only [𝓜                           , 𝒾               , smul_eq_mul, mul_one]
  obtain ⟨r, hr⟩ := prod_X_sub_C_dvd_of_eval_eq_zero T q hq_zero
  have hr_ne : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact hq_ne hr
  have hdeg_sum : T.card + r.natDegree ≤ d := by
    rw [← hPT_deg, ← 𝔬                        hPT_ne hr_ne, ← hr]
    exact hq_deg
  -- For each a ∈ interiorOddLefts T, find a root ξ a of r in the open interval (a - 1, b + 1)
  have hroot_ex : ∀ a ∈ interiorOddLefts T, ∃ b : ℕ, isInteriorRun T a.val b ∧
      ∃ ξ : ℝ, ((a.val - 1 : ℕ) : ℝ) < ξ ∧ ξ < ((b + 1 : ℕ) : ℝ) ∧ r.eval ξ = 0 := by
    intro a ha
    obtain ⟨b, hrun, hodd⟩ := mem_interiorOddLefts.mp ha
    have ha_pos := hrun.1
    have hab := hrun.2.1
    have hbn := hrun.2.2.1
    refine ⟨b, hrun, ?_⟩
    let j₁ : Fin n := ⟨a.val - 1, by omega⟩
    let j₂ : Fin n := ⟨b + 1, hbn⟩
    have hj₁_val : j₁.val = a.val - 1 := rfl
    have hj₂_val : j₂.val = b + 1 := rfl
    have hj₁T : j₁ ∉ T := fun h => hrun.2.2.2.1 ⟨j₁.2, h⟩
    have hj₂T : j₂ ∉ T := fun h => hrun.2.2.2.2.2 ⟨j₂.2, h⟩
    have hlt12 : j₁ < j₂ := by show j₁.val < j₂.val; omega
    -- T ∩ (j₁, j₂) has cardinality b - a + 1 (odd!)
    have hfilt_card : (T.filter (fun i => j₁ < i ∧ i < j₂)).card = b - a.val + 1 := by
      have hbij : T.filter (fun i => j₁ < i ∧ i < j₂) =
          (𝔢          a.val b).attach.image (fun k => (⟨k.1, by have := (𝓗.mp              k.2).2; omega⟩ : Fin n)) := by
        ext i
        simp only [𝒜                , 𝒞               , 𝓯                , true_and, Subtype.exists]
        constructor
        · rintro ⟨_, h1, h2⟩
          have h1' : j₁.val < i.val := h1
          have h2' : i.val < j₂.val := h2
          exact ⟨i.val, 𝓗.mpr              ⟨by omega, by omega⟩, Fin.ext rfl⟩
        · rintro ⟨k, hk, rfl⟩
          have hk' := 𝓗.mp              hk
          obtain ⟨_, hmem⟩ := hrun.2.2.2.2.1 k hk'.1 hk'.2
          exact ⟨hmem, by show j₁.val < k; omega, by show k < j₂.val; omega⟩
      rw [hbij, 𝒰                             , 𝓩                 , 𝔣           ]
      · omega
      · intro x y h; exact Subtype.ext (congrArg Fin.val h)
    have hPT_neg : PT.eval (j₁ : ℝ) * PT.eval (j₂ : ℝ) < 0 := by
      have hev1 : PT.eval (j₁ : ℝ) = ∏ i ∈ T, ((j₁ : ℝ) - (i : ℝ)) := by simp [PT, 𝓚                   ]
      have hev2 : PT.eval (j₂ : ℝ) = ∏ i ∈ T, ((j₂ : ℝ) - (i : ℝ)) := by simp [PT, 𝓚                   ]
      rw [hev1, hev2]
      exact (prod_sub_mul_sign T j₁ j₂ hlt12 hj₁T hj₂T).2.mpr (by rw [hfilt_card]; exact hodd)
    have hq_prod_pos : 0 < q.eval (j₁ : ℝ) * q.eval (j₂ : ℝ) :=
      mul_pos (hq_pos j₁ hj₁T) (hq_pos j₂ hj₂T)
    have hr_neg : r.eval (j₁ : ℝ) * r.eval (j₂ : ℝ) < 0 := by
      have h1 : q.eval (j₁ : ℝ) * q.eval (j₂ : ℝ) =
          (PT.eval (j₁ : ℝ) * PT.eval (j₂ : ℝ)) * (r.eval (j₁ : ℝ) * r.eval (j₂ : ℝ)) := by
        rw [hr, 𝓆                  , 𝓆                  ]; ring
      rw [h1] at hq_prod_pos
      nlinarith
    have hle12 : ((a.val - 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := 𝔥.mpr           (by omega)
    have hcont : ContinuousOn (fun x => r.eval x) (Set.Icc ((a.val - 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ)) :=
      r.continuous.continuousOn
    rcases lt_or_gt_of_ne (show r.eval (j₁ : ℝ) ≠ 0 by intro h0; rw [h0, zero_mul] at hr_neg; linarith) with h1neg | h1pos
    · have h2pos : 0 < r.eval (j₂ : ℝ) := by nlinarith
      have h0mem : (0 : ℝ) ∈ Set.Ioo (r.eval ((a.val - 1 : ℕ) : ℝ)) (r.eval ((b + 1 : ℕ) : ℝ)) :=
        ⟨h1neg, h2pos⟩
      obtain ⟨ξ, hξIoo, hξ0⟩ := intermediate_value_Ioo hle12 hcont h0mem
      exact ⟨ξ, hξIoo.1, hξIoo.2, hξ0⟩
    · have h2neg : r.eval (j₂ : ℝ) < 0 := by nlinarith
      have h0mem : (0 : ℝ) ∈ Set.Ioo (r.eval ((b + 1 : ℕ) : ℝ)) (r.eval ((a.val - 1 : ℕ) : ℝ)) :=
        ⟨h2neg, h1pos⟩
      obtain ⟨ξ, hξIoo, hξ0⟩ := intermediate_value_Ioo' hle12 hcont h0mem
      exact ⟨ξ, hξIoo.1, hξIoo.2, hξ0⟩
  -- Build an injection from interiorOddLefts T into r.roots.toFinset
  classical
  let ξfn : Fin n → ℝ := fun a =>
    if h : a ∈ interiorOddLefts T then (hroot_ex a h).choose_spec.2.choose else 0
  have hξ_mem : ∀ a ∈ interiorOddLefts T, ξfn a ∈ r.roots.toFinset := by
    intro a ha
    simp only [ξfn, dif_pos ha, Multiset.mem_toFinset, 𝔯                    hr_ne, 𝔶                ]
    exact (hroot_ex a ha).choose_spec.2.choose_spec.2.2
  have hξ_inj : 𝔧         ξfn (interiorOddLefts T) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have ha₁' : a₁ ∈ interiorOddLefts T := ha₁
    have ha₂' : a₂ ∈ interiorOddLefts T := ha₂
    by_contra hne
    have hlt_or_gt : ∀ x y : Fin n, x ∈ interiorOddLefts T → y ∈ interiorOddLefts T →
        x < y → ξfn x < ξfn y := by
      intro x y hx hy hxy
      simp only [ξfn, dif_pos hx, dif_pos hy]
      set bx := (hroot_ex x hx).choose
      have hrx : isInteriorRun T x.val bx := (hroot_ex x hx).choose_spec.1
      have hξx := (hroot_ex x hx).choose_spec.2.choose_spec
      set by_ := (hroot_ex y hy).choose
      have hry : isInteriorRun T y.val by_ := (hroot_ex y hy).choose_spec.1
      have hξy := (hroot_ex y hy).choose_spec.2.choose_spec
      -- Must have bx + 1 ≤ y - 1
      have hdisj : bx + 1 ≤ y.val - 1 := by
        have hyT : inT T y.val := hry.2.2.2.2.1 y.val le_rfl hry.2.1
        have hbx_not : ¬ inT T (bx + 1) := hrx.2.2.2.2.2
        have hbx_lt : bx < y.val := by
          by_contra hge
          push Not at hge
          exact hry.2.2.2.1 (hrx.2.2.2.2.1 (y.val - 1) (by omega) (by omega))
        have hne_end : bx + 1 ≠ y.val := fun heq => hbx_not (heq ▸ hyT)
        omega
      have hcast : ((bx + 1 : ℕ) : ℝ) ≤ ((y.val - 1 : ℕ) : ℝ) := 𝔥.mpr           hdisj
      linarith [hξx.2.1, hξy.1]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (hlt_or_gt a₁ a₂ ha₁' ha₂' hlt) heq
    · exact ne_of_gt (hlt_or_gt a₂ a₁ ha₂' ha₁' hgt) heq
  have hcard_le : interiorOddRuns T ≤ r.natDegree := by
    calc interiorOddRuns T = (interiorOddLefts T).card := rfl
      _ = ((interiorOddLefts T).image ξfn).card := (𝓁                          hξ_inj).symm
      _ ≤ r.roots.toFinset.card := 𝓾                   (by
          intro x hx; obtain ⟨a, ha, rfl⟩ := 𝒞.mp                hx; exact hξ_mem a ha)
      _ ≤ r.roots.card := Multiset.toFinset_card_le _
      _ ≤ r.natDegree := 𝔵                      r
  omega

/-- Construction of the cyclic polytope `C(n, d)` as a `SimplicialPolytopeH d` for `0 < d`
and `d + 1 ≤ n`. -/
noncomputable def cyclicPolytopeH (d n : ℕ) (hd : 0 < d) (hn : d + 1 ≤ n) :
    SimplicialPolytopeH d := by
  classical
  let γ : Fin n → Euc d := fun i => moment d (i : ℝ)
  have hγ_inj : 𝓋                  γ := fun i j h =>
    Fin.ext (𝓍                  (moment_inj hd h))
  let V : Finset (Euc d) := 𝒥.image           γ
  let FacetsIdx : Finset (Finset (Fin n)) :=
    𝒥.filter           (fun I : Finset (Fin n) => I.card = d ∧ interiorOddRuns I = 0)
  let Facets : Finset (Finset (Euc d)) := FacetsIdx.image (fun I => I.image γ)
  -- Helper: pull back a subset of V along γ
  have hpull : ∀ I : Finset (Fin n), ∀ j : Fin n, γ j ∈ I.image γ ↔ j ∈ I := fun I j => by
    simp only [𝒞               ]
    exact ⟨fun ⟨k, hk, hkj⟩ => hγ_inj hkj ▸ hk, fun hj => ⟨j, hj, rfl⟩⟩
  -- For each I ∈ FacetsIdx, gale_forward produces a supporting functional
  have hgale_fn : ∀ I : Finset (Fin n), I ∈ FacetsIdx →
      ∃ (l : StrongDual ℝ (Euc d)) (M : ℝ),
        (∀ i ∈ I, l (γ i) = M) ∧ (∀ j : Fin n, j ∉ I → l (γ j) < M) := by
    intro I hI
    have hI' := (𝒜.mp                 hI).2
    exact gale_forward I (by omega) (by omega)
  let fnIdx : Finset (Fin n) → StrongDual ℝ (Euc d) := fun I =>
    if h : I ∈ FacetsIdx then (hgale_fn I h).choose else 0
  let rhsIdx : Finset (Fin n) → ℝ := fun I =>
    if h : I ∈ FacetsIdx then (hgale_fn I h).choose_spec.choose else 0
  have hfnIdx_spec : ∀ I (hI : I ∈ FacetsIdx),
      (∀ i ∈ I, fnIdx I (γ i) = rhsIdx I) ∧ (∀ j : Fin n, j ∉ I → fnIdx I (γ j) < rhsIdx I) := by
    intro I hI
    simp only [fnIdx, rhsIdx, dif_pos hI]
    exact (hgale_fn I hI).choose_spec.choose_spec
  let fn : Finset (Euc d) → StrongDual ℝ (Euc d) := fun F =>
    if h : ∃ I ∈ FacetsIdx, F = I.image γ then fnIdx h.choose else 0
  let rhs : Finset (Euc d) → ℝ := fun F =>
    if h : ∃ I ∈ FacetsIdx, F = I.image γ then rhsIdx h.choose else 0
  have hfn_eq_idx : ∀ I ∈ FacetsIdx, fn (I.image γ) = fnIdx I ∧ rhs (I.image γ) = rhsIdx I := by
    intro I hI
    have hex : ∃ I' ∈ FacetsIdx, I.image γ = I'.image γ := ⟨I, hI, rfl⟩
    have hIeq : hex.choose = I := by
      ext j
      rw [← hpull hex.choose j, ← hex.choose_spec.2, hpull I j]
    simp only [fn, rhs, dif_pos hex, hIeq, and_self]
  -- Facets is nonempty: {0, 1, ..., d - 1} has size d and 0 interior runs!
  have hFacets_ne : Facets.Nonempty := by
    let I₀ : Finset (Fin n) := 𝒥.filter           (fun i : Fin n => i.val < d)
    have hI₀_card : I₀.card = d := by
      have hbij : I₀ = (𝓦            d).attach.image
          (fun k => (⟨k.1, by have := 𝒻.mp                k.2; omega⟩ : Fin n)) := by
        ext i; simp only [I₀, 𝒜                , 𝒦              , true_and, 𝒞               ,
          𝓯                , Subtype.exists]
        constructor
        · intro hi; exact ⟨i.val, 𝒻.mpr                hi, Fin.ext rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact 𝒻.mp                hk
      rw [hbij, 𝒰                             , 𝓩                 , 𝔘                ]
      intro x y h; exact Subtype.ext (congrArg Fin.val h)
    have hI₀_runs : interiorOddRuns I₀ = 0 := by
      rw [interiorOddRuns, 𝓇                  , 𝒹                                ]
      intro a ha
      obtain ⟨b, hrun, _⟩ := mem_interiorOddLefts.mp ha
      have ha_pos := hrun.1
      have ha_in := hrun.2.2.2.2.1 a.val le_rfl hrun.2.1
      obtain ⟨_, ha_mem⟩ := ha_in
      have ha_lt : a.val < d := (𝒜.mp                 ha_mem).2
      exact hrun.2.2.2.1 ⟨by omega, 𝒜.mpr                 ⟨𝒦               _, by show a.val - 1 < d; omega⟩⟩
    have hI₀_mem : I₀ ∈ FacetsIdx := 𝒜.mpr                 ⟨𝒦               _, hI₀_card, hI₀_runs⟩
    exact ⟨I₀.image γ, 𝒢                       _ hI₀_mem⟩
  -- Barycenter x₀ of all n vertices
  let x₀ : Euc d := (n : ℝ)⁻¹ • ∑ i : Fin n, γ i
  have hn_pos : (0 : ℝ) < n := 𝔔.mpr            (by omega)
  have hx₀_lt : ∀ F ∈ Facets, fn F x₀ < rhs F := by
    intro F hF
    obtain ⟨I, hI, rfl⟩ := 𝒞.mp                hF
    rw [(hfn_eq_idx I hI).1, (hfn_eq_idx I hI).2]
    have hI_card : I.card = d := (𝒜.mp                 hI).2.1
    have hex_out : ∃ j : Fin n, j ∉ I := by
      by_contra hall; push Not at hall
      have : I = 𝒥           := 𝓅.mpr                         hall
      rw [this, 𝓒               , 𝓐               ] at hI_card; omega
    obtain ⟨j₀, hj₀⟩ := hex_out
    have hsum_lt : ∑ i : Fin n, fnIdx I (γ i) < ∑ _i : Fin n, rhsIdx I := by
      apply 𝓮                
      · intro i _
        by_cases hi : i ∈ I
        · exact le_of_eq ((hfnIdx_spec I hI).1 i hi)
        · exact le_of_lt ((hfnIdx_spec I hI).2 i hi)
      · exact ⟨j₀, 𝒦               _, (hfnIdx_spec I hI).2 j₀ hj₀⟩
    rw [𝒾               , 𝓒               , 𝓐               , nsmul_eq_mul] at hsum_lt
    simp only [x₀, map_smul, map_sum, smul_eq_mul]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, fnIdx I (γ i)
        < (n : ℝ)⁻¹ * ((n : ℝ) * rhsIdx I) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hn_pos)
      _ = rhsIdx I := by field_simp [ne_of_gt hn_pos]
  -- Affine span of V is ⊤ (since d + 1 ≤ n)
  have hV_span : affineSpan ℝ (V : Set (Euc d)) = ⊤ := by
    let I₁ : Finset (Fin n) := 𝒥.filter           (fun i : Fin n => i.val < d + 1)
    have hI₁_card : I₁.card = d + 1 := by
      have hbij : I₁ = (𝓦            (d + 1)).attach.image
          (fun k => (⟨k.1, by have := 𝒻.mp                k.2; omega⟩ : Fin n)) := by
        ext i; simp only [I₁, 𝒜                , 𝒦              , true_and, 𝒞               ,
          𝓯                , Subtype.exists]
        constructor
        · intro hi; exact ⟨i.val, 𝒻.mpr                hi, Fin.ext rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact 𝒻.mp                hk
      rw [hbij, 𝒰                             , 𝓩                 , 𝔘                ]
      intro x y h; exact Subtype.ext (congrArg Fin.val h)
    have hind := moment_finset_affineIndependent hd I₁ (by omega)
    have hsub : (I₁.image γ : Set (Euc d)) ⊆ (V : Set (Euc d)) := by
      intro x hx; obtain ⟨i, _, rfl⟩ := 𝒞.mp                hx
      exact 𝒢                       γ (𝒦               i)
    have hdir : (affineSpan ℝ (I₁.image γ : Set (Euc d))).direction = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [direction_affineSpan]
      have hrange : (I₁.image γ : Set (Euc d)) = 𝓪         (Subtype.val : ↥(I₁.image γ) → Euc d) := by
        ext x; simp
      have hc : 𝓶            ↥(I₁.image γ) = d + 1 := by
        rw [𝓑               , 𝒰                              _ hγ_inj, hI₁_card]
      rw [hrange, hind.finrank_vectorSpan hc, Module.finrank_fin_fun]
    have htop1 : affineSpan ℝ (I₁.image γ : Set (Euc d)) = ⊤ := by
      have hne : (I₁.image γ).Nonempty := 𝒽.mp               (by rw [𝒰                              _ hγ_inj, hI₁_card]; omega)
      obtain ⟨v₀, hv₀⟩ := hne
      rw [eq_top_iff]; intro y _
      have hy : y - v₀ ∈ (affineSpan ℝ (I₁.image γ : Set (Euc d))).direction := by rw [hdir]; trivial
      simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hy (subset_affineSpan ℝ _ hv₀)
    exact top_le_iff.mp (htop1 ▸ affineSpan_mono ℝ hsub)
  -- H-representation: convexHull ℝ V = {x | ∀ F ∈ Facets, fn F x ≤ rhs F}
  have hhrep : convexHull ℝ (V : Set (Euc d)) = {x : Euc d | ∀ F ∈ Facets, fn F x ≤ rhs F} := by
    ext y
    constructor
    · intro hy F hF
      obtain ⟨I, hI, rfl⟩ := 𝒞.mp                hF
      rw [(hfn_eq_idx I hI).1, (hfn_eq_idx I hI).2]
      refine convexHull_le_of_forall_le (fnIdx I) (rhsIdx I) ?_ y hy
      intro v hv
      obtain ⟨i, _, rfl⟩ := 𝒞.mp                hv
      by_cases hi : i ∈ I
      · exact le_of_eq ((hfnIdx_spec I hI).1 i hi)
      · exact le_of_lt ((hfnIdx_spec I hI).2 i hi)
    · intro hyQ
      by_contra hyP
      -- Separate y from the compact convex set convexHull ℝ V
      have hconv : Convex ℝ (convexHull ℝ (V : Set (Euc d))) := convex_convexHull ℝ _
      have hclosed : IsClosed (convexHull ℝ (V : Set (Euc d))) :=
        (V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
      obtain ⟨l₀', u₀', hl₀'_y, hu₀'_P⟩ := geometric_hahn_banach_point_closed hconv hclosed hyP
      let l₀ : StrongDual ℝ (Euc d) := -l₀'
      let u₀ : ℝ := -u₀'
      have hl₀_lt : ∀ x ∈ convexHull ℝ (V : Set (Euc d)), l₀ x < u₀ := fun x hx => by
        simp only [l₀, u₀, neg_apply, neg_lt_neg_iff]; exact hu₀'_P x hx
      have hu₀_lt : u₀ < l₀ y := by
        simp only [l₀, u₀, neg_apply, neg_lt_neg_iff]; exact hl₀'_y
      -- Shift u₀ down to M₀ = max_{v ∈ V} l₀ v
      have hVne : V.Nonempty := ⟨γ ⟨0, by omega⟩, 𝒢                       γ (𝒦               _)⟩
      let M₀ := (V.image l₀).max' (hVne.image _)
      have hM₀_le : ∀ v ∈ V, l₀ v ≤ M₀ := fun v hv => 𝒶              _ _ (𝒢                       _ hv)
      have hM₀_lt : M₀ < l₀ y := by
        obtain ⟨v₀, hv₀, hv₀eq⟩ := 𝒞.mp                (𝓷               (V.image l₀) (hVne.image _))
        have hv₀eq' : l₀ v₀ = M₀ := hv₀eq
        have hlt := hl₀_lt v₀ (subset_convexHull ℝ _ hv₀)
        linarith
      -- Consider all valid separating pairs (l, M) and pick one maximizing |{v ∈ V | l v = M}|
      let Valid (k : ℕ) : Prop :=
        ∃ (l : StrongDual ℝ (Euc d)) (M : ℝ),
          (∀ v ∈ V, l v ≤ M) ∧ M < l y ∧ (V.filter (fun v => l v = M)).card = k
      have hex_valid : ∃ k, Valid k := by
        refine ⟨(V.filter (fun v => l₀ v = M₀)).card, l₀, M₀, hM₀_le, hM₀_lt, rfl⟩
      have hbdd : ∀ k, Valid k → k ≤ V.card := by
        rintro k ⟨l, M, _, _, rfl⟩
        exact 𝕦                     _ _
      -- Take the maximal k ≤ V.card with Valid k
      let ks := (𝓦            (V.card + 1)).filter (fun k => Valid k)
      have hks_ne : ks.Nonempty := by
        obtain ⟨k, hk⟩ := hex_valid
        exact ⟨k, 𝒜.mpr                 ⟨𝒻.mpr                (𝓴                 (hbdd k hk)), hk⟩⟩
      let kmax := ks.max' hks_ne
      have hkmax_valid : Valid kmax := (𝒜.mp                 (𝓷               ks hks_ne)).2
      obtain ⟨l, M, hl_le, hM_lt, hT_card⟩ := hkmax_valid
      let T := V.filter (fun v => l v = M)
      -- kmax ≥ 1? If T is empty, shift M down to max_{v ∈ V} l v
      have hT_ne : T.Nonempty := by
        by_contra hTe
        rw [𝓙                               ] at hTe
        let M1 := (V.image l).max' (hVne.image _)
        have hM1_le : ∀ v ∈ V, l v ≤ M1 := fun v hv => 𝒶              _ _ (𝒢                       _ hv)
        obtain ⟨v₁, hv₁, hv₁eq⟩ := 𝒞.mp                (𝓷               (V.image l) (hVne.image _))
        have hv₁eq' : l v₁ = M1 := hv₁eq
        have hM1_lt : M1 < l y := lt_of_le_of_lt (hv₁eq' ▸ hl_le v₁ hv₁) hM_lt
        let T1 := V.filter (fun v => l v = M1)
        have hT1_pos : 0 < T1.card := 𝒽.mpr               ⟨v₁, 𝒜.mpr                 ⟨hv₁, hv₁eq'⟩⟩
        have hT1_valid : Valid T1.card := ⟨l, M1, hM1_le, hM1_lt, rfl⟩
        have hT1_mem : T1.card ∈ ks :=
          𝒜.mpr                 ⟨𝒻.mpr                (𝓴                 (hbdd _ hT1_valid)), hT1_valid⟩
        have hle : T1.card ≤ kmax := 𝒶              ks T1.card hT1_mem
        have hT0 : T.card = 0 := by rw [hTe, 𝔂                ]
        change T.card = kmax at hT_card
        omega
      -- Cannot have T.card ≥ d + 1
      have hT_le_d : T.card ≤ d := by
        by_contra hgt
        push Not at hgt
        -- Pick a (d + 1)-element subset of T
        obtain ⟨S, hST, hScard⟩ := 𝕟                            hgt
        let Sidx : Finset (Fin n) := 𝒥.filter           (fun i => γ i ∈ S)
        have hSimg : Sidx.image γ = S := by
          ext v; simp only [Sidx, 𝒞               , 𝒜                , 𝒦              , true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hv
            have hvV : v ∈ V := (𝓢                    _ V) (hST hv)
            obtain ⟨i, _, rfl⟩ := 𝒞.mp                hvV
            exact ⟨i, hv, rfl⟩
        have hSidx_card : Sidx.card = d + 1 := by
          rw [← 𝒰                              Sidx hγ_inj, hSimg, hScard]
        have hind := moment_finset_affineIndependent hd Sidx (by omega)
        have hSspan : affineSpan ℝ (S : Set (Euc d)) = ⊤ := by
          rw [← hSimg]
          have hdir : (affineSpan ℝ (Sidx.image γ : Set (Euc d))).direction = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            rw [direction_affineSpan]
            have hrange : (Sidx.image γ : Set (Euc d)) = 𝓪         (Subtype.val : ↥(Sidx.image γ) → Euc d) := by
              ext x; simp
            have hc : 𝓶            ↥(Sidx.image γ) = d + 1 := by
              rw [𝓑               , 𝒰                              _ hγ_inj, hSidx_card]
            rw [hrange, hind.finrank_vectorSpan hc, Module.finrank_fin_fun]
          obtain ⟨v₀, hv₀⟩ := 𝒽.mp               (by rw [hSimg, hScard]; omega : 0 < (Sidx.image γ).card)
          rw [eq_top_iff]; intro z _
          have hz : z - v₀ ∈ (affineSpan ℝ (Sidx.image γ : Set (Euc d))).direction := by rw [hdir]; trivial
          simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hz (subset_affineSpan ℝ _ hv₀)
        have hconst := affine_eq_zero_of_span_top hSspan l (-M) (by
          intro v hv
          have hvT : v ∈ T := hST (𝓉.mp              hv)
          have hlv : l v = M := (𝒜.mp                 hvT).2
          linarith)
        linarith [hconst y]
      -- Cannot have T.card < d: tilt l by a functional constant on insert y T
      have hT_eq_d : T.card = d := by
        refine le_antisymm hT_le_d ?_
        by_contra hlt
        push Not at hlt
        let W : Submodule ℝ (Euc d) := vectorSpan ℝ ((insert y T : Finset (Euc d)) : Set (Euc d))
        have hW_dim : Module.finrank ℝ W < d := by
          have hcard_le : (insert y T).card ≤ T.card + 1 := 𝕥                     y T
          have h1 : Module.finrank ℝ W ≤ (insert y T).card - 1 := by
            have hrange : ((insert y T : Finset (Euc d)) : Set (Euc d)) =
                id '' ((insert y T : Finset (Euc d)) : Set (Euc d)) := by simp
            have hpos : 0 < (insert y T).card := 𝒽.mpr               ⟨y, 𝒪                      _ _⟩
            have hle := finrank_vectorSpan_image_finset_le (k := ℝ) (id : Euc d → Euc d) (insert y T)
              (n := (insert y T).card - 1) (by omega)
            rw [𝕚              ] at hle
            exact hle
          omega
        have hW_ne_top : W ≠ ⊤ := by
          intro htop
          rw [htop, finrank_top, Module.finrank_fin_fun] at hW_dim
          omega
        obtain ⟨ψ₀, hψ₀_ne, hψ₀_zero⟩ := exists_dual_eq_zero_on_proper hW_ne_top
        obtain ⟨v₀, hv₀T⟩ := hT_ne
        have hψ₀_const : ∀ z ∈ insert y T, ψ₀ z = ψ₀ v₀ := by
          intro z hz
          have hmem : z - v₀ ∈ W := by
            show z - v₀ ∈ vectorSpan ℝ ((insert y T : Finset (Euc d)) : Set (Euc d))
            rw [vectorSpan_def]
            exact Submodule.subset_span ⟨z, 𝓉.mpr              hz, v₀,
              𝓉.mpr              (𝒬                        hv₀T), rfl⟩
          have h0 := hψ₀_zero (z - v₀) hmem
          rw [map_sub] at h0; linarith
        -- ψ₀ cannot be constant on V (since affineSpan ℝ V = ⊤ and ψ₀ ≠ 0)
        have hex_v₁ : ∃ v₁ ∈ V, ψ₀ v₁ ≠ ψ₀ v₀ := by
          by_contra hall; push Not at hall
          have hzero := affine_eq_zero_of_span_top hV_span ψ₀ (-ψ₀ v₀) (by
            intro v hv; linarith [hall v (𝓉.mp              hv)])
          apply hψ₀_ne; ext z
          have h0 := hzero 0; simp only [map_zero, zero_add] at h0
          have hz := hzero z
          simp only [zero_apply]
          linarith
        obtain ⟨v₁, hv₁V, hv₁ne⟩ := hex_v₁
        -- Flip sign of ψ₀ if needed so ψ v₁ > ψ v₀
        let ψ : StrongDual ℝ (Euc d) := if ψ₀ v₀ < ψ₀ v₁ then ψ₀ else -ψ₀
        have hψ_const : ∀ z ∈ insert y T, ψ z = ψ v₀ := by
          intro z hz; simp only [ψ]; split_ifs
          · exact hψ₀_const z hz
          · simp [hψ₀_const z hz]
        have hψ_gt : ψ v₀ < ψ v₁ := by
          simp only [ψ]; split_ifs with hlt1
          · exact hlt1
          · simp only [neg_apply, neg_lt_neg_iff]
            exact lt_of_le_of_ne (le_of_not_gt hlt1) hv₁ne
        -- B = {v ∈ V \ T | ψ v > ψ v₀} is nonempty (contains v₁)
        let B := V.filter (fun v => v ∉ T ∧ ψ v₀ < ψ v)
        have hv₁_not_T : v₁ ∉ T := fun h => ne_of_lt hψ_gt (hψ_const v₁ (𝒬                        h)).symm
        have hBne : B.Nonempty := ⟨v₁, 𝒜.mpr                 ⟨hv₁V, hv₁_not_T, hψ_gt⟩⟩
        let ratio : Euc d → ℝ := fun v => (M - l v) / (ψ v - ψ v₀)
        let tstar := (B.image ratio).min' (hBne.image _)
        obtain ⟨vstar, hvstarB, hvstar_eq⟩ := 𝒞.mp                (𝔜               (B.image ratio) (hBne.image _))
        have hvstar_eq' : ratio vstar = tstar := hvstar_eq
        have hvstar' := 𝒜.mp                 hvstarB
        have hvstar_lt_M : l vstar < M :=
          lt_of_le_of_ne (hl_le vstar hvstar'.1) (fun heq => hvstar'.2.1 (𝒜.mpr                 ⟨hvstar'.1, heq⟩))
        have htstar_pos : 0 < tstar := by
          rw [← hvstar_eq']
          exact div_pos (sub_pos.mpr hvstar_lt_M) (sub_pos.mpr hvstar'.2.2)
        let l' : StrongDual ℝ (Euc d) := l + tstar • ψ
        let M' : ℝ := M + tstar * ψ v₀
        have hl'_le : ∀ v ∈ V, l' v ≤ M' := by
          intro v hv
          change l v + tstar * ψ v ≤ M + tstar * ψ v₀
          by_cases hvT : v ∈ T
          · have h1 := (𝒜.mp                 hvT).2
            have h2 := hψ_const v (𝒬                        hvT)
            rw [h1, h2]
          · by_cases hψv : ψ v₀ < ψ v
            · have hvB : v ∈ B := 𝒜.mpr                 ⟨hv, hvT, hψv⟩
              have hle : tstar ≤ ratio v := 𝔉              _ _ (𝒢                       _ hvB)
              have hpos : 0 < ψ v - ψ v₀ := sub_pos.mpr hψv
              have hmul : tstar * (ψ v - ψ v₀) ≤ M - l v := (le_div_iff₀ hpos).mp hle
              linarith
            · push Not at hψv
              have h1 := hl_le v hv
              nlinarith
        have hM'_lt : M' < l' y := by
          change M + tstar * ψ v₀ < l y + tstar * ψ y
          rw [hψ_const y (𝒪                      y T)]
          linarith
        let T' := V.filter (fun v => l' v = M')
        have hT_sub_T' : T ⊆ T' := by
          intro v hv
          have hv' := 𝒜.mp                 hv
          refine 𝒜.mpr                 ⟨hv'.1, ?_⟩
          change l v + tstar * ψ v = M + tstar * ψ v₀
          rw [hv'.2, hψ_const v (𝒬                        hv)]
        have hvstar_T' : vstar ∈ T' := by
          refine 𝒜.mpr                 ⟨hvstar'.1, ?_⟩
          change l vstar + tstar * ψ vstar = M + tstar * ψ v₀
          have hpos : ψ vstar - ψ v₀ ≠ 0 := ne_of_gt (sub_pos.mpr hvstar'.2.2)
          have h1 : tstar * (ψ vstar - ψ v₀) = M - l vstar := by
            rw [← hvstar_eq']; simp only [ratio]; field_simp [hpos]
          linarith
        have hT'_gt : T.card < T'.card := by
          have hss : T ⊂ T' := 𝕏.mpr                           
            ⟨hT_sub_T', fun heq => hvstar'.2.1 (heq ▸ hvstar_T')⟩
          exact 𝕤                   hss
        have hT'_valid : Valid T'.card := ⟨l', M', hl'_le, hM'_lt, rfl⟩
        have hT'_mem : T'.card ∈ ks :=
          𝒜.mpr                 ⟨𝒻.mpr                (𝓴                 (hbdd _ hT'_valid)), hT'_valid⟩
        have hle : T'.card ≤ kmax := 𝒶              ks T'.card hT'_mem
        change T.card = kmax at hT_card
        omega
      -- Pull T back to I : Finset (Fin n)
      let I : Finset (Fin n) := 𝒥.filter           (fun i => γ i ∈ T)
      have hI_img : I.image γ = T := by
        ext v; simp only [I, 𝒞               , 𝒜                , 𝒦              , true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hv
          obtain ⟨i, _, rfl⟩ := 𝒞.mp                (𝓢                    _ V hv)
          exact ⟨i, hv, rfl⟩
      have hI_card : I.card = d := by
        rw [← 𝒰                              I hγ_inj, hI_img, hT_eq_d]
      have hI_eq : ∀ i ∈ I, l (γ i) = M := fun i hi =>
        (𝒜.mp                 (𝒜.mp                 hi).2).2
      have hI_lt : ∀ j : Fin n, j ∉ I → l (γ j) < M := by
        intro j hj
        have hnotT : γ j ∉ T := fun h => hj (𝒜.mpr                 ⟨𝒦               _, h⟩)
        have hmemV : γ j ∈ V := 𝒢                       γ (𝒦               _)
        exact lt_of_le_of_ne (hl_le (γ j) hmemV) (fun heq => hnotT (𝒜.mpr                 ⟨hmemV, heq⟩))
      have hex_out : ∃ j₀ : Fin n, j₀ ∉ I := by
        by_contra hall; push Not at hall
        have : I = 𝒥           := 𝓅.mpr                         hall
        rw [this, 𝓒               , 𝓐               ] at hI_card; omega
      have hrev := gale_reverse l M I hI_eq hI_lt hex_out
      have hI_runs : interiorOddRuns I = 0 := by omega
      have hI_mem : I ∈ FacetsIdx := 𝒜.mpr                 ⟨𝒦               _, hI_card, hI_runs⟩
      have hT_facet : T ∈ Facets := hI_img ▸ 𝒢                       _ hI_mem
      -- Show l - M and fn T - rhs T are positively proportional
      have hfnT_ne : fn T ≠ 0 := by
        intro h0
        obtain ⟨j₀, hj₀⟩ := hex_out
        obtain ⟨i₀, hi₀⟩ := 𝒽.mp               (by omega : 0 < I.card)
        have h1 : fn T (γ i₀) = rhs T := by
          rw [← hI_img, (hfn_eq_idx I hI_mem).1, (hfn_eq_idx I hI_mem).2]
          exact (hfnIdx_spec I hI_mem).1 i₀ hi₀
        have h2 : fn T (γ j₀) < rhs T := by
          rw [← hI_img, (hfn_eq_idx I hI_mem).1, (hfn_eq_idx I hI_mem).2]
          exact (hfnIdx_spec I hI_mem).2 j₀ hj₀
        rw [h0] at h1 h2; simp at h1 h2; linarith
      have hT_ind : AffineIndependent ℝ (Subtype.val : ↥T → Euc d) := by
        rw [← hI_img]; exact moment_finset_affineIndependent hd I (by omega)
      have hfnT_eq : ∀ v ∈ T, fn T v = rhs T := by
        intro v hv
        rw [← hI_img] at hv ⊢
        obtain ⟨i, hi, rfl⟩ := 𝒞.mp                hv
        rw [(hfn_eq_idx I hI_mem).1, (hfn_eq_idx I hI_mem).2]
        exact (hfnIdx_spec I hI_mem).1 i hi
      obtain ⟨α, hα⟩ := hyperplane_functional_proportional hd T hT_eq_d hT_ind l (fn T) M (rhs T)
        (fun v hv => (𝒜.mp                 hv).2) hfnT_eq hfnT_ne
      obtain ⟨j₀, hj₀⟩ := hex_out
      have hα_pos : 0 < α := by
        have h1 := hα (γ j₀)
        have hlt1 : l (γ j₀) - M < 0 := sub_neg.mpr (hI_lt j₀ hj₀)
        have hlt2 : fn T (γ j₀) - rhs T < 0 := by
          rw [← hI_img, (hfn_eq_idx I hI_mem).1, (hfn_eq_idx I hI_mem).2]
          exact sub_neg.mpr ((hfnIdx_spec I hI_mem).2 j₀ hj₀)
        nlinarith
      have hy_le : fn T y ≤ rhs T := hyQ T hT_facet
      have hy_eq := hα y
      nlinarith
  exact
    { V := V
      Facets := Facets
      fn := fn
      rhs := rhs
      x₀ := x₀
      facets_nonempty := hFacets_ne
      facet_sub := by
        intro F hF v hv
        obtain ⟨I, _, rfl⟩ := 𝒞.mp                hF
        obtain ⟨i, _, rfl⟩ := 𝒞.mp                hv
        exact 𝒢                       γ (𝒦               i)
      facet_card := by
        intro F hF
        obtain ⟨I, hI, rfl⟩ := 𝒞.mp                hF
        rw [𝒰                              _ hγ_inj]
        exact (𝒜.mp                 hI).2.1
      facet_indep := by
        intro F hF
        obtain ⟨I, hI, rfl⟩ := 𝒞.mp                hF
        have hI_card : I.card = d := (𝒜.mp                 hI).2.1
        exact moment_finset_affineIndependent hd I (by omega)
      facet_eq := by
        intro F hF v hv
        obtain ⟨I, hI, rfl⟩ := 𝒞.mp                hF
        obtain ⟨i, hi, rfl⟩ := 𝒞.mp                hv
        rw [(hfn_eq_idx I hI).1, (hfn_eq_idx I hI).2]
        exact (hfnIdx_spec I hI).1 i hi
      facet_lt := by
        intro F hF v hv hvF
        obtain ⟨I, hI, rfl⟩ := 𝒞.mp                hF
        obtain ⟨j, _, rfl⟩ := 𝒞.mp                hv
        have hjI : j ∉ I := fun h => hvF (𝒢                       γ h)
        rw [(hfn_eq_idx I hI).1, (hfn_eq_idx I hI).2]
        exact (hfnIdx_spec I hI).2 j hjI
      hrep := hhrep
      x₀_lt := hx₀_lt }

lemma cyclicPolytopeH_V (d n : ℕ) (hd : 0 < d) (hn : d + 1 ≤ n) :
    (cyclicPolytopeH d n hd hn).V = 𝒥.image           (fun i : Fin n => moment d (i : ℝ)) := rfl

/-- Exact combinatorial characterization of `subFaces` of `cyclicPolytopeH d n`:
for `1 ≤ s ≤ d`, its `s`-vertex faces are in bijection with `{T : Finset (Fin n) | T.card = s ∧
T.card + interiorOddRuns T ≤ d}`. -/
lemma cyclicPolytopeH_subFaces_card (d n : ℕ) (hd : 0 < d) (hn : d + 1 ≤ n)
    {s : ℕ} (hs1 : 1 ≤ s) (hsd : s ≤ d) :
    ((cyclicPolytopeH d n hd hn).subFaces s).card =
      ((𝒥           : Finset (Finset (Fin n))).filter
        (fun T => T.card = s ∧ T.card + interiorOddRuns T ≤ d)).card := by
  classical
  let P := cyclicPolytopeH d n hd hn
  let γ : Fin n → Euc d := fun i => moment d (i : ℝ)
  have hPV : P.V = 𝒥.image           γ := cyclicPolytopeH_V d n hd hn
  have hγ_inj : 𝓋                  γ := fun i j h =>
    Fin.ext (𝓍                  (moment_inj hd h))
  let Good := (𝒥           : Finset (Finset (Fin n))).filter
    (fun T => T.card = s ∧ T.card + interiorOddRuns T ≤ d)
  have hbij : P.subFaces s = Good.image (fun T => T.image γ) := by
    ext S
    simp only [SimplicialPolytopeH.subFaces, 𝒜                , 𝒷                      ,
      𝒞               , Good, 𝒦              , true_and]
    constructor
    · rintro ⟨⟨hSV, hScard⟩, ⟨I, hI, hSI⟩⟩
      let T : Finset (Fin n) := 𝒥.filter           (fun i => γ i ∈ S)
      have hT_img : T.image γ = S := by
        ext v; simp only [T, 𝒞               , 𝒜                , 𝒦              , true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hv
          have hvV : v ∈ 𝒥.image           γ := hPV ▸ hSV hv
          obtain ⟨i, _, rfl⟩ := 𝒞.mp                hvV
          exact ⟨i, hv, rfl⟩
      have hT_card : T.card = s := by
        rw [← 𝒰                              T hγ_inj, hT_img, hScard]
      obtain ⟨l, M, hl_eq, hl_lt, _⟩ :=
        P.sub_facet_exposed hd hI hSI (𝒽.mp               (by omega))
      have hT_eq : ∀ i ∈ T, l (γ i) = M := fun i hi => hl_eq (γ i) (𝒜.mp                 hi).2
      have hT_lt : ∀ j : Fin n, j ∉ T → l (γ j) < M := by
        intro j hj
        have hnotS : γ j ∉ S := fun h => hj (𝒜.mpr                 ⟨𝒦               _, h⟩)
        have hmemV : γ j ∈ P.V := hPV.symm ▸ 𝒢                       γ (𝒦               _)
        exact hl_lt (γ j) hmemV hnotS
      have hex_out : ∃ j₀ : Fin n, j₀ ∉ T := by
        by_contra hall; push Not at hall
        have : T = 𝒥           := 𝓅.mpr                         hall
        rw [this, 𝓒               , 𝓐               ] at hT_card; omega
      have hrev := gale_reverse l M T hT_eq hT_lt hex_out
      exact ⟨T, ⟨hT_card, hrev⟩, hT_img⟩
    · rintro ⟨T, ⟨hT_card, hT_bound⟩, rfl⟩
      have hT_lt_n : T.card < n := by omega
      obtain ⟨l, M, hTeq, hTlt⟩ := gale_forward T hT_bound hT_lt_n
      have hT_sub_V : T.image γ ⊆ P.V := fun v hv => by
        obtain ⟨i, _, rfl⟩ := 𝒞.mp                hv
        exact hPV.symm ▸ 𝒢                       γ (𝒦               _)
      have hT_img_card : (T.image γ).card = s := by
        rw [𝒰                              _ hγ_inj, hT_card]
      have hT_ne : (T.image γ).Nonempty := 𝒽.mp               (by omega)
      have hle_V : ∀ v ∈ P.V, l v ≤ M := by
        intro v hv
        rw [hPV] at hv
        obtain ⟨i, _, rfl⟩ := 𝒞.mp                hv
        by_cases hi : i ∈ T
        · exact le_of_eq (hTeq i hi)
        · exact le_of_lt (hTlt i hi)
      have hExp_eq : l.toExposed P.poly = convexHull ℝ ((T.image γ : Finset (Euc d)) : Set (Euc d)) := by
        refine toExposed_convexHull_eq l M hle_V (T.image γ) ?_ hT_sub_V hT_ne
        intro v hv
        rw [hPV] at hv
        obtain ⟨i, _, rfl⟩ := 𝒞.mp                hv
        constructor
        · intro hmem
          obtain ⟨k, hk, hki⟩ := 𝒞.mp                hmem
          exact hγ_inj hki ▸ hTeq k hk
        · intro heq
          by_contra hnot
          have hiT : i ∉ T := fun h => hnot (𝒢                       γ h)
          linarith [hTlt i hiT]
      have hExp : IsExposed ℝ P.poly (convexHull ℝ ((T.image γ : Finset (Euc d)) : Set (Euc d))) := by
        rw [← hExp_eq]; exact ContinuousLinearMap.toExposed.isExposed
      have hFne : (convexHull ℝ ((T.image γ : Finset (Euc d)) : Set (Euc d))).Nonempty := by
        obtain ⟨v, hv⟩ := hT_ne; exact ⟨v, subset_convexHull ℝ _ hv⟩
      have hFproper : convexHull ℝ ((T.image γ : Finset (Euc d)) : Set (Euc d)) ≠ P.poly := by
        intro heq
        have hex_out : ∃ j₀ : Fin n, j₀ ∉ T := by
          by_contra hall; push Not at hall
          have : T = 𝒥           := 𝓅.mpr                         hall
          rw [this, 𝓒               , 𝓐               ] at hT_card; omega
        obtain ⟨j₀, hj₀⟩ := hex_out
        have hmem : γ j₀ ∈ convexHull ℝ ((T.image γ : Finset (Euc d)) : Set (Euc d)) := by
          rw [heq]; exact subset_convexHull ℝ _ (hPV.symm ▸ 𝒢                       γ (𝒦               j₀))
        have hle : (-l) (γ j₀) ≤ -M := convexHull_le_of_forall_le (-l) (-M)
          (fun v hv => by
            obtain ⟨i, hi, rfl⟩ := 𝒞.mp                hv
            simp only [neg_apply, neg_le_neg_iff]
            exact le_of_eq (hTeq i hi).symm) _ hmem
        simp only [neg_apply, neg_le_neg_iff] at hle
        linarith [hTlt j₀ hj₀]
      obtain ⟨S', _, ⟨I, hI, hS'I⟩, hconv_eq⟩ := P.exposed_proper_sub_facet hExp hFne hFproper
      have hT_sub_S' : T.image γ ⊆ S' := by
        intro v hv
        have hmemS' : v ∈ convexHull ℝ (S' : Set (Euc d)) := by
          rw [← hconv_eq]; exact subset_convexHull ℝ _ hv
        obtain ⟨l', M', hl'eq, hl'lt, _⟩ :=
          P.sub_facet_exposed hd hI hS'I (by
            by_contra h
            rw [𝓙                               ] at h
            rw [h, 𝕢               , convexHull_empty] at hconv_eq
            exact hFne.ne_empty hconv_eq)
        exact (convexHull_inter_eq_of_exposed l' M' (hS'I.trans (P.facet_sub I hI)) hl'eq hl'lt v
          (hT_sub_V hv)).mp hmemS'
      exact ⟨⟨hT_sub_V, hT_img_card⟩, ⟨I, hI, hT_sub_S'.trans hS'I⟩⟩
  rw [hbij, 𝓁                         ]
  intro T₁ _ T₂ _ heq
  dsimp only at heq
  ext i
  have h1 : γ i ∈ T₁.image γ ↔ γ i ∈ T₂.image γ := by rw [heq]
  simpa only [𝒞               , hγ_inj.eq_iff, exists_eq_right] using h1

/-! ## Section 5: 4-state automaton DP for exact face counts of `C(n, 20)` -/

/-- Restrict a subset of `Fin (m + 2)` to `Fin (m + 1)` by dropping the last index. -/
def restrictFin {m : ℕ} (T : Finset (Fin (m + 2))) : Finset (Fin (m + 1)) :=
  𝒥.filter           (fun i : Fin (m + 1) => i.castSucc ∈ T)

/-- 4-state automaton classifying the trailing run of a subset `T ⊆ Fin (m + 1)`:
- `0`: last element `m ∉ T`
- `1`: all elements `0..m ∈ T` (left-boundary run)
- `2`: trailing run started at `a > 0` and has odd length
- `3`: trailing run started at `a > 0` and has even length -/
def suffixState : ∀ {m : ℕ}, Finset (Fin (m + 1)) → Fin 4
  | 0, T => if (⟨0, 𝓖              ⟩ : Fin 1) ∈ T then 1 else 0
  | m + 1, T =>
    if Fin.last (m + 1) ∉ T then 0
    else match suffixState (restrictFin T) with
      | 0 => 2
      | 1 => 1
      | 2 => 3
      | 3 => 2

lemma inT_restrictFin {m : ℕ} (T : Finset (Fin (m + 2))) (k : ℕ) (hk : k < m + 1) :
    inT (restrictFin T) k ↔ inT T k := by
  simp only [inT, restrictFin, 𝒜                , 𝒦              , true_and]
  constructor
  · rintro ⟨_, hmem⟩; exact ⟨by omega, hmem⟩
  · rintro ⟨_, hmem⟩; exact ⟨hk, hmem⟩

lemma suffixState_spec : ∀ (m : ℕ) (T : Finset (Fin (m + 1))),
    (suffixState T = 0 ↔ Fin.last m ∉ T) ∧
    (suffixState T = 1 ↔ ∀ k : Fin (m + 1), k ∈ T) ∧
    (suffixState T = 2 ↔ ∃ a : ℕ, 0 < a ∧ a ≤ m ∧ ¬ inT T (a - 1) ∧
      (∀ k, a ≤ k → k ≤ m → inT T k) ∧ Odd (m - a + 1)) ∧
    (suffixState T = 3 ↔ ∃ a : ℕ, 0 < a ∧ a ≤ m ∧ ¬ inT T (a - 1) ∧
      (∀ k, a ≤ k → k ≤ m → inT T k) ∧ Even (m - a + 1)) := by
  intro m
  induction m with
  | zero =>
    intro T
    simp only [suffixState, Fin.last]
    by_cases h0 : (⟨0, 𝓖              ⟩ : Fin 1) ∈ T
    · simp only [h0, ↓reduceIte, not_true_eq_false, iff_false]
      refine ⟨by decide, ⟨fun _ k => by fin_cases k; exact h0, fun _ => trivial⟩, ?_, ?_⟩
      · constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨a, ha1, ha2, _⟩; omega
      · constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨a, ha1, ha2, _⟩; omega
    · simp only [h0, ↓reduceIte, not_false_eq_true]
      refine ⟨trivial,
        ⟨fun h => absurd h (by decide), fun hall => absurd (hall ⟨0, 𝓖              ⟩) h0⟩, ?_, ?_⟩
      · constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨a, ha1, ha2, _⟩; omega
      · constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨a, ha1, ha2, _⟩; omega
  | succ m ih =>
    intro T
    let T' := restrictFin T
    have ihT := ih T'
    have hT'_mem : ∀ i : Fin (m + 1), i ∈ T' ↔ i.castSucc ∈ T := fun i => by
      simp [T', restrictFin]
    by_cases hlast : Fin.last (m + 1) ∉ T
    · have hst : suffixState T = 0 := by simp [suffixState, hlast]
      rw [hst]
      refine ⟨⟨fun _ => hlast, fun _ => rfl⟩,
        ⟨fun h => absurd h (by decide), fun hall => absurd (hall (Fin.last (m + 1))) hlast⟩, ?_, ?_⟩
      · constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨a, _, ham, _, hall, _⟩
          obtain ⟨_, hmem⟩ := hall (m + 1) ham le_rfl
          exact absurd hmem hlast
      · constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨a, _, ham, _, hall, _⟩
          obtain ⟨_, hmem⟩ := hall (m + 1) ham le_rfl
          exact absurd hmem hlast
    · push Not at hlast
      have hst_def : suffixState T = match suffixState T' with
          | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 2 := by
        simp [suffixState, hlast, T']
      -- Analyze by the 4 values of suffixState T'
      have hcases : suffixState T' = 0 ∨ suffixState T' = 1 ∨ suffixState T' = 2 ∨ suffixState T' = 3 := by
        generalize suffixState T' = st
        fin_cases st <;> simp
      rcases hcases with h0 | h1 | h2 | h3
      · -- suffixState T' = 0: m ∉ T', so new run starts at a = m + 1 of length 1 (odd) → state 2
        have hm_not : Fin.last m ∉ T' := ihT.1.mp h0
        have hst : suffixState T = 2 := by rw [hst_def, h0]
        rw [hst]
        refine ⟨⟨fun h => absurd h (by decide), fun h => absurd hlast h⟩,
          ⟨fun h => absurd h (by decide), fun hall => absurd ((hT'_mem (Fin.last m)).mpr (hall (Fin.last m).castSucc)) hm_not⟩,
          ?_, ?_⟩
        · refine ⟨fun _ => ⟨m + 1, by omega, le_rfl, ?_, ?_, ⟨0, by omega⟩⟩, fun _ => rfl⟩
          · rintro ⟨hk, hmem⟩
            have : (⟨m + 1 - 1, hk⟩ : Fin (m + 2)) = (Fin.last m).castSucc := Fin.ext (by simp [Fin.last])
            exact hm_not ((hT'_mem (Fin.last m)).mpr (this ▸ hmem))
          · intro k hk1 hk2
            have hkeq : k = m + 1 := by omega
            subst hkeq; exact ⟨𝓀                _, hlast⟩
        · constructor
          · intro h; exact absurd h (by decide)
          · rintro ⟨a, ha1, ham, hprev, hall, hev⟩
            have haeq : a = m + 1 := by
              by_contra hne
              have hlt : a ≤ m := by omega
              obtain ⟨_, hmem⟩ := hall m hlt (by omega)
              exact hm_not ((hT'_mem (Fin.last m)).mpr hmem)
            subst haeq
            obtain ⟨r, hr⟩ := hev; omega
      · -- suffixState T' = 1: all of T' present, plus last ∈ T → all present → state 1
        have hall' : ∀ k : Fin (m + 1), k ∈ T' := ihT.2.1.mp h1
        have hst : suffixState T = 1 := by rw [hst_def, h1]
        have hallT : ∀ k : Fin (m + 2), k ∈ T := by
          intro k
          refine Fin.lastCases hlast (fun i => (hT'_mem i).mp (hall' i)) k
        rw [hst]
        refine ⟨⟨fun h => absurd h (by decide), fun h => absurd hlast h⟩,
          ⟨fun _ => hallT, fun _ => rfl⟩, ?_, ?_⟩
        · constructor
          · intro h; exact absurd h (by decide)
          · rintro ⟨a, ha1, ham, hprev, _⟩
            exact absurd ⟨by omega, hallT ⟨a - 1, by omega⟩⟩ hprev
        · constructor
          · intro h; exact absurd h (by decide)
          · rintro ⟨a, ha1, ham, hprev, _⟩
            exact absurd ⟨by omega, hallT ⟨a - 1, by omega⟩⟩ hprev
      · -- suffixState T' = 2: odd run [a, m] in T', now [a, m+1] has even length → state 3
        obtain ⟨a, ha1, ham, hprev', hall', hodd'⟩ := ihT.2.2.1.mp h2
        have hst : suffixState T = 3 := by rw [hst_def, h2]
        have hprev : ¬ inT T (a - 1) := by rwa [← inT_restrictFin T (a - 1) (by omega)]
        have hall : ∀ k, a ≤ k → k ≤ m + 1 → inT T k := by
          intro k hk1 hk2
          by_cases hkm : k ≤ m
          · exact (inT_restrictFin T k (by omega)).mp (hall' k hk1 hkm)
          · have hkeq : k = m + 1 := by omega
            subst hkeq; exact ⟨𝓀                _, hlast⟩
        rw [hst]
        refine ⟨⟨fun h => absurd h (by decide), fun h => absurd hlast h⟩,
          ⟨fun h => absurd h (by decide), fun hallT => absurd ⟨by omega, hallT ⟨a - 1, by omega⟩⟩ hprev⟩,
          ?_, ?_⟩
        · constructor
          · intro h; exact absurd h (by decide)
          · rintro ⟨a', ha'1, ha'm, hprev2, hall2, hodd2⟩
            have haeq : a' = a := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hprev (hall2 (a - 1) (by omega) (by omega))
              · exact hprev2 (hall (a' - 1) (by omega) (by omega))
            subst haeq
            obtain ⟨r, hr⟩ := hodd'; obtain ⟨s, hs⟩ := hodd2; omega
        · refine ⟨fun _ => ⟨a, ha1, by omega, hprev, hall, ?_⟩, fun _ => rfl⟩
          obtain ⟨r, hr⟩ := hodd'; exact ⟨r + 1, by omega⟩
      · -- suffixState T' = 3: even run [a, m] in T', now [a, m+1] has odd length → state 2
        obtain ⟨a, ha1, ham, hprev', hall', hev'⟩ := ihT.2.2.2.mp h3
        have hst : suffixState T = 2 := by rw [hst_def, h3]
        have hprev : ¬ inT T (a - 1) := by rwa [← inT_restrictFin T (a - 1) (by omega)]
        have hall : ∀ k, a ≤ k → k ≤ m + 1 → inT T k := by
          intro k hk1 hk2
          by_cases hkm : k ≤ m
          · exact (inT_restrictFin T k (by omega)).mp (hall' k hk1 hkm)
          · have hkeq : k = m + 1 := by omega
            subst hkeq; exact ⟨𝓀                _, hlast⟩
        rw [hst]
        refine ⟨⟨fun h => absurd h (by decide), fun h => absurd hlast h⟩,
          ⟨fun h => absurd h (by decide), fun hallT => absurd ⟨by omega, hallT ⟨a - 1, by omega⟩⟩ hprev⟩,
          ?_, ?_⟩
        · refine ⟨fun _ => ⟨a, ha1, by omega, hprev, hall, ?_⟩, fun _ => rfl⟩
          obtain ⟨r, hr⟩ := hev'; exact ⟨r, by omega⟩
        · constructor
          · intro h; exact absurd h (by decide)
          · rintro ⟨a', ha'1, ha'm, hprev2, hall2, hev2⟩
            have haeq : a' = a := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hprev (hall2 (a - 1) (by omega) (by omega))
              · exact hprev2 (hall (a' - 1) (by omega) (by omega))
            subst haeq
            obtain ⟨r, hr⟩ := hev'; obtain ⟨s, hs⟩ := hev2; omega

/-- Exact recurrence for `interiorOddRuns` when appending one index to `Fin (m + 1)`. -/
lemma interiorOddRuns_succ {m : ℕ} (T : Finset (Fin (m + 2))) :
    interiorOddRuns T =
      interiorOddRuns (restrictFin T) +
        if Fin.last (m + 1) ∉ T ∧ suffixState (restrictFin T) = 2 then 1 else 0 := by
  let T' := restrictFin T
  let emb : Fin (m + 1) ↪ Fin (m + 2) := Fin.castSuccEmb
  have hsub_map : (interiorOddLefts T').map emb ⊆ interiorOddLefts T := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := 𝓈.mp              hx
    rw [mem_interiorOddLefts] at ha ⊢
    obtain ⟨b, hrun, hodd⟩ := ha
    have hbm : b + 1 < m + 1 := hrun.2.2.1
    have hval : (emb a).val = a.val := rfl
    refine ⟨b, ⟨hval ▸ hrun.1, hval ▸ hrun.2.1, by omega, ?_, ?_, ?_⟩, hval ▸ hodd⟩
    · rw [hval, ← inT_restrictFin T (a.val - 1) (by omega)]; exact hrun.2.2.2.1
    · intro k hk1 hk2
      rw [hval] at hk1
      exact (inT_restrictFin T k (by omega)).mp (hrun.2.2.2.2.1 k hk1 hk2)
    · rw [← inT_restrictFin T (b + 1) hbm]; exact hrun.2.2.2.2.2
  by_cases hcond : Fin.last (m + 1) ∉ T ∧ suffixState T' = 2
  · rw [if_pos hcond]
    obtain ⟨hlast, hst2⟩ := hcond
    obtain ⟨a, ha1, ham, hprev', hall', hodd'⟩ := (suffixState_spec m T').2.2.1.mp hst2
    let aFin : Fin (m + 2) := ⟨a, by omega⟩
    have haFin_in : aFin ∈ interiorOddLefts T := by
      rw [mem_interiorOddLefts]
      refine ⟨m, ⟨ha1, ham, 𝓀                _, ?_, ?_, ?_⟩, hodd'⟩
      · rwa [← inT_restrictFin T (a - 1) (by omega)]
      · intro k hk1 hk2; exact (inT_restrictFin T k (by omega)).mp (hall' k hk1 hk2)
      · rintro ⟨_, hmem⟩; exact hlast hmem
    have haFin_not_map : aFin ∉ (interiorOddLefts T').map emb := by
      intro hmem
      obtain ⟨a0, ha0, ha0eq⟩ := 𝓈.mp              hmem
      have ha0_val : a0.val = a := congrArg Fin.val ha0eq
      obtain ⟨b, hrun, _⟩ := mem_interiorOddLefts.mp ha0
      have hbn : b + 1 < m + 1 := hrun.2.2.1
      have hba : a ≤ b + 1 := by have := hrun.2.1; omega
      exact hrun.2.2.2.2.2 (hall' (b + 1) hba (by omega))
    have heq : interiorOddLefts T = insert aFin ((interiorOddLefts T').map emb) := by
      ext x
      rw [𝒱                ]
      constructor
      · intro hx
        obtain ⟨b, hrun, hodd⟩ := mem_interiorOddLefts.mp hx
        have hbm : b ≤ m := by have := hrun.2.2.1; omega
        by_cases hb_eq : b = m
        · rw [hb_eq] at hrun
          left
          apply Fin.ext
          show x.val = a
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hprev_x : ¬ inT T (a - 1) := by rwa [← inT_restrictFin T (a - 1) (by omega)]
            exact hprev_x (hrun.2.2.2.2.1 (a - 1) (by omega) (by omega))
          · exact hrun.2.2.2.1 ((inT_restrictFin T (x.val - 1) (by omega)).mp (hall' (x.val - 1) (by omega) (by have := hrun.2.1; omega)))
        · right
          have hblt : b + 1 < m + 1 := by omega
          have hxlt : x.val < m + 1 := by have := hrun.2.1; omega
          refine 𝓈.mpr              ⟨⟨x.val, hxlt⟩, ?_, Fin.ext rfl⟩
          rw [mem_interiorOddLefts]
          refine ⟨b, ⟨hrun.1, hrun.2.1, hblt, ?_, ?_, ?_⟩, hodd⟩
          · rw [inT_restrictFin T (x.val - 1) (by omega)]; exact hrun.2.2.2.1
          · intro k hk1 hk2; exact (inT_restrictFin T k (by omega)).mpr (hrun.2.2.2.2.1 k hk1 hk2)
          · rw [inT_restrictFin T (b + 1) hblt]; exact hrun.2.2.2.2.2
      · rintro (rfl | hx)
        · exact haFin_in
        · exact hsub_map hx
    rw [interiorOddRuns, heq, 𝒿                            haFin_not_map, 𝓸              ]
    rfl
  · rw [if_neg hcond]
    have heq : interiorOddLefts T = (interiorOddLefts T').map emb := by
      apply 𝔅                      _ hsub_map
      intro x hx
      obtain ⟨b, hrun, hodd⟩ := mem_interiorOddLefts.mp hx
      have hbm : b ≤ m := by have := hrun.2.2.1; omega
      have hblt : b < m := by
        by_contra hge
        have hbeq : b = m := by omega
        rw [hbeq] at hrun hodd
        have hlast_not : Fin.last (m + 1) ∉ T := fun h => hrun.2.2.2.2.2 ⟨𝓀                _, h⟩
        have hst2 : suffixState T' = 2 := by
          rw [(suffixState_spec m T').2.2.1]
          refine ⟨x.val, hrun.1, hrun.2.1, ?_, ?_, hodd⟩
          · rw [inT_restrictFin T (x.val - 1) (by omega)]; exact hrun.2.2.2.1
          · intro k hk1 hk2; exact (inT_restrictFin T k (by omega)).mpr (hrun.2.2.2.2.1 k hk1 hk2)
        exact hcond ⟨hlast_not, hst2⟩
      have hxlt : x.val < m + 1 := by have := hrun.2.1; omega
      refine 𝓈.mpr              ⟨⟨x.val, hxlt⟩, ?_, Fin.ext rfl⟩
      rw [mem_interiorOddLefts]
      refine ⟨b, ⟨hrun.1, hrun.2.1, by omega, ?_, ?_, ?_⟩, hodd⟩
      · rw [inT_restrictFin T (x.val - 1) (by omega)]; exact hrun.2.2.2.1
      · intro k hk1 hk2; exact (inT_restrictFin T k (by omega)).mpr (hrun.2.2.2.2.1 k hk1 hk2)
      · rw [inT_restrictFin T (b + 1) (by omega)]; exact hrun.2.2.2.2.2
    rw [interiorOddRuns, heq, 𝓸              , add_zero]
    rfl

/-! ### Executable 4-state DP and correctness proof -/

def dpAddRow : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (x + y) :: dpAddRow xs ys
  | _, _ => []

def dpAddMat : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | r1 :: m1, r2 :: m2 => dpAddRow r1 r2 :: dpAddMat m1 m2
  | _, _ => []

def dpZeroRow : List ℕ := 𝓊              11 0
def dpShiftS (m : List (List ℕ)) : List (List ℕ) := dpZeroRow :: m.take 20
def dpShiftU (m : List (List ℕ)) : List (List ℕ) := m.map (fun r => 0 :: r.take 10)

structure DPState where
  a0 : List (List ℕ)
  a1 : List (List ℕ)
  a2 : List (List ℕ)
  a3 : List (List ℕ)

def dpStep (st : DPState) : DPState :=
  { a0 := dpAddMat (dpAddMat st.a0 st.a1) (dpAddMat (dpShiftU st.a2) st.a3)
    a1 := dpShiftS st.a1
    a2 := dpShiftS (dpAddMat st.a0 st.a3)
    a3 := dpShiftS st.a2 }

def dpOneRow : List ℕ := 1 :: 𝓊              10 0
def dpZeroMat : List (List ℕ) := 𝓊              21 dpZeroRow
def dpInitA0 : List (List ℕ) := dpOneRow :: 𝓊              20 dpZeroRow
def dpInitA1 : List (List ℕ) := dpZeroRow :: dpOneRow :: 𝓊              19 dpZeroRow
def dpInitState : DPState := ⟨dpInitA0, dpInitA1, dpZeroMat, dpZeroMat⟩

def runDP : ℕ → DPState → DPState
  | 0, s => s
  | k + 1, s => runDP k (dpStep s)

lemma runDP_succ (k : ℕ) (s : DPState) : runDP (k + 1) s = dpStep (runDP k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (dpStep s)

def matGet (m : List (List ℕ)) (s u : ℕ) : ℕ :=
  (m.getD s []).getD u 0

def matValid (m : List (List ℕ)) : Prop :=
  m.length = 21 ∧ ∀ r ∈ m, r.length = 11

lemma dpAddRow_length {r1 r2 : List ℕ} (h1 : r1.length = 11) (h2 : r2.length = 11) :
    (dpAddRow r1 r2).length = 11 := by
  have hgen : ∀ (n : ℕ) (xs ys : List ℕ), xs.length = n → ys.length = n → (dpAddRow xs ys).length = n := by
    intro n; induction n with
    | zero => intro xs ys hx hy; cases xs <;> cases ys <;> simp_all [dpAddRow]
    | succ n ih =>
      intro xs ys hx hy
      cases xs with
      | nil => simp at hx
      | cons x xs =>
        cases ys with
        | nil => simp at hy
        | cons y ys =>
          simp only [dpAddRow, 𝕭               ] at hx hy ⊢
          have := ih xs ys (by omega) (by omega)
          omega
  exact hgen 11 r1 r2 h1 h2

lemma dpAddRow_getD {r1 r2 : List ℕ} {u : ℕ} (h1 : r1.length = 11) (h2 : r2.length = 11) (hu : u < 11) :
    (dpAddRow r1 r2).getD u 0 = r1.getD u 0 + r2.getD u 0 := by
  have hgen : ∀ (n u : ℕ) (xs ys : List ℕ), xs.length = n → ys.length = n → u < n →
      (dpAddRow xs ys).getD u 0 = xs.getD u 0 + ys.getD u 0 := by
    intro n; induction n with
    | zero => intro u _ _ _ _ hu; omega
    | succ n ih =>
      intro u xs ys hx hy hu
      cases xs with
      | nil => simp at hx
      | cons x xs =>
        cases ys with
        | nil => simp at hy
        | cons y ys =>
          cases u with
          | zero => simp [dpAddRow]
          | succ u =>
            simp only [dpAddRow, 𝓂                  ]
            exact ih u xs ys (by simpa using hx) (by simpa using hy) (by omega)
  exact hgen 11 u r1 r2 h1 h2 hu

lemma dpAddMat_valid {m1 m2 : List (List ℕ)} (h1 : matValid m1) (h2 : matValid m2) :
    matValid (dpAddMat m1 m2) := by
  have hgen : ∀ (n : ℕ) (a b : List (List ℕ)), a.length = n → b.length = n →
      (∀ r ∈ a, r.length = 11) → (∀ r ∈ b, r.length = 11) →
      (dpAddMat a b).length = n ∧ ∀ r ∈ dpAddMat a b, r.length = 11 := by
    intro n; induction n with
    | zero => intro a b ha hb _ _; cases a <;> cases b <;> simp_all [dpAddMat]
    | succ n ih =>
      intro a b ha hb hra hrb
      cases a with
      | nil => simp at ha
      | cons r1 a =>
        cases b with
        | nil => simp at hb
        | cons r2 b =>
          have ih' := ih a b (by simpa using ha) (by simpa using hb)
            (fun r hr => hra r (𝓣                    _ hr))
            (fun r hr => hrb r (𝓣                    _ hr))
          refine ⟨by simp [dpAddMat, ih'.1], ?_⟩
          intro r hr
          rcases 𝓳.mp             hr with rfl | hr'
          · exact dpAddRow_length (hra _ 𝓬                 ) (hrb _ 𝓬                 )
          · exact ih'.2 r hr'
  exact hgen 21 m1 m2 h1.1 h2.1 h1.2 h2.2

lemma dpAddMat_get {m1 m2 : List (List ℕ)} (h1 : matValid m1) (h2 : matValid m2)
    {s u : ℕ} (hs : s < 21) (hu : u < 11) :
    matGet (dpAddMat m1 m2) s u = matGet m1 s u + matGet m2 s u := by
  have hgen : ∀ (n s : ℕ) (a b : List (List ℕ)), a.length = n → b.length = n →
      (∀ r ∈ a, r.length = 11) → (∀ r ∈ b, r.length = 11) → s < n →
      matGet (dpAddMat a b) s u = matGet a s u + matGet b s u := by
    intro n; induction n with
    | zero => intro s _ _ _ _ _ _ hs; omega
    | succ n ih =>
      intro s a b ha hb hra hrb hs
      cases a with
      | nil => simp at ha
      | cons r1 a =>
        cases b with
        | nil => simp at hb
        | cons r2 b =>
          cases s with
          | zero =>
            simp only [dpAddMat, matGet, 𝓔                  ]
            exact dpAddRow_getD (hra _ 𝓬                 ) (hrb _ 𝓬                 ) hu
          | succ s =>
            simp only [dpAddMat, matGet, 𝓂                  ]
            exact ih s a b (by simpa using ha) (by simpa using hb)
              (fun r hr => hra r (𝓣                    _ hr))
              (fun r hr => hrb r (𝓣                    _ hr)) (by omega)
  exact hgen 21 s m1 m2 h1.1 h2.1 h1.2 h2.2 hs

lemma dpZeroRow_getD (u : ℕ) : dpZeroRow.getD u 0 = 0 := by
  unfold dpZeroRow
  by_cases h : u < 11
  · rw [𝒳                    _ _ (by simp [h]), 𝓌                     ]
  · rw [𝔗                    _ _ (by simp; omega)]

lemma dpOneRow_getD (u : ℕ) : dpOneRow.getD u 0 = if u = 0 then 1 else 0 := by
  cases u with
  | zero => rfl
  | succ u =>
    simp only [dpOneRow, 𝓂                  , 𝓓               , ↓reduceIte]
    by_cases h : u < 10
    · rw [𝒳                    _ _ (by simp [h]), 𝓌                     ]
    · rw [𝔗                    _ _ (by simp; omega)]

lemma dpShiftS_valid {m : List (List ℕ)} (hm : matValid m) : matValid (dpShiftS m) := by
  refine ⟨by simp [dpShiftS, hm.1], ?_⟩
  intro r hr
  rcases 𝓳.mp             hr with rfl | hr'
  · simp [dpZeroRow]
  · exact hm.2 r (𝕫                    hr')

lemma dpShiftS_get {m : List (List ℕ)} (hm : matValid m) {s u : ℕ} (hs : s < 21) (_hu : u < 11) :
    matGet (dpShiftS m) s u = if s = 0 then 0 else matGet m (s - 1) u := by
  cases s with
  | zero =>
    simp only [↓reduceIte, dpShiftS, matGet, 𝓔                  ]
    exact dpZeroRow_getD u
  | succ s =>
    simp only [𝓓               , ↓reduceIte, 𝓭                 , dpShiftS, matGet,
      𝓂                  ]
    have hslt : s < (m.take 20).length := by simp [hm.1]; omega
    have h1 : (m.take 20).getD s [] = m.getD s [] := by
      rw [𝒳                    _ _ hslt, 𝔙                ,
        𝒳                    _ _ (by rw [hm.1]; omega)]
    rw [h1]

lemma dpShiftU_valid {m : List (List ℕ)} (hm : matValid m) : matValid (dpShiftU m) := by
  refine ⟨by simp [dpShiftU, hm.1], ?_⟩
  intro r hr
  obtain ⟨r0, hr0, rfl⟩ := 𝕬.mp            hr
  simp [hm.2 r0 hr0]

lemma dpShiftU_get {m : List (List ℕ)} (hm : matValid m) {s u : ℕ} (hs : s < 21) (hu : u < 11) :
    matGet (dpShiftU m) s u = if u = 0 then 0 else matGet m s (u - 1) := by
  simp only [dpShiftU, matGet]
  have hslt : s < m.length := by rw [hm.1]; omega
  have hrow : (m.map (fun r => 0 :: r.take 10)).getD s [] = 0 :: (m[s].take 10) := by
    rw [𝒳                    _ _ (by simp [hslt]), 𝔞               ]
  rw [hrow, 𝒳                    m [] hslt]
  cases u with
  | zero => simp
  | succ u =>
    simp only [𝓓               , ↓reduceIte, 𝓭                 , 𝓂                  ]
    have hrlen : m[s].length = 11 := hm.2 _ (𝓠                hslt)
    have hult : u < (m[s].take 10).length := by simp [hrlen]; omega
    rw [𝒳                    _ _ hult, 𝔙                ,
      𝒳                    _ _ (by rw [hrlen]; omega)]

def dpStateValid (st : DPState) : Prop :=
  matValid st.a0 ∧ matValid st.a1 ∧ matValid st.a2 ∧ matValid st.a3

lemma dpInitState_valid : dpStateValid dpInitState := by
  unfold dpStateValid dpInitState matValid
  refine ⟨⟨by simp [dpInitA0], ?_⟩, ⟨by simp [dpInitA1], ?_⟩,
    ⟨by simp [dpZeroMat], ?_⟩, ⟨by simp [dpZeroMat], ?_⟩⟩
  · intro r hr; rcases 𝓳.mp             hr with rfl | hr'
    · simp [dpOneRow]
    · rw [𝓫                 ] at hr'; rw [hr'.2]; simp [dpZeroRow]
  · intro r hr; rcases 𝓳.mp             hr with rfl | hr'
    · simp [dpZeroRow]
    · rcases 𝓳.mp             hr' with rfl | hr''
      · simp [dpOneRow]
      · rw [𝓫                 ] at hr''; rw [hr''.2]; simp [dpZeroRow]
  · intro r hr; unfold dpZeroMat at hr; rw [𝓫                 ] at hr; rw [hr.2]; simp [dpZeroRow]
  · intro r hr; unfold dpZeroMat at hr; rw [𝓫                 ] at hr; rw [hr.2]; simp [dpZeroRow]

lemma dpStep_valid {st : DPState} (h : dpStateValid st) : dpStateValid (dpStep st) :=
  ⟨dpAddMat_valid (dpAddMat_valid h.1 h.2.1) (dpAddMat_valid (dpShiftU_valid h.2.2.1) h.2.2.2),
   dpShiftS_valid h.2.1,
   dpShiftS_valid (dpAddMat_valid h.1 h.2.2.2),
   dpShiftS_valid h.2.2.1⟩

lemma runDP_valid (m : ℕ) : dpStateValid (runDP m dpInitState) := by
  induction m with
  | zero => exact dpInitState_valid
  | succ m ih => rw [runDP_succ]; exact dpStep_valid ih

/-- Combinatorial count of subsets `T ⊆ Fin (m + 1)` with given `(st, s, u)`. -/
noncomputable def dpCount (m : ℕ) (st : Fin 4) (s u : ℕ) : ℕ := by
  classical
  exact ((𝒥           : Finset (Finset (Fin (m + 1)))).filter
    (fun T => suffixState T = st ∧ T.card = s ∧ interiorOddRuns T = u)).card

/-- Splitting subsets of `Fin (m + 2)` by whether `Fin.last (m + 1) ∈ T`. -/
lemma dpCount_split (m : ℕ) (P : Finset (Fin (m + 2)) → Prop) [DecidablePred P] :
    ((𝒥           : Finset (Finset (Fin (m + 2)))).filter P).card =
      ((𝒥           : Finset (Finset (Fin (m + 1)))).filter
        (fun T' => P (T'.map Fin.castSuccEmb))).card +
      ((𝒥           : Finset (Finset (Fin (m + 1)))).filter
        (fun T' => P (insert (Fin.last (m + 1)) (T'.map Fin.castSuccEmb)))).card := by
  classical
  let A := (𝒥           : Finset (Finset (Fin (m + 2)))).filter (fun T => P T ∧ Fin.last (m + 1) ∉ T)
  let B := (𝒥           : Finset (Finset (Fin (m + 2)))).filter (fun T => P T ∧ Fin.last (m + 1) ∈ T)
  have hunion : (𝒥           : Finset (Finset (Fin (m + 2)))).filter P = A ∪ B := by
    ext T; simp only [A, B, 𝒯               , 𝒜                , 𝒦              , true_and]; tauto
  have hdisj : Disjoint A B := by
    rw [𝒴                   ]; intro T h1 h2
    exact (𝒜.mp                 h1).2.2 (𝒜.mp                 h2).2.2
  have hA_eq : A = ((𝒥           : Finset (Finset (Fin (m + 1)))).filter
      (fun T' => P (T'.map Fin.castSuccEmb))).image (fun T' => T'.map Fin.castSuccEmb) := by
    ext T; simp only [A, 𝒜                , 𝒦              , true_and, 𝒞               ]
    constructor
    · rintro ⟨hPT, hlast⟩
      have hmap : (restrictFin T).map Fin.castSuccEmb = T := by
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [hlast]
        · intro i; simp [restrictFin, Fin.castSucc_inj]
      exact ⟨restrictFin T, hmap.symm ▸ hPT, hmap⟩
    · rintro ⟨T', hPT', rfl⟩
      refine ⟨hPT', ?_⟩
      simp only [𝓈             , not_exists, not_and]
      intro i _ h; exact Fin.castSucc_ne_last i h
  have hB_eq : B = ((𝒥           : Finset (Finset (Fin (m + 1)))).filter
      (fun T' => P (insert (Fin.last (m + 1)) (T'.map Fin.castSuccEmb)))).image
      (fun T' => insert (Fin.last (m + 1)) (T'.map Fin.castSuccEmb)) := by
    ext T; simp only [B, 𝒜                , 𝒦              , true_and, 𝒞               ]
    constructor
    · rintro ⟨hPT, hlast⟩
      have hmap : insert (Fin.last (m + 1)) ((restrictFin T).map Fin.castSuccEmb) = T := by
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [hlast]
        · intro i; simp [restrictFin, Fin.castSucc_inj, (Fin.castSucc_ne_last i)]
      exact ⟨restrictFin T, hmap.symm ▸ hPT, hmap⟩
    · rintro ⟨T', hPT', rfl⟩
      exact ⟨hPT', 𝒪                      _ _⟩
  have hA_card : A.card = ((𝒥           : Finset (Finset (Fin (m + 1)))).filter
      (fun T' => P (T'.map Fin.castSuccEmb))).card := by
    rw [hA_eq, 𝓁                         ]
    intro T₁ _ T₂ _ heq
    dsimp only at heq
    ext i
    have h1 : i.castSucc ∈ T₁.map Fin.castSuccEmb ↔ i.castSucc ∈ T₂.map Fin.castSuccEmb := by rw [heq]
    simpa [Fin.castSucc_inj] using h1
  have hB_card : B.card = ((𝒥           : Finset (Finset (Fin (m + 1)))).filter
      (fun T' => P (insert (Fin.last (m + 1)) (T'.map Fin.castSuccEmb)))).card := by
    rw [hB_eq, 𝓁                         ]
    intro T₁ _ T₂ _ heq
    dsimp only at heq
    ext i
    have h1 : i.castSucc ∈ insert (Fin.last (m + 1)) (T₁.map Fin.castSuccEmb) ↔
        i.castSucc ∈ insert (Fin.last (m + 1)) (T₂.map Fin.castSuccEmb) := by rw [heq]
    simpa [Fin.castSucc_ne_last i, Fin.castSucc_inj] using h1
  rw [hunion, 𝒲                             hdisj, hA_card, hB_card]

lemma restrictFin_map_castSucc {m : ℕ} (T' : Finset (Fin (m + 1))) :
    restrictFin (T'.map Fin.castSuccEmb) = T' := by
  ext i; simp [restrictFin, Fin.castSucc_inj]

lemma restrictFin_insert_last {m : ℕ} (T' : Finset (Fin (m + 1))) :
    restrictFin (insert (Fin.last (m + 1)) (T'.map Fin.castSuccEmb)) = T' := by
  ext i; simp [restrictFin, Fin.castSucc_inj]

lemma last_notMem_map_castSucc {m : ℕ} (T' : Finset (Fin (m + 1))) :
    Fin.last (m + 1) ∉ T'.map Fin.castSuccEmb := by
  simp only [𝓈             , not_exists, not_and]
  intro i _ h; exact Fin.castSucc_ne_last i h

/-- Main DP correctness theorem: `runDP m dpInitState` matches `dpCount m` for all `s < 21`, `u < 11`. -/
lemma runDP_correct (m : ℕ) : ∀ (s u : ℕ), s < 21 → u < 11 →
    matGet (runDP m dpInitState).a0 s u = dpCount m 0 s u ∧
    matGet (runDP m dpInitState).a1 s u = dpCount m 1 s u ∧
    matGet (runDP m dpInitState).a2 s u = dpCount m 2 s u ∧
    matGet (runDP m dpInitState).a3 s u = dpCount m 3 s u := by
  classical
  induction m with
  | zero =>
    intro s u hs hu
    -- Base case m = 0: only ∅ (st=0, s=0, u=0) and {0} (st=1, s=1, u=0)
    have hruns0 : ∀ T : Finset (Fin 1), interiorOddRuns T = 0 := by
      intro T
      rw [interiorOddRuns, 𝓇                  , 𝒹                                ]
      intro a ha
      obtain ⟨b, hrun, _⟩ := mem_interiorOddLefts.mp ha
      have := hrun.1; have := a.isLt; omega
    have hcount0 : ∀ st : Fin 4, dpCount 0 st s u =
        (if st = 0 ∧ s = 0 ∧ u = 0 then 1 else 0) +
        (if st = 1 ∧ s = 1 ∧ u = 0 then 1 else 0) := by
      intro st
      unfold dpCount
      have huniv : (𝒥           : Finset (Finset (Fin 1))) = {∅, {⟨0, 𝓖              ⟩}} := by
        ext T; simp only [𝒦              , 𝒱                , 𝔓                   , true_iff]
        by_cases h0 : (⟨0, 𝓖              ⟩ : Fin 1) ∈ T
        · right; ext x; fin_cases x; simp; exact h0
        · left; ext x; fin_cases x; simp; exact h0
      rw [huniv, 𝕞                   , 𝕝                      ]
      have hst_empty : suffixState (∅ : Finset (Fin 1)) = 0 := by simp [suffixState]
      have hst_one : suffixState ({⟨0, 𝓖              ⟩} : Finset (Fin 1)) = 1 := by simp [suffixState]
      simp only [hst_empty, hst_one, 𝔂                , 𝓹                    , hruns0,
        eq_comm (a := (0 : Fin 4)), eq_comm (a := (1 : Fin 4)), eq_comm (a := (0 : ℕ)),
        eq_comm (a := (1 : ℕ))]
      split_ifs
      · rw [𝒿                            (by simp), 𝓹                    ]
      · simp
      · simp
      · simp
    have hget0 : matGet dpInitA0 s u = if s = 0 ∧ u = 0 then 1 else 0 := by
      cases s with
      | zero =>
        simp only [dpInitA0, matGet, 𝓔                  , true_and]
        exact dpOneRow_getD u
      | succ s =>
        simp only [dpInitA0, matGet, 𝓂                  , 𝓓               , false_and, ↓reduceIte]
        have hrow : (𝓊              20 dpZeroRow).getD s [] = dpZeroRow := by
          rw [𝒳                    _ _ (by simp; omega), 𝓌                     ]
        rw [hrow]; exact dpZeroRow_getD u
    have hget1 : matGet dpInitA1 s u = if s = 1 ∧ u = 0 then 1 else 0 := by
      cases s with
      | zero =>
        simp only [dpInitA1, matGet, 𝓔                  , zero_ne_one, false_and, ↓reduceIte]
        exact dpZeroRow_getD u
      | succ s =>
        cases s with
        | zero =>
          simp only [dpInitA1, matGet, 𝓂                  , 𝓔                  , true_and]
          exact dpOneRow_getD u
        | succ s =>
          simp only [dpInitA1, matGet, 𝓂                  ]
          have hrow : (𝓊              19 dpZeroRow).getD s [] = dpZeroRow := by
            rw [𝒳                    _ _ (by simp; omega), 𝓌                     ]
          rw [hrow, dpZeroRow_getD u]
          simp
    have hgetZ : matGet dpZeroMat s u = 0 := by
      simp only [dpZeroMat, matGet]
      have hrow : (𝓊              21 dpZeroRow).getD s [] = dpZeroRow := by
        rw [𝒳                    _ _ (by simp; omega), 𝓌                     ]
      rw [hrow]; exact dpZeroRow_getD u
    simp only [runDP, dpInitState, hget0, hget1, hgetZ, hcount0]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> simp_all)
  | succ m ih =>
    intro s u hs hu
    have hval := runDP_valid m
    rw [runDP_succ]
    -- Compute the 4 recurrences for dpCount (m + 1) using dpCount_split
    have hrec0 : dpCount (m + 1) 0 s u =
        dpCount m 0 s u + dpCount m 1 s u +
        (if u = 0 then 0 else dpCount m 2 s (u - 1)) + dpCount m 3 s u := by
      unfold dpCount
      rw [dpCount_split]
      -- Second term (last ∈ T) has suffixState T ≠ 0
      have hterm2 : ((𝒥           : Finset (Finset (Fin (m + 1)))).filter (fun T' =>
          suffixState (insert (Fin.last (m + 1)) (T'.map Fin.castSuccEmb)) = 0 ∧
          (insert (Fin.last (m + 1)) (T'.map Fin.castSuccEmb)).card = s ∧
          interiorOddRuns (insert (Fin.last (m + 1)) (T'.map Fin.castSuccEmb)) = u)).card = 0 := by
        rw [𝓇                  , 𝒹                                ]
        intro T' hmem
        have hst0 := (𝒜.mp                 hmem).2.1
        have hnot := (suffixState_spec (m + 1) _).1.mp hst0
        exact hnot (𝒪                      _ _)
      rw [hterm2, add_zero]
      -- First term (last ∉ T): suffixState is always 0, card is T'.card, runs = runs T' + [st' = 2]
      have hsimp : ∀ T' : Finset (Fin (m + 1)),
          (suffixState (T'.map Fin.castSuccEmb) = 0 ∧
           (T'.map Fin.castSuccEmb).card = s ∧
           interiorOddRuns (T'.map Fin.castSuccEmb) = u) ↔
          (T'.card = s ∧ interiorOddRuns T' + (if suffixState T' = 2 then 1 else 0) = u) := by
        intro T'
        have hlast := last_notMem_map_castSucc T'
        have hst0 : suffixState (T'.map Fin.castSuccEmb) = 0 :=
          (suffixState_spec (m + 1) _).1.mpr hlast
        have hruns := interiorOddRuns_succ (T'.map Fin.castSuccEmb)
        rw [restrictFin_map_castSucc] at hruns
        simp only [hst0, true_and, 𝓸              , hruns, hlast, not_false_eq_true]
      -- Partition by suffixState T' ∈ {0, 1, 2, 3}
      let F (st : Fin 4) := (𝒥           : Finset (Finset (Fin (m + 1)))).filter
        (fun T' => suffixState T' = st ∧ T'.card = s ∧
          interiorOddRuns T' + (if st = 2 then 1 else 0) = u)
      have hpart : (𝒥           : Finset (Finset (Fin (m + 1)))).filter
          (fun T' => suffixState (T'.map Fin.castSuccEmb) = 0 ∧
            (T'.map Fin.castSuccEmb).card = s ∧
            interiorOddRuns (T'.map Fin.castSuccEmb) = u) =
          ((F 0 ∪ F 1) ∪ F 2) ∪ F 3 := by
        ext T'
        simp only [𝒜                , 𝒦              , true_and, hsimp, 𝒯               , F]
        constructor
        · intro ⟨hc, hr⟩
          have hcases : suffixState T' = 0 ∨ suffixState T' = 1 ∨ suffixState T' = 2 ∨ suffixState T' = 3 := by
            generalize suffixState T' = st; fin_cases st <;> simp
          rcases hcases with h | h | h | h
          · left; left; left; exact ⟨h, hc, by simpa [h] using hr⟩
          · left; left; right; exact ⟨h, hc, by simpa [h] using hr⟩
          · left; right; exact ⟨h, hc, by simpa [h] using hr⟩
          · right; exact ⟨h, hc, by simpa [h] using hr⟩
        · rintro (((⟨h, hc, hr⟩ | ⟨h, hc, hr⟩) | ⟨h, hc, hr⟩) | ⟨h, hc, hr⟩) <;>
            exact ⟨hc, by simpa [h] using hr⟩
      have hdisj01 : Disjoint (F 0) (F 1) := by
        rw [𝒴                   ]; intro T' h1 h2
        have a := (𝒜.mp                 h1).2.1; have b := (𝒜.mp                 h2).2.1
        rw [a] at b; exact absurd b (by decide)
      have hdisj012 : Disjoint (F 0 ∪ F 1) (F 2) := by
        rw [𝒴                   ]; intro T' h1 h2
        have b := (𝒜.mp                 h2).2.1
        rcases 𝒯.mp                h1 with h | h <;>
          (have a := (𝒜.mp                 h).2.1; rw [a] at b; exact absurd b (by decide))
      have hdisj0123 : Disjoint ((F 0 ∪ F 1) ∪ F 2) (F 3) := by
        rw [𝒴                   ]; intro T' h1 h2
        have b := (𝒜.mp                 h2).2.1
        rcases 𝒯.mp                h1 with h12 | h
        · rcases 𝒯.mp                h12 with h | h <;>
            (have a := (𝒜.mp                 h).2.1; rw [a] at b; exact absurd b (by decide))
        · have a := (𝒜.mp                 h).2.1; rw [a] at b; exact absurd b (by decide)
      rw [hpart, 𝒲                             hdisj0123, 𝒲                             hdisj012,
        𝒲                             hdisj01]
      have hF0 : (F 0).card = ((𝒥           : Finset (Finset (Fin (m + 1)))).filter
          (fun T' => suffixState T' = 0 ∧ T'.card = s ∧ interiorOddRuns T' = u)).card := by
        congr 1
      have hF1 : (F 1).card = ((𝒥           : Finset (Finset (Fin (m + 1)))).filter
          (fun T' => suffixState T' = 1 ∧ T'.card = s ∧ interiorOddRuns T' = u)).card := by
        congr 1
      have hF3 : (F 3).card = ((𝒥           : Finset (Finset (Fin (m + 1)))).filter
          (fun T' => suffixState T' = 3 ∧ T'.card = s ∧ interiorOddRuns T' = u)).card := by
        congr 1
      have hF2 : (F 2).card = if u = 0 then 0 else
          ((𝒥           : Finset (Finset (Fin (m + 1)))).filter
            (fun T' => suffixState T' = 2 ∧ T'.card = s ∧ interiorOddRuns T' = u - 1)).card := by
        cases u with
        | zero =>
          simp only [↓reduceIte, 𝓇                  , 𝒹                                ]
          intro T' h; have := (𝒜.mp                 h).2.2.2; simp at this
        | succ u =>
          simp only [𝓓               , ↓reduceIte, 𝓭                 ]
          congr 1; ext T'; simp [F]
      rw [hF0, hF1, hF2, hF3]
    -- Helper for st ∈ {1, 2, 3}: last must be in T, so card = T'.card + 1 and runs = runs T'
    have hrec_pos : ∀ st : Fin 4, st ≠ 0 →
        dpCount (m + 1) st s u =
          if s = 0 then 0 else
          ((𝒥           : Finset (Finset (Fin (m + 1)))).filter
            (fun T' => (match suffixState T' with | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 2) = st ∧
              T'.card = s - 1 ∧ interiorOddRuns T' = u)).card := by
      intro st hstne
      unfold dpCount
      rw [dpCount_split]
      have hterm1 : ((𝒥           : Finset (Finset (Fin (m + 1)))).filter (fun T' =>
          suffixState (T'.map Fin.castSuccEmb) = st ∧
          (T'.map Fin.castSuccEmb).card = s ∧
          interiorOddRuns (T'.map Fin.castSuccEmb) = u)).card = 0 := by
        rw [𝓇                  , 𝒹                                ]
        intro T' hmem
        have hst0 : suffixState (T'.map Fin.castSuccEmb) = 0 :=
          (suffixState_spec (m + 1) _).1.mpr (last_notMem_map_castSucc T')
        exact hstne (hst0 ▸ (𝒜.mp                 hmem).2.1).symm
      rw [hterm1, zero_add]
      have hsimp : ∀ T' : Finset (Fin (m + 1)),
          (suffixState (insert (Fin.last (m + 1)) (T'.map Fin.castSuccEmb)) = st ∧
           (insert (Fin.last (m + 1)) (T'.map Fin.castSuccEmb)).card = s ∧
           interiorOddRuns (insert (Fin.last (m + 1)) (T'.map Fin.castSuccEmb)) = u) ↔
          ((match suffixState T' with | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 2) = st ∧
           T'.card + 1 = s ∧ interiorOddRuns T' = u) := by
        intro T'
        have hmem_last : Fin.last (m + 1) ∈ insert (Fin.last (m + 1)) (T'.map Fin.castSuccEmb) :=
          𝒪                      _ _
        have hst_eq : suffixState (insert (Fin.last (m + 1)) (T'.map Fin.castSuccEmb)) =
            match suffixState T' with | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 2 := by
          simp [suffixState, hmem_last, restrictFin_insert_last]
        have hcard_eq : (insert (Fin.last (m + 1)) (T'.map Fin.castSuccEmb)).card = T'.card + 1 := by
          rw [𝒿                            (last_notMem_map_castSucc T'), 𝓸              ]
        have hruns_eq : interiorOddRuns (insert (Fin.last (m + 1)) (T'.map Fin.castSuccEmb)) =
            interiorOddRuns T' := by
          rw [interiorOddRuns_succ, restrictFin_insert_last]
          simp [hmem_last]
        rw [hst_eq, hcard_eq, hruns_eq]
      cases s with
      | zero =>
        simp only [↓reduceIte, 𝓇                  , 𝒹                                ]
        intro T' h
        exact (𝒜.mp                 h).2.2.1 (Fin.last (m + 1)) (𝒪                      _ _)
      | succ s =>
        simp only [𝓓               , ↓reduceIte, 𝓭                 ]
        congr 1; ext T'
        simp only [𝒜                , 𝒦              , true_and, hsimp, Nat.add_right_cancel_iff]
    have hrec1 : dpCount (m + 1) 1 s u = if s = 0 then 0 else dpCount m 1 (s - 1) u := by
      rw [hrec_pos 1 (by decide)]
      split_ifs with hs0
      · rfl
      · unfold dpCount; congr 1; ext T'
        simp only [𝒜                , 𝒦              , true_and]
        have hiff : (match suffixState T' with | 0 => (2 : Fin 4) | 1 => 1 | 2 => 3 | 3 => 2) = 1 ↔
            suffixState T' = 1 := by generalize suffixState T' = st; fin_cases st <;> decide
        rw [hiff]
    have hrec2 : dpCount (m + 1) 2 s u =
        if s = 0 then 0 else dpCount m 0 (s - 1) u + dpCount m 3 (s - 1) u := by
      rw [hrec_pos 2 (by decide)]
      split_ifs with hs0
      · rfl
      · unfold dpCount
        have hunion : (𝒥           : Finset (Finset (Fin (m + 1)))).filter
            (fun T' => (match suffixState T' with | 0 => (2 : Fin 4) | 1 => 1 | 2 => 3 | 3 => 2) = 2 ∧
              T'.card = s - 1 ∧ interiorOddRuns T' = u) =
            (𝒥.filter           (fun T' => suffixState T' = 0 ∧ T'.card = s - 1 ∧ interiorOddRuns T' = u)) ∪
            (𝒥.filter           (fun T' => suffixState T' = 3 ∧ T'.card = s - 1 ∧ interiorOddRuns T' = u)) := by
          ext T'; simp only [𝒜                , 𝒦              , true_and, 𝒯               ]
          have hiff : (match suffixState T' with | 0 => (2 : Fin 4) | 1 => 1 | 2 => 3 | 3 => 2) = 2 ↔
              suffixState T' = 0 ∨ suffixState T' = 3 := by
            generalize suffixState T' = st; fin_cases st <;> decide
          rw [hiff]; tauto
        rw [hunion, 𝒲                            ]
        rw [𝒴                   ]; intro T' h1 h2
        have a := (𝒜.mp                 h1).2.1; have b := (𝒜.mp                 h2).2.1
        rw [a] at b; exact absurd b (by decide)
    have hrec3 : dpCount (m + 1) 3 s u = if s = 0 then 0 else dpCount m 2 (s - 1) u := by
      rw [hrec_pos 3 (by decide)]
      split_ifs with hs0
      · rfl
      · unfold dpCount; congr 1; ext T'
        simp only [𝒜                , 𝒦              , true_and]
        have hiff : (match suffixState T' with | 0 => (2 : Fin 4) | 1 => 1 | 2 => 3 | 3 => 2) = 3 ↔
            suffixState T' = 2 := by generalize suffixState T' = st; fin_cases st <;> decide
        rw [hiff]
    -- Match all 4 matrix entries against hrec0, hrec1, hrec2, hrec3
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [dpStep]
      rw [dpAddMat_get (dpAddMat_valid hval.1 hval.2.1) (dpAddMat_valid (dpShiftU_valid hval.2.2.1) hval.2.2.2) hs hu,
        dpAddMat_get hval.1 hval.2.1 hs hu,
        dpAddMat_get (dpShiftU_valid hval.2.2.1) hval.2.2.2 hs hu,
        dpShiftU_get hval.2.2.1 hs hu]
      rw [(ih s u hs hu).1, (ih s u hs hu).2.1, (ih s u hs hu).2.2.2, hrec0]
      split_ifs with hu0
      · omega
      · rw [(ih s (u - 1) hs (by omega)).2.2.1]; omega
    · simp only [dpStep]
      rw [dpShiftS_get hval.2.1 hs hu, hrec1]
      split_ifs with hs0
      · rfl
      · exact (ih (s - 1) u (by omega) hu).2.1
    · simp only [dpStep]
      rw [dpShiftS_get (dpAddMat_valid hval.1 hval.2.2.2) hs hu, hrec2]
      split_ifs with hs0
      · rfl
      · rw [dpAddMat_get hval.1 hval.2.2.2 (by omega) hu,
          (ih (s - 1) u (by omega) hu).1, (ih (s - 1) u (by omega) hu).2.2.2]
    · simp only [dpStep]
      rw [dpShiftS_get hval.2.2.1 hs hu, hrec3]
      split_ifs with hs0
      · rfl
      · exact (ih (s - 1) u (by omega) hu).2.2.1

def dpSumRow (r : List ℕ) (lim : ℕ) : ℕ :=
  (r.take (lim + 1)).foldl (· + ·) 0

def dpFaceRow (st : DPState) (s : ℕ) : ℕ :=
  let lim := 20 - s
  dpSumRow (st.a0.getD s []) lim + dpSumRow (st.a1.getD s []) lim +
  dpSumRow (st.a2.getD s []) lim + dpSumRow (st.a3.getD s []) lim

lemma foldl_add_eq_sum (l : List ℕ) (init : ℕ) :
    l.foldl (· + ·) init = init + l.sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp only [𝕰              , 𝕩            , ih]; omega

lemma dpSumRow_eq_finset_sum (r : List ℕ) (hr : r.length = 11) (lim : ℕ) :
    dpSumRow r lim = ∑ u ∈ 𝓦            (min (lim + 1) 11), r.getD u 0 := by
  unfold dpSumRow
  rw [foldl_add_eq_sum, zero_add]
  have hgen : ∀ (k : ℕ) (l : List ℕ), k ≤ l.length →
      (l.take k).sum = ∑ u ∈ 𝓦            k, l.getD u 0 := by
    intro k; induction k with
    | zero => intro l _; simp
    | succ k ih =>
      intro l hk
      rw [𝕨                , 𝕪              , ih l (by omega), 𝕊                    ]
      congr 1
      have hlt : k < l.length := by omega
      simp [𝕯                        hlt]
  have htake : r.take (lim + 1) = r.take (min (lim + 1) 11) := by
    by_cases h : lim + 1 ≤ 11
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega), 𝔒                      (by omega), 𝔒                      (by omega)]
  rw [htake]
  exact hgen _ r (by omega)

/-- For every `1 ≤ s ≤ 20`, `dpFaceRow (runDP m dpInitState) s` equals the exact count of
`s`-vertex faces of `C(m + 1, 20)`. -/
lemma dpFaceRow_eq_gale_count (m : ℕ) {s : ℕ} (hs1 : 1 ≤ s) (hs20 : s ≤ 20) :
    dpFaceRow (runDP m dpInitState) s =
      ((𝒥           : Finset (Finset (Fin (m + 1)))).filter
        (fun T => T.card = s ∧ T.card + interiorOddRuns T ≤ 20)).card := by
  classical
  have hval := runDP_valid m
  have hslt : s < 21 := by omega
  have hr0 : ((runDP m dpInitState).a0.getD s []).length = 11 := by
    rw [𝒳                    _ _ (by rw [hval.1.1]; omega)]
    exact hval.1.2 _ (𝓠                _)
  have hr1 : ((runDP m dpInitState).a1.getD s []).length = 11 := by
    rw [𝒳                    _ _ (by rw [hval.2.1.1]; omega)]
    exact hval.2.1.2 _ (𝓠                _)
  have hr2 : ((runDP m dpInitState).a2.getD s []).length = 11 := by
    rw [𝒳                    _ _ (by rw [hval.2.2.1.1]; omega)]
    exact hval.2.2.1.2 _ (𝓠                _)
  have hr3 : ((runDP m dpInitState).a3.getD s []).length = 11 := by
    rw [𝒳                    _ _ (by rw [hval.2.2.2.1]; omega)]
    exact hval.2.2.2.2 _ (𝓠                _)
  dsimp only [dpFaceRow]
  rw [dpSumRow_eq_finset_sum _ hr0, dpSumRow_eq_finset_sum _ hr1,
    dpSumRow_eq_finset_sum _ hr2, dpSumRow_eq_finset_sum _ hr3]
  set R := 𝓦            (min (20 - s + 1) 11)
  have hsum_eq :
      (∑ u ∈ R, ((runDP m dpInitState).a0.getD s []).getD u 0) +
      (∑ u ∈ R, ((runDP m dpInitState).a1.getD s []).getD u 0) +
      (∑ u ∈ R, ((runDP m dpInitState).a2.getD s []).getD u 0) +
      (∑ u ∈ R, ((runDP m dpInitState).a3.getD s []).getD u 0) =
      ∑ u ∈ R, (dpCount m 0 s u + dpCount m 1 s u + dpCount m 2 s u + dpCount m 3 s u) := by
    simp only [← 𝒸                     ]
    refine 𝒵                rfl fun u hu => ?_
    have hult : u < 11 := by
      have := 𝒻.mp                hu; omega
    have hcorr := runDP_correct m s u hslt hult
    simp only [matGet] at hcorr
    rw [hcorr.1, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2]
  rw [hsum_eq]
  -- Each u term sums over the 4 states = card of {T | T.card = s ∧ interiorOddRuns T = u}
  have hper_u : ∀ u : ℕ,
      dpCount m 0 s u + dpCount m 1 s u + dpCount m 2 s u + dpCount m 3 s u =
      ((𝒥           : Finset (Finset (Fin (m + 1)))).filter
        (fun T => T.card = s ∧ interiorOddRuns T = u)).card := by
    intro u
    unfold dpCount
    let G (st : Fin 4) := (𝒥           : Finset (Finset (Fin (m + 1)))).filter
      (fun T => suffixState T = st ∧ T.card = s ∧ interiorOddRuns T = u)
    have hunion : ((G 0 ∪ G 1) ∪ G 2) ∪ G 3 =
        (𝒥           : Finset (Finset (Fin (m + 1)))).filter
          (fun T => T.card = s ∧ interiorOddRuns T = u) := by
      ext T; simp only [G, 𝒯               , 𝒜                , 𝒦              , true_and]
      constructor
      · rintro (((⟨_, hc, hr⟩ | ⟨_, hc, hr⟩) | ⟨_, hc, hr⟩) | ⟨_, hc, hr⟩) <;> exact ⟨hc, hr⟩
      · intro ⟨hc, hr⟩
        have hcases : suffixState T = 0 ∨ suffixState T = 1 ∨ suffixState T = 2 ∨ suffixState T = 3 := by
          generalize suffixState T = st; fin_cases st <;> simp
        rcases hcases with h | h | h | h
        · left; left; left; exact ⟨h, hc, hr⟩
        · left; left; right; exact ⟨h, hc, hr⟩
        · left; right; exact ⟨h, hc, hr⟩
        · right; exact ⟨h, hc, hr⟩
    have hd01 : Disjoint (G 0) (G 1) := by
      rw [𝒴                   ]; intro T h1 h2
      have a := (𝒜.mp                 h1).2.1; have b := (𝒜.mp                 h2).2.1
      rw [a] at b; exact absurd b (by decide)
    have hd012 : Disjoint (G 0 ∪ G 1) (G 2) := by
      rw [𝒴                   ]; intro T h1 h2
      have b := (𝒜.mp                 h2).2.1
      rcases 𝒯.mp                h1 with h | h <;>
        (have a := (𝒜.mp                 h).2.1; rw [a] at b; exact absurd b (by decide))
    have hd0123 : Disjoint ((G 0 ∪ G 1) ∪ G 2) (G 3) := by
      rw [𝒴                   ]; intro T h1 h2
      have b := (𝒜.mp                 h2).2.1
      rcases 𝒯.mp                h1 with h12 | h
      · rcases 𝒯.mp                h12 with h | h <;>
          (have a := (𝒜.mp                 h).2.1; rw [a] at b; exact absurd b (by decide))
      · have a := (𝒜.mp                 h).2.1; rw [a] at b; exact absurd b (by decide)
    rw [← hunion, 𝒲                             hd0123, 𝒲                             hd012,
      𝒲                             hd01]
  rw [𝒵                rfl (fun u _ => hper_u u)]
  -- Sum over u ∈ R equals card of biUnion = {T | T.card = s ∧ T.card + interiorOddRuns T ≤ 20}
  rw [← 𝕧                  ]
  · congr 1
    ext T
    simp only [𝕗                 , 𝒻               , 𝒜                , 𝒦              , true_and, R]
    constructor
    · rintro ⟨u, hu, hcard, hruns⟩
      exact ⟨hcard, by omega⟩
    · rintro ⟨hcard, hbound⟩
      have hruns_le_s : interiorOddRuns T ≤ s := by
        rw [← hcard]; exact 𝓾                   (interiorOddLefts_subset T)
      exact ⟨interiorOddRuns T, by omega, hcard, rfl⟩
  · intro u₁ _ u₂ _ hne
    show Disjoint _ _
    rw [𝒴                   ]
    intro T h1 h2
    exact hne ((𝒜.mp                 h1).2.2.symm.trans (𝒜.mp                 h2).2.2)

/-- Exact `f`-vector `(f_0, ..., f_{19})` of the cyclic polytope `C(169, 20)`. -/
def cyclic169F : List ℕ :=
  [169, 14196, 790244, 32795126, 1082239158, 29581203652, 688819456468,
   13948593993477, 249524848105533, 3992397569688528, 28956900849063122,
   116032750404153323, 292518643859253422, 496180018484575308,
   584473699791202936, 481597206221145014, 273352102619897301,
   102129246109883564, 22660039030493150, 2266003903049315]

set_option maxRecDepth 20000 in
lemma dpFaceRow_168_all :
    (𝔦          20).map (fun k => dpFaceRow (runDP 168 dpInitState) (k + 1)) = cyclic169F := by
  decide

lemma dpFaceRow_168_get (k : Fin 20) :
    dpFaceRow (runDP 168 dpInitState) (k.val + 1) = cyclic169F.getD k.val 0 := by
  have h := congrArg (fun l : List ℕ => l.getD k.val 0) dpFaceRow_168_all
  have hlen : k.val < ((𝔦          20).map (fun j => dpFaceRow (runDP 168 dpInitState) (j + 1))).length := by
    simp [k.isLt]
  rw [𝒳                    _ _ hlen, 𝔞               , 𝕮                 ] at h
  exact h

end OMA.P_oeis_a013640

theorem OMA.solution : type_of% @OMA.S_oeis_a013640.main := by
  let P₀ := OMA.P_oeis_a013640.cyclicPolytopeH 20 169 (by omega) (by omega)
  obtain ⟨Pm, hlow, htop⟩ :=
    OMA.P_oeis_a013640.stack_iter (d := 20) (by omega) P₀ 4203045807457
  refine ⟨Pm.poly, OMA.S_oeis_a013640.a013640, Pm.isSimplicialPolytope, ?_, rfl, ?_, ?_⟩
  · intro k
    have hfc := Pm.hasFaceCount (by omega) k.isLt
    have hP₀_card : (P₀.subFaces (k.val + 1)).card = OMA.P_oeis_a013640.cyclic169F.getD k.val 0 := by
      rw [OMA.P_oeis_a013640.cyclicPolytopeH_subFaces_card 20 169 (by omega) (by omega)
        (by omega) (by omega)]
      rw [← OMA.P_oeis_a013640.dpFaceRow_eq_gale_count 168 (by omega) (by omega)]
      exact OMA.P_oeis_a013640.dpFaceRow_168_get k
    have hcard_eq : (Pm.subFaces (k.val + 1)).card = OMA.S_oeis_a013640.a013640 k := by
      by_cases hk : k.val < 19
      · rw [hlow k.val hk, hP₀_card]
        have hcheck : ∀ j : Fin 20, j.val < 19 →
            OMA.P_oeis_a013640.cyclic169F.getD j.val 0 + 4203045807457 * 𝓺          20 j.val =
              OMA.S_oeis_a013640.a013640 j := by decide
        exact hcheck k hk
      · have hk19 : k.val = 19 := by omega
        have hk20 : k.val + 1 = 20 := by omega
        have hP0_20 : (P₀.subFaces 20).card = OMA.P_oeis_a013640.cyclic169F.getD 19 0 := by
          simpa [hk19] using hP₀_card
        have ha19 : OMA.S_oeis_a013640.a013640 k = OMA.S_oeis_a013640.a013640 (19 : Fin 20) :=
          congrArg OMA.S_oeis_a013640.a013640 (Fin.ext hk19)
        rw [hk20, htop, hP0_20, ha19]
        decide
    rwa [hcard_eq] at hfc
  · decide
  · decide
