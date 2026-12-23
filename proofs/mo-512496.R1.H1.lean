import OMAReductions.R_mo_512496_R1
open Finset renaming mem_univ → 𝒞,sum_congr → 𝒦,univ → 𝒪,mem_filter → 𝒬,sum_add_distrib → 𝒳,sum_eq_single → 𝒶,sum_filter → 𝒷,mul_sum → 𝒿,sum_sub_distrib → 𝓊,card_univ → 𝓍,sum_subtype → 𝓎,mem_powersetCard → 𝓏,prod_congr → 𝓒,add_sum_erase → 𝓖,sum_mul → 𝓘,mem_map → 𝓙,subset_univ → 𝓚,sum_const → 𝓢,mem_erase → 𝓣,sum_ite_eq → 𝓯,sum_boole → 𝓱,card_map → 𝓴,prod_mul_distrib → 𝓷,sum_neg_distrib → 𝓸,mul_prod_erase → 𝓹,sum_ite_eq' → 𝓾,sum_eq_zero → 𝓿,sum_subset → 𝔂,sum_comm → 𝔈,sum_range_sub → 𝔣,sum_pair → 𝔤,sum_fiberwise_of_maps_to → 𝔥,sum_coe_sort → 𝔦,sum_bij → 𝔧,prod_univ_sum → 𝔨,prod_subtype → 𝔩,prod_filter → 𝔪,prod_eq_single → 𝔫,prod_eq_one → 𝔬,mem_singleton → 𝔭,mem_insert → 𝔮,mem_image_of_mem → 𝔯,mem_image → 𝔰,mem_coe → 𝔱,eq_of_subset_of_card_le → 𝔲,card_image_of_injective → 𝔳
open Fintype renaming card → 𝒜,equivOfCardEq → 𝒻,card_coe → 𝒽,card_subtype_compl → 𝓃,card_pos_iff → 𝓇,card_unique → 𝓈,card_congr → 𝓉,card_fin → 𝓜,sum_prod_type → 𝓧,bijective_iff_injective_and_card → 𝓨,sum_sum_type → 𝓫,sum_unique → 𝓬,sum_prod_type_right → 𝓵,equivFin → 𝔁,prod_prod_type → 𝔖,card_sum → 𝔗,card_eq_zero_iff → 𝔘
open Function renaming Injective → 𝒰,Bijective → 𝓺
open Matrix renaming submatrix_apply → 𝒥,add_apply → 𝒩,fromBlocks → 𝒯,of_apply → 𝒱,of → 𝒲,mul_apply → 𝒴,det_mul → 𝒵,fromBlocks_multiply → 𝒸,det_submatrix_equiv_self → 𝒹,smul_apply → 𝓁,transpose_apply → 𝓂,det_one → 𝓅,diagonal_apply → 𝓆,neg_apply → 𝓌,one_mul → 𝓐,mul_one → 𝓑,sub_apply → 𝓓,det_transpose → 𝓔,mul_neg → 𝓗,one_apply → 𝓠,smul_mul → 𝓥,diagonal → 𝓦,zero_apply → 𝓭,det_apply' → 𝓮,det → 𝓶,mul_diagonal → 𝓻,det_permute' → 𝓼,det_diagonal → 𝓽,zero_mul → 𝔇,neg_mul → 𝔉,mul_zero → 𝔙,mulVec → 𝔚,map_apply → 𝔛,exists_mulVec_eq_zero_iff → 𝔜,det_zero_of_column_eq → 𝔞,det_unique → 𝔟,det_succ_row_zero → 𝔡,det_isEmpty → 𝔢
open Nat renaming card_eq_fintype_card → 𝓀,pos_of_ne_zero → 𝓛,cast_sub → 𝓲,cast_pos → 𝓳,sub_add_cancel → 𝔄,lt_of_le_of_ne → 𝔅,le_of_not_lt → 𝔍,cast_ne_zero → 𝔎,cast_zero → 𝔒,cast_one → 𝔓,card → 𝔔
open Real renaming cos → 𝒢,sqrt → 𝒾,cos_sub → 𝓩,cos_add → 𝓪,sin → 𝓰,sin_nat_mul_pi → 𝔀,mul_self_sqrt → 𝔃,sqrt_mul → 𝔏,cos_neg → 𝔑,sqrt_sq → 𝔴,sqrt_pos → 𝔵,sqrt_one → 𝔶,sin_zero → 𝔷,sin_sub → 𝔸,sin_pos_of_pos_of_lt_pi → 𝔹,sin_add → 𝔾,pi_pos → 𝕀
open Set renaming mem_singleton_iff → 𝓋


namespace OMA.P_mo_512496_R1_H1

open OMA.S_mo_512496 Matrix SimpleGraph

private lemma det_sq_submatrix_equiv {M₁ M₂ N₁ N₂ : Type}
    [Fintype M₁] [DecidableEq M₁] [Fintype M₂] [DecidableEq M₂]
    [Fintype N₁] [DecidableEq N₁] [Fintype N₂] [DecidableEq N₂]
    (e₁ : M₁ ≃ M₂) (e₂ : N₁ ≃ N₂) (A : Matrix M₂ N₂ ℚ) (f : M₁ ≃ N₁) :
    ((A.submatrix e₁ (e₂ ∘ f)).det) ^ 2 =
      ((A.submatrix id (e₂ ∘ f ∘ e₁.symm)).det) ^ 2 := by
  have heq : A.submatrix e₁ (e₂ ∘ f) =
      (A.submatrix id (e₂ ∘ f ∘ e₁.symm)).submatrix e₁ e₁ := by
    ext i j
    simp [𝒥                     ]
  rw [heq, 𝒹                              ]

private lemma det_sq_eq_of_equiv {M N : Type}
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (A : Matrix M N ℚ) (g₁ g₂ : M ≃ N) :
    ((A.submatrix id g₁).det) ^ 2 = ((A.submatrix id g₂).det) ^ 2 := by
  have h1 : |(A.submatrix id g₁).det| = |(A.submatrix id g₂).det| := by
    let σ : Equiv.Perm M := g₁.trans g₂.symm
    have hg : (g₁ : M → N) = g₂ ∘ σ := by
      funext i
      simp [σ]
    rw [hg]
    change |((A.submatrix id g₂).submatrix id σ).det| = |(A.submatrix id g₂).det|
    rw [𝓼                  , abs_mul, abs_unit_intCast, one_mul]
  rw [← sq_abs ((A.submatrix id g₁).det), ← sq_abs ((A.submatrix id g₂).det), h1]

private noncomputable def equivInsertZero {α : Type} [DecidableEq α] {d : ℕ}
    (x₀ : α) (e : Fin d ≃ {x : α // x ≠ x₀}) : Fin (d + 1) ≃ α where
  toFun := Fin.cases x₀ (fun j => (e j).val)
  invFun x := if hx : x = x₀ then 0 else (e.symm ⟨x, hx⟩).succ
  left_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have hne : (e j).val ≠ x₀ := (e j).property
      simp [hne]
  right_inv x := by
    by_cases hx : x = x₀
    · subst hx; simp
    · simp [hx]

private noncomputable def edgeInc {W : Type} [DecidableEq W]
    (ord : W → ℕ) (e : Sym2 W) (u : W) : ℚ :=
  if hu : u ∈ e then
    if ord u < ord (Sym2.Mem.other hu) then 1
    else if ord (Sym2.Mem.other hu) < ord u then -1
    else 0
  else 0

private lemma edgeInc_eq_zero_of_notMem {W : Type} [DecidableEq W]
    (ord : W → ℕ) {e : Sym2 W} {u : W} (hu : u ∉ e) :
    edgeInc ord e u = 0 := by
  simp [edgeInc, hu]

private lemma edgeInc_mk {W : Type} [DecidableEq W]
    (ord : W → ℕ) (hord : 𝒰                  ord) {a b : W} (hab : a ≠ b) (u : W) :
    edgeInc ord s(a, b) u =
      (if ord a < ord b then (1 : ℚ) else -1) *
        ((if u = a then 1 else 0) - (if u = b then 1 else 0)) := by
  have hord_ne : ord a ≠ ord b := hord.ne hab
  by_cases hua : u = a
  · subst hua
    have hmem : u ∈ s(u, b) := Sym2.mem_mk_left u b
    have hother : Sym2.Mem.other hmem = b := by
      have hsp := Sym2.other_spec hmem
      rcases Sym2.eq_iff.mp hsp with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact False.elim (hab h1)
    simp only [edgeInc, dif_pos hmem, hother, if_true, if_neg hab, sub_zero, mul_one]
    by_cases hlt : ord u < ord b
    · simp [hlt]
    · have hgt : ord b < ord u := 𝔅                  (𝔍                hlt) hord_ne.symm
      simp [hlt, hgt]
  · by_cases hub : u = b
    · subst hub
      have hmem : u ∈ s(a, u) := Sym2.mem_mk_right a u
      have hother : Sym2.Mem.other hmem = a := by
        have hsp := Sym2.other_spec hmem
        rcases Sym2.eq_iff.mp hsp with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact False.elim (hua h1)
        · exact h2
      simp only [edgeInc, dif_pos hmem, hother, if_neg hua, if_true, zero_sub, mul_neg, mul_one]
      by_cases hlt : ord a < ord u
      · have hnot : ¬ord u < ord a := Nat.not_lt.mpr hlt.le
        simp [hlt, hnot]
      · have hgt : ord u < ord a := 𝔅                  (𝔍                hlt) hord_ne.symm
        simp [hlt, hgt]
    · have hnotmem : u ∉ s(a, b) := by
        rw [Sym2.mem_iff]
        rintro (rfl | rfl)
        · exact hua rfl
        · exact hub rfl
      simp [edgeInc, hnotmem, hua, hub]

private lemma edgeInc_mul_self_or_other {W : Type} [DecidableEq W]
    (ord : W → ℕ) (hord : 𝒰                  ord) {a b : W} (hab : a ≠ b) (u w : W) :
    edgeInc ord s(a, b) u * edgeInc ord s(a, b) w =
      (if u = w then (if u ∈ s(a, b) then (1 : ℚ) else 0)
       else -(if s(u, w) = s(a, b) then (1 : ℚ) else 0)) := by
  rw [edgeInc_mk ord hord hab u, edgeInc_mk ord hord hab w]
  have hsgn_sq : (if ord a < ord b then (1 : ℚ) else -1) *
      (if ord a < ord b then (1 : ℚ) else -1) = 1 := by
    split_ifs <;> norm_num
  have hprod : ((if ord a < ord b then (1 : ℚ) else -1) *
        ((if u = a then 1 else 0) - (if u = b then 1 else 0))) *
      ((if ord a < ord b then (1 : ℚ) else -1) *
        ((if w = a then 1 else 0) - (if w = b then 1 else 0))) =
      ((if u = a then 1 else 0) - (if u = b then 1 else 0)) *
        ((if w = a then 1 else 0) - (if w = b then 1 else 0)) := by
    calc _ = ((if ord a < ord b then (1 : ℚ) else -1) *
              (if ord a < ord b then (1 : ℚ) else -1)) *
             (((if u = a then 1 else 0) - (if u = b then 1 else 0)) *
              ((if w = a then 1 else 0) - (if w = b then 1 else 0))) := by ring
      _ = _ := by rw [hsgn_sq, one_mul]
  rw [hprod]
  by_cases huw : u = w
  · subst huw
    rw [if_pos rfl]
    by_cases hua : u = a
    · subst hua
      simp [Sym2.mem_iff, hab]
    · by_cases hub : u = b
      · subst hub
        simp [Sym2.mem_iff, hua]
      · simp [Sym2.mem_iff, hua, hub]
  · rw [if_neg huw]
    by_cases hua : u = a <;> by_cases hub : u = b <;>
      by_cases hwa : w = a <;> by_cases hwb : w = b <;>
      simp_all

private lemma lapMatrix_eq_sum_edgeInc {W : Type} [Fintype W] [DecidableEq W]
    (ord : W → ℕ) (hord : 𝒰                  ord)
    (G : SimpleGraph W) [DecidableRel G.Adj] (u w : W) :
    (G.lapMatrix ℚ) u w =
      ∑ e ∈ G.edgeFinset, edgeInc ord e u * edgeInc ord e w := by
  have hterm : ∀ e ∈ G.edgeFinset,
      edgeInc ord e u * edgeInc ord e w =
        (if u = w then (if u ∈ e then (1 : ℚ) else 0)
         else -(if s(u, w) = e then (1 : ℚ) else 0)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he
      exact edgeInc_mul_self_or_other ord hord (G.ne_of_adj hadj) u w
  rw [𝒦                rfl hterm]
  simp only [SimpleGraph.lapMatrix, 𝓓               , SimpleGraph.degMatrix,
    𝓆                    , SimpleGraph.adjMatrix_apply]
  by_cases huw : u = w
  · subst huw
    have hnot : ¬G.Adj u u := G.loopless.irrefl u
    simp only [if_true, if_neg hnot, sub_zero, 𝓱               ]
    rw [← G.incidenceFinset_eq_filter u, G.card_incidenceFinset_eq_degree u]
  · simp only [if_neg huw, zero_sub, 𝓸                     , neg_inj]
    by_cases hadj : G.Adj u w
    · have hmem : s(u, w) ∈ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using hadj
      rw [if_pos hadj]
      have hsum : (∑ x ∈ G.edgeFinset, if s(u, w) = x then (1 : ℚ) else 0) = 1 := by
        rw [𝓯                 G.edgeFinset s(u, w) (fun _ => (1 : ℚ)), if_pos hmem]
      exact hsum.symm
    · have hmem : s(u, w) ∉ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using hadj
      rw [if_neg hadj]
      have hsum : (∑ x ∈ G.edgeFinset, if s(u, w) = x then (1 : ℚ) else 0) = 0 := by
        rw [𝓯                 G.edgeFinset s(u, w) (fun _ => (1 : ℚ)), if_neg hmem]
      exact hsum.symm

private noncomputable def minorSq {M N : Type}
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (B : Matrix M N ℚ) (S : Finset N) : ℚ :=
  if h : S.card = 𝒜            M then
    let g₀ : M ≃ S := 𝒻                     (by rw [𝒽               , h])
    ((B.submatrix id (fun i : M => (g₀ i).val)).det) ^ 2
  else 0

private lemma minorSq_eq_of_equiv {M N : Type}
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (B : Matrix M N ℚ) (S : Finset N) (g : M ≃ S) :
    minorSq B S = ((B.submatrix id (fun i : M => (g i).val)).det) ^ 2 := by
  have hcard : S.card = 𝒜            M := by
    have hc := 𝓉                  g
    rwa [𝒽               , eq_comm] at hc
  dsimp only [minorSq]
  rw [dif_pos hcard]
  let g₀ : M ≃ S := 𝒻                     (by rw [𝒽               , hcard])
  let B_S : Matrix M S ℚ := fun i e => B i e.val
  change ((B_S.submatrix id g₀).det) ^ 2 = ((B_S.submatrix id g).det) ^ 2
  exact det_sq_eq_of_equiv B_S g₀ g

private lemma det_mul_transpose_eq_sum_powersetCard {M N : Type}
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (B : Matrix M N ℚ) :
    (B * B.transpose).det =
      ∑ S ∈ (𝒪           : Finset N).powersetCard (𝒜            M), minorSq B S := by
  classical
  rw [𝓮                ]
  have hexp (σ : Equiv.Perm M) :
      ((Equiv.Perm.sign σ : ℤ) : ℚ) * (∏ i : M, (B * B.transpose) (σ i) i) =
        ∑ f : M → N, (∏ i : M, B i (f i)) *
          (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i : M, B (σ i) (f i)) := by
    have hprod : (∏ i : M, (B * B.transpose) (σ i) i) =
        ∑ f : M → N, ∏ i : M, (B (σ i) (f i) * B i (f i)) := by
      simp only [𝒴               , 𝓂                     ]
      have hps := 𝔨                    (fun _ : M => (𝒪           : Finset N))
        (fun i j => B (σ i) j * B i j)
      simpa using hps
    rw [hprod, 𝒿             ]
    refine 𝒦                rfl fun f _ => ?_
    rw [𝓷                      ]
    ring
  have hsum_step : (∑ σ : Equiv.Perm M, ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i : M, (B * B.transpose) (σ i) i) =
      ∑ σ : Equiv.Perm M, ∑ f : M → N, (∏ i : M, B i (f i)) *
        (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i : M, B (σ i) (f i)) :=
    𝒦                rfl fun σ _ => hexp σ
  rw [hsum_step, 𝔈              ]
  have hinner (f : M → N) :
      (∑ x : Equiv.Perm M, (∏ i : M, B i (f i)) *
        (((Equiv.Perm.sign x : ℤ) : ℚ) * ∏ i : M, B (x i) (f i))) =
      (∏ i : M, B i (f i)) * (B.submatrix id f).det := by
    rw [← 𝒿             , 𝓮                ]
    rfl
  simp_rw [hinner]
  let Inj : Finset (M → N) := 𝒪.filter           𝒰                 
  have hfilter : (∑ f : M → N, (∏ i : M, B i (f i)) * (B.submatrix id f).det) =
      ∑ f ∈ Inj, (∏ i : M, B i (f i)) * (B.submatrix id f).det := by
    refine (𝔂                 (𝓚                  Inj) ?_).symm
    intro f _ hf
    have hnot : ¬𝒰                  f := fun hi => hf (𝒬.mpr                 ⟨𝒞               f, hi⟩)
    unfold 𝒰                  at hnot
    push Not at hnot
    obtain ⟨i₁, i₂, hfeq, hne⟩ := hnot
    have hdet0 : (B.submatrix id f).det = 0 :=
      𝔞                            hne (fun k => by simp [𝒥                     , hfeq])
    rw [hdet0, mul_zero]
  rw [hfilter]
  let P := (𝒪           : Finset N).powersetCard (𝒜            M)
  have hmaps : ∀ f ∈ Inj, 𝒪.image           f ∈ P := by
    intro f hf
    have hinj : 𝒰                  f := (𝒬.mp                 hf).2
    rw [𝓏                      ]
    refine ⟨𝓚                  _, ?_⟩
    rw [𝔳                              𝒪           hinj, 𝓍               ]
  rw [← 𝔥                               hmaps]
  refine 𝒦                rfl fun S hS => ?_
  have hScard : S.card = 𝒜            M := (𝓏.mp                       hS).2
  let g₀ : M ≃ S := 𝒻                     (by rw [𝒽               , hScard])
  let B₀ : Matrix M M ℚ := B.submatrix id (fun i : M => (g₀ i).val)
  have hminor : minorSq B S = B₀.det ^ 2 := minorSq_eq_of_equiv B S g₀
  rw [hminor]
  let φ : Equiv.Perm M → (M → N) := fun τ i => (g₀ (τ i)).val
  have hbij : (∑ f ∈ Inj.filter (fun f => 𝒪.image           f = S),
      (∏ i : M, B i (f i)) * (B.submatrix id f).det) =
      ∑ τ ∈ (𝒪           : Finset (Equiv.Perm M)),
        (∏ i : M, B i (φ τ i)) * (B.submatrix id (φ τ)).det := by
    refine (𝔧              (fun τ _ => φ τ) ?_ ?_ ?_ ?_).symm
    · intro τ _
      have hinj_φ : 𝒰                  (φ τ) :=
        Subtype.val_injective.comp (g₀.injective.comp τ.injective)
      refine 𝒬.mpr                 ⟨𝒬.mpr                 ⟨𝒞               _, hinj_φ⟩, ?_⟩
      ext y
      simp only [𝔰               , 𝒞              , true_and, φ]
      constructor
      · rintro ⟨i, rfl⟩
        exact (g₀ (τ i)).property
      · intro hy
        exact ⟨τ.symm (g₀.symm ⟨y, hy⟩), by simp⟩
    · intro τ₁ _ τ₂ _ hφ
      ext i
      have h1 : (g₀ (τ₁ i)).val = (g₀ (τ₂ i)).val := congrFun hφ i
      exact g₀.injective (Subtype.ext h1)
    · intro f hf
      obtain ⟨hf_inj_mem, hf_img⟩ := 𝒬.mp                 hf
      have hf_inj : 𝒰                  f := (𝒬.mp                 hf_inj_mem).2
      let fS : M → S := fun i => ⟨f i, by rw [← hf_img]; exact 𝔯                       f (𝒞               i)⟩
      have hfS_inj : 𝒰                  fS := fun i₁ i₂ h => hf_inj (congrArg Subtype.val h)
      have hfS_bij : 𝓺                  fS :=
        (𝓨                                        fS).mpr
          ⟨hfS_inj, by rw [𝒽               , hScard]⟩
      let ef : M ≃ S := Equiv.ofBijective fS hfS_bij
      let τ : Equiv.Perm M := ef.trans g₀.symm
      refine ⟨τ, 𝒞               τ, ?_⟩
      funext i
      change (g₀ (g₀.symm (ef i))).val = f i
      rw [Equiv.apply_symm_apply]
      rfl
    · intro τ _
      rfl
  rw [hbij]
  have hperm (τ : Equiv.Perm M) :
      (B.submatrix id (φ τ)).det = ((Equiv.Perm.sign τ : ℤ) : ℚ) * B₀.det := by
    have hsub : B.submatrix id (φ τ) = B₀.submatrix id τ := by
      ext i j
      rfl
    rw [hsub, 𝓼                  ]
  simp_rw [hperm]
  have hpull : (∑ τ : Equiv.Perm M,
      (∏ i : M, B i (φ τ i)) * (((Equiv.Perm.sign τ : ℤ) : ℚ) * B₀.det)) =
      (∑ τ : Equiv.Perm M, ((Equiv.Perm.sign τ : ℤ) : ℚ) * ∏ i : M, B₀ᵀ (τ i) i) * B₀.det := by
    rw [𝓘             ]
    refine 𝒦                rfl fun τ _ => ?_
    have hp : (∏ i : M, B i (φ τ i)) = ∏ i : M, B₀ᵀ (τ i) i := by
      refine 𝓒                 rfl fun i _ => ?_
      simp [B₀, φ, 𝓂                     , 𝒥                     ]
    rw [hp]
    ring
  rw [hpull]
  have hdetT : (∑ τ : Equiv.Perm M, ((Equiv.Perm.sign τ : ℤ) : ℚ) * ∏ i : M, B₀ᵀ (τ i) i) =
      B₀.det := by
    rw [← 𝓔                    B₀, 𝓮                ]
  rw [hdetT, sq]

private lemma tree_inc_det_sq :
    ∀ (d : ℕ) {W : Type} [Fintype W] [DecidableEq W]
      (ord : W → ℕ) (_ : 𝒰                  ord)
      (T : SimpleGraph W) [DecidableRel T.Adj]
      (_ : T.IsTree) (root : W)
      (_ : 𝒜            {u : W // u ≠ root} = d)
      (g : {u : W // u ≠ root} ≃ {e : Sym2 W // e ∈ T.edgeFinset}),
      ((𝒲         fun (x y : {u : W // u ≠ root}) =>
          edgeInc ord (g y).val x.val).det) ^ 2 = 1
  | 0, W, _, _, ord, _, T, _, _, root, hd, g => by
      have : IsEmpty {u : W // u ≠ root} := 𝔘.mp                        hd
      simp [𝔢                 ]
  | d + 1, W, _, _, ord, hord, T, _, hT, root, hd, g => by
      classical
      have hne_sub : Nonempty {u : W // u ≠ root} :=
        𝓇.mp                    (by omega)
      obtain ⟨⟨u_some, hu_some⟩⟩ := hne_sub
      have : Nontrivial W := ⟨⟨u_some, root, hu_some⟩⟩
      obtain ⟨u₁, u₂, hne12, hdeg1, hdeg2⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ leaf : W, leaf ≠ root ∧ T.degree leaf = 1 := by
        by_cases h1 : u₁ = root
        · exact ⟨u₂, fun h2 => hne12 (h1.trans h2.symm), hdeg2⟩
        · exact ⟨u₁, h1, hdeg1⟩
      obtain ⟨leaf, hleaf_ne, hleaf_deg⟩ := hex_leaf
      obtain ⟨nbr, hadj_leaf, huniq_nbr⟩ :=
        SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hleaf_deg
      have hleaf_ne_nbr : leaf ≠ nbr := T.ne_of_adj hadj_leaf
      let e_leaf : Sym2 W := s(leaf, nbr)
      have he_leaf : e_leaf ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj_leaf
      have hleaf_mem_iff : ∀ e : {e : Sym2 W // e ∈ T.edgeFinset},
          leaf ∈ e.val ↔ e = ⟨e_leaf, he_leaf⟩ := by
        intro ⟨e, he⟩
        constructor
        · intro hmem
          apply Subtype.ext
          dsimp only [e_leaf]
          induction e using Sym2.ind with
          | _ a b =>
            have hadj : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he
            rcases Sym2.mem_iff.mp hmem with rfl | rfl
            · rw [huniq_nbr b hadj]
            · rw [huniq_nbr a hadj.symm, Sym2.eq_swap]
        · intro h
          rw [congrArg Subtype.val h]
          exact Sym2.mem_mk_left leaf nbr
      let V_nr := {u : W // u ≠ root}
      let E_T := {e : Sym2 W // e ∈ T.edgeFinset}
      let x₀ : V_nr := ⟨leaf, hleaf_ne⟩
      let e₀ : E_T := ⟨e_leaf, he_leaf⟩
      let W' := {w : W // w ∈ ({leaf}ᶜ : Set W)}
      let T' : SimpleGraph W' := T.induce ({leaf}ᶜ : Set W)
      have hT'_tree : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hleaf_deg,
         hT.isAcyclic.induce ({leaf}ᶜ : Set W)⟩
      let root' : W' := ⟨root, fun h => hleaf_ne (𝓋.mp                     h).symm⟩
      let V'_nr := {u' : W' // u' ≠ root'}
      let E_T' := {e' : Sym2 W' // e' ∈ T'.edgeFinset}
      let eq_V : V'_nr ≃ {x : V_nr // x ≠ x₀} :=
        { toFun := fun u' =>
            ⟨⟨u'.val.val, fun h => u'.property (Subtype.ext h)⟩,
             fun h => u'.val.property (𝓋.mpr                     (congrArg Subtype.val h))⟩
          invFun := fun x =>
            ⟨⟨x.val.val, fun h => x.property (Subtype.ext (𝓋.mp                     h))⟩,
             fun h => x.val.property (congrArg Subtype.val h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hcard_rem_V : 𝒜            {x : V_nr // x ≠ x₀} = d := by
        have hc := 𝓃                          (fun x : V_nr => x = x₀)
        have h1 : 𝒜            {x : V_nr // x = x₀} = 1 := 𝓈                  
        change 𝒜            {x : V_nr // ¬x = x₀} = d
        rw [hc, hd, h1]
        omega
      have hcard_V'_nr : 𝒜            V'_nr = d := by
        rw [𝓉                  eq_V, hcard_rem_V]
      have hcard_ET : 𝒜            E_T = d + 1 := by
        rw [← 𝓉                  g, hd]
      have hcard_rem_E : 𝒜            {e : E_T // e ≠ e₀} = d := by
        have hc := 𝓃                          (fun e : E_T => e = e₀)
        have h1 : 𝒜            {e : E_T // e = e₀} = 1 := 𝓈                  
        change 𝒜            {e : E_T // ¬e = e₀} = d
        rw [hc, hcard_ET, h1]
        omega
      have hcard_W' : 𝒜            W' = d + 1 := by
        have hc := 𝓃                          (fun u' : W' => u' = root')
        have h1 : 𝒜            {u' : W' // u' = root'} = 1 := 𝓈                  
        have hpos : 1 ≤ 𝒜            W' := 𝓇.mpr                    ⟨root'⟩
        have hc' : 𝒜            {u' : W' // ¬u' = root'} = d := hcard_V'_nr
        rw [hc, h1] at hc'
        omega
      have hcard_ET' : 𝒜            E_T' = d := by
        have hce := hT'_tree.card_edgeFinset
        rw [hcard_W'] at hce
        have hcoe : 𝒜            E_T' = T'.edgeFinset.card := 𝒽                _
        omega
      let mapE : E_T' → {e : E_T // e ≠ e₀} := fun e' =>
        ⟨⟨Sym2.map Subtype.val e'.val, by
            rcases e' with ⟨e'_val, he'_mem⟩
            induction e'_val using Sym2.ind with
            | _ a' b' =>
              have hadj' : T'.Adj a' b' := SimpleGraph.mem_edgeFinset.mp he'_mem
              exact SimpleGraph.mem_edgeFinset.mpr hadj'⟩,
         by
            intro heq
            have hval : Sym2.map Subtype.val e'.val = e_leaf :=
              congrArg (fun z : E_T => z.val) heq
            have hmem : leaf ∈ Sym2.map Subtype.val e'.val := by
              rw [hval]; exact Sym2.mem_mk_left leaf nbr
            rcases e' with ⟨e'_val, _⟩
            induction e'_val using Sym2.ind with
            | _ a' b' =>
              rcases Sym2.mem_iff.mp hmem with h1 | h2
              · exact a'.property (𝓋.mpr                     h1.symm)
              · exact b'.property (𝓋.mpr                     h2.symm)⟩
      have hmapE_inj : 𝒰                  mapE := by
        intro e₁ e₂ h
        have hv : Sym2.map Subtype.val e₁.val = Sym2.map Subtype.val e₂.val :=
          congrArg (fun z : {e : E_T // e ≠ e₀} => z.val.val) h
        exact Subtype.ext (Sym2.map.injective Subtype.val_injective hv)
      have hmapE_bij : 𝓺                  mapE :=
        (𝓨                                        mapE).mpr
          ⟨hmapE_inj, by rw [hcard_ET', hcard_rem_E]⟩
      let eq_E : E_T' ≃ {e : E_T // e ≠ e₀} := Equiv.ofBijective mapE hmapE_bij
      let e_fin_V : Fin d ≃ V'_nr := (𝒻                     (by rw [𝓜               , hcard_V'_nr])).symm
      let g' : V'_nr ≃ E_T' :=
        𝒻                     (by rw [hcard_V'_nr, hcard_ET'])
      let e_row : Fin (d + 1) ≃ V_nr := equivInsertZero x₀ (e_fin_V.trans eq_V)
      let e_col_E : Fin (d + 1) ≃ E_T := equivInsertZero e₀ ((e_fin_V.trans g').trans eq_E)
      let A_raw : Matrix V_nr E_T ℚ := fun x e => edgeInc ord e.val x.val
      have hdet_reroute :
          ((𝒲         fun x y : V_nr => edgeInc ord (g y).val x.val).det) ^ 2 =
          ((A_raw.submatrix e_row e_col_E).det) ^ 2 := by
        change ((A_raw.submatrix id g).det) ^ 2 = ((A_raw.submatrix e_row e_col_E).det) ^ 2
        have h1 : ((A_raw.submatrix e_row e_col_E).det) ^ 2 =
            ((A_raw.submatrix id (e_row.symm.trans e_col_E)).det) ^ 2 := by
          have heq : A_raw.submatrix e_row e_col_E =
              (A_raw.submatrix id (e_row.symm.trans e_col_E)).submatrix e_row e_row := by
            ext i j
            simp [𝒥                     ]
          rw [heq, 𝒹                              ]
        rw [h1]
        exact det_sq_eq_of_equiv A_raw g (e_row.symm.trans e_col_E)
      rw [hdet_reroute]
      let M_fin : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := A_raw.submatrix e_row e_col_E
      change M_fin.det ^ 2 = 1
      rw [𝔡                       , Fin.sum_univ_succ]
      have hrow0_succ : ∀ j : Fin d, M_fin 0 j.succ = 0 := by
        intro j
        change edgeInc ord (e_col_E j.succ).val (e_row 0).val = 0
        have hr0 : (e_row 0).val = leaf := rfl
        rw [hr0]
        apply edgeInc_eq_zero_of_notMem
        intro hmem
        have heq := (hleaf_mem_iff (e_col_E j.succ)).mp hmem
        exact (((e_fin_V.trans g').trans eq_E) j).property heq
      have hsum_zero : (∑ j : Fin d, (-1 : ℚ) ^ (j.succ : ℕ) * M_fin 0 j.succ *
          (M_fin.submatrix Fin.succ j.succ.succAbove).det) = 0 := by
        refine 𝓿                  fun j _ => ?_
        rw [hrow0_succ j, mul_zero, zero_mul]
      rw [hsum_zero, add_zero]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      have h00_sq : (M_fin 0 0) ^ 2 = 1 := by
        change (edgeInc ord e_leaf leaf) ^ 2 = 1
        dsimp only [e_leaf]
        rw [edgeInc_mk ord hord hleaf_ne_nbr leaf]
        simp only [if_true, if_neg hleaf_ne_nbr, sub_zero, mul_one]
        split_ifs <;> norm_num
      rw [mul_pow, h00_sq, one_mul]
      let ord' : W' → ℕ := fun w' => ord w'.val
      have hord' : 𝒰                  ord' := hord.comp Subtype.val_injective
      let M_sub : Matrix V'_nr V'_nr ℚ :=
        𝒲         fun x' y' => edgeInc ord' (g' y').val x'.val
      have hsub_eq : M_fin.submatrix Fin.succ Fin.succ = M_sub.submatrix e_fin_V e_fin_V := by
        ext i j
        change edgeInc ord ((eq_E (g' (e_fin_V j))).val).val ((eq_V (e_fin_V i)).val).val =
          edgeInc ord' (g' (e_fin_V j)).val (e_fin_V i).val
        let x' := e_fin_V i
        let e' := g' (e_fin_V j)
        change edgeInc ord (Sym2.map Subtype.val e'.val) x'.val.val =
          edgeInc ord' e'.val x'.val
        rcases e' with ⟨e'_val, he'_mem⟩
        induction e'_val using Sym2.ind with
        | _ a' b' =>
          have hadj' : T'.Adj a' b' := SimpleGraph.mem_edgeFinset.mp he'_mem
          have hne' : a' ≠ b' := T'.ne_of_adj hadj'
          have hne_val : a'.val ≠ b'.val := Subtype.val_injective.ne hne'
          rw [Sym2.map_mk]
          rw [edgeInc_mk ord hord hne_val x'.val.val, edgeInc_mk ord' hord' hne' x'.val]
          have h1 : (x'.val.val = a'.val) ↔ (x'.val = a') := Subtype.ext_iff.symm
          have h2 : (x'.val.val = b'.val) ↔ (x'.val = b') := Subtype.ext_iff.symm
          simp only [ord', h1, h2]
      rw [hsub_eq, 𝒹                              ]
      exact tree_inc_det_sq d ord' hord' T' hT'_tree root' hcard_V'_nr g'

private def graphOfEdges {W : Type} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] (S : Finset {e : Sym2 W // e ∈ G.edgeFinset}) : SimpleGraph W :=
  SimpleGraph.fromEdgeSet (Subtype.val '' (S : Set {e : Sym2 W // e ∈ G.edgeFinset}))

private lemma graphOfEdges_adj {W : Type} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] (S : Finset {e : Sym2 W // e ∈ G.edgeFinset}) (a b : W) :
    (graphOfEdges G S).Adj a b ↔ ∃ e ∈ S, e.val = s(a, b) := by
  dsimp only [graphOfEdges]
  rw [SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_image, 𝔱             ]
  constructor
  · rintro ⟨⟨e, heS, heq⟩, _⟩
    exact ⟨e, heS, heq⟩
  · rintro ⟨e, heS, heq⟩
    have hadj : G.Adj a b := by
      have hm := e.property
      rw [heq, SimpleGraph.mem_edgeFinset] at hm
      exact hm
    exact ⟨⟨e, heS, heq⟩, G.ne_of_adj hadj⟩

private lemma graphOfEdges_le {W : Type} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] (S : Finset {e : Sym2 W // e ∈ G.edgeFinset}) :
    graphOfEdges G S ≤ G := by
  intro a b hadj
  obtain ⟨e, _, heq⟩ := (graphOfEdges_adj G S a b).mp hadj
  have hm := e.property
  rw [heq, SimpleGraph.mem_edgeFinset] at hm
  exact hm

private lemma graphOfEdges_edgeFinset {W : Type} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] (S : Finset {e : Sym2 W // e ∈ G.edgeFinset})
    [DecidableRel (graphOfEdges G S).Adj] :
    (graphOfEdges G S).edgeFinset = S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext e₀
  simp only [SimpleGraph.mem_edgeFinset, 𝓙             ,
    Function.Embedding.coeFn_mk]
  induction e₀ using Sym2.ind with
  | _ a b =>
    exact graphOfEdges_adj G S a b

private lemma minorSq_eq_zero_of_not_tree {W : Type} [Fintype W] [DecidableEq W]
    (ord : W → ℕ) (hord : 𝒰                  ord)
    (G : SimpleGraph W) [DecidableRel G.Adj] (root : W)
    (S : Finset {e : Sym2 W // e ∈ G.edgeFinset})
    (hScard : S.card = 𝒜            {u : W // u ≠ root})
    (hnot : ¬(graphOfEdges G S).IsTree) :
    minorSq (𝒲         fun (x : {u : W // u ≠ root}) (e : {e : Sym2 W // e ∈ G.edgeFinset}) =>
      edgeInc ord e.val x.val) S = 0 := by
  classical
  let V' := {u : W // u ≠ root}
  let E := {e : Sym2 W // e ∈ G.edgeFinset}
  let B : Matrix V' E ℚ := 𝒲         fun x e => edgeInc ord e.val x.val
  let H := graphOfEdges G S
  have hV_card : 𝒜            W = 𝒜            V' + 1 := by
    have hc : 𝒜            {u : W // u ≠ root} = 𝒜            W - 𝒜            {u : W // u = root} :=
      𝓃                          (fun u : W => u = root)
    have h1 : 𝒜            {u : W // u = root} = 1 := 𝓈                  
    have hpos : 1 ≤ 𝒜            W := 𝓇.mpr                    ⟨root⟩
    change 𝒜            W = 𝒜            {u : W // u ≠ root} + 1
    rw [hc, h1]
    exact (𝔄                  hpos).symm
  have hH_card : 𝔔        H.edgeSet + 1 = 𝔔        W := by
    rw [𝓀                       , 𝓀                       , ← H.edgeFinset_card,
      graphOfEdges_edgeFinset G S, 𝓴              , hScard, hV_card]
  have hnot_conn : ¬H.Connected := by
    intro hconn
    exact hnot (H.isTree_iff_connected_and_card.mpr ⟨hconn, hH_card⟩)
  have hnot_pre : ¬H.Preconnected := by
    intro hpre
    exact hnot_conn { preconnected := hpre, nonempty := ⟨root⟩ }
  unfold SimpleGraph.Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨u₁, u₂, hnot_reach12⟩ := hnot_pre
  have hex_unreach : ∃ u₀ : W, ¬H.Reachable u₀ root := by
    by_cases h1 : H.Reachable u₁ root
    · refine ⟨u₂, fun h2 => hnot_reach12 (h1.trans h2.symm)⟩
    · exact ⟨u₁, h1⟩
  obtain ⟨u₀, hu₀_not_root⟩ := hex_unreach
  have hu₀_ne : u₀ ≠ root :=
    fun h => hu₀_not_root (h ▸ SimpleGraph.Reachable.refl (G := H) root)
  let g₀ : V' ≃ S := 𝒻                     (by rw [𝒽               , hScard])
  rw [minorSq_eq_of_equiv B S g₀]
  let M_S : Matrix V' V' ℚ := B.submatrix id (fun i : V' => (g₀ i).val)
  suffices hdet0 : M_S.det = 0 by
    change M_S.det ^ 2 = 0
    rw [hdet0, zero_pow (by norm_num)]
  rw [← 𝓔                   ]
  apply 𝔜.mp                               
  let w : V' → ℚ := fun x => if H.Reachable x.val u₀ then 1 else 0
  have hw_ne : w ≠ 0 := by
    intro hz
    have h1 : w ⟨u₀, hu₀_ne⟩ = 0 := congrFun hz ⟨u₀, hu₀_ne⟩
    have h2 : w ⟨u₀, hu₀_ne⟩ = 1 := if_pos (SimpleGraph.Reachable.refl u₀)
    linarith
  refine ⟨w, hw_ne, ?_⟩
  ext y
  simp only [Pi.zero_apply, 𝔚            , dotProduct, 𝓂                     , M_S, B,
    𝒥                     , 𝒱              , id_eq]
  rcases g₀ y with ⟨⟨e_val, he_G⟩, he_S⟩
  dsimp only
  induction e_val using Sym2.ind with
  | _ a b =>
    have hadj_H : H.Adj a b := (graphOfEdges_adj G S a b).mpr ⟨⟨s(a, b), he_G⟩, he_S, rfl⟩
    have hab : a ≠ b := H.ne_of_adj hadj_H
    by_cases hra : H.Reachable a u₀
    · have hrb : H.Reachable b u₀ := hadj_H.symm.reachable.trans hra
      have ha_ne : a ≠ root := fun h => hu₀_not_root (h ▸ hra.symm)
      have hb_ne : b ≠ root := fun h => hu₀_not_root (h ▸ hrb.symm)
      let xa : V' := ⟨a, ha_ne⟩
      let xb : V' := ⟨b, hb_ne⟩
      have hxab : xa ≠ xb := fun h => hab (congrArg Subtype.val h)
      have hterm (x : V') : edgeInc ord s(a, b) x.val * w x =
          (if ord a < ord b then (1 : ℚ) else -1) *
            ((if x = xa then 1 else 0) - (if x = xb then 1 else 0)) := by
        rw [edgeInc_mk ord hord hab x.val]
        by_cases hxa : x = xa
        · subst hxa
          have hwa : w xa = 1 := if_pos hra
          have hxa_b : xa.val ≠ b := hab
          rw [hwa, if_pos (rfl : xa.val = a), if_neg hxa_b, if_pos (rfl : xa = xa), if_neg hxab,
            mul_one]
        · by_cases hxb : x = xb
          · subst hxb
            have hwb : w xb = 1 := if_pos hrb
            have hxb_a : xb.val ≠ a := hab.symm
            rw [hwb, if_neg hxb_a, if_pos (rfl : xb.val = b), if_neg hxa, if_pos (rfl : xb = xb),
              mul_one]
          · have hna : x.val ≠ a := fun h => hxa (Subtype.ext h)
            have hnb : x.val ≠ b := fun h => hxb (Subtype.ext h)
            rw [if_neg hxa, if_neg hxb, if_neg hna, if_neg hnb]
            split_ifs <;> ring
      simp_rw [hterm]
      rw [← 𝒿             , 𝓊                     ,
        𝓾                  𝒪           xa (fun _ => (1 : ℚ)),
        𝓾                  𝒪           xb (fun _ => (1 : ℚ)),
        if_pos (𝒞               xa), if_pos (𝒞               xb), sub_self, mul_zero]
    · have hrb : ¬H.Reachable b u₀ := fun hb => hra (hadj_H.reachable.trans hb)
      refine 𝓿                  fun x _ => ?_
      rw [edgeInc_mk ord hord hab x.val]
      by_cases hxa : x.val = a
      · have hw0 : w x = 0 := if_neg (hxa ▸ hra)
        rw [hw0, mul_zero]
      · by_cases hxb : x.val = b
        · have hw0 : w x = 0 := if_neg (hxb ▸ hrb)
          rw [hw0, mul_zero]
        · simp [hxa, hxb]

theorem kirchhoff_general {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (root : W) :
    let ι (x : {u : W // u ≠ root}) : W := x.val
    (trees G : ℚ) = ((G.lapMatrix ℚ).submatrix ι ι).det := by
  classical
  intro ι
  let ord : W → ℕ := fun w => ((𝔁                W) w).val
  have hord : 𝒰                  ord :=
    Fin.val_injective.comp (𝔁                W).injective
  let V' := {u : W // u ≠ root}
  let E := {e : Sym2 W // e ∈ G.edgeFinset}
  let B : Matrix V' E ℚ := 𝒲         fun x e => edgeInc ord e.val x.val
  have hlap : (G.lapMatrix ℚ).submatrix ι ι = B * B.transpose := by
    ext x y
    simp only [𝒥                     , ι, 𝒴               , 𝓂                     , B,
      𝒱              , lapMatrix_eq_sum_edgeInc ord hord G x.val y.val]
    exact (𝔦                   G.edgeFinset
      (fun e => edgeInc ord e x.val * edgeInc ord e y.val)).symm
  rw [hlap, det_mul_transpose_eq_sum_powersetCard B]
  let P := (𝒪           : Finset E).powersetCard (𝒜            V')
  have hminor_eval : ∀ S ∈ P,
      minorSq B S = if (graphOfEdges G S).IsTree then 1 else 0 := by
    intro S hS
    have hScard : S.card = 𝒜            V' := (𝓏.mp                       hS).2
    by_cases htree : (graphOfEdges G S).IsTree
    · rw [if_pos htree]
      let H := graphOfEdges G S
      let g₀ : V' ≃ S := 𝒻                     (by rw [𝒽               , hScard])
      rw [minorSq_eq_of_equiv B S g₀]
      let e_map : S ≃ {e₀ : Sym2 W // e₀ ∈ H.edgeFinset} :=
        { toFun := fun s =>
            ⟨s.val.val, by
              have hm : s.val.val ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩ :=
                𝓙.mpr              ⟨s.val, s.property, rfl⟩
              exact (graphOfEdges_edgeFinset G S).symm ▸ hm⟩
          invFun := fun e₀ =>
            ⟨⟨e₀.val, by
                have hm : e₀.val ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩ :=
                  (graphOfEdges_edgeFinset G S) ▸ e₀.property
                obtain ⟨e, _, heq⟩ := 𝓙.mp              hm
                exact heq ▸ e.property⟩,
             by
                have hm : e₀.val ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩ :=
                  (graphOfEdges_edgeFinset G S) ▸ e₀.property
                obtain ⟨e, heS, heq⟩ := 𝓙.mp              hm
                have : e = ⟨e₀.val, heq ▸ e.property⟩ := Subtype.ext heq
                rwa [← this]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact tree_inc_det_sq (𝒜            V') ord hord H htree root rfl (g₀.trans e_map)
    · rw [if_neg htree]
      exact minorSq_eq_zero_of_not_tree ord hord G root S hScard htree
  rw [𝒦                rfl hminor_eval, 𝓱               ]
  congr 1
  unfold trees
  rw [𝓀                       ]
  have hV_card : 𝒜            W = 𝒜            V' + 1 := by
    have hc : 𝒜            {u : W // u ≠ root} = 𝒜            W - 𝒜            {u : W // u = root} :=
      𝓃                          (fun u : W => u = root)
    have h1 : 𝒜            {u : W // u = root} = 1 := 𝓈                  
    have hpos : 1 ≤ 𝒜            W := 𝓇.mpr                    ⟨root⟩
    change 𝒜            W = 𝒜            {u : W // u ≠ root} + 1
    rw [hc, h1]
    exact (𝔄                  hpos).symm
  let TreeSub := {T : SimpleGraph W // T ≤ G ∧ T.IsTree}
  let edgesOf (T : SimpleGraph W) : Finset E :=
    𝒪.filter           (fun e : E => e.val ∈ T.edgeSet)
  have hgraph_edgesOf (T : SimpleGraph W) (hTG : T ≤ G) :
      graphOfEdges G (edgesOf T) = T := by
    ext a b
    rw [graphOfEdges_adj]
    constructor
    · rintro ⟨e, he, heq⟩
      have hm : e.val ∈ T.edgeSet := (𝒬.mp                 he).2
      rw [heq] at hm
      simpa using hm
    · intro hadj
      have heG : s(a, b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (hTG hadj)
      refine ⟨⟨s(a, b), heG⟩, ?_, rfl⟩
      exact 𝒬.mpr                 ⟨𝒞               _, by simpa using hadj⟩
  have hedgesOf_graph (S : Finset E) : edgesOf (graphOfEdges G S) = S := by
    ext e
    simp only [edgesOf, 𝒬                , 𝒞              , true_and]
    rcases e with ⟨e_val, heG⟩
    induction e_val using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, graphOfEdges_adj]
      constructor
      · rintro ⟨e', he'S, heq⟩
        have : e' = ⟨s(a, b), heG⟩ := Subtype.ext heq
        rwa [← this]
      · intro hmem
        exact ⟨⟨s(a, b), heG⟩, hmem, rfl⟩
  let eq_trees : TreeSub ≃ {S : Finset E // S ∈ P ∧ (graphOfEdges G S).IsTree} :=
    { toFun := fun ⟨T, hTG, hT⟩ =>
        ⟨edgesOf T,
         ⟨𝓏.mpr                       ⟨𝓚                  _, by
            have h1 : ((graphOfEdges G (edgesOf T)).edgeFinset).card = (edgesOf T).card := by
              rw [graphOfEdges_edgeFinset G (edgesOf T), 𝓴              ]
            rw [hgraph_edgesOf T hTG] at h1
            have h2 := hT.card_edgeFinset
            omega⟩,
          by rwa [hgraph_edgesOf T hTG]⟩⟩
      invFun := fun ⟨S, _, hS_tree⟩ =>
        ⟨graphOfEdges G S, graphOfEdges_le G S, hS_tree⟩
      left_inv := fun ⟨T, hTG, _⟩ => Subtype.ext (hgraph_edgesOf T hTG)
      right_inv := fun ⟨S, _, _⟩ => Subtype.ext (hedgesOf_graph S) }
  rw [𝓉                  eq_trees]
  have hcoe_card : 𝒜            {S : Finset E // S ∈ P ∧ (graphOfEdges G S).IsTree} =
      (P.filter (fun S => (graphOfEdges G S).IsTree)).card := by
    rw [← 𝒽               ]
    refine 𝓉                 
      { toFun := fun x => ⟨x.val, 𝒬.mpr                 x.property⟩
        invFun := fun x => ⟨x.val, 𝒬.mp                 x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact hcoe_card


private lemma kirchhoff_real {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (root : W) :
    let ι (x : {u : W // u ≠ root}) : W := x.val
    (trees G : ℝ) = ((G.lapMatrix ℝ).submatrix ι ι).det := by
  intro ι
  have hq := kirchhoff_general G root
  dsimp only at hq
  have hcast : ((trees G : ℚ) : ℝ) = (((G.lapMatrix ℚ).submatrix ι ι).det : ℝ) :=
    congrArg (Rat.cast : ℚ → ℝ) hq
  rw [Rat.cast_natCast] at hcast
  rw [hcast]
  have hdet := RingHom.map_det (Rat.castHom ℝ) ((G.lapMatrix ℚ).submatrix ι ι)
  rw [Rat.coe_castHom] at hdet
  rw [hdet]
  congr 1
  ext x y
  simp only [RingHom.mapMatrix_apply, 𝔛               , 𝒥                     ,
    SimpleGraph.lapMatrix, 𝓓               , SimpleGraph.degMatrix, 𝓆                    ,
    SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

private lemma lapMatrix_row_sum_zero {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (u : W) :
    ∑ w : W, (G.lapMatrix ℝ) u w = 0 := by
  simp only [SimpleGraph.lapMatrix, 𝓓               , SimpleGraph.degMatrix,
    𝓆                    , SimpleGraph.adjMatrix_apply, 𝓊                     ,
    𝓯                , 𝒞              , ↓reduceIte, 𝓱               ]
  have hdeg : (𝒪.filter           (fun x => G.Adj u x)).card = G.degree u := by
    rw [← G.card_neighborFinset_eq_degree u]
    congr 1
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg, sub_self]

private lemma lapMatrix_symm {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (u w : W) :
    (G.lapMatrix ℝ) u w = (G.lapMatrix ℝ) w u := by
  by_cases h : u = w
  · subst h; rfl
  · have h' : w ≠ u := Ne.symm h
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply, h, h', G.adj_comm]

private lemma lapMatrix_col_sum_zero {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (w : W) :
    ∑ u : W, (G.lapMatrix ℝ) u w = 0 := by
  simp_rw [lapMatrix_symm G _ w]
  exact lapMatrix_row_sum_zero G w

private def equivUnitSumCompl {W : Type} [DecidableEq W] (root : W) :
    Unit ⊕ {u : W // u ≠ root} ≃ W where
  toFun := Sum.elim (fun _ => root) Subtype.val
  invFun w := if h : w = root then Sum.inl () else Sum.inr ⟨w, h⟩
  left_inv s := by
    rcases s with (_ | ⟨u, hu⟩)
    · simp
    · simp [hu]
  right_inv w := by
    by_cases h : w = root
    · subst h; simp
    · simp [h]

private lemma sum_root_add_compl {W : Type} [Fintype W] [DecidableEq W]
    (root : W) (f : W → ℝ) :
    f root + ∑ x : {u : W // u ≠ root}, f x.val = ∑ w : W, f w := by
  rw [← Equiv.sum_comp (equivUnitSumCompl root) f, 𝓫                   ]
  congr 1
  exact (𝓬                  (fun a : Unit => f ((equivUnitSumCompl root) (.inl a)))).symm

private lemma lapMatrix_add_const_det {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (root : W) (c : ℝ) :
    ((G.lapMatrix ℝ) + 𝒲         (fun _ _ => c)).det =
      c * (𝒜            W : ℝ) ^ 2 * (trees G : ℝ) := by
  let V' := {u : W // u ≠ root}
  let ev : Unit ⊕ V' ≃ W := equivUnitSumCompl root
  let L := G.lapMatrix ℝ
  let N : ℝ := (𝒜            W : ℝ)
  have hN_pos : 0 < 𝒜            W := 𝓇.mpr                    ⟨root⟩
  have hN_ne : N ≠ 0 := 𝔎.mpr                hN_pos.ne'
  let M : Matrix W W ℝ := L + 𝒲         (fun _ _ => c)
  rw [← 𝒹                               ev M]
  let M₁₁ : Matrix Unit Unit ℝ := 𝒲         fun _ _ => L root root + c
  let M₁₂ : Matrix Unit V' ℝ := 𝒲         fun _ y => L root y.val + c
  let M₂₁ : Matrix V' Unit ℝ := 𝒲         fun x _ => L x.val root + c
  let L' : Matrix V' V' ℝ := L.submatrix Subtype.val Subtype.val
  let M₂₂ : Matrix V' V' ℝ := L' + 𝒲         (fun _ _ => c)
  have hM_sub : M.submatrix ev ev = 𝒯                 M₁₁ M₁₂ M₂₁ M₂₂ := by
    ext (_ | x) (_ | y) <;> rfl
  rw [hM_sub]
  let E_R : Matrix (Unit ⊕ V') (Unit ⊕ V') ℝ :=
    𝒯                 1 (𝒲         fun _ _ => 1) 0 1
  let E_C : Matrix (Unit ⊕ V') (Unit ⊕ V') ℝ :=
    𝒯                 1 0 (𝒲         fun _ _ => 1) 1
  let F_R : Matrix (Unit ⊕ V') (Unit ⊕ V') ℝ :=
    𝒯                 1 0 (𝒲         fun _ _ => -(1 / N)) 1
  have hdet_ER : E_R.det = 1 := by
    dsimp only [E_R]
    rw [Matrix.det_fromBlocks_zero₂₁, 𝓅             , 𝓅             , mul_one]
  have hdet_EC : E_C.det = 1 := by
    dsimp only [E_C]
    rw [Matrix.det_fromBlocks_zero₁₂, 𝓅             , 𝓅             , mul_one]
  have hdet_FR : F_R.det = 1 := by
    dsimp only [F_R]
    rw [Matrix.det_fromBlocks_zero₁₂, 𝓅             , 𝓅             , mul_one]
  have hcol_sum (w : W) : (L root w + c) + ∑ x : V', (L x.val w + c) = c * N := by
    rw [sum_root_add_compl root (fun u => L u w + c), 𝒳                     ,
      lapMatrix_col_sum_zero G w, zero_add, 𝓢               , 𝓍               , nsmul_eq_mul]
    dsimp only [N]
    ring
  have hrow_sum (u : W) : (L u root + c) + ∑ y : V', (L u y.val + c) = c * N := by
    rw [sum_root_add_compl root (fun w => L u w + c), 𝒳                     ,
      lapMatrix_row_sum_zero G u, zero_add, 𝓢               , 𝓍               , nsmul_eq_mul]
    dsimp only [N]
    ring
  let C₁₁ : Matrix Unit Unit ℝ := 𝒲         fun _ _ => c * N
  let C₁₁_sq : Matrix Unit Unit ℝ := 𝒲         fun _ _ => c * N ^ 2
  let C₁₂ : Matrix Unit V' ℝ := 𝒲         fun _ _ => c * N
  let C₂₁ : Matrix V' Unit ℝ := 𝒲         fun _ _ => c * N
  have hstep1 : E_R * 𝒯                 M₁₁ M₁₂ M₂₁ M₂₂ =
      𝒯                 C₁₁ C₁₂ M₂₁ M₂₂ := by
    dsimp only [E_R]
    rw [𝒸                         ]
    simp only [𝓐             , 𝔇              , zero_add]
    congr 1
    · ext _ _
      simp only [𝒩               , 𝒴               , M₁₁, M₂₁, C₁₁, 𝒱              , one_mul]
      exact hcol_sum root
    · ext _ y
      simp only [𝒩               , 𝒴               , M₁₂, M₂₂, L', C₁₂, 𝒥                     ,
        𝒱              , one_mul]
      exact hcol_sum y.val
  have hstep2 :
      𝒯                 C₁₁ C₁₂ M₂₁ M₂₂ * E_C =
      𝒯                 C₁₁_sq C₁₂ C₂₁ M₂₂ := by
    dsimp only [E_C]
    rw [𝒸                         ]
    simp only [𝓑             , 𝔙              , zero_add]
    congr 1
    · ext _ _
      simp only [𝒩               , 𝒴               , C₁₁, C₁₂, C₁₁_sq, 𝒱              , mul_one,
        𝓢               , 𝓍               , nsmul_eq_mul]
      have hconst := sum_root_add_compl root (fun _ => c * N)
      simp only [𝓢               , 𝓍               , nsmul_eq_mul] at hconst
      calc c * N + (𝒜            V' : ℝ) * (c * N) = (𝒜            W : ℝ) * (c * N) := hconst
        _ = c * N ^ 2 := by dsimp only [N]; ring
    · ext x _
      simp only [𝒩               , 𝒴               , M₂₁, M₂₂, L', C₂₁, 𝒥                     ,
        𝒱              , mul_one]
      exact hrow_sum x.val
  have hstep3 :
      F_R * 𝒯                 C₁₁_sq C₁₂ C₂₁ M₂₂ =
      𝒯                 C₁₁_sq C₁₂ 0 L' := by
    dsimp only [F_R]
    rw [𝒸                         ]
    simp only [𝓐             , 𝔇              , add_zero]
    congr 1
    · ext x _
      simp only [𝒩               , 𝒴               , C₁₁_sq, C₂₁, 𝒱              ,
        𝓬                 , 𝓭                ]
      field_simp [hN_ne]
      ring
    · ext x y
      simp only [𝒩               , 𝒴               , C₁₂, M₂₂, 𝒱              , 𝓬                 ]
      field_simp [hN_ne]
      ring
  have hprod_eq :
      F_R * (E_R * 𝒯                 M₁₁ M₁₂ M₂₁ M₂₂ * E_C) =
      𝒯                 C₁₁_sq C₁₂ 0 L' := by
    rw [hstep1, hstep2, hstep3]
  have hC11_det : C₁₁_sq.det = c * N ^ 2 := by
    rw [𝔟                ]
    rfl
  have hdet_eq := congrArg 𝓶          hprod_eq
  rw [𝒵             , 𝒵             , 𝒵             , hdet_FR, hdet_ER, hdet_EC,
    one_mul, one_mul, mul_one, Matrix.det_fromBlocks_zero₂₁, hC11_det] at hdet_eq
  rw [hdet_eq, kirchhoff_real G root]

private def pathAdj (m : ℕ) (a b : Fin m) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val

private lemma pathAdj_irrefl (m : ℕ) (a : Fin m) : ¬pathAdj m a a := by
  unfold pathAdj
  omega

private lemma pathAdj_symm (m : ℕ) {a b : Fin m} (h : pathAdj m a b) : pathAdj m b a :=
  h.symm

private def pathGraph (m : ℕ) : SimpleGraph (Fin m) :=
  SimpleGraph.fromRel (pathAdj m)

private lemma pathGraph_adj (m : ℕ) (a b : Fin m) :
    (pathGraph m).Adj a b ↔ pathAdj m a b := by
  rw [pathGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact pathAdj_symm m h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    subst heq
    exact pathAdj_irrefl m a h

private lemma pathGraph_isTree (k : ℕ) : (pathGraph (k + 2)).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hreach (x : Fin (k + 2)) : (pathGraph (k + 2)).Reachable 0 x := by
    induction x using Fin.induction with
    | zero => exact SimpleGraph.Reachable.refl 0
    | succ i ih =>
      have hadj : (pathGraph (k + 2)).Adj i.castSucc i.succ := by
        rw [pathGraph_adj]
        left
        simp
      exact ih.trans hadj.reachable
  have hconn : (pathGraph (k + 2)).Connected :=
    { preconnected := fun x y => (hreach x).symm.trans (hreach y)
      nonempty := ⟨0⟩ }
  refine ⟨hconn, ?_⟩
  rw [𝓀                       , 𝓀                       , 𝓜               ,
    ← (pathGraph (k + 2)).edgeFinset_card]
  let emb : Fin (k + 1) ↪ Sym2 (Fin (k + 2)) :=
    { toFun := fun i => s(i.castSucc, i.succ)
      inj' := by
        intro i j hij
        rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.castSucc_injective (k + 1) h1
        · have v1 := congrArg Fin.val h1
          have v2 := congrArg Fin.val h2
          simp only [Fin.val_castSucc, Fin.val_succ] at v1 v2
          omega }
  have hedge_eq : (pathGraph (k + 2)).edgeFinset = (𝒪           : Finset (Fin (k + 1))).map emb := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, pathGraph_adj, pathAdj,
        𝓙             ]
      constructor
      · rintro (hab | hba)
        · let i₀ : Fin (k + 1) := ⟨a.val, by omega⟩
          refine ⟨i₀, 𝒞               _, ?_⟩
          change s(i₀.castSucc, i₀.succ) = s(a, b)
          rw [Sym2.eq_iff]
          exact Or.inl ⟨Fin.ext rfl, Fin.ext hab⟩
        · let i₀ : Fin (k + 1) := ⟨b.val, by omega⟩
          refine ⟨i₀, 𝒞               _, ?_⟩
          change s(i₀.castSucc, i₀.succ) = s(a, b)
          rw [Sym2.eq_iff]
          exact Or.inr ⟨Fin.ext rfl, Fin.ext hba⟩
      · rintro ⟨i, _, hi⟩
        change s(i.castSucc, i.succ) = s(a, b) at hi
        rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1; subst h2; left; simp
        · subst h1; subst h2; right; simp
  rw [hedge_eq, 𝓴              , 𝓍               , 𝓜               ]

private lemma trees_pathGraph (k : ℕ) : trees (pathGraph (k + 2)) = 1 := by
  classical
  unfold trees
  rw [𝓀                       ]
  let P := pathGraph (k + 2)
  have hP_tree : P.IsTree := pathGraph_isTree k
  have : Unique {T : SimpleGraph (Fin (k + 2)) // T ≤ P ∧ T.IsTree} :=
    { default := ⟨P, le_rfl, hP_tree⟩
      uniq := by
        rintro ⟨T, hTP, hT_tree⟩
        apply Subtype.ext
        have hsub : T.edgeFinset ⊆ P.edgeFinset := by
          intro e he
          induction e using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
            exact hTP he
        have hcT := hT_tree.card_edgeFinset
        have hcP := hP_tree.card_edgeFinset
        have hcard_eq : P.edgeFinset.card ≤ T.edgeFinset.card := by omega
        have heq_fin : T.edgeFinset = P.edgeFinset :=
          𝔲                              hsub hcard_eq
        ext a b
        have hmem : s(a, b) ∈ T.edgeFinset ↔ s(a, b) ∈ P.edgeFinset := by rw [heq_fin]
        simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hmem }
  exact 𝓈                  

private lemma exists_fin_swap_of_pathAdj {k : ℕ} {x y : Fin (k + 2)}
    (h : pathAdj (k + 2) x y) :
    ∃ i : Fin (k + 1), Equiv.swap i.castSucc i.succ = Equiv.swap x y := by
  rcases h with hxy | hyx
  · refine ⟨⟨x.val, by omega⟩, ?_⟩
    have hx : (⟨x.val, by omega⟩ : Fin (k + 1)).castSucc = x := Fin.ext rfl
    have hy : (⟨x.val, by omega⟩ : Fin (k + 1)).succ = y := Fin.ext (by simpa using hxy)
    rw [hx, hy]
  · refine ⟨⟨y.val, by omega⟩, ?_⟩
    have hy : (⟨y.val, by omega⟩ : Fin (k + 1)).castSucc = y := Fin.ext rfl
    have hx : (⟨y.val, by omega⟩ : Fin (k + 1)).succ = x := Fin.ext (by simpa using hyx)
    rw [hy, hx, Equiv.swap_comm]

private lemma swap_pair_adj_iff (k : ℕ) {a b c d : Fin (k + 2)}
    (hab : a ≠ b) (hcd : c ≠ d) (hne : (a, b) ≠ (c, d)) :
    (∃ i : Fin (k + 1),
      (Equiv.swap i.castSucc i.succ a, Equiv.swap i.castSucc i.succ b) = (c, d)) ↔
    ((pathAdj (k + 2) a c ∧ b = d) ∨ (a = c ∧ pathAdj (k + 2) b d) ∨
      (pathAdj (k + 2) a b ∧ c = b ∧ d = a)) := by
  constructor
  · rintro ⟨i, hpair⟩
    have ha : Equiv.swap i.castSucc i.succ a = c := (Prod.mk.inj hpair).1
    have hb : Equiv.swap i.castSucc i.succ b = d := (Prod.mk.inj hpair).2
    let p₀ := i.castSucc
    let p₁ := i.succ
    have hp01 : pathAdj (k + 2) p₀ p₁ := Or.inl (by simp [p₀, p₁])
    have hp_ne : p₀ ≠ p₁ := fun h => pathAdj_irrefl (k + 2) p₀ (h ▸ hp01)
    by_cases ha_in : a = p₀ ∨ a = p₁
    · by_cases hb_in : b = p₀ ∨ b = p₁
      · right; right
        rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
        · exact False.elim (hab rfl)
        · refine ⟨hp01, ?_, ?_⟩
          · rw [← ha]; exact Equiv.swap_apply_left p₀ p₁
          · rw [← hb]; exact Equiv.swap_apply_right p₀ p₁
        · refine ⟨pathAdj_symm (k + 2) hp01, ?_, ?_⟩
          · rw [← ha]; exact Equiv.swap_apply_right p₀ p₁
          · rw [← hb]; exact Equiv.swap_apply_left p₀ p₁
        · exact False.elim (hab rfl)
      · push Not at hb_in
        left
        have hbd : b = d := by
          rw [← hb, Equiv.swap_apply_of_ne_of_ne hb_in.1 hb_in.2]
        rcases ha_in with rfl | rfl
        · have hc : c = p₁ := by rw [← ha]; exact Equiv.swap_apply_left p₀ p₁
          rw [hc]; exact ⟨hp01, hbd⟩
        · have hc : c = p₀ := by rw [← ha]; exact Equiv.swap_apply_right p₀ p₁
          rw [hc]; exact ⟨pathAdj_symm (k + 2) hp01, hbd⟩
    · push Not at ha_in
      have hac : a = c := by
        rw [← ha, Equiv.swap_apply_of_ne_of_ne ha_in.1 ha_in.2]
      by_cases hb_in : b = p₀ ∨ b = p₁
      · right; left
        rcases hb_in with rfl | rfl
        · have hd : d = p₁ := by rw [← hb]; exact Equiv.swap_apply_left p₀ p₁
          rw [hd]; exact ⟨hac, hp01⟩
        · have hd : d = p₀ := by rw [← hb]; exact Equiv.swap_apply_right p₀ p₁
          rw [hd]; exact ⟨hac, pathAdj_symm (k + 2) hp01⟩
      · push Not at hb_in
        have hbd : b = d := by
          rw [← hb, Equiv.swap_apply_of_ne_of_ne hb_in.1 hb_in.2]
        exact False.elim (hne (Prod.ext hac hbd))
  · rintro (⟨hac, rfl⟩ | ⟨rfl, hbd⟩ | ⟨hab_adj, hcb, hda⟩)
    · obtain ⟨i, hi⟩ := exists_fin_swap_of_pathAdj hac
      refine ⟨i, ?_⟩
      rw [hi, Equiv.swap_apply_left a c, Equiv.swap_apply_of_ne_of_ne hab.symm hcd.symm]
    · obtain ⟨i, hi⟩ := exists_fin_swap_of_pathAdj hbd
      refine ⟨i, ?_⟩
      rw [hi, Equiv.swap_apply_of_ne_of_ne hab hcd, Equiv.swap_apply_left b d]
    · obtain ⟨i, hi⟩ := exists_fin_swap_of_pathAdj hab_adj
      refine ⟨i, ?_⟩
      rw [hi, hcb, hda, Equiv.swap_apply_left a b, Equiv.swap_apply_right a b]

private abbrev VOrd (k : ℕ) := {p : Fin (k + 2) × Fin (k + 2) // p.1 ≠ p.2}
private abbrev VU (k : ℕ) := {p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2}

private def UGraph (k : ℕ) : SimpleGraph (VU k) :=
  SimpleGraph.fromRel fun x y => ∃ e ∈ adjacent k,
    let g := Equiv.swap e.1 e.2
    (g x.val.1, g x.val.2) = y.val ∨ (g x.val.2, g x.val.1) = y.val

private lemma ordinary_adj_iff (k : ℕ) (u v : VOrd k) :
    (ordinary k).Adj u v ↔
      ((pathAdj (k + 2) u.val.1 v.val.1 ∧ u.val.2 = v.val.2) ∨
       (u.val.1 = v.val.1 ∧ pathAdj (k + 2) u.val.2 v.val.2) ∨
       (pathAdj (k + 2) u.val.1 u.val.2 ∧ v.val.1 = u.val.2 ∧ v.val.2 = u.val.1)) := by
  simp only [ordinary, pairGraph, SimpleGraph.fromRel_adj, List.mem_map, adjacent, List.mem_ofFn]
  have hrel (x y : VOrd k) (hxy : x ≠ y) :
      (∃ g, (∃ e, (∃ i : Fin (k + 1), (i.castSucc, i.succ) = e) ∧
        (Equiv.swap e.1 e.2 : Fin (k + 2) → Fin (k + 2)) = g) ∧
        (g x.val.1, g x.val.2) = y.val) ↔
      ((pathAdj (k + 2) x.val.1 y.val.1 ∧ x.val.2 = y.val.2) ∨
       (x.val.1 = y.val.1 ∧ pathAdj (k + 2) x.val.2 y.val.2) ∨
       (pathAdj (k + 2) x.val.1 x.val.2 ∧ y.val.1 = x.val.2 ∧ y.val.2 = x.val.1)) := by
    rw [← swap_pair_adj_iff k x.property y.property (fun h => hxy (Subtype.ext h))]
    constructor
    · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, h⟩
      exact ⟨i, h⟩
    · rintro ⟨i, h⟩
      exact ⟨_, ⟨(i.castSucc, i.succ), ⟨i, rfl⟩, rfl⟩, h⟩
  by_cases huv : u = v
  · subst huv
    simp [pathAdj_irrefl, u.property]
  · rw [and_iff_right huv, hrel u v huv, hrel v u (Ne.symm huv)]
    constructor
    · rintro (h | h)
      · exact h
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨pathAdj_symm (k + 2) h1, h2.symm⟩
        · exact Or.inr (Or.inl ⟨h1.symm, pathAdj_symm (k + 2) h2⟩)
        · refine Or.inr (Or.inr ⟨?_, h3.symm, h2.symm⟩)
          rw [h2, h3]
          exact pathAdj_symm (k + 2) h1
    · intro h
      exact Or.inl h

private lemma UGraph_adj_iff (k : ℕ) (p q : VU k) :
    (UGraph k).Adj p q ↔
      ((pathAdj (k + 2) p.val.1 q.val.1 ∧ p.val.2 = q.val.2) ∨
       (p.val.1 = q.val.1 ∧ pathAdj (k + 2) p.val.2 q.val.2)) := by
  simp only [UGraph, SimpleGraph.fromRel_adj, adjacent, List.mem_ofFn]
  have hrel (x y : VU k) (hxy : x ≠ y) :
      (∃ e, (∃ i : Fin (k + 1), (i.castSucc, i.succ) = e) ∧
        ((Equiv.swap e.1 e.2 x.val.1, Equiv.swap e.1 e.2 x.val.2) = y.val ∨
         (Equiv.swap e.1 e.2 x.val.2, Equiv.swap e.1 e.2 x.val.1) = y.val)) ↔
      ((pathAdj (k + 2) x.val.1 y.val.1 ∧ x.val.2 = y.val.2) ∨
       (x.val.1 = y.val.1 ∧ pathAdj (k + 2) x.val.2 y.val.2)) := by
    have hx_lt : x.val.1.val < x.val.2.val := x.property
    have hy_lt : y.val.1.val < y.val.2.val := y.property
    have hx_ne : x.val.1 ≠ x.val.2 := ne_of_lt x.property
    have hy_ne : y.val.1 ≠ y.val.2 := ne_of_lt y.property
    have hne1 : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    have hne2 : (x.val.2, x.val.1) ≠ y.val := by
      intro h
      have h1 : x.val.2.val = y.val.1.val := congrArg Fin.val (Prod.mk.inj h).1
      have h2 : x.val.1.val = y.val.2.val := congrArg Fin.val (Prod.mk.inj h).2
      omega
    have hex :
        (∃ e, (∃ i : Fin (k + 1), (i.castSucc, i.succ) = e) ∧
          ((Equiv.swap e.1 e.2 x.val.1, Equiv.swap e.1 e.2 x.val.2) = y.val ∨
           (Equiv.swap e.1 e.2 x.val.2, Equiv.swap e.1 e.2 x.val.1) = y.val)) ↔
        ((∃ i : Fin (k + 1),
            (Equiv.swap i.castSucc i.succ x.val.1, Equiv.swap i.castSucc i.succ x.val.2) = y.val) ∨
         (∃ i : Fin (k + 1),
            (Equiv.swap i.castSucc i.succ x.val.2, Equiv.swap i.castSucc i.succ x.val.1) = y.val)) := by
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, h | h⟩
        · exact Or.inl ⟨i, h⟩
        · exact Or.inr ⟨i, h⟩
      · rintro (⟨i, h⟩ | ⟨i, h⟩)
        · exact ⟨_, ⟨i, rfl⟩, Or.inl h⟩
        · exact ⟨_, ⟨i, rfl⟩, Or.inr h⟩
    rw [hex, swap_pair_adj_iff k hx_ne hy_ne hne1, swap_pair_adj_iff k hx_ne.symm hy_ne hne2]
    constructor
    · rintro ((h | h | ⟨_, h2, h3⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2, h3⟩))
      · exact Or.inl h
      · exact Or.inr h
      · have v2 := congrArg Fin.val h2
        have v3 := congrArg Fin.val h3
        omega
      · unfold pathAdj at h1
        have v2 := congrArg Fin.val h2
        omega
      · unfold pathAdj at h2
        have v1 := congrArg Fin.val h1
        omega
      · exact False.elim (hne1 (Prod.ext h2.symm h3.symm))
    · intro h
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
  by_cases hpq : p = q
  · subst hpq
    simp [pathAdj_irrefl]
  · rw [and_iff_right hpq, hrel p q hpq, hrel q p (Ne.symm hpq)]
    constructor
    · rintro (h | h)
      · exact h
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨pathAdj_symm (k + 2) h1, h2.symm⟩
        · exact Or.inr ⟨h1.symm, pathAdj_symm (k + 2) h2⟩
    · intro h
      exact Or.inl h

private def equivSumVU (k : ℕ) : VU k ⊕ VU k ≃ VOrd k where
  toFun s := match s with
    | .inl p => ⟨p.val, ne_of_lt p.property⟩
    | .inr p => ⟨(p.val.2, p.val.1), (ne_of_lt p.property).symm⟩
  invFun u :=
    if h : u.val.1 < u.val.2 then .inl ⟨u.val, h⟩
    else .inr ⟨(u.val.2, u.val.1), lt_of_le_of_ne (not_lt.mp h) u.property.symm⟩
  left_inv s := by
    rcases s with (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩)
    · simp [hab]
    · have hnot : ¬b < a := not_lt.mpr hab.le
      simp [hnot]
  right_inv u := by
    rcases u with ⟨⟨a, b⟩, hab⟩
    by_cases h : a < b
    · simp [h]
    · simp [h]

private lemma ordinary_adj_sum_inl_inl (k : ℕ) (p q : VU k) :
    (ordinary k).Adj (equivSumVU k (.inl p)) (equivSumVU k (.inl q)) ↔
      (UGraph k).Adj p q := by
  rw [ordinary_adj_iff, UGraph_adj_iff]
  simp only [equivSumVU, Equiv.coe_fn_mk]
  constructor
  · rintro (h | h | ⟨_, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr h
    · have hp : p.val.1.val < p.val.2.val := p.property
      have hq : q.val.1.val < q.val.2.val := q.property
      have v2 := congrArg Fin.val h2
      have v3 := congrArg Fin.val h3
      omega
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

private lemma ordinary_adj_sum_inr_inr (k : ℕ) (p q : VU k) :
    (ordinary k).Adj (equivSumVU k (.inr p)) (equivSumVU k (.inr q)) ↔
      (UGraph k).Adj p q := by
  rw [ordinary_adj_iff, UGraph_adj_iff]
  simp only [equivSumVU, Equiv.coe_fn_mk]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2, h3⟩)
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
    · have hp : p.val.1.val < p.val.2.val := p.property
      have hq : q.val.1.val < q.val.2.val := q.property
      have v2 := congrArg Fin.val h2
      have v3 := congrArg Fin.val h3
      omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩

private lemma ordinary_adj_sum_inl_inr (k : ℕ) (p q : VU k) :
    (ordinary k).Adj (equivSumVU k (.inl p)) (equivSumVU k (.inr q)) ↔
      (p = q ∧ pathAdj (k + 2) p.val.1 p.val.2) := by
  rw [ordinary_adj_iff]
  simp only [equivSumVU, Equiv.coe_fn_mk]
  have hp : p.val.1.val < p.val.2.val := p.property
  have hq : q.val.1.val < q.val.2.val := q.property
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · unfold pathAdj at h1
      have v2 := congrArg Fin.val h2
      omega
    · unfold pathAdj at h2
      have v1 := congrArg Fin.val h1
      omega
    · refine ⟨Subtype.ext (Prod.ext h3.symm h2.symm), h1⟩
  · rintro ⟨rfl, h1⟩
    exact Or.inr (Or.inr ⟨h1, rfl, rfl⟩)

private lemma ordinary_adj_sum_inr_inl (k : ℕ) (p q : VU k) :
    (ordinary k).Adj (equivSumVU k (.inr p)) (equivSumVU k (.inl q)) ↔
      (p = q ∧ pathAdj (k + 2) p.val.1 p.val.2) := by
  rw [SimpleGraph.adj_comm, ordinary_adj_sum_inl_inr]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩

private lemma lapMatrix_diag_eq_sum_offDiag {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (u : W) :
    (G.lapMatrix ℝ) u u = ∑ w : W, if G.Adj u w then (1 : ℝ) else 0 := by
  have hsum := lapMatrix_row_sum_zero G u
  rw [← 𝓖                    𝒪           _ (𝒞               u)] at hsum
  have hoff : ∑ w ∈ 𝒪.erase           u, (G.lapMatrix ℝ) u w =
      -(∑ w : W, if G.Adj u w then (1 : ℝ) else 0) := by
    rw [← 𝓖                    𝒪          
      (fun w => if G.Adj u w then (1 : ℝ) else 0) (𝒞               u)]
    rw [if_neg (G.loopless.irrefl u), zero_add, ← 𝓸                     ]
    refine 𝒦                rfl fun w hw => ?_
    have hne : u ≠ w := (𝓣.mp                hw).1.symm
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply, hne]
  linarith

private noncomputable def rungDiag (k : ℕ) : Matrix (VU k) (VU k) ℝ :=
  letI := Classical.decPred (fun p : VU k => pathAdj (k + 2) p.val.1 p.val.2)
  𝓦               fun p : VU k => if pathAdj (k + 2) p.val.1 p.val.2 then (1 : ℝ) else 0

private lemma ordinary_lap_submatrix_blocks (k : ℕ) :
    letI := Classical.decRel (ordinary k).Adj
    letI := Classical.decRel (UGraph k).Adj
    ((ordinary k).lapMatrix ℝ).submatrix (equivSumVU k) (equivSumVU k) =
      𝒯                 ((UGraph k).lapMatrix ℝ + rungDiag k) (-rungDiag k)
        (-rungDiag k) ((UGraph k).lapMatrix ℝ + rungDiag k) := by
  classical
  let e := equivSumVU k
  have hdiag_inl (p : VU k) :
      ((ordinary k).lapMatrix ℝ) (e (.inl p)) (e (.inl p)) =
        ((UGraph k).lapMatrix ℝ) p p + rungDiag k p p := by
    rw [lapMatrix_diag_eq_sum_offDiag (ordinary k), lapMatrix_diag_eq_sum_offDiag (UGraph k),
      ← Equiv.sum_comp e, 𝓫                   ]
    congr 1
    · refine 𝒦                rfl fun q _ => ?_
      simp [e, ordinary_adj_sum_inl_inl]
    · dsimp only [e]
      simp_rw [ordinary_adj_sum_inl_inr]
      have hsum : (∑ q : VU k, if p = q ∧ pathAdj (k + 2) p.val.1 p.val.2 then (1 : ℝ) else 0) =
          if pathAdj (k + 2) p.val.1 p.val.2 then 1 else 0 := by
        rw [𝒶                    p]
        · simp
        · intro q _ hqp
          have hne : p ≠ q := hqp.symm
          simp [hne]
        · intro hp
          exact False.elim (hp (𝒞               p))
      rw [hsum]
      simp [rungDiag]
  have hdiag_inr (p : VU k) :
      ((ordinary k).lapMatrix ℝ) (e (.inr p)) (e (.inr p)) =
        ((UGraph k).lapMatrix ℝ) p p + rungDiag k p p := by
    rw [lapMatrix_diag_eq_sum_offDiag (ordinary k), lapMatrix_diag_eq_sum_offDiag (UGraph k),
      ← Equiv.sum_comp e, 𝓫                   , add_comm]
    congr 1
    · refine 𝒦                rfl fun q _ => ?_
      simp [e, ordinary_adj_sum_inr_inr]
    · dsimp only [e]
      simp_rw [ordinary_adj_sum_inr_inl]
      have hsum : (∑ q : VU k, if p = q ∧ pathAdj (k + 2) p.val.1 p.val.2 then (1 : ℝ) else 0) =
          if pathAdj (k + 2) p.val.1 p.val.2 then 1 else 0 := by
        rw [𝒶                    p]
        · simp
        · intro q _ hqp
          have hne : p ≠ q := hqp.symm
          simp [hne]
        · intro hp
          exact False.elim (hp (𝒞               p))
      rw [hsum]
      simp [rungDiag]
  ext (p | p) (q | q)
  · simp only [𝒥                     , Matrix.fromBlocks_apply₁₁, 𝒩               ]
    by_cases hpq : p = q
    · subst hpq
      exact hdiag_inl p
    · have he_ne : e (.inl p) ≠ e (.inl q) := fun h => hpq (Sum.inl.inj (e.injective h))
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix_apply, hpq, he_ne, e, ordinary_adj_sum_inl_inl, rungDiag]
  · simp only [𝒥                     , Matrix.fromBlocks_apply₁₂, 𝓌               ]
    have he_ne : e (.inl p) ≠ e (.inr q) := fun h => by cases e.injective h
    by_cases hpq : p = q
    · subst hpq
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix_apply, he_ne, e, ordinary_adj_sum_inl_inr, rungDiag]
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix_apply, he_ne, hpq, e, ordinary_adj_sum_inl_inr, rungDiag]
  · simp only [𝒥                     , Matrix.fromBlocks_apply₂₁, 𝓌               ]
    have he_ne : e (.inr p) ≠ e (.inl q) := fun h => by cases e.injective h
    by_cases hpq : p = q
    · subst hpq
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix_apply, he_ne, e, ordinary_adj_sum_inr_inl, rungDiag]
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix_apply, he_ne, hpq, e, ordinary_adj_sum_inr_inl, rungDiag]
  · simp only [𝒥                     , Matrix.fromBlocks_apply₂₂, 𝒩               ]
    by_cases hpq : p = q
    · subst hpq
      exact hdiag_inr p
    · have he_ne : e (.inr p) ≠ e (.inr q) := fun h => hpq (Sum.inr.inj (e.injective h))
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix_apply, hpq, he_ne, e, ordinary_adj_sum_inr_inr, rungDiag]

private noncomputable def antiMat (k : ℕ) : Matrix (VU k) (VU k) ℝ :=
  letI := Classical.decRel (UGraph k).Adj
  (UGraph k).lapMatrix ℝ + (2 : ℝ) • rungDiag k

private lemma trees_ordinary_eq_half_trees_U_mul_antiDet (k : ℕ) :
    (trees (ordinary k) : ℝ) = (1 / 2 : ℝ) * (trees (UGraph k) : ℝ) * (antiMat k).det := by
  classical
  let rootU : VU k := ⟨(0, 1), by simp⟩
  let rootOrd : VOrd k := equivSumVU k (.inl rootU)
  let NU : ℝ := (𝒜            (VU k) : ℝ)
  let N : ℝ := (𝒜            (VOrd k) : ℝ)
  have hcard : 𝒜            (VOrd k) = 2 * 𝒜            (VU k) := by
    rw [← 𝓉                  (equivSumVU k), 𝔗               , two_mul]
  have hN_eq : N = 2 * NU := by
    dsimp only [N, NU]
    exact_mod_cast hcard
  have hNU_pos : 0 < 𝒜            (VU k) := 𝓇.mpr                    ⟨rootU⟩
  have hNU_ne : NU ≠ 0 := 𝔎.mpr                hNU_pos.ne'
  have hN_ne : N ≠ 0 := by rw [hN_eq]; positivity
  have hstab_ord := lapMatrix_add_const_det (ordinary k) rootOrd (1 / N ^ 2)
  have hcancel_ord : 1 / N ^ 2 * N ^ 2 = 1 := by field_simp [hN_ne]
  dsimp only [N] at hcancel_ord
  rw [hcancel_ord, one_mul] at hstab_ord
  rw [← hstab_ord]
  let M_ord := (ordinary k).lapMatrix ℝ + 𝒲         (fun (_ _ : VOrd k) => 1 / N ^ 2)
  change M_ord.det = _
  rw [← 𝒹                               (equivSumVU k) M_ord]
  let J₀ : Matrix (VU k) (VU k) ℝ := 𝒲         (fun _ _ => 1 / N ^ 2)
  let A₀ : Matrix (VU k) (VU k) ℝ := (UGraph k).lapMatrix ℝ + rungDiag k
  let B₀ : Matrix (VU k) (VU k) ℝ := -rungDiag k
  have hM_blocks : M_ord.submatrix (equivSumVU k) (equivSumVU k) =
      𝒯                 (A₀ + J₀) (B₀ + J₀) (B₀ + J₀) (A₀ + J₀) := by
    have hL := ordinary_lap_submatrix_blocks k
    ext (p | p) (q | q)
    · have h1 := congrFun (congrFun hL (.inl p)) (.inl q)
      simp only [M_ord, 𝒥                     , 𝒩               , 𝒱              ,
        Matrix.fromBlocks_apply₁₁] at h1 ⊢
      rw [h1]
      rfl
    · have h1 := congrFun (congrFun hL (.inl p)) (.inr q)
      simp only [M_ord, 𝒥                     , 𝒩               , 𝒱              ,
        Matrix.fromBlocks_apply₁₂] at h1 ⊢
      rw [h1]
      rfl
    · have h1 := congrFun (congrFun hL (.inr p)) (.inl q)
      simp only [M_ord, 𝒥                     , 𝒩               , 𝒱              ,
        Matrix.fromBlocks_apply₂₁] at h1 ⊢
      rw [h1]
      rfl
    · have h1 := congrFun (congrFun hL (.inr p)) (.inr q)
      simp only [M_ord, 𝒥                     , 𝒩               , 𝒱              ,
        Matrix.fromBlocks_apply₂₂] at h1 ⊢
      rw [h1]
      rfl
  rw [hM_blocks]
  let I_U : Matrix (VU k) (VU k) ℝ := 1
  let H_half : Matrix (VU k) (VU k) ℝ := (1 / 2 : ℝ) • I_U
  let Q : Matrix (VU k ⊕ VU k) (VU k ⊕ VU k) ℝ := 𝒯                 I_U I_U I_U (-I_U)
  let Q_inv : Matrix (VU k ⊕ VU k) (VU k ⊕ VU k) ℝ :=
    𝒯                 H_half H_half H_half (-H_half)
  have hQ_inv_Q : Q_inv * Q = 1 := by
    dsimp only [Q_inv, Q, H_half, I_U]
    rw [𝒸                         ]
    simp only [𝓑             , 𝓗             , neg_neg]
    ext (p | p) (q | q)
    · simp only [Matrix.fromBlocks_apply₁₁, 𝒩               , 𝓁                , smul_eq_mul,
        𝓠               , Sum.inl.injEq]
      split_ifs <;> norm_num
    · simp [Matrix.fromBlocks_apply₁₂]
    · simp [Matrix.fromBlocks_apply₂₁]
    · simp only [Matrix.fromBlocks_apply₂₂, 𝒩               , 𝓁                ,
        smul_eq_mul, 𝓠               , Sum.inr.injEq]
      split_ifs <;> norm_num
  have hdet_Q : Q_inv.det * Q.det = 1 := by
    rw [← 𝒵             , hQ_inv_Q, 𝓅             ]
  let B_sym : Matrix (VU k) (VU k) ℝ :=
    (UGraph k).lapMatrix ℝ + 𝒲         (fun _ _ => 1 / (2 * NU ^ 2))
  have hconj :
      Q_inv * 𝒯                 (A₀ + J₀) (B₀ + J₀) (B₀ + J₀) (A₀ + J₀) * Q =
        𝒯                 B_sym 0 0 (antiMat k) := by
    dsimp only [Q_inv, Q, H_half, I_U]
    rw [𝒸                         , 𝒸                         ]
    ext (p | p) (q | q)
    · simp only [Matrix.fromBlocks_apply₁₁, 𝒩               , 𝓑             , 𝓗             ,
        𝓌               , 𝓁                , smul_eq_mul, 𝓥              , 𝓐             ,
        A₀, B₀, J₀, B_sym, 𝒱              , hN_eq]
      field_simp [hNU_ne]
      ring
    · simp only [Matrix.fromBlocks_apply₁₂, 𝒩               , 𝓑             , 𝓗             ,
        𝓌               , 𝓁                , smul_eq_mul, 𝓥              , 𝓐             ,
        𝓭                ]
      ring
    · simp only [Matrix.fromBlocks_apply₂₁, 𝒩               , 𝓑             , 𝓗             ,
        𝓌               , 𝓁                , smul_eq_mul, 𝓥              , 𝓐             ,
        𝔉             , 𝓭                ]
      ring
    · simp only [Matrix.fromBlocks_apply₂₂, 𝒩               , 𝓑             , 𝓗             ,
        𝓌               , 𝓁                , smul_eq_mul, 𝓥              , 𝓐             ,
        𝔉             , A₀, B₀, J₀, antiMat]
      ring
  have hdet_conj := congrArg 𝓶          hconj
  rw [𝒵             , 𝒵             , mul_right_comm Q_inv.det, hdet_Q, one_mul,
    Matrix.det_fromBlocks_zero₂₁] at hdet_conj
  rw [hdet_conj]
  have hstab_U := lapMatrix_add_const_det (UGraph k) rootU (1 / (2 * NU ^ 2))
  have hcancel_U : 1 / (2 * NU ^ 2) * NU ^ 2 = 1 / 2 := by field_simp [hNU_ne]
  dsimp only [NU] at hcancel_U
  rw [hcancel_U] at hstab_U
  change B_sym.det = _ at hstab_U
  rw [hstab_U]

private noncomputable def pathLap (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  letI := Classical.decRel (pathGraph m).Adj
  (pathGraph m).lapMatrix ℝ

private lemma antiMat_eq_kron_pathLap (k : ℕ) (p q : VU k) :
    antiMat k p q =
      pathLap (k + 2) p.val.1 q.val.1 * (if p.val.2 = q.val.2 then 1 else 0) +
      (if p.val.1 = q.val.1 then 1 else 0) * pathLap (k + 2) p.val.2 q.val.2 := by
  classical
  let m := k + 2
  by_cases hpq : p = q
  · subst hpq
    rcases p with ⟨⟨a, b⟩, hab⟩
    have hab_val : a.val < b.val := hab
    simp only [if_true, mul_one, one_mul, antiMat, 𝒩               , 𝓁                ,
      smul_eq_mul, rungDiag, 𝓆                    , pathLap]
    rw [lapMatrix_diag_eq_sum_offDiag (UGraph k), lapMatrix_diag_eq_sum_offDiag (pathGraph m) a,
      lapMatrix_diag_eq_sum_offDiag (pathGraph m) b]
    simp_rw [pathGraph_adj, UGraph_adj_iff]
    rw [← 𝓖                    𝒪          
      (fun x => if pathAdj m a x then (1 : ℝ) else 0) (𝒞               b)]
    rw [← 𝓖                    𝒪          
      (fun y => if pathAdj m b y then (1 : ℝ) else 0) (𝒞               a)]
    have hba_symm : (if pathAdj m b a then (1 : ℝ) else 0) =
        if pathAdj m a b then 1 else 0 := by
      by_cases h : pathAdj m a b
      · rw [if_pos h, if_pos (pathAdj_symm m h)]
      · have h' : ¬pathAdj m b a := fun hba => h (pathAdj_symm m hba)
        rw [if_neg h, if_neg h']
    rw [hba_symm]
    have hsplit_U :
        (∑ r : VU k, if (pathAdj m a r.val.1 ∧ b = r.val.2) ∨ (a = r.val.1 ∧ pathAdj m b r.val.2)
          then (1 : ℝ) else 0) =
        (∑ r : VU k, if pathAdj m a r.val.1 ∧ b = r.val.2 then (1 : ℝ) else 0) +
        (∑ r : VU k, if a = r.val.1 ∧ pathAdj m b r.val.2 then (1 : ℝ) else 0) := by
      rw [← 𝒳                     ]
      refine 𝒦                rfl fun r _ => ?_
      by_cases h1 : pathAdj m a r.val.1 ∧ b = r.val.2
      · have h2 : ¬(a = r.val.1 ∧ pathAdj m b r.val.2) := by
          rintro ⟨har, _⟩
          exact pathAdj_irrefl m a (har ▸ h1.1)
        rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero]
      · by_cases h2 : a = r.val.1 ∧ pathAdj m b r.val.2
        · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add]
        · have h12 : ¬((pathAdj m a r.val.1 ∧ b = r.val.2) ∨ (a = r.val.1 ∧ pathAdj m b r.val.2)) := by
            rintro (h | h)
            · exact h1 h
            · exact h2 h
          rw [if_neg h12, if_neg h1, if_neg h2, add_zero]
    rw [hsplit_U]
    have hsum1 :
        (∑ r : VU k, if pathAdj m a r.val.1 ∧ b = r.val.2 then (1 : ℝ) else 0) =
          ∑ x ∈ 𝒪.erase           b, if pathAdj m a x then (1 : ℝ) else 0 := by
      have hlhs :
          (∑ r : VU k, if pathAdj m a r.val.1 ∧ b = r.val.2 then (1 : ℝ) else 0) =
            ∑ p ∈ 𝒪.filter           (fun p : Fin m × Fin m => p.1 < p.2),
              if pathAdj m a p.1 ∧ b = p.2 then (1 : ℝ) else 0 := by
        rw [← 𝓎                  (𝒪.filter           (fun p : Fin m × Fin m => p.1 < p.2))
          (fun _ => 𝒬.trans                 (and_iff_right (𝒞               _)))
          (fun p => if pathAdj m a p.1 ∧ b = p.2 then (1 : ℝ) else 0)]
      rw [hlhs, 𝒷                , 𝓧                    ]
      have hcollapse (x : Fin m) :
          (∑ y : Fin m, if x < y then (if pathAdj m a x ∧ b = y then (1 : ℝ) else 0) else 0) =
            if x < b ∧ pathAdj m a x then 1 else 0 := by
        rw [𝒶                    b]
        · by_cases h1 : x < b
          · by_cases h2 : pathAdj m a x
            · rw [if_pos h1, if_pos ⟨h2, rfl⟩, if_pos ⟨h1, h2⟩]
            · have hnot2 : ¬(pathAdj m a x ∧ b = b) := fun h => h2 h.1
              have hnot3 : ¬(x < b ∧ pathAdj m a x) := fun h => h2 h.2
              rw [if_pos h1, if_neg hnot2, if_neg hnot3]
          · have hnot3 : ¬(x < b ∧ pathAdj m a x) := fun h => h1 h.1
            rw [if_neg h1, if_neg hnot3]
        · intro y _ hyb
          have hby : b ≠ y := hyb.symm
          simp [hby]
        · intro hb
          exact False.elim (hb (𝒞               b))
      simp_rw [hcollapse]
      rw [← 𝒷                 (p := fun x => x < b ∧ pathAdj m a x) (f := fun _ => (1 : ℝ)),
        ← 𝒷                 (p := fun x => pathAdj m a x) (f := fun _ => (1 : ℝ))]
      congr 1
      ext x
      simp only [𝒬                , 𝒞              , true_and, and_true, 𝓣               ,
        Fin.lt_def]
      constructor
      · rintro ⟨hxb, hax⟩
        refine ⟨?_, hax⟩
        intro h
        subst h
        exact lt_irrefl _ hxb
      · rintro ⟨hxb, hax⟩
        refine ⟨?_, hax⟩
        have hne_val : x.val ≠ b.val := fun h => hxb (Fin.ext h)
        unfold pathAdj at hax
        omega
    have hsum2 :
        (∑ r : VU k, if a = r.val.1 ∧ pathAdj m b r.val.2 then (1 : ℝ) else 0) =
          ∑ y ∈ 𝒪.erase           a, if pathAdj m b y then (1 : ℝ) else 0 := by
      have hlhs :
          (∑ r : VU k, if a = r.val.1 ∧ pathAdj m b r.val.2 then (1 : ℝ) else 0) =
            ∑ p ∈ 𝒪.filter           (fun p : Fin m × Fin m => p.1 < p.2),
              if a = p.1 ∧ pathAdj m b p.2 then (1 : ℝ) else 0 := by
        rw [← 𝓎                  (𝒪.filter           (fun p : Fin m × Fin m => p.1 < p.2))
          (fun _ => 𝒬.trans                 (and_iff_right (𝒞               _)))
          (fun p => if a = p.1 ∧ pathAdj m b p.2 then (1 : ℝ) else 0)]
      rw [hlhs, 𝒷                , 𝓵                          ]
      have hcollapse (y : Fin m) :
          (∑ x : Fin m, if x < y then (if a = x ∧ pathAdj m b y then (1 : ℝ) else 0) else 0) =
            if a < y ∧ pathAdj m b y then 1 else 0 := by
        rw [𝒶                    a]
        · by_cases h1 : a < y
          · by_cases h2 : pathAdj m b y
            · rw [if_pos h1, if_pos ⟨rfl, h2⟩, if_pos ⟨h1, h2⟩]
            · have hnot2 : ¬(a = a ∧ pathAdj m b y) := fun h => h2 h.2
              have hnot3 : ¬(a < y ∧ pathAdj m b y) := fun h => h2 h.2
              rw [if_pos h1, if_neg hnot2, if_neg hnot3]
          · have hnot3 : ¬(a < y ∧ pathAdj m b y) := fun h => h1 h.1
            rw [if_neg h1, if_neg hnot3]
        · intro x _ hxa
          have hax : a ≠ x := hxa.symm
          simp [hax]
        · intro ha
          exact False.elim (ha (𝒞               a))
      simp_rw [hcollapse]
      rw [← 𝒷                 (p := fun y => a < y ∧ pathAdj m b y) (f := fun _ => (1 : ℝ)),
        ← 𝒷                 (p := fun y => pathAdj m b y) (f := fun _ => (1 : ℝ))]
      congr 1
      ext y
      simp only [𝒬                , 𝒞              , true_and, and_true, 𝓣               ,
        Fin.lt_def]
      constructor
      · rintro ⟨hay, hby⟩
        refine ⟨?_, hby⟩
        intro h
        subst h
        exact lt_irrefl _ hay
      · rintro ⟨hya, hby⟩
        refine ⟨?_, hby⟩
        have hne_val : y.val ≠ a.val := fun h => hya (Fin.ext h)
        unfold pathAdj at hby
        omega
    rw [hsum1, hsum2]
    ring
  · have hdiag0 : rungDiag k p q = 0 := by
      simp [rungDiag, hpq]
    simp only [antiMat, 𝒩               , 𝓁                , smul_eq_mul, hdiag0, mul_zero,
      add_zero]
    simp only [SimpleGraph.lapMatrix, 𝓓               , SimpleGraph.degMatrix,
      𝓆                    , if_neg hpq, zero_sub, SimpleGraph.adjMatrix_apply, UGraph_adj_iff,
      pathLap, pathGraph_adj]
    by_cases h1 : p.val.1 = q.val.1
    · have h2 : p.val.2 ≠ q.val.2 := fun h => hpq (Subtype.ext (Prod.ext h1 h))
      have hno1 : ¬pathAdj (k + 2) q.val.1 q.val.1 := pathAdj_irrefl (k + 2) q.val.1
      simp [h1, h2, hno1]
    · by_cases h2 : p.val.2 = q.val.2
      · have hno2 : ¬pathAdj (k + 2) q.val.2 q.val.2 := pathAdj_irrefl (k + 2) q.val.2
        simp [h1, h2, hno2]
      · simp [h1, h2]

private lemma sum_cos_odd_grid {m q : ℕ} (hm : 0 < m) (hq0 : 0 < q) (hq2 : q < 2 * m) :
    ∑ x : Fin m, 𝒢        (Real.pi * (q : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ))) = 0 := by
  let α : ℝ := Real.pi * (q : ℝ) / (2 * (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := 𝓳.mpr            hm
  have hq_pos : (0 : ℝ) < (q : ℝ) := 𝓳.mpr            hq0
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_lt : α < Real.pi := by
    dsimp only [α]
    rw [div_lt_iff₀ (by positivity)]
    have hlt : (q : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hq2
    nlinarith [𝕀          ]
  have hsin_ne : 2 * 𝓰        α ≠ 0 :=
    mul_ne_zero two_ne_zero (𝔹                            hα_pos hα_lt).ne'
  have htele (n : ℕ) :
      2 * 𝓰        α * 𝒢        (Real.pi * (q : ℝ) * (2 * (n : ℝ) + 1) / (2 * (m : ℝ))) =
        𝓰        (2 * α * ((n + 1 : ℕ) : ℝ)) - 𝓰        (2 * α * (n : ℝ)) := by
    have harg : Real.pi * (q : ℝ) * (2 * (n : ℝ) + 1) / (2 * (m : ℝ)) =
        α * (2 * (n : ℝ) + 1) := by
      dsimp only [α]; ring
    have h1 : 2 * α * ((n + 1 : ℕ) : ℝ) = α * (2 * (n : ℝ) + 1) + α := by push_cast; ring
    have h2 : 2 * α * (n : ℝ) = α * (2 * (n : ℝ) + 1) - α := by ring
    rw [harg, h1, h2, 𝔾           , 𝔸           ]
    ring
  suffices hmul :
      2 * 𝓰        α *
        (∑ x : Fin m, 𝒢        (Real.pi * (q : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ)))) = 0 from
    (mul_eq_zero.mp hmul).resolve_left hsin_ne
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ =>
    𝒢        (Real.pi * (q : ℝ) * (2 * (n : ℝ) + 1) / (2 * (m : ℝ)))) m]
  rw [𝒿             ]
  simp_rw [htele]
  rw [𝔣                    (fun n : ℕ => 𝓰        (2 * α * (n : ℝ))) m]
  have hend : 2 * α * (m : ℝ) = (q : ℝ) * Real.pi := by
    dsimp only [α]
    field_simp [hm_pos.ne']
  rw [hend, 𝔀                  , 𝔒            , mul_zero, 𝔷            , sub_self]

private noncomputable def cNorm (m : ℕ) (r : Fin m) : ℝ :=
  if r.val = 0 then 𝒾         (1 / (m : ℝ)) else 𝒾         (2 / (m : ℝ))

private noncomputable def vDct (m : ℕ) (r x : Fin m) : ℝ :=
  cNorm m r * 𝒢        (Real.pi * (r.val : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ)))

private noncomputable def lamPath (m : ℕ) (r : Fin m) : ℝ :=
  2 - 2 * 𝒢        (Real.pi * (r.val : ℝ) / (m : ℝ))

private lemma vDct_orthonormal {m : ℕ} (hm : 0 < m) (r s : Fin m) :
    (∑ x : Fin m, vDct m r x * vDct m s x) = if r = s then 1 else 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := 𝓳.mpr            hm
  let qDiff : ℕ := if s.val ≤ r.val then r.val - s.val else s.val - r.val
  let qSum : ℕ := r.val + s.val
  have hprod_cos (x : Fin m) :
      𝒢        (Real.pi * (r.val : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ))) *
      𝒢        (Real.pi * (s.val : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ))) =
      (𝒢        (Real.pi * (qDiff : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ))) +
       𝒢        (Real.pi * (qSum : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ)))) / 2 := by
    let A := Real.pi * (r.val : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ))
    let B := Real.pi * (s.val : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ))
    have hAB : 𝒢        A * 𝒢        B = (𝒢        (A - B) + 𝒢        (A + B)) / 2 := by
      rw [𝓩           , 𝓪           ]; ring
    change 𝒢        A * 𝒢        B = _
    rw [hAB]
    have hplus : A + B = Real.pi * (qSum : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ)) := by
      dsimp only [A, B, qSum]; push_cast; ring
    have hminus : 𝒢        (A - B) =
        𝒢        (Real.pi * (qDiff : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ))) := by
      by_cases hle : s.val ≤ r.val
      · have hq : (qDiff : ℝ) = (r.val : ℝ) - (s.val : ℝ) := by
          dsimp only [qDiff]; rw [if_pos hle, 𝓲            hle]
        have harg : A - B = Real.pi * (qDiff : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ)) := by
          dsimp only [A, B]; rw [hq]; ring
        rw [harg]
      · have hle' : r.val ≤ s.val := Nat.le_of_not_le hle
        have hq : (qDiff : ℝ) = (s.val : ℝ) - (r.val : ℝ) := by
          dsimp only [qDiff]; rw [if_neg hle, 𝓲            hle']
        have harg : A - B = -(Real.pi * (qDiff : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ))) := by
          dsimp only [A, B]; rw [hq]; ring
        rw [harg, 𝔑           ]
    rw [hplus, hminus]
  have hpull : (∑ x : Fin m, vDct m r x * vDct m s x) =
      (cNorm m r * cNorm m s / 2) *
        ((∑ x : Fin m, 𝒢        (Real.pi * (qDiff : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ)))) +
         (∑ x : Fin m, 𝒢        (Real.pi * (qSum : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ))))) := by
    rw [← 𝒳                     , 𝒿             ]
    refine 𝒦                rfl fun x _ => ?_
    dsimp only [vDct]
    rw [show cNorm m r * 𝒢        (Real.pi * (r.val : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ))) *
          (cNorm m s * 𝒢        (Real.pi * (s.val : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ)))) =
        (cNorm m r * cNorm m s) *
          (𝒢        (Real.pi * (r.val : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ))) *
           𝒢        (Real.pi * (s.val : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ)))) by ring,
      hprod_cos x]
    ring
  rw [hpull]
  by_cases hrs : r = s
  · subst hrs
    rw [if_pos rfl]
    have hqd0 : qDiff = 0 := by dsimp only [qDiff]; simp
    have hsum_d : (∑ x : Fin m,
        𝒢        (Real.pi * (qDiff : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ)))) = (m : ℝ) := by
      rw [hqd0]; simp
    rw [hsum_d]
    by_cases hr0 : r.val = 0
    · have hqs0 : qSum = 0 := by dsimp only [qSum]; omega
      have hsum_s : (∑ x : Fin m,
          𝒢        (Real.pi * (qSum : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (m : ℝ)))) = (m : ℝ) := by
        rw [hqs0]; simp
      rw [hsum_s]
      simp only [cNorm, if_pos hr0]
      have hsq : 𝒾         (1 / (m : ℝ)) * 𝒾         (1 / (m : ℝ)) = 1 / (m : ℝ) :=
        𝔃                  (by positivity)
      rw [hsq]
      field_simp [hm_pos.ne']
      ring
    · have hqs_pos : 0 < qSum := by dsimp only [qSum]; omega
      have hqs_lt : qSum < 2 * m := by
        have hrm : r.val < m := r.isLt
        dsimp only [qSum]; omega
      rw [sum_cos_odd_grid hm hqs_pos hqs_lt, add_zero]
      simp only [cNorm, if_neg hr0]
      have hsq : 𝒾         (2 / (m : ℝ)) * 𝒾         (2 / (m : ℝ)) = 2 / (m : ℝ) :=
        𝔃                  (by positivity)
      rw [hsq]
      field_simp [hm_pos.ne']
  · rw [if_neg hrs]
    have hne_val : r.val ≠ s.val := fun h => hrs (Fin.ext h)
    have hr_lt : r.val < m := r.isLt
    have hs_lt : s.val < m := s.isLt
    have hqd_pos : 0 < qDiff := by
      dsimp only [qDiff]; split_ifs <;> omega
    have hqd_lt : qDiff < 2 * m := by
      dsimp only [qDiff]; split_ifs <;> omega
    have hqs_pos : 0 < qSum := by dsimp only [qSum]; omega
    have hqs_lt : qSum < 2 * m := by dsimp only [qSum]; omega
    rw [sum_cos_odd_grid hm hqd_pos hqd_lt, sum_cos_odd_grid hm hqs_pos hqs_lt,
      add_zero, mul_zero]

private lemma lapMatrix_mulVec_eq_sum_adj {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (f : W → ℝ) (u : W) :
    (∑ w : W, (G.lapMatrix ℝ) u w * f w) =
      ∑ w : W, if G.Adj u w then f u - f w else 0 := by
  have hzero : ∑ w : W, (G.lapMatrix ℝ) u w * f u = 0 := by
    rw [← 𝓘             , lapMatrix_row_sum_zero G u, zero_mul]
  calc (∑ w : W, (G.lapMatrix ℝ) u w * f w)
      = (∑ w : W, (G.lapMatrix ℝ) u w * f w) - (∑ w : W, (G.lapMatrix ℝ) u w * f u) := by
          rw [hzero, sub_zero]
    _ = ∑ w : W, (G.lapMatrix ℝ) u w * (f w - f u) := by
          rw [← 𝓊                     ]
          refine 𝒦                rfl fun w _ => by ring
    _ = ∑ w : W, if G.Adj u w then f u - f w else 0 := by
          refine 𝒦                rfl fun w _ => ?_
          by_cases huw : u = w
          · subst huw
            rw [if_neg (G.loopless.irrefl u), sub_self, mul_zero]
          · simp only [SimpleGraph.lapMatrix, 𝓓               , SimpleGraph.degMatrix,
              𝓆                    , if_neg huw, zero_sub, SimpleGraph.adjMatrix_apply]
            split_ifs <;> ring

private lemma pathLap_mulVec_vDct (k : ℕ) (r x : Fin (k + 2)) :
    (∑ y : Fin (k + 2), pathLap (k + 2) x y * vDct (k + 2) r y) =
      lamPath (k + 2) r * vDct (k + 2) r x := by
  classical
  let m := k + 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp only [m]; positivity
  rw [pathLap, lapMatrix_mulVec_eq_sum_adj]
  simp_rw [pathGraph_adj]
  let θ : ℝ := Real.pi * (r.val : ℝ) / (2 * (m : ℝ))
  have hlam : lamPath m r = 2 - 2 * 𝒢        (2 * θ) := by
    dsimp only [lamPath, θ]
    congr 2
    ring
  have hv (y : Fin m) : vDct m r y = cNorm m r * 𝒢        (θ * (2 * (y.val : ℝ) + 1)) := by
    dsimp only [vDct, θ]
    congr 2
    ring
  rw [hlam]
  by_cases hx0 : x.val = 0
  · let y₁ : Fin m := ⟨1, by dsimp only [m]; omega⟩
    have hsingle : (∑ y : Fin m, if pathAdj m x y then vDct m r x - vDct m r y else 0) =
        vDct m r x - vDct m r y₁ := by
      rw [𝒶                    y₁]
      · have hadj : pathAdj m x y₁ := Or.inl (by dsimp only [y₁]; omega)
        rw [if_pos hadj]
      · intro y _ hy
        have hnot : ¬pathAdj m x y := by
          unfold pathAdj
          intro h
          apply hy
          ext
          dsimp only [y₁]
          omega
        rw [if_neg hnot]
      · intro hy
        exact False.elim (hy (𝒞               y₁))
    rw [hsingle, hv x, hv y₁]
    simp only [hx0, 𝔒            , y₁, 𝔓           ]
    have htrig : 𝒢        (θ * (2 * 0 + 1)) - 𝒢        (θ * (2 * 1 + 1)) =
        (2 - 2 * 𝒢        (2 * θ)) * 𝒢        (θ * (2 * 0 + 1)) := by
      have h0 : θ * (2 * 0 + 1) = θ := by ring
      have h1 : θ * (2 * 1 + 1) = θ + 2 * θ := by ring
      have h2 : θ - 2 * θ = -θ := by ring
      have hc1 := 𝓪            θ (2 * θ)
      have hc2 := 𝓩            θ (2 * θ)
      rw [h2, 𝔑           ] at hc2
      rw [h0, h1]
      linarith
    calc cNorm m r * 𝒢        (θ * (2 * 0 + 1)) - cNorm m r * 𝒢        (θ * (2 * 1 + 1))
        = cNorm m r * (𝒢        (θ * (2 * 0 + 1)) - 𝒢        (θ * (2 * 1 + 1))) := by ring
      _ = (2 - 2 * 𝒢        (2 * θ)) * (cNorm m r * 𝒢        (θ * (2 * 0 + 1))) := by
          rw [htrig]; ring
  · have hx_pos : 0 < x.val := 𝓛                  hx0
    by_cases hxm : x.val + 1 < m
    · let y₀ : Fin m := ⟨x.val - 1, by omega⟩
      let y₂ : Fin m := ⟨x.val + 1, hxm⟩
      have hy02 : y₀ ≠ y₂ := by
        intro h
        have hv02 := congrArg Fin.val h
        dsimp only [y₀, y₂] at hv02
        omega
      have hpair : (∑ y : Fin m, if pathAdj m x y then vDct m r x - vDct m r y else 0) =
          (vDct m r x - vDct m r y₀) + (vDct m r x - vDct m r y₂) := by
        have hsub : (∑ y : Fin m, if pathAdj m x y then vDct m r x - vDct m r y else 0) =
            ∑ y ∈ ({y₀, y₂} : Finset (Fin m)),
              if pathAdj m x y then vDct m r x - vDct m r y else 0 := by
          refine (𝔂                 (𝓚                  _) ?_).symm
          intro y _ hy
          simp only [𝔮                , 𝔭                   , not_or] at hy
          have hnot : ¬pathAdj m x y := by
            unfold pathAdj
            rintro (h | h)
            · exact hy.2 (Fin.ext (by dsimp only [y₂]; omega))
            · exact hy.1 (Fin.ext (by dsimp only [y₀]; omega))
          rw [if_neg hnot]
        rw [hsub, 𝔤               hy02]
        have hadj0 : pathAdj m x y₀ := Or.inr (by dsimp only [y₀]; omega)
        have hadj2 : pathAdj m x y₂ := Or.inl rfl
        rw [if_pos hadj0, if_pos hadj2]
      rw [hpair, hv x, hv y₀, hv y₂]
      let A : ℝ := θ * (2 * (x.val : ℝ) + 1)
      have hA0 : θ * (2 * (y₀.val : ℝ) + 1) = A - 2 * θ := by
        dsimp only [y₀, A]
        rw [𝓲            hx_pos]
        push_cast
        ring
      have hA2 : θ * (2 * (y₂.val : ℝ) + 1) = A + 2 * θ := by
        dsimp only [y₂, A]
        push_cast
        ring
      change (cNorm m r * 𝒢        A - cNorm m r * 𝒢        (θ * (2 * (y₀.val : ℝ) + 1))) +
        (cNorm m r * 𝒢        A - cNorm m r * 𝒢        (θ * (2 * (y₂.val : ℝ) + 1))) =
        (2 - 2 * 𝒢        (2 * θ)) * (cNorm m r * 𝒢        A)
      rw [hA0, hA2]
      have hc1 := 𝓩            A (2 * θ)
      have hc2 := 𝓪            A (2 * θ)
      calc (cNorm m r * 𝒢        A - cNorm m r * 𝒢        (A - 2 * θ)) +
           (cNorm m r * 𝒢        A - cNorm m r * 𝒢        (A + 2 * θ))
          = cNorm m r * (2 * 𝒢        A - (𝒢        (A - 2 * θ) + 𝒢        (A + 2 * θ))) := by
              ring
        _ = (2 - 2 * 𝒢        (2 * θ)) * (cNorm m r * 𝒢        A) := by
              rw [hc1, hc2]; ring
    · have hx_last : x.val + 1 = m := by
        have hlt : x.val < m := x.isLt
        omega
      let y₀ : Fin m := ⟨x.val - 1, by omega⟩
      have hsingle : (∑ y : Fin m, if pathAdj m x y then vDct m r x - vDct m r y else 0) =
          vDct m r x - vDct m r y₀ := by
        rw [𝒶                    y₀]
        · have hadj0 : pathAdj m x y₀ := Or.inr (by dsimp only [y₀]; omega)
          rw [if_pos hadj0]
        · intro y _ hy
          have hnot : ¬pathAdj m x y := by
            unfold pathAdj
            have hylt : y.val < m := y.isLt
            intro h
            apply hy
            ext
            dsimp only [y₀]
            omega
          rw [if_neg hnot]
        · intro hy
          exact False.elim (hy (𝒞               y₀))
      rw [hsingle, hv x, hv y₀]
      let A : ℝ := θ * (2 * (x.val : ℝ) + 1)
      have hA0 : θ * (2 * (y₀.val : ℝ) + 1) = A - 2 * θ := by
        dsimp only [y₀, A]
        rw [𝓲            hx_pos]
        push_cast
        ring
      have hcast_last : (x.val : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hx_last
      have hApi : A = (r.val : ℝ) * Real.pi - θ := by
        dsimp only [A, θ]
        have hxm_r : (x.val : ℝ) = (m : ℝ) - 1 := by linarith
        rw [hxm_r]
        field_simp [hm_pos.ne']
        ring
      have hA_refl : 𝒢        (A + 2 * θ) = 𝒢        A := by
        have h1 : A + 2 * θ = (r.val : ℝ) * Real.pi + θ := by rw [hApi]; ring
        rw [h1, hApi, 𝓪           , 𝓩           , 𝔀                  ]
        ring
      change cNorm m r * 𝒢        A - cNorm m r * 𝒢        (θ * (2 * (y₀.val : ℝ) + 1)) =
        (2 - 2 * 𝒢        (2 * θ)) * (cNorm m r * 𝒢        A)
      rw [hA0]
      have hc1 := 𝓩            A (2 * θ)
      have hc2 := 𝓪            A (2 * θ)
      rw [hA_refl] at hc2
      calc cNorm m r * 𝒢        A - cNorm m r * 𝒢        (A - 2 * θ)
          = cNorm m r * (2 * 𝒢        A - (𝒢        (A - 2 * θ) + 𝒢        A)) := by ring
        _ = (2 - 2 * 𝒢        (2 * θ)) * (cNorm m r * 𝒢        A) := by
              have hsum_c : 𝒢        (A - 2 * θ) + 𝒢        A =
                  2 * 𝒢        A * 𝒢        (2 * θ) := by linarith [hc1, hc2]
              rw [hsum_c]; ring

private lemma prod_lamPath_pos (k : ℕ) :
    (∏ s : Fin (k + 2), if 0 < s.val then lamPath (k + 2) s else 1) = ((k + 2 : ℕ) : ℝ) := by
  classical
  let m := k + 2
  have hm_pos_nat : 0 < m := by dsimp only [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := 𝓳.mpr            hm_pos_nat
  let V : Matrix (Fin m) (Fin m) ℝ := 𝒲         fun x r => vDct m r x
  have hVtV : V.transpose * V = 1 := by
    ext r s
    simp only [𝒴               , 𝓂                     , V, 𝒱              , 𝓠               ]
    exact vDct_orthonormal hm_pos_nat r s
  have hV_det_ne : V.det ≠ 0 := by
    intro h0
    have h1 : (V.transpose * V).det = 1 := by rw [hVtV, 𝓅             ]
    rw [𝒵             , 𝓔                   , h0, zero_mul] at h1
    norm_num at h1
  let M_p : Matrix (Fin m) (Fin m) ℝ := pathLap m + 𝒲         (fun _ _ => 1 / (m : ℝ) ^ 2)
  have hMp_det : M_p.det = 1 := by
    have hstab := lapMatrix_add_const_det (pathGraph m) (0 : Fin m) (1 / (m : ℝ) ^ 2)
    rw [𝓜               , trees_pathGraph k, 𝔓           , mul_one] at hstab
    have hcancel : 1 / (m : ℝ) ^ 2 * (m : ℝ) ^ 2 = 1 := by field_simp [hm_pos.ne']
    rw [hcancel] at hstab
    exact hstab
  let D_p : Matrix (Fin m) (Fin m) ℝ :=
    𝓦               fun r : Fin m => if r.val = 0 then 1 / (m : ℝ) else lamPath m r
  have hsum_v (r : Fin m) :
      (∑ y : Fin m, vDct m r y) = if r.val = 0 then 𝒾         (m : ℝ) else 0 := by
    have horth := vDct_orthonormal hm_pos_nat (0 : Fin m) r
    have hv0 (y : Fin m) : vDct m 0 y = 𝒾         (1 / (m : ℝ)) := by
      simp [vDct, cNorm]
    simp_rw [hv0] at horth
    rw [← 𝒿             ] at horth
    have hsqrt_ne : 𝒾         (1 / (m : ℝ)) ≠ 0 := (𝔵.mpr             (by positivity)).ne'
    by_cases hr0 : r.val = 0
    · have hr_eq : (0 : Fin m) = r := Fin.ext hr0.symm
      rw [if_pos hr_eq] at horth
      rw [if_pos hr0]
      have hmul : 𝒾         (1 / (m : ℝ)) * 𝒾         (m : ℝ) = 1 := by
        rw [mul_comm, ← 𝔏             hm_pos.le]
        field_simp [hm_pos.ne']
        exact 𝔶            
      exact mul_left_cancel₀ hsqrt_ne (horth.trans hmul.symm)
    · have hr_ne : (0 : Fin m) ≠ r := fun h => hr0 (congrArg Fin.val h).symm
      rw [if_neg hr_ne] at horth
      rw [if_neg hr0]
      exact (mul_eq_zero.mp horth).resolve_left hsqrt_ne
  have hMp_V : M_p * V = V * D_p := by
    ext x r
    dsimp only [D_p]
    rw [𝓻                  ]
    simp only [𝒴               , M_p, 𝒩               , 𝒱              , V, add_mul,
      𝒳                     ]
    dsimp only [m]
    rw [pathLap_mulVec_vDct k r x, ← 𝒿             ]
    change lamPath m r * vDct m r x + 1 / (m : ℝ) ^ 2 * ∑ y : Fin m, vDct m r y = _
    rw [hsum_v r]
    by_cases hr0 : r.val = 0
    · rw [if_pos hr0, if_pos hr0]
      have hlam0 : lamPath m r = 0 := by
        simp [lamPath, hr0]
      have hvr : vDct m r x = 𝒾         (1 / (m : ℝ)) := by
        simp [vDct, cNorm, hr0]
      rw [hlam0, zero_mul, zero_add, hvr]
      have hprod_sq : 𝒾         (m : ℝ) = (m : ℝ) * 𝒾         (1 / (m : ℝ)) := by
        have h1 : (m : ℝ) * 𝒾         (1 / (m : ℝ)) =
            𝒾         ((m : ℝ) ^ 2) * 𝒾         (1 / (m : ℝ)) := by
          rw [𝔴            hm_pos.le]
        rw [h1, ← 𝔏             (by positivity)]
        congr 1
        field_simp [hm_pos.ne']
      rw [hprod_sq]
      dsimp only [m] at hm_pos ⊢
      field_simp [hm_pos.ne']
    · rw [if_neg hr0, if_neg hr0, mul_zero, add_zero]
      dsimp only [m]
      exact mul_comm _ _
  have hdet_eq := congrArg 𝓶          hMp_V
  rw [𝒵             , 𝒵             , hMp_det, one_mul, mul_comm V.det] at hdet_eq
  have hDp_det : D_p.det = 1 :=
    mul_right_cancel₀ hV_det_ne (hdet_eq.symm.trans (one_mul V.det).symm)
  rw [𝓽                  ] at hDp_det
  have hprod_split :
      (∏ r : Fin m, if r.val = 0 then 1 / (m : ℝ) else lamPath m r) =
        (1 / (m : ℝ)) * (∏ s : Fin m, if 0 < s.val then lamPath m s else 1) := by
    rw [← 𝓹                     𝒪          
      (fun r : Fin m => if r.val = 0 then 1 / (m : ℝ) else lamPath m r) (𝒞               (0 : Fin m))]
    rw [← 𝓹                     𝒪          
      (fun s : Fin m => if 0 < s.val then lamPath m s else 1) (𝒞               (0 : Fin m))]
    simp only [Fin.val_zero, ↓reduceIte, lt_self_iff_false, one_mul]
    congr 1
    refine 𝓒                 rfl fun s hs => ?_
    have hs_ne : s ≠ 0 := (𝓣.mp                hs).1
    have hs_val_ne : s.val ≠ 0 := fun h => hs_ne (Fin.ext h)
    have hs_pos : 0 < s.val := 𝓛                  hs_val_ne
    rw [if_neg hs_val_ne, if_pos hs_pos]
  rw [hprod_split] at hDp_det
  have hres : (∏ s : Fin m, if 0 < s.val then lamPath m s else 1) = (m : ℝ) := by
    have hmul := congrArg ((m : ℝ) * ·) hDp_det
    have hc : (m : ℝ) * (1 / (m : ℝ) * ∏ s : Fin m, if 0 < s.val then lamPath m s else 1) =
        ∏ s : Fin m, if 0 < s.val then lamPath m s else 1 := by
      field_simp [hm_pos.ne']
    change (m : ℝ) * (1 / (m : ℝ) * ∏ s : Fin m, if 0 < s.val then lamPath m s else 1) =
      (m : ℝ) * 1 at hmul
    rw [hc, mul_one] at hmul
    exact hmul
  exact hres

private noncomputable def wedgeVec (m : ℕ) (q : {p : Fin m × Fin m // p.1 < p.2})
    (x y : Fin m) : ℝ :=
  vDct m q.val.1 x * vDct m q.val.2 y - vDct m q.val.1 y * vDct m q.val.2 x

private lemma wedgeMat_orthonormal (k : ℕ) :
    let m := k + 2
    let W : Matrix (VU k) (VU k) ℝ := 𝒲         fun p q => wedgeVec m q p.val.1 p.val.2
    W.transpose * W = 1 := by
  classical
  intro m W
  have hm : 0 < m := by dsimp only [m]; omega
  ext q₁ q₂
  simp only [𝒴               , 𝓂                     , W, 𝒱              , 𝓠               ]
  have hdouble :
      2 * (∑ p : VU k, wedgeVec m q₁ p.val.1 p.val.2 * wedgeVec m q₂ p.val.1 p.val.2) =
        ∑ x : Fin m, ∑ y : Fin m, wedgeVec m q₁ x y * wedgeVec m q₂ x y := by
    have hsum_sub :
        (∑ p : VU k, wedgeVec m q₁ p.val.1 p.val.2 * wedgeVec m q₂ p.val.1 p.val.2) =
          ∑ x : Fin m, ∑ y : Fin m,
            if x < y then wedgeVec m q₁ x y * wedgeVec m q₂ x y else 0 := by
      rw [← 𝓎                  (𝒪.filter           (fun p : Fin m × Fin m => p.1 < p.2))
        (fun _ => 𝒬.trans                 (and_iff_right (𝒞               _)))
        (fun p => wedgeVec m q₁ p.1 p.2 * wedgeVec m q₂ p.1 p.2)]
      rw [𝒷                , 𝓧                    ]
    have hswap :
        (∑ x : Fin m, ∑ y : Fin m,
          if x < y then wedgeVec m q₁ x y * wedgeVec m q₂ x y else 0) =
        (∑ x : Fin m, ∑ y : Fin m,
          if y < x then wedgeVec m q₁ x y * wedgeVec m q₂ x y else 0) := by
      rw [𝔈              ]
      refine 𝒦                rfl fun x _ => 𝒦                rfl fun y _ => ?_
      by_cases hxy : y < x
      · rw [if_pos hxy, if_pos hxy]
        dsimp only [wedgeVec]
        ring
      · rw [if_neg hxy, if_neg hxy]
    rw [two_mul, hsum_sub]
    nth_rw 2 [hswap]
    rw [← 𝒳                     ]
    refine 𝒦                rfl fun x _ => ?_
    rw [← 𝒳                     ]
    refine 𝒦                rfl fun y _ => ?_
    by_cases hlt : x < y
    · have hnot : ¬y < x := not_lt.mpr hlt.le
      rw [if_pos hlt, if_neg hnot, add_zero]
    · by_cases hgt : y < x
      · rw [if_neg hlt, if_pos hgt, zero_add]
      · have heq : x = y := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst heq
        rw [if_neg hlt, add_zero]
        dsimp only [wedgeVec]
        ring
  have hfull :
      (∑ x : Fin m, ∑ y : Fin m, wedgeVec m q₁ x y * wedgeVec m q₂ x y) =
        2 * (if q₁ = q₂ then 1 else 0) := by
    let r₁ := q₁.val.1; let s₁ := q₁.val.2
    let r₂ := q₂.val.1; let s₂ := q₂.val.2
    have hexp (x y : Fin m) :
        wedgeVec m q₁ x y * wedgeVec m q₂ x y =
          (vDct m r₁ x * vDct m r₂ x) * (vDct m s₁ y * vDct m s₂ y) -
          (vDct m r₁ x * vDct m s₂ x) * (vDct m s₁ y * vDct m r₂ y) -
          (vDct m s₁ x * vDct m r₂ x) * (vDct m r₁ y * vDct m s₂ y) +
          (vDct m s₁ x * vDct m s₂ x) * (vDct m r₁ y * vDct m r₂ y) := by
      dsimp only [wedgeVec, r₁, s₁, r₂, s₂]; ring
    simp_rw [hexp, 𝒳                     , 𝓊                     , ← 𝒿             ,
      ← 𝓘             , vDct_orthonormal hm]
    have hq1 : r₁.val < s₁.val := q₁.property
    have hq2 : r₂.val < s₂.val := q₂.property
    have hcross0 : (if r₁ = s₂ then (1 : ℝ) else 0) * (if s₁ = r₂ then 1 else 0) = 0 := by
      by_cases hrs : r₁ = s₂
      · have hsr : s₁ ≠ r₂ := by
          intro hsr
          have vr := congrArg Fin.val hrs
          have vs := congrArg Fin.val hsr
          omega
        rw [if_neg hsr, mul_zero]
      · rw [if_neg hrs, zero_mul]
    have hcross0' : (if s₁ = r₂ then (1 : ℝ) else 0) * (if r₁ = s₂ then 1 else 0) = 0 := by
      rw [mul_comm, hcross0]
    rw [hcross0, hcross0', sub_zero, sub_zero]
    have hdiag_eq : (if r₁ = r₂ then (1 : ℝ) else 0) * (if s₁ = s₂ then 1 else 0) =
        if q₁ = q₂ then 1 else 0 := by
      by_cases hq : q₁ = q₂
      · subst hq
        rw [if_pos rfl, if_pos rfl, if_pos rfl, mul_one]
      · rw [if_neg hq]
        by_cases hrr : r₁ = r₂
        · have hss : s₁ ≠ s₂ := fun hss => hq (Subtype.ext (Prod.ext hrr hss))
          rw [if_neg hss, mul_zero]
        · rw [if_neg hrr, zero_mul]
    calc (if r₁ = r₂ then (1 : ℝ) else 0) * (if s₁ = s₂ then 1 else 0) +
         (if s₁ = s₂ then (1 : ℝ) else 0) * (if r₁ = r₂ then 1 else 0)
        = 2 * ((if r₁ = r₂ then (1 : ℝ) else 0) * (if s₁ = s₂ then 1 else 0)) := by ring
      _ = 2 * (if q₁ = q₂ then 1 else 0) := by rw [hdiag_eq]
  linarith

private lemma antiMat_mul_wedgeMat (k : ℕ) :
    let m := k + 2
    let W : Matrix (VU k) (VU k) ℝ := 𝒲         fun p q => wedgeVec m q p.val.1 p.val.2
    let D : Matrix (VU k) (VU k) ℝ :=
      𝓦               fun q : VU k => lamPath m q.val.1 + lamPath m q.val.2
    antiMat k * W = W * D := by
  classical
  intro m W D
  ext p q
  dsimp only [D]
  rw [𝓻                  ]
  simp only [𝒴               , W, 𝒱              ]
  simp_rw [antiMat_eq_kron_pathLap k p, add_mul, 𝒳                     ]
  rcases p with ⟨⟨i, j⟩, hij⟩
  have hij_val : i.val < j.val := hij
  have hfirst :
      (∑ a_p : VU k, pathLap m i a_p.val.1 *
        (if j = a_p.val.2 then 1 else 0) * wedgeVec m q a_p.val.1 a_p.val.2) =
      ∑ a : Fin m, pathLap m i a * wedgeVec m q a j := by
    have hlhs :
        (∑ a_p : VU k, pathLap m i a_p.val.1 *
          (if j = a_p.val.2 then 1 else 0) * wedgeVec m q a_p.val.1 a_p.val.2) =
        ∑ x : Fin m, ∑ y : Fin m,
          if x < y then pathLap m i x * (if j = y then 1 else 0) * wedgeVec m q x y else 0 := by
      rw [← 𝓎                  (𝒪.filter           (fun r : Fin m × Fin m => r.1 < r.2))
        (fun _ => 𝒬.trans                 (and_iff_right (𝒞               _)))
        (fun r => pathLap m i r.1 * (if j = r.2 then 1 else 0) * wedgeVec m q r.1 r.2)]
      rw [𝒷                , 𝓧                    ]
    rw [hlhs]
    refine 𝒦                rfl fun a _ => ?_
    rw [𝒶                    j]
    · simp only [↓reduceIte, mul_one]
      by_cases haj : a < j
      · rw [if_pos haj]
      · rw [if_neg haj]
        by_cases ha_eq : a = j
        · subst ha_eq
          have hw0 : wedgeVec m q a a = 0 := by dsimp only [wedgeVec]; ring
          rw [hw0, mul_zero]
        · have hgt : j.val < a.val :=
            lt_of_le_of_ne (not_lt.mp haj) (fun h => ha_eq (Fin.ext h.symm))
          have hne_ia : i ≠ a := fun h => by
            have hv := congrArg Fin.val h; omega
          have hno_adj : ¬pathAdj m i a := by
            unfold pathAdj; omega
          have hlap0 : pathLap m i a = 0 := by
            simp [pathLap, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
              SimpleGraph.adjMatrix_apply, pathGraph_adj, hne_ia, hno_adj]
          rw [hlap0, zero_mul]
    · intro y _ hyj
      have hjy : j ≠ y := hyj.symm
      simp [hjy]
    · intro hj
      exact False.elim (hj (𝒞               j))
  have hsecond :
      (∑ b_p : VU k, (if i = b_p.val.1 then 1 else 0) *
        pathLap m j b_p.val.2 * wedgeVec m q b_p.val.1 b_p.val.2) =
      ∑ b : Fin m, pathLap m j b * wedgeVec m q i b := by
    have hlhs :
        (∑ b_p : VU k, (if i = b_p.val.1 then 1 else 0) *
          pathLap m j b_p.val.2 * wedgeVec m q b_p.val.1 b_p.val.2) =
        ∑ y : Fin m, ∑ x : Fin m,
          if x < y then (if i = x then 1 else 0) * pathLap m j y * wedgeVec m q x y else 0 := by
      rw [← 𝓎                  (𝒪.filter           (fun r : Fin m × Fin m => r.1 < r.2))
        (fun _ => 𝒬.trans                 (and_iff_right (𝒞               _)))
        (fun r => (if i = r.1 then 1 else 0) * pathLap m j r.2 * wedgeVec m q r.1 r.2)]
      rw [𝒷                , 𝓵                          ]
    rw [hlhs]
    refine 𝒦                rfl fun b _ => ?_
    rw [𝒶                    i]
    · simp only [↓reduceIte, one_mul]
      by_cases hib : i < b
      · rw [if_pos hib]
      · rw [if_neg hib]
        by_cases hb_eq : b = i
        · subst hb_eq
          have hw0 : wedgeVec m q b b = 0 := by dsimp only [wedgeVec]; ring
          rw [hw0, mul_zero]
        · have hlt : b.val < i.val :=
            lt_of_le_of_ne (not_lt.mp hib) (fun h => hb_eq (Fin.ext h))
          have hne_jb : j ≠ b := fun h => by
            have hv := congrArg Fin.val h; omega
          have hno_adj : ¬pathAdj m j b := by
            unfold pathAdj; omega
          have hlap0 : pathLap m j b = 0 := by
            simp [pathLap, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
              SimpleGraph.adjMatrix_apply, pathGraph_adj, hne_jb, hno_adj]
          rw [hlap0, zero_mul]
    · intro x _ hxi
      have hix : i ≠ x := hxi.symm
      simp [hix]
    · intro hi
      exact False.elim (hi (𝒞               i))
  rw [hfirst, hsecond]
  dsimp only [wedgeVec, m]
  simp_rw [mul_sub, 𝓊                     ]
  have h1 : (∑ a : Fin (k + 2), pathLap (k + 2) i a * (vDct (k + 2) q.val.1 a * vDct (k + 2) q.val.2 j)) =
      (lamPath (k + 2) q.val.1 * vDct (k + 2) q.val.1 i) * vDct (k + 2) q.val.2 j := by
    rw [← pathLap_mulVec_vDct k q.val.1 i, 𝓘             ]
    refine 𝒦                rfl fun a _ => by ring
  have h2 : (∑ a : Fin (k + 2), pathLap (k + 2) i a * (vDct (k + 2) q.val.1 j * vDct (k + 2) q.val.2 a)) =
      vDct (k + 2) q.val.1 j * (lamPath (k + 2) q.val.2 * vDct (k + 2) q.val.2 i) := by
    rw [← pathLap_mulVec_vDct k q.val.2 i, 𝒿             ]
    refine 𝒦                rfl fun a _ => by ring
  have h3 : (∑ b : Fin (k + 2), pathLap (k + 2) j b * (vDct (k + 2) q.val.1 i * vDct (k + 2) q.val.2 b)) =
      vDct (k + 2) q.val.1 i * (lamPath (k + 2) q.val.2 * vDct (k + 2) q.val.2 j) := by
    rw [← pathLap_mulVec_vDct k q.val.2 j, 𝒿             ]
    refine 𝒦                rfl fun b _ => by ring
  have h4 : (∑ b : Fin (k + 2), pathLap (k + 2) j b * (vDct (k + 2) q.val.1 b * vDct (k + 2) q.val.2 i)) =
      (lamPath (k + 2) q.val.1 * vDct (k + 2) q.val.1 j) * vDct (k + 2) q.val.2 i := by
    rw [← pathLap_mulVec_vDct k q.val.1 j, 𝓘             ]
    refine 𝒦                rfl fun b _ => by ring
  rw [h1, h2, h3, h4]
  ring

private lemma antiMat_det_eq_mul_quarter (k : ℕ) :
    (antiMat k).det = ((k + 2 : ℕ) : ℝ) * quarter (k + 2) := by
  classical
  let m := k + 2
  let W : Matrix (VU k) (VU k) ℝ := 𝒲         fun p q => wedgeVec m q p.val.1 p.val.2
  let D : Matrix (VU k) (VU k) ℝ :=
    𝓦               fun q : VU k => lamPath m q.val.1 + lamPath m q.val.2
  have hWtW : W.transpose * W = 1 := wedgeMat_orthonormal k
  have hW_det_ne : W.det ≠ 0 := by
    intro h0
    have h1 : (W.transpose * W).det = 1 := by rw [hWtW, 𝓅             ]
    rw [𝒵             , 𝓔                   , h0, zero_mul] at h1
    norm_num at h1
  have hAW : antiMat k * W = W * D := antiMat_mul_wedgeMat k
  have hdet_eq := congrArg 𝓶          hAW
  rw [𝒵             , 𝒵             , mul_comm (antiMat k).det] at hdet_eq
  have hA_det : (antiMat k).det = D.det := mul_left_cancel₀ hW_det_ne hdet_eq
  rw [hA_det, 𝓽                  ]
  have hprod_sub :
      (∏ q : VU k, (lamPath m q.val.1 + lamPath m q.val.2)) =
        ∏ r : Fin m, ∏ s : Fin m, if r < s then lamPath m r + lamPath m s else 1 := by
    rw [← 𝔩                   (𝒪.filter           (fun p : Fin m × Fin m => p.1 < p.2))
      (fun _ => 𝒬.trans                 (and_iff_right (𝒞               _)))
      (fun p => lamPath m p.1 + lamPath m p.2)]
    rw [𝔪                 , 𝔖                     ]
  rw [hprod_sub]
  have hsplit_factor (r s : Fin m) :
      (if r < s then lamPath m r + lamPath m s else 1) =
        (if r = 0 ∧ r < s then lamPath m r + lamPath m s else 1) *
        (if 0 < r.val ∧ r < s then lamPath m r + lamPath m s else 1) := by
    by_cases hrs : r < s
    · by_cases hr0 : r = 0
      · subst hr0
        simp [hrs]
      · have hpos : 0 < r.val := 𝓛                  (fun h => hr0 (Fin.ext h))
        simp [hrs, hr0, hpos]
    · simp [hrs]
  simp_rw [hsplit_factor, 𝓷                      ]
  congr 1
  · rw [𝔫                     (0 : Fin m)]
    · have h0 (s : Fin m) :
          (if (0 : Fin m) = 0 ∧ (0 : Fin m) < s then lamPath m 0 + lamPath m s else 1) =
            if 0 < s.val then lamPath m s else 1 := by
        have hlam0 : lamPath m 0 = 0 := by simp [lamPath]
        have hlt_iff : (0 : Fin m) < s ↔ 0 < s.val := Fin.pos_iff_ne_zero.trans
          ⟨fun h => 𝓛                  (fun hv => h (Fin.ext hv)),
           fun h heq => Nat.ne_of_gt h (congrArg Fin.val heq)⟩
        rw [hlam0, zero_add]
        by_cases hs : 0 < s.val
        · rw [if_pos ⟨rfl, hlt_iff.mpr hs⟩, if_pos hs]
        · have hnot : ¬((0 : Fin m) = 0 ∧ (0 : Fin m) < s) := fun ⟨_, h⟩ => hs (hlt_iff.mp h)
          rw [if_neg hnot, if_neg hs]
      exact (𝓒                 rfl fun s _ => h0 s).trans (prod_lamPath_pos k)
    · intro r _ hr0
      refine 𝔬                  fun s _ => ?_
      simp [hr0]
    · intro h0
      exact False.elim (h0 (𝒞               0))
  · unfold quarter
    refine 𝓒                 rfl fun r _ => 𝓒                 rfl fun s _ => ?_
    by_cases hcond : 0 < r.val ∧ r < s
    · rw [if_pos hcond, if_pos hcond]
      dsimp only [lamPath, m]
      ring
    · rw [if_neg hcond, if_neg hcond]

theorem ordinary_ratio (k : ℕ) :
    (trees (ordinary k) : ℝ) =
      ((k + 2 : ℕ) : ℝ) / 2 * (trees (UGraph k) : ℝ) * quarter (k + 2) := by
  rw [trees_ordinary_eq_half_trees_U_mul_antiDet k, antiMat_det_eq_mul_quarter k]
  ring

end OMA.P_mo_512496_R1_H1

theorem OMA.solution : OMA.R_mo_512496_R1.H1 :=
  OMA.P_mo_512496_R1_H1.ordinary_ratio
