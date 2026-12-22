import OMAReductions.R_mo_506584_R3
open Finset renaming range → 𝒜,mem_filter → 𝒢,mem_range → 𝒩,univ → 𝒬,mem_univ → 𝒱,card_le_card → 𝒳,card_range → 𝒶,mem_Icc → 𝒷,sum_congr → 𝓁,Icc → 𝓃,mem_sigma → 𝓐,card_bij → 𝓓,sum_range_succ → 𝓔,mem_coe → 𝓗,filter_subset → 𝓘,mem_product → 𝓚,card_le_card_of_injOn → 𝓧,card_insert_of_notMem → 𝓨,mem_singleton → 𝓳,filter_insert → 𝓴,filter_congr → 𝓷,card_filter → 𝓹,card_sigma → 𝓻,card_pos → 𝓾,mem_map → 𝔁,ext_iff → 𝔂,sum_le_sum → 𝔨,sum_comm → 𝔩,range_add_one → 𝔪,mem_insert → 𝔫,filter_true_of_mem → 𝔬,filter_map → 𝔭,filter_eq_empty_iff → 𝔮,card_product → 𝔯,card_map → 𝔰,card_eq_zero → 𝔱,card_eq_sum_card_fiberwise → 𝔲,card_eq_one → 𝔳
open List renaming length → 𝒞,getElem_append_left → 𝒥,mem_cons_of_mem → 𝒪,getElem_append_right → 𝒯,getElem_mem → 𝒰,getD → 𝒲,mem_iff_getElem → 𝒴,pairwise_cons → 𝒵,flatten_cons → 𝒸,append_assoc → 𝒻,mem_cons → 𝒽,getElem?_eq_getElem → 𝒾,count_cons → 𝓀,length_pos_iff → 𝓂,mem_map → 𝓅,count_append → 𝓆,getElem_cons_zero → 𝓇,length_singleton → 𝓈,pairwise_append → 𝓉,count_pos_iff → 𝓋,pairwise_iff_getElem → 𝓍,mem_flatten → 𝓑,count_nil → 𝓙,getElem_range → 𝓛,nodup_iff_injective_getElem → 𝓠,ofFn → 𝓢,getElem_map → 𝓣,flatten_nil → 𝓥,ext_getElem → 𝓦,eq_nil_of_length_eq_zero → 𝓪,mem_append → 𝓫,append_nil → 𝓬,range → 𝓭,getElem?_append_left → 𝓯,map_cons → 𝓰,reverse_append → 𝓺,length_append → 𝓼,reverseRecOn → 𝓽,length_ofFn → 𝔀,length_map → 𝔃,foldl_cons → 𝔄,sum_cons → 𝔴,singleton_append → 𝔵,reverse_singleton → 𝔶,reverse_reverse → 𝔷,reverse_eq_nil_iff → 𝔸,reverse → 𝔹,ofFn_succ' → 𝔾,nodup_range → 𝕀,nodup_nil → 𝕁,nodup_append → 𝕂,mem_range → 𝕃,map_eq_nil_iff → 𝕄,length_range → 𝕆,length_cons → 𝕊,le_sum_of_mem → 𝕌,getElem_ofFn → 𝕍,flatten_append → 𝕎,count_eq_zero → 𝕏
open List.cons renaming inj → 𝒿,injEq → 𝓏
open Multiset renaming ofList → 𝒹,count_filter → 𝓒,count_filter_of_pos → 𝓜,filter_singleton → 𝓩,count_eq_zero → 𝓮,induction → 𝓲,card_add → 𝓶,mem_coe → 𝓸,sum_cons → 𝔉,sum_add → 𝔊,sum → 𝔍,mem_of_mem_filter → 𝔎,mem_cons_self → 𝔏,mem_cons_of_mem → 𝔐,le_sum_of_mem → 𝔑,le_iff_exists_add → 𝔒,le_iff_count → 𝔓,filter_le → 𝔔,filter_eq_nil → 𝔖,filter_cons_of_pos → 𝔗,filter_cons_of_neg → 𝔘,filter_add → 𝔙,filter → 𝔚,count_filter_of_neg → 𝔛,count_cons_of_ne → 𝔜,count_add → 𝔞,coe_count → 𝔟,coe_add → 𝔡,card_le_card → 𝔢,card_eq_zero → 𝔣,card_cons → 𝔤
open Nat renaming zero_le → 𝓊,card_Icc → 𝓖,lt_irrefl → 𝓱,zero_add → 𝓵,lt_of_succ_lt → 𝓿
open Option renaming isSome_iff_exists → 𝓌,getD_some → 𝓎,isSome_some → 𝔧
open Option.some renaming inj → 𝒦
open Set renaming MapsTo → 𝔇,InjOn → 𝔈


-- Adapted from the Apache-2.0 open batch PR #187476 by claudevsmith-coder.

namespace MO506584R3H2

open scoped BigOperators
open OMA.S_mo_506584 (row cells kostka numSYT)

/-! ### Section 1: Covers on vectors and lists -/

private def IsVecCover {m : ℕ} (f : Fin m → ℕ) (r : ℕ)
    (mark : Fin m → Option (Fin r)) : Prop :=
  ∀ (i j : Fin m) (t : Fin r),
    i < j → mark i = some t → mark j = some t → f i ≤ f j

private def coveredCard {m r : ℕ} (mark : Fin m → Option (Fin r)) : ℕ :=
  (𝒬.filter           (fun i : Fin m => (mark i).isSome = true)).card

private def listVec (L : List ℕ) : Fin L.length → ℕ :=
  fun i => L[i.val]

private def IsListCover (L : List ℕ) (r : ℕ)
    (mark : Fin L.length → Option (Fin r)) : Prop :=
  IsVecCover (listVec L) r mark

private def CoverBound (L : List ℕ) (r B : ℕ) : Prop :=
  (∀ mark, IsListCover L r mark → coveredCard mark ≤ B) ∧
  ∃ mark, IsListCover L r mark ∧ coveredCard mark = B

private def SameCovers (L1 L2 : List ℕ) : Prop :=
  ∀ (r k : ℕ),
    (∃ mark, IsListCover L1 r mark ∧ coveredCard mark = k) ↔
    (∃ mark, IsListCover L2 r mark ∧ coveredCard mark = k)

private lemma coverBound_of_sameCovers {L1 L2 : List ℕ} {r B : ℕ}
    (hs : SameCovers L1 L2) (hb : CoverBound L2 r B) : CoverBound L1 r B := by
  constructor
  · intro mark hmark
    rcases (hs r (coveredCard mark)).mp ⟨mark, hmark, rfl⟩ with ⟨mark2, hmark2, hcard⟩
    rw [← hcard]
    exact hb.1 mark2 hmark2
  · rcases hb.2 with ⟨mark2, hmark2, hcard⟩
    exact (hs r B).mpr ⟨mark2, hmark2, hcard⟩

private lemma coveredCard_eq_of_equiv {m r : ℕ}
    {mark1 mark2 : Fin m → Option (Fin r)} (σ : Fin m ≃ Fin m)
    (h : ∀ i, (mark2 (σ i)).isSome = (mark1 i).isSome) :
    coveredCard mark2 = coveredCard mark1 := by
  unfold coveredCard
  symm
  refine 𝓓               (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [𝒢                , 𝒱              , true_and] at hi ⊢
    rw [h i, hi]
  · intro i1 _ i2 _ heq
    exact σ.injective heq
  · intro j hj
    simp only [𝒢                , 𝒱              , true_and] at hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [𝒢                , 𝒱              , true_and]
    have hj' := h (σ.symm j)
    rw [σ.apply_symm_apply] at hj'
    rw [← hj', hj]

private lemma coveredCard_eq_of_cast {m1 m2 r : ℕ} (h : m1 = m2)
    (mark : Fin m1 → Option (Fin r)) :
    coveredCard (fun i : Fin m2 => mark (i.cast h.symm)) = coveredCard mark := by
  subst h
  rfl

private def swapColor {r : ℕ} (t s : Fin r) : Option (Fin r) → Option (Fin r)
  | none => none
  | some c => if c = t then some s else if c = s then some t else some c

private lemma swapColor_isSome {r : ℕ} (t s : Fin r) (o : Option (Fin r)) :
    (swapColor t s o).isSome = o.isSome := by
  cases o with
  | none => rfl
  | some c =>
      dsimp [swapColor]
      split_ifs <;> rfl

private lemma swapColor_eq_some_iff {r : ℕ} {t s : Fin r} (hts : s ≠ t)
    {o : Option (Fin r)} {q : Fin r} :
    swapColor t s o = some q ↔
      (q = t ∧ o = some s) ∨ (q = s ∧ o = some t) ∨ (q ≠ t ∧ q ≠ s ∧ o = some q) := by
  cases o with
  | none =>
      simp [swapColor]
  | some c =>
      dsimp only [swapColor]
      by_cases hct : c = t
      · subst hct
        rw [if_pos rfl]
        constructor
        · intro h
          have hsq : s = q := 𝒦               h
          subst hsq
          exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · rintro (⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨hne, _, h⟩)
          · exact False.elim (hts (𝒦               h).symm)
          · rfl
          · exact False.elim (hne (𝒦               h).symm)
      · rw [if_neg hct]
        by_cases hcs : c = s
        · subst hcs
          rw [if_pos rfl]
          constructor
          · intro h
            have htq : t = q := 𝒦               h
            subst htq
            exact Or.inl ⟨rfl, rfl⟩
          · rintro (⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨_, hne, h⟩)
            · rfl
            · exact False.elim (hts (𝒦               h))
            · exact False.elim (hne (𝒦               h).symm)
        · rw [if_neg hcs]
          constructor
          · intro h
            have hcq : c = q := 𝒦               h
            subst hcq
            exact Or.inr (Or.inr ⟨hct, hcs, rfl⟩)
          · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, _, h⟩)
            · exact False.elim (hcs (𝒦               h))
            · exact False.elim (hct (𝒦               h))
            · exact h

/-! ### Section 2: Elementary Knuth steps preserve covers -/

private inductive KnuthEquiv : List ℕ → List ℕ → Prop
  | refl (L : List ℕ) : KnuthEquiv L L
  | symm {L1 L2 : List ℕ} : KnuthEquiv L1 L2 → KnuthEquiv L2 L1
  | trans {L1 L2 L3 : List ℕ} : KnuthEquiv L1 L2 → KnuthEquiv L2 L3 → KnuthEquiv L1 L3
  | k1 (u v : List ℕ) {x y z : ℕ} (hxy : x ≤ y) (hyz : y < z) :
      KnuthEquiv (u ++ [x, z, y] ++ v) (u ++ [z, x, y] ++ v)
  | k2 (u v : List ℕ) {x y z : ℕ} (hxy : x < y) (hyz : y ≤ z) :
      KnuthEquiv (u ++ [y, x, z] ++ v) (u ++ [y, z, x] ++ v)

private lemma knuthEquiv_append (u v : List ℕ) {L1 L2 : List ℕ} (h : KnuthEquiv L1 L2) :
    KnuthEquiv (u ++ L1 ++ v) (u ++ L2 ++ v) := by
  induction h with
  | refl _ => exact KnuthEquiv.refl _
  | symm _ ih => exact KnuthEquiv.symm ih
  | trans _ _ ih1 ih2 => exact KnuthEquiv.trans ih1 ih2
  | @k1 u' v' x y z hxy hyz =>
      have h1 : u ++ (u' ++ [x, z, y] ++ v') ++ v = (u ++ u') ++ [x, z, y] ++ (v' ++ v) := by
        simp [𝒻                ]
      have h2 : u ++ (u' ++ [z, x, y] ++ v') ++ v = (u ++ u') ++ [z, x, y] ++ (v' ++ v) := by
        simp [𝒻                ]
      rw [h1, h2]
      exact KnuthEquiv.k1 (u ++ u') (v' ++ v) hxy hyz
  | @k2 u' v' x y z hxy hyz =>
      have h1 : u ++ (u' ++ [y, x, z] ++ v') ++ v = (u ++ u') ++ [y, x, z] ++ (v' ++ v) := by
        simp [𝒻                ]
      have h2 : u ++ (u' ++ [y, z, x] ++ v') ++ v = (u ++ u') ++ [y, z, x] ++ (v' ++ v) := by
        simp [𝒻                ]
      rw [h1, h2]
      exact KnuthEquiv.k2 (u ++ u') (v' ++ v) hxy hyz

private lemma knuthEquiv_append_left (u : List ℕ) {L1 L2 : List ℕ} (h : KnuthEquiv L1 L2) :
    KnuthEquiv (u ++ L1) (u ++ L2) := by
  simpa using knuthEquiv_append u [] h

private lemma knuthEquiv_append_right (v : List ℕ) {L1 L2 : List ℕ} (h : KnuthEquiv L1 L2) :
    KnuthEquiv (L1 ++ v) (L2 ++ v) := by
  simpa using knuthEquiv_append [] v h

private lemma getElem_triple_0 (u v : List ℕ) (a b c : ℕ) :
    (u ++ [a, b, c] ++ v)[u.length]'(by simp) = a := by
  rw [𝒥                        (by simp), 𝒯                         le_rfl]
  simp

private lemma getElem_triple_1 (u v : List ℕ) (a b c : ℕ) :
    (u ++ [a, b, c] ++ v)[u.length + 1]'(by simp) = b := by
  rw [𝒥                        (by simp), 𝒯                         (by omega)]
  simp

private lemma getElem_triple_2 (u v : List ℕ) (a b c : ℕ) :
    (u ++ [a, b, c] ++ v)[u.length + 2]'(by simp) = c := by
  rw [𝒥                        (by simp), 𝒯                         (by omega)]
  simp

private lemma getElem_triple_eq_outside (u v : List ℕ) (a1 b1 c1 a2 b2 c2 : ℕ)
    {i : ℕ} (hi1 : i < (u ++ [a1, b1, c1] ++ v).length)
    (hi2 : i < (u ++ [a2, b2, c2] ++ v).length)
    (hout : i < u.length ∨ u.length + 2 < i) :
    (u ++ [a1, b1, c1] ++ v)[i]'hi1 = (u ++ [a2, b2, c2] ++ v)[i]'hi2 := by
  rcases hout with hlt | hgt
  · rw [𝒥                        (by simp; omega), 𝒥                        hlt,
        𝒥                        (by simp; omega), 𝒥                        hlt]
  · rw [𝒯                         (by simp; omega), 𝒯                         (by simp; omega)]
    congr 1
    simp

private lemma coverLift_swap_adj {m r : ℕ} {f1 f2 : Fin m → ℕ}
    {pos : ℕ} (hpos : pos + 1 < m)
    (hf0 : f2 ⟨pos, by omega⟩ = f1 ⟨pos + 1, hpos⟩)
    (hf1 : f2 ⟨pos + 1, hpos⟩ = f1 ⟨pos, by omega⟩)
    (hfout : ∀ i : Fin m, i.val ≠ pos → i.val ≠ pos + 1 → f2 i = f1 i)
    {mark1 : Fin m → Option (Fin r)} (hcov : IsVecCover f1 r mark1)
    (hnot : ∀ t : Fin r,
      ¬ (mark1 ⟨pos, by omega⟩ = some t ∧ mark1 ⟨pos + 1, hpos⟩ = some t)) :
    ∃ mark2 : Fin m → Option (Fin r),
      IsVecCover f2 r mark2 ∧ coveredCard mark2 = coveredCard mark1 := by
  let p0 : Fin m := ⟨pos, by omega⟩
  let p1 : Fin m := ⟨pos + 1, hpos⟩
  have hp0v : p0.val = pos := rfl
  have hp1v : p1.val = pos + 1 := rfl
  let σ : Fin m ≃ Fin m := Equiv.swap p0 p1
  let mark2 : Fin m → Option (Fin r) := fun i => mark1 (σ i)
  have hf_eq : ∀ i : Fin m, f2 i = f1 (σ i) := by
    intro i
    by_cases h0 : i = p0
    · subst h0
      simp only [σ, Equiv.swap_apply_left]
      exact hf0
    · by_cases h1 : i = p1
      · subst h1
        simp only [σ, Equiv.swap_apply_right]
        exact hf1
      · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
        exact hfout i (fun hv => h0 (Fin.ext hv)) (fun hv => h1 (Fin.ext hv))
  refine ⟨mark2, ?_, ?_⟩
  · intro i j t hij hi hj
    rw [hf_eq i, hf_eq j]
    by_cases hp : i = p0 ∧ j = p1
    · rcases hp with ⟨rfl, rfl⟩
      simp only [mark2, σ, Equiv.swap_apply_left, Equiv.swap_apply_right] at hi hj
      exact False.elim (hnot t ⟨hj, hi⟩)
    · have hσlt : σ i < σ j := by
        have hijv : i.val < j.val := hij
        change (σ i).val < (σ j).val
        by_cases hi0 : i = p0
        · subst hi0
          have hj1 : j ≠ p1 := fun h => hp ⟨rfl, h⟩
          have hj0 : j ≠ p0 := ne_of_gt hij
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
          have : j.val ≠ pos + 1 := fun hv => hj1 (Fin.ext hv)
          change pos + 1 < j.val
          omega
        · by_cases hi1 : i = p1
          · subst hi1
            have hj0 : j ≠ p0 := fun h => by subst h; omega
            have hj1 : j ≠ p1 := ne_of_gt hij
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
            change pos < j.val
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
            by_cases hj0 : j = p0
            · subst hj0
              rw [Equiv.swap_apply_left]
              change i.val < pos + 1
              omega
            · by_cases hj1 : j = p1
              · subst hj1
                rw [Equiv.swap_apply_right]
                have : i.val ≠ pos := fun hv => hi0 (Fin.ext hv)
                change i.val < pos
                omega
              · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
                exact hijv
      exact hcov (σ i) (σ j) t hσlt hi hj
  · refine coveredCard_eq_of_equiv σ (fun i => ?_)
    simp [mark2, σ]

private lemma coverLift_k1_fwd {m r : ℕ} {f1 f2 : Fin m → ℕ}
    {p x y z : ℕ} (hp : p + 2 < m) (hxy : x ≤ y) (hyz : y < z)
    (h10 : f1 ⟨p, by omega⟩ = x) (h11 : f1 ⟨p + 1, by omega⟩ = z)
    (h12 : f1 ⟨p + 2, hp⟩ = y)
    (h20 : f2 ⟨p, by omega⟩ = z) (h21 : f2 ⟨p + 1, by omega⟩ = x)
    (h22 : f2 ⟨p + 2, hp⟩ = y)
    (hout : ∀ i : Fin m, i.val < p ∨ p + 2 < i.val → f2 i = f1 i)
    {mark1 : Fin m → Option (Fin r)} (hcov : IsVecCover f1 r mark1) :
    ∃ mark2 : Fin m → Option (Fin r),
      IsVecCover f2 r mark2 ∧ coveredCard mark2 = coveredCard mark1 := by
  let p0 : Fin m := ⟨p, by omega⟩
  let p1 : Fin m := ⟨p + 1, by omega⟩
  let p2 : Fin m := ⟨p + 2, hp⟩
  have hp0v : p0.val = p := rfl
  have hp1v : p1.val = p + 1 := rfl
  have hp2v : p2.val = p + 2 := rfl
  have hp01 : p0 ≠ p1 := fun h => by have := congr_arg Fin.val h; omega
  have hp02 : p0 ≠ p2 := fun h => by have := congr_arg Fin.val h; omega
  have hp12 : p1 ≠ p2 := fun h => by have := congr_arg Fin.val h; omega
  by_cases hsame : ∃ t : Fin r, mark1 p0 = some t ∧ mark1 p1 = some t
  · rcases hsame with ⟨t, ht0, ht1⟩
    have hc_ne_t : mark1 p2 ≠ some t := by
      intro ht2
      have hle := hcov p1 p2 t (by change p + 1 < p + 2; omega) ht1 ht2
      rw [h11, h12] at hle
      omega
    cases hmp2 : mark1 p2 with
    | none =>
        let mark2 : Fin m → Option (Fin r) := fun i =>
          if i = p0 then none
          else if i = p1 then some t
          else if i = p2 then some t
          else mark1 i
        refine ⟨mark2, ?_, ?_⟩
        · intro i j q hij hi hj
          by_cases hqt : q = t
          · subst hqt
            have hbnd_lt : ∀ k : Fin m, k.val < p → mark2 k = some q → f2 k ≤ x := by
              intro k hkp hk
              have hk0 : k ≠ p0 := fun h => by subst h; omega
              have hk1 : k ≠ p1 := fun h => by subst h; omega
              have hk2 : k ≠ p2 := fun h => by subst h; omega
              simp only [mark2, hk0, hk1, hk2, ↓reduceIte] at hk
              rw [hout k (Or.inl hkp), ← h10]
              exact hcov k p0 q hkp hk ht0
            have hbnd_gt : ∀ k : Fin m, p + 2 < k.val → mark2 k = some q → z ≤ f2 k := by
              intro k hkp hk
              have hk0 : k ≠ p0 := fun h => by subst h; omega
              have hk1 : k ≠ p1 := fun h => by subst h; omega
              have hk2 : k ≠ p2 := fun h => by subst h; omega
              simp only [mark2, hk0, hk1, hk2, ↓reduceIte] at hk
              rw [hout k (Or.inr hkp), ← h11]
              exact hcov p1 k q (by change p + 1 < k.val; omega) ht1 hk
            have hi0 : i ≠ p0 := by
              intro h; subst h; simp [mark2] at hi
            have hj0 : j ≠ p0 := by
              intro h; subst h; simp [mark2] at hj
            by_cases hip : i.val < p
            · have hix := hbnd_lt i hip hi
              by_cases hjp : j.val < p
              · have hj1 : j ≠ p1 := fun h => by subst h; omega
                have hj2 : j ≠ p2 := fun h => by subst h; omega
                have hi1 : i ≠ p1 := fun h => by subst h; omega
                have hi2 : i ≠ p2 := fun h => by subst h; omega
                simp only [mark2, hi0, hi1, hi2, hj0, hj1, hj2, ↓reduceIte] at hi hj
                rw [hout i (Or.inl hip), hout j (Or.inl hjp)]
                exact hcov i j q hij hi hj
              · by_cases hj1 : j = p1
                · subst hj1; rw [h21]; exact hix
                · by_cases hj2 : j = p2
                  · subst hj2; rw [h22]; omega
                  · have hjgt : p + 2 < j.val := by
                      have : j.val ≠ p := fun hv => hj0 (Fin.ext hv)
                      have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                      have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                      omega
                    have hjz := hbnd_gt j hjgt hj
                    omega
            · by_cases hi1 : i = p1
              · subst hi1
                rw [h21]
                by_cases hj2 : j = p2
                · subst hj2; rw [h22]; exact hxy
                · have hjgt : p + 2 < j.val := by
                    have : j.val > p + 1 := hij
                    have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                    omega
                  have hjz := hbnd_gt j hjgt hj
                  omega
              · by_cases hi2 : i = p2
                · subst hi2
                  rw [h22]
                  have hjgt : p + 2 < j.val := hij
                  have hjz := hbnd_gt j hjgt hj
                  omega
                · have higt : p + 2 < i.val := by
                    have : i.val ≠ p := fun hv => hi0 (Fin.ext hv)
                    have : i.val ≠ p + 1 := fun hv => hi1 (Fin.ext hv)
                    have : i.val ≠ p + 2 := fun hv => hi2 (Fin.ext hv)
                    omega
                  have hjgt : p + 2 < j.val := lt_trans higt hij
                  have hj1 : j ≠ p1 := fun h => by subst h; omega
                  have hj2 : j ≠ p2 := fun h => by subst h; omega
                  simp only [mark2, hi0, hi1, hi2, hj0, hj1, hj2, ↓reduceIte] at hi hj
                  rw [hout i (Or.inr higt), hout j (Or.inr hjgt)]
                  exact hcov i j q hij hi hj
          · have hnot_triple : ∀ k : Fin m, mark2 k = some q →
                (k.val < p ∨ p + 2 < k.val) ∧ mark1 k = some q := by
              intro k hk
              have hk0 : k ≠ p0 := fun h => by subst h; simp [mark2] at hk
              have hk1 : k ≠ p1 := fun h => by subst h; simp [mark2, show p1 ≠ p0 by intro h; have := congr_arg Fin.val h; simp [p0, p1] at this] at hk; exact hqt hk.symm
              have hk2 : k ≠ p2 := fun h => by
                subst h
                have h20' : p2 ≠ p0 := by intro h; have := congr_arg Fin.val h; simp [p0, p2] at this
                have h21' : p2 ≠ p1 := by intro h; have := congr_arg Fin.val h; simp [p1, p2] at this
                simp [mark2, h20', h21'] at hk
                exact hqt hk.symm
              simp only [mark2, hk0, hk1, hk2, ↓reduceIte] at hk
              refine ⟨?_, hk⟩
              have : k.val ≠ p := fun hv => hk0 (Fin.ext hv)
              have : k.val ≠ p + 1 := fun hv => hk1 (Fin.ext hv)
              have : k.val ≠ p + 2 := fun hv => hk2 (Fin.ext hv)
              omega
            rcases hnot_triple i hi with ⟨hiout, hi1⟩
            rcases hnot_triple j hj with ⟨hjout, hj1⟩
            rw [hout i hiout, hout j hjout]
            exact hcov i j q hij hi1 hj1
        · refine coveredCard_eq_of_equiv (Equiv.swap p0 p2) (fun i => ?_)
          by_cases hi0 : i = p0
          · subst hi0
            simp [mark2, hp02.symm, hp12.symm, ht0]
          · by_cases hi2 : i = p2
            · subst hi2
              simp [mark2, hmp2]
            · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi2]
              by_cases hi1 : i = p1
              · subst hi1
                simp [mark2, hp01.symm, ht1]
              · simp [mark2, hi0, hi1, hi2]
    | some s =>
        have hst : s ≠ t := fun h => hc_ne_t (h ▸ hmp2)
        let mark2 : Fin m → Option (Fin r) := fun i =>
          if i.val < p then mark1 i
          else if i = p0 then some s
          else if i = p1 then some t
          else if i = p2 then some t
          else swapColor t s (mark1 i)
        refine ⟨mark2, ?_, ?_⟩
        · intro i j q hij hi hj
          have hbef : ∀ k : Fin m, k.val < p → mark2 k = mark1 k := fun k hk => by
            simp [mark2, hk]
          have haft : ∀ k : Fin m, p + 2 < k.val → mark2 k = swapColor t s (mark1 k) := by
            intro k hk
            have hklt : ¬ k.val < p := by omega
            have hk0 : k ≠ p0 := fun h => by subst h; omega
            have hk1 : k ≠ p1 := fun h => by subst h; omega
            have hk2 : k ≠ p2 := fun h => by subst h; omega
            simp [mark2, hklt, hk0, hk1, hk2]
          have hm0 : mark2 p0 = some s := by simp [mark2, p0]
          have hm1 : mark2 p1 = some t := by
            have h1lt : ¬ p1.val < p := by simp [p1]
            simp [mark2, h1lt, hp01.symm]
          have hm2 : mark2 p2 = some t := by
            have h2lt : ¬ p2.val < p := by simp [p2]
            simp [mark2, h2lt, hp02.symm, hp12.symm]
          by_cases hqt : q = t
          · subst hqt
            have hi0 : i ≠ p0 := fun h => by subst h; rw [hm0] at hi; exact hst (𝒦               hi)
            have hj0 : j ≠ p0 := fun h => by subst h; rw [hm0] at hj; exact hst (𝒦               hj)
            have hlt_x : ∀ k : Fin m, k.val < p → mark2 k = some q → f2 k ≤ x := by
              intro k hk hmk
              rw [hbef k hk] at hmk
              rw [hout k (Or.inl hk), ← h10]
              exact hcov k p0 q hk hmk ht0
            have hgt_y : ∀ k : Fin m, p + 2 < k.val → mark2 k = some q → y ≤ f2 k ∧ mark1 k = some s := by
              intro k hk hmk
              rw [haft k hk, swapColor_eq_some_iff hst] at hmk
              rcases hmk with ⟨_, hms⟩ | ⟨heq, _⟩ | ⟨hne, _, _⟩
              · refine ⟨?_, hms⟩
                rw [hout k (Or.inr hk), ← h12]
                exact hcov p2 k s hk hmp2 hms
              · exact False.elim (hst heq.symm)
              · exact False.elim (hne rfl)
            by_cases hip : i.val < p
            · have hix := hlt_x i hip hi
              by_cases hjp : j.val < p
              · rw [hbef i hip] at hi
                rw [hbef j hjp] at hj
                rw [hout i (Or.inl hip), hout j (Or.inl hjp)]
                exact hcov i j q hij hi hj
              · by_cases hj1 : j = p1
                · subst hj1; rw [h21]; exact hix
                · by_cases hj2 : j = p2
                  · subst hj2; rw [h22]; omega
                  · have hjgt : p + 2 < j.val := by
                      have : j.val ≠ p := fun hv => hj0 (Fin.ext hv)
                      have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                      have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                      omega
                    have hjy := (hgt_y j hjgt hj).1
                    omega
            · by_cases hi1 : i = p1
              · subst hi1; rw [h21]
                by_cases hj2 : j = p2
                · subst hj2; rw [h22]; exact hxy
                · have hjgt : p + 2 < j.val := by
                    have : j.val > p + 1 := hij
                    have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                    omega
                  have hjy := (hgt_y j hjgt hj).1
                  omega
              · by_cases hi2 : i = p2
                · subst hi2; rw [h22]
                  have hjgt : p + 2 < j.val := hij
                  exact (hgt_y j hjgt hj).1
                · have higt : p + 2 < i.val := by
                    have : i.val ≠ p := fun hv => hi0 (Fin.ext hv)
                    have : i.val ≠ p + 1 := fun hv => hi1 (Fin.ext hv)
                    have : i.val ≠ p + 2 := fun hv => hi2 (Fin.ext hv)
                    omega
                  have hjgt : p + 2 < j.val := lt_trans higt hij
                  rw [hout i (Or.inr higt), hout j (Or.inr hjgt)]
                  exact hcov i j s hij (hgt_y i higt hi).2 (hgt_y j hjgt hj).2
          · by_cases hqs : q = s
            · subst hqs
              have hi1 : i ≠ p1 := fun h => by subst h; rw [hm1] at hi; exact hqt (𝒦               hi).symm
              have hi2 : i ≠ p2 := fun h => by subst h; rw [hm2] at hi; exact hqt (𝒦               hi).symm
              have hj1 : j ≠ p1 := fun h => by subst h; rw [hm1] at hj; exact hqt (𝒦               hj).symm
              have hj2 : j ≠ p2 := fun h => by subst h; rw [hm2] at hj; exact hqt (𝒦               hj).symm
              have hlt_y : ∀ k : Fin m, k.val < p → mark2 k = some q → f2 k ≤ y := by
                intro k hk hmk
                rw [hbef k hk] at hmk
                rw [hout k (Or.inl hk), ← h12]
                exact hcov k p2 q (by change k.val < p + 2; omega) hmk hmp2
              have hgt_z : ∀ k : Fin m, p + 2 < k.val → mark2 k = some q → z ≤ f2 k ∧ mark1 k = some t := by
                intro k hk hmk
                rw [haft k hk, swapColor_eq_some_iff hst] at hmk
                rcases hmk with ⟨heq, _⟩ | ⟨_, hmt⟩ | ⟨_, hne, _⟩
                · exact False.elim (hst heq)
                · refine ⟨?_, hmt⟩
                  rw [hout k (Or.inr hk), ← h11]
                  exact hcov p1 k t (by change p + 1 < k.val; omega) ht1 hmt
                · exact False.elim (hne rfl)
              by_cases hip : i.val < p
              · have hiy := hlt_y i hip hi
                by_cases hjp : j.val < p
                · rw [hbef i hip] at hi
                  rw [hbef j hjp] at hj
                  rw [hout i (Or.inl hip), hout j (Or.inl hjp)]
                  exact hcov i j q hij hi hj
                · by_cases hj0 : j = p0
                  · subst hj0; rw [h20]; omega
                  · have hjgt : p + 2 < j.val := by
                      have : j.val ≠ p := fun hv => hj0 (Fin.ext hv)
                      have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                      have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                      omega
                    have hjz := (hgt_z j hjgt hj).1
                    omega
              · by_cases hi0 : i = p0
                · subst hi0; rw [h20]
                  have hjgt : p + 2 < j.val := by
                    have : j.val > p := hij
                    have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                    have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                    omega
                  exact (hgt_z j hjgt hj).1
                · have higt : p + 2 < i.val := by
                    have : i.val ≠ p := fun hv => hi0 (Fin.ext hv)
                    have : i.val ≠ p + 1 := fun hv => hi1 (Fin.ext hv)
                    have : i.val ≠ p + 2 := fun hv => hi2 (Fin.ext hv)
                    omega
                  have hjgt : p + 2 < j.val := lt_trans higt hij
                  rw [hout i (Or.inr higt), hout j (Or.inr hjgt)]
                  exact hcov i j t hij (hgt_z i higt hi).2 (hgt_z j hjgt hj).2
            · have hother : ∀ k : Fin m, mark2 k = some q →
                  (k.val < p ∨ p + 2 < k.val) ∧ mark1 k = some q := by
                intro k hk
                by_cases hkp : k.val < p
                · rw [hbef k hkp] at hk
                  exact ⟨Or.inl hkp, hk⟩
                · have hk0 : k ≠ p0 := fun h => by subst h; rw [hm0] at hk; exact hqs (𝒦               hk).symm
                  have hk1 : k ≠ p1 := fun h => by subst h; rw [hm1] at hk; exact hqt (𝒦               hk).symm
                  have hk2 : k ≠ p2 := fun h => by subst h; rw [hm2] at hk; exact hqt (𝒦               hk).symm
                  have hkgt : p + 2 < k.val := by
                    have : k.val ≠ p := fun hv => hk0 (Fin.ext hv)
                    have : k.val ≠ p + 1 := fun hv => hk1 (Fin.ext hv)
                    have : k.val ≠ p + 2 := fun hv => hk2 (Fin.ext hv)
                    omega
                  rw [haft k hkgt, swapColor_eq_some_iff hst] at hk
                  rcases hk with ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, _, hmq⟩
                  · exact False.elim (hqt heq)
                  · exact False.elim (hqs heq)
                  · exact ⟨Or.inr hkgt, hmq⟩
              rcases hother i hi with ⟨hiout, hi1⟩
              rcases hother j hj with ⟨hjout, hj1⟩
              rw [hout i hiout, hout j hjout]
              exact hcov i j q hij hi1 hj1
        · refine coveredCard_eq_of_equiv (Equiv.refl (Fin m)) (fun i => ?_)
          simp only [Equiv.refl_apply]
          by_cases hip : i.val < p
          · simp [mark2, hip]
          · by_cases hi0 : i = p0
            · subst hi0; simp [mark2, p0, ht0]
            · by_cases hi1 : i = p1
              · subst hi1; simp [mark2, hip, hp01.symm, ht1]
              · by_cases hi2 : i = p2
                · subst hi2; simp [mark2, hip, hp02.symm, hp12.symm, hmp2]
                · simp [mark2, hip, hi0, hi1, hi2, swapColor_isSome]
  · refine coverLift_swap_adj (pos := p) (by omega) ?_ ?_ ?_ hcov (fun t h => hsame ⟨t, h⟩)
    · rw [h20, h11]
    · rw [h21, h10]
    · intro i hi0 hi1
      by_cases hi2 : i = p2
      · subst hi2; rw [h22, h12]
      · have : i.val ≠ p + 2 := fun hv => hi2 (Fin.ext hv)
        exact hout i (by omega)

private lemma coverLift_k1_bwd {m r : ℕ} {f1 f2 : Fin m → ℕ}
    {p x y z : ℕ} (hp : p + 2 < m) (hxy : x ≤ y) (hyz : y < z)
    (h10 : f1 ⟨p, by omega⟩ = z) (h11 : f1 ⟨p + 1, by omega⟩ = x)
    (h12 : f1 ⟨p + 2, hp⟩ = y)
    (h20 : f2 ⟨p, by omega⟩ = x) (h21 : f2 ⟨p + 1, by omega⟩ = z)
    (h22 : f2 ⟨p + 2, hp⟩ = y)
    (hout : ∀ i : Fin m, i.val < p ∨ p + 2 < i.val → f2 i = f1 i)
    {mark1 : Fin m → Option (Fin r)} (hcov : IsVecCover f1 r mark1) :
    ∃ mark2 : Fin m → Option (Fin r),
      IsVecCover f2 r mark2 ∧ coveredCard mark2 = coveredCard mark1 := by
  refine coverLift_swap_adj (pos := p) (by omega) ?_ ?_ ?_ hcov ?_
  · rw [h20, h11]
  · rw [h21, h10]
  · intro i hi0 hi1
    by_cases hi2 : i = ⟨p + 2, hp⟩
    · subst hi2; rw [h22, h12]
    · have : i.val ≠ p + 2 := fun hv => hi2 (Fin.ext hv)
      exact hout i (by omega)
  · intro t ⟨h0, h1⟩
    have hle := hcov ⟨p, by omega⟩ ⟨p + 1, by omega⟩ t (by change p < p + 1; omega) h0 h1
    rw [h10, h11] at hle
    omega

private lemma coverLift_k2_fwd {m r : ℕ} {f1 f2 : Fin m → ℕ}
    {p x y z : ℕ} (hp : p + 2 < m) (hxy : x < y) (hyz : y ≤ z)
    (h10 : f1 ⟨p, by omega⟩ = y) (h11 : f1 ⟨p + 1, by omega⟩ = x)
    (h12 : f1 ⟨p + 2, hp⟩ = z)
    (h20 : f2 ⟨p, by omega⟩ = y) (h21 : f2 ⟨p + 1, by omega⟩ = z)
    (h22 : f2 ⟨p + 2, hp⟩ = x)
    (hout : ∀ i : Fin m, i.val < p ∨ p + 2 < i.val → f2 i = f1 i)
    {mark1 : Fin m → Option (Fin r)} (hcov : IsVecCover f1 r mark1) :
    ∃ mark2 : Fin m → Option (Fin r),
      IsVecCover f2 r mark2 ∧ coveredCard mark2 = coveredCard mark1 := by
  let p0 : Fin m := ⟨p, by omega⟩
  let p1 : Fin m := ⟨p + 1, by omega⟩
  let p2 : Fin m := ⟨p + 2, hp⟩
  have hp0v : p0.val = p := rfl
  have hp1v : p1.val = p + 1 := rfl
  have hp2v : p2.val = p + 2 := rfl
  have hp01 : p0 ≠ p1 := fun h => by have := congr_arg Fin.val h; omega
  have hp02 : p0 ≠ p2 := fun h => by have := congr_arg Fin.val h; omega
  have hp12 : p1 ≠ p2 := fun h => by have := congr_arg Fin.val h; omega
  by_cases hsame : ∃ t : Fin r, mark1 p1 = some t ∧ mark1 p2 = some t
  · rcases hsame with ⟨t, ht1, ht2⟩
    have ha_ne_t : mark1 p0 ≠ some t := by
      intro ht0
      have hle := hcov p0 p1 t (by change p < p + 1; omega) ht0 ht1
      rw [h10, h11] at hle
      omega
    cases hmp0 : mark1 p0 with
    | none =>
        let mark2 : Fin m → Option (Fin r) := fun i =>
          if i = p0 then some t
          else if i = p1 then some t
          else if i = p2 then none
          else mark1 i
        refine ⟨mark2, ?_, ?_⟩
        · intro i j q hij hi hj
          by_cases hqt : q = t
          · subst hqt
            have hbnd_lt : ∀ k : Fin m, k.val < p → mark2 k = some q → f2 k ≤ x := by
              intro k hkp hk
              have hk0 : k ≠ p0 := fun h => by subst h; omega
              have hk1 : k ≠ p1 := fun h => by subst h; omega
              have hk2 : k ≠ p2 := fun h => by subst h; omega
              simp only [mark2, hk0, hk1, hk2, ↓reduceIte] at hk
              rw [hout k (Or.inl hkp), ← h11]
              exact hcov k p1 q (by change k.val < p + 1; omega) hk ht1
            have hbnd_gt : ∀ k : Fin m, p + 2 < k.val → mark2 k = some q → z ≤ f2 k := by
              intro k hkp hk
              have hk0 : k ≠ p0 := fun h => by subst h; omega
              have hk1 : k ≠ p1 := fun h => by subst h; omega
              have hk2 : k ≠ p2 := fun h => by subst h; omega
              simp only [mark2, hk0, hk1, hk2, ↓reduceIte] at hk
              rw [hout k (Or.inr hkp), ← h12]
              exact hcov p2 k q hkp ht2 hk
            have hi2 : i ≠ p2 := by
              intro h; subst h; simp [mark2, hp02.symm, hp12.symm] at hi
            have hj2 : j ≠ p2 := by
              intro h; subst h; simp [mark2, hp02.symm, hp12.symm] at hj
            by_cases hip : i.val < p
            · have hix := hbnd_lt i hip hi
              by_cases hjp : j.val < p
              · have hj0 : j ≠ p0 := fun h => by subst h; omega
                have hj1 : j ≠ p1 := fun h => by subst h; omega
                have hi0 : i ≠ p0 := fun h => by subst h; omega
                have hi1 : i ≠ p1 := fun h => by subst h; omega
                simp only [mark2, hi0, hi1, hi2, hj0, hj1, hj2, ↓reduceIte] at hi hj
                rw [hout i (Or.inl hip), hout j (Or.inl hjp)]
                exact hcov i j q hij hi hj
              · by_cases hj0 : j = p0
                · subst hj0; rw [h20]; omega
                · by_cases hj1 : j = p1
                  · subst hj1; rw [h21]; omega
                  · have hjgt : p + 2 < j.val := by
                      have : j.val ≠ p := fun hv => hj0 (Fin.ext hv)
                      have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                      have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                      omega
                    have hjz := hbnd_gt j hjgt hj
                    omega
            · by_cases hi0 : i = p0
              · subst hi0; rw [h20]
                by_cases hj1 : j = p1
                · subst hj1; rw [h21]; exact hyz
                · have hjgt : p + 2 < j.val := by
                    have : j.val > p := hij
                    have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                    have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                    omega
                  have hjz := hbnd_gt j hjgt hj
                  omega
              · by_cases hi1 : i = p1
                · subst hi1; rw [h21]
                  have hjgt : p + 2 < j.val := by
                    have : j.val > p + 1 := hij
                    have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                    omega
                  exact hbnd_gt j hjgt hj
                · have higt : p + 2 < i.val := by
                    have : i.val ≠ p := fun hv => hi0 (Fin.ext hv)
                    have : i.val ≠ p + 1 := fun hv => hi1 (Fin.ext hv)
                    have : i.val ≠ p + 2 := fun hv => hi2 (Fin.ext hv)
                    omega
                  have hjgt : p + 2 < j.val := lt_trans higt hij
                  have hj0 : j ≠ p0 := fun h => by subst h; omega
                  have hj1 : j ≠ p1 := fun h => by subst h; omega
                  simp only [mark2, hi0, hi1, hi2, hj0, hj1, hj2, ↓reduceIte] at hi hj
                  rw [hout i (Or.inr higt), hout j (Or.inr hjgt)]
                  exact hcov i j q hij hi hj
          · have hnot_triple : ∀ k : Fin m, mark2 k = some q →
                (k.val < p ∨ p + 2 < k.val) ∧ mark1 k = some q := by
              intro k hk
              have hk0 : k ≠ p0 := fun h => by subst h; simp [mark2] at hk; exact hqt hk.symm
              have hk1 : k ≠ p1 := fun h => by subst h; simp [mark2, hp01.symm] at hk; exact hqt hk.symm
              have hk2 : k ≠ p2 := fun h => by subst h; simp [mark2, hp02.symm, hp12.symm] at hk
              simp only [mark2, hk0, hk1, hk2, ↓reduceIte] at hk
              refine ⟨?_, hk⟩
              have : k.val ≠ p := fun hv => hk0 (Fin.ext hv)
              have : k.val ≠ p + 1 := fun hv => hk1 (Fin.ext hv)
              have : k.val ≠ p + 2 := fun hv => hk2 (Fin.ext hv)
              omega
            rcases hnot_triple i hi with ⟨hiout, hi1⟩
            rcases hnot_triple j hj with ⟨hjout, hj1⟩
            rw [hout i hiout, hout j hjout]
            exact hcov i j q hij hi1 hj1
        · refine coveredCard_eq_of_equiv (Equiv.swap p0 p2) (fun i => ?_)
          by_cases hi0 : i = p0
          · subst hi0; simp [mark2, hp02.symm, hp12.symm, hmp0]
          · by_cases hi2 : i = p2
            · subst hi2; simp [mark2, ht2]
            · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi2]
              by_cases hi1 : i = p1
              · subst hi1; simp [mark2, hp01.symm, ht1]
              · simp [mark2, hi0, hi1, hi2]
    | some s =>
        have hst : s ≠ t := fun h => ha_ne_t (h ▸ hmp0)
        let mark2 : Fin m → Option (Fin r) := fun i =>
          if i.val < p then swapColor t s (mark1 i)
          else if i = p0 then some t
          else if i = p1 then some t
          else if i = p2 then some s
          else mark1 i
        refine ⟨mark2, ?_, ?_⟩
        · intro i j q hij hi hj
          have hbef : ∀ k : Fin m, k.val < p → mark2 k = swapColor t s (mark1 k) := fun k hk => by
            simp [mark2, hk]
          have haft : ∀ k : Fin m, p + 2 < k.val → mark2 k = mark1 k := by
            intro k hk
            have hklt : ¬ k.val < p := by omega
            have hk0 : k ≠ p0 := fun h => by subst h; omega
            have hk1 : k ≠ p1 := fun h => by subst h; omega
            have hk2 : k ≠ p2 := fun h => by subst h; omega
            simp [mark2, hklt, hk0, hk1, hk2]
          have hm0 : mark2 p0 = some t := by simp [mark2, p0]
          have hm1 : mark2 p1 = some t := by
            have h1lt : ¬ p1.val < p := by simp [p1]
            simp [mark2, h1lt, hp01.symm]
          have hm2 : mark2 p2 = some s := by
            have h2lt : ¬ p2.val < p := by simp [p2]
            simp [mark2, h2lt, hp02.symm, hp12.symm]
          by_cases hqt : q = t
          · subst hqt
            have hi2 : i ≠ p2 := fun h => by subst h; rw [hm2] at hi; exact hst (𝒦               hi)
            have hj2 : j ≠ p2 := fun h => by subst h; rw [hm2] at hj; exact hst (𝒦               hj)
            have hlt_y : ∀ k : Fin m, k.val < p → mark2 k = some q → f2 k ≤ y ∧ mark1 k = some s := by
              intro k hk hmk
              rw [hbef k hk, swapColor_eq_some_iff hst] at hmk
              rcases hmk with ⟨_, hms⟩ | ⟨heq, _⟩ | ⟨hne, _, _⟩
              · refine ⟨?_, hms⟩
                rw [hout k (Or.inl hk), ← h10]
                exact hcov k p0 s hk hms hmp0
              · exact False.elim (hst heq.symm)
              · exact False.elim (hne rfl)
            have hgt_z : ∀ k : Fin m, p + 2 < k.val → mark2 k = some q → z ≤ f2 k := by
              intro k hk hmk
              rw [haft k hk] at hmk
              rw [hout k (Or.inr hk), ← h12]
              exact hcov p2 k q hk ht2 hmk
            by_cases hip : i.val < p
            · have hiy := hlt_y i hip hi
              by_cases hjp : j.val < p
              · have hjy := hlt_y j hjp hj
                rw [hout i (Or.inl hip), hout j (Or.inl hjp)]
                exact hcov i j s hij hiy.2 hjy.2
              · by_cases hj0 : j = p0
                · subst hj0; rw [h20]; exact hiy.1
                · by_cases hj1 : j = p1
                  · subst hj1; rw [h21]; omega
                  · have hjgt : p + 2 < j.val := by
                      have : j.val ≠ p := fun hv => hj0 (Fin.ext hv)
                      have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                      have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                      omega
                    have hjz := hgt_z j hjgt hj
                    omega
            · by_cases hi0 : i = p0
              · subst hi0; rw [h20]
                by_cases hj1 : j = p1
                · subst hj1; rw [h21]; exact hyz
                · have hjgt : p + 2 < j.val := by
                    have : j.val > p := hij
                    have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                    have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                    omega
                  have hjz := hgt_z j hjgt hj
                  omega
              · by_cases hi1 : i = p1
                · subst hi1; rw [h21]
                  have hjgt : p + 2 < j.val := by
                    have : j.val > p + 1 := hij
                    have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                    omega
                  exact hgt_z j hjgt hj
                · have higt : p + 2 < i.val := by
                    have : i.val ≠ p := fun hv => hi0 (Fin.ext hv)
                    have : i.val ≠ p + 1 := fun hv => hi1 (Fin.ext hv)
                    have : i.val ≠ p + 2 := fun hv => hi2 (Fin.ext hv)
                    omega
                  have hjgt : p + 2 < j.val := lt_trans higt hij
                  rw [haft i higt] at hi
                  rw [haft j hjgt] at hj
                  rw [hout i (Or.inr higt), hout j (Or.inr hjgt)]
                  exact hcov i j q hij hi hj
          · by_cases hqs : q = s
            · subst hqs
              have hi0 : i ≠ p0 := fun h => by subst h; rw [hm0] at hi; exact hqt (𝒦               hi).symm
              have hi1 : i ≠ p1 := fun h => by subst h; rw [hm1] at hi; exact hqt (𝒦               hi).symm
              have hj0 : j ≠ p0 := fun h => by subst h; rw [hm0] at hj; exact hqt (𝒦               hj).symm
              have hj1 : j ≠ p1 := fun h => by subst h; rw [hm1] at hj; exact hqt (𝒦               hj).symm
              have hlt_x : ∀ k : Fin m, k.val < p → mark2 k = some q → f2 k ≤ x ∧ mark1 k = some t := by
                intro k hk hmk
                rw [hbef k hk, swapColor_eq_some_iff hst] at hmk
                rcases hmk with ⟨heq, _⟩ | ⟨_, hmt⟩ | ⟨_, hne, _⟩
                · exact False.elim (hst heq)
                · refine ⟨?_, hmt⟩
                  rw [hout k (Or.inl hk), ← h11]
                  exact hcov k p1 t (by change k.val < p + 1; omega) hmt ht1
                · exact False.elim (hne rfl)
              have hgt_y : ∀ k : Fin m, p + 2 < k.val → mark2 k = some q → y ≤ f2 k := by
                intro k hk hmk
                rw [haft k hk] at hmk
                rw [hout k (Or.inr hk), ← h10]
                exact hcov p0 k q (by change p < k.val; omega) hmp0 hmk
              by_cases hip : i.val < p
              · have hix := hlt_x i hip hi
                by_cases hjp : j.val < p
                · have hjx := hlt_x j hjp hj
                  rw [hout i (Or.inl hip), hout j (Or.inl hjp)]
                  exact hcov i j t hij hix.2 hjx.2
                · by_cases hj2 : j = p2
                  · subst hj2; rw [h22]; exact hix.1
                  · have hjgt : p + 2 < j.val := by
                      have : j.val ≠ p := fun hv => hj0 (Fin.ext hv)
                      have : j.val ≠ p + 1 := fun hv => hj1 (Fin.ext hv)
                      have : j.val ≠ p + 2 := fun hv => hj2 (Fin.ext hv)
                      omega
                    have hjy := hgt_y j hjgt hj
                    omega
              · by_cases hi2 : i = p2
                · subst hi2; rw [h22]
                  have hjgt : p + 2 < j.val := hij
                  have hjy := hgt_y j hjgt hj
                  omega
                · have higt : p + 2 < i.val := by
                    have : i.val ≠ p := fun hv => hi0 (Fin.ext hv)
                    have : i.val ≠ p + 1 := fun hv => hi1 (Fin.ext hv)
                    have : i.val ≠ p + 2 := fun hv => hi2 (Fin.ext hv)
                    omega
                  have hjgt : p + 2 < j.val := lt_trans higt hij
                  rw [haft i higt] at hi
                  rw [haft j hjgt] at hj
                  rw [hout i (Or.inr higt), hout j (Or.inr hjgt)]
                  exact hcov i j q hij hi hj
            · have hother : ∀ k : Fin m, mark2 k = some q →
                  (k.val < p ∨ p + 2 < k.val) ∧ mark1 k = some q := by
                intro k hk
                by_cases hkp : k.val < p
                · rw [hbef k hkp, swapColor_eq_some_iff hst] at hk
                  rcases hk with ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, _, hmq⟩
                  · exact False.elim (hqt heq)
                  · exact False.elim (hqs heq)
                  · exact ⟨Or.inl hkp, hmq⟩
                · have hk0 : k ≠ p0 := fun h => by subst h; rw [hm0] at hk; exact hqt (𝒦               hk).symm
                  have hk1 : k ≠ p1 := fun h => by subst h; rw [hm1] at hk; exact hqt (𝒦               hk).symm
                  have hk2 : k ≠ p2 := fun h => by subst h; rw [hm2] at hk; exact hqs (𝒦               hk).symm
                  have hkgt : p + 2 < k.val := by
                    have : k.val ≠ p := fun hv => hk0 (Fin.ext hv)
                    have : k.val ≠ p + 1 := fun hv => hk1 (Fin.ext hv)
                    have : k.val ≠ p + 2 := fun hv => hk2 (Fin.ext hv)
                    omega
                  rw [haft k hkgt] at hk
                  exact ⟨Or.inr hkgt, hk⟩
              rcases hother i hi with ⟨hiout, hi1⟩
              rcases hother j hj with ⟨hjout, hj1⟩
              rw [hout i hiout, hout j hjout]
              exact hcov i j q hij hi1 hj1
        · refine coveredCard_eq_of_equiv (Equiv.refl (Fin m)) (fun i => ?_)
          simp only [Equiv.refl_apply]
          by_cases hip : i.val < p
          · simp [mark2, hip, swapColor_isSome]
          · by_cases hi0 : i = p0
            · subst hi0; simp [mark2, p0, hmp0]
            · by_cases hi1 : i = p1
              · subst hi1; simp [mark2, hip, hp01.symm, ht1]
              · by_cases hi2 : i = p2
                · subst hi2; simp [mark2, hip, hp02.symm, hp12.symm, ht2]
                · simp [mark2, hip, hi0, hi1, hi2]
  · refine coverLift_swap_adj (pos := p + 1) hp ?_ ?_ ?_ hcov (fun t h => hsame ⟨t, h⟩)
    · rw [h21, h12]
    · rw [h22, h11]
    · intro i hi1 hi2
      by_cases hi0 : i = p0
      · subst hi0; rw [h20, h10]
      · have : i.val ≠ p := fun hv => hi0 (Fin.ext hv)
        exact hout i (by omega)

private lemma coverLift_k2_bwd {m r : ℕ} {f1 f2 : Fin m → ℕ}
    {p x y z : ℕ} (hp : p + 2 < m) (hxy : x < y) (hyz : y ≤ z)
    (h10 : f1 ⟨p, by omega⟩ = y) (h11 : f1 ⟨p + 1, by omega⟩ = z)
    (h12 : f1 ⟨p + 2, hp⟩ = x)
    (h20 : f2 ⟨p, by omega⟩ = y) (h21 : f2 ⟨p + 1, by omega⟩ = x)
    (h22 : f2 ⟨p + 2, hp⟩ = z)
    (hout : ∀ i : Fin m, i.val < p ∨ p + 2 < i.val → f2 i = f1 i)
    {mark1 : Fin m → Option (Fin r)} (hcov : IsVecCover f1 r mark1) :
    ∃ mark2 : Fin m → Option (Fin r),
      IsVecCover f2 r mark2 ∧ coveredCard mark2 = coveredCard mark1 := by
  refine coverLift_swap_adj (pos := p + 1) hp ?_ ?_ ?_ hcov ?_
  · rw [h21, h12]
  · rw [h22, h11]
  · intro i hi1 hi2
    by_cases hi0 : i = ⟨p, by omega⟩
    · subst hi0; rw [h20, h10]
    · have : i.val ≠ p := fun hv => hi0 (Fin.ext hv)
      exact hout i (by omega)
  · intro t ⟨h1, h2⟩
    have hle := hcov ⟨p + 1, by omega⟩ ⟨p + 2, hp⟩ t (by change p + 1 < p + 2; omega) h1 h2
    rw [h11, h12] at hle
    omega

private lemma sameCovers_of_vecLift {L1 L2 : List ℕ} (hlen : L1.length = L2.length)
    (hfwd : ∀ (r : ℕ) (mark1 : Fin L1.length → Option (Fin r)),
      IsVecCover (listVec L1) r mark1 →
      ∃ mark2 : Fin L1.length → Option (Fin r),
        IsVecCover (fun i => L2[i.val]'(hlen ▸ i.isLt)) r mark2 ∧
        coveredCard mark2 = coveredCard mark1)
    (hbwd : ∀ (r : ℕ) (mark1 : Fin L2.length → Option (Fin r)),
      IsVecCover (listVec L2) r mark1 →
      ∃ mark2 : Fin L2.length → Option (Fin r),
        IsVecCover (fun i => L1[i.val]'(hlen.symm ▸ i.isLt)) r mark2 ∧
        coveredCard mark2 = coveredCard mark1) :
    SameCovers L1 L2 := by
  intro r k
  constructor
  · rintro ⟨mark1, hmark1, hcard⟩
    rcases hfwd r mark1 hmark1 with ⟨mark2, hmark2, hcard2⟩
    refine ⟨fun i => mark2 (i.cast hlen.symm), ?_, ?_⟩
    · intro i j t hij hi hj
      exact hmark2 (i.cast hlen.symm) (j.cast hlen.symm) t hij hi hj
    · rw [coveredCard_eq_of_cast hlen mark2, hcard2, hcard]
  · rintro ⟨mark1, hmark1, hcard⟩
    rcases hbwd r mark1 hmark1 with ⟨mark2, hmark2, hcard2⟩
    refine ⟨fun i => mark2 (i.cast hlen), ?_, ?_⟩
    · intro i j t hij hi hj
      exact hmark2 (i.cast hlen) (j.cast hlen) t hij hi hj
    · rw [coveredCard_eq_of_cast hlen.symm mark2, hcard2, hcard]

private lemma sameCovers_of_knuthEquiv {L1 L2 : List ℕ} (h : KnuthEquiv L1 L2) :
    SameCovers L1 L2 := by
  induction h with
  | refl _ =>
      intro r k; exact Iff.rfl
  | symm _ ih =>
      intro r k; exact (ih r k).symm
  | trans _ _ ih1 ih2 =>
      intro r k; exact (ih1 r k).trans (ih2 r k)
  | @k1 u v x y z hxy hyz =>
      have hlen : (u ++ [x, z, y] ++ v).length = (u ++ [z, x, y] ++ v).length := by simp
      refine sameCovers_of_vecLift hlen ?_ ?_
      · intro r mark1 hmark1
        exact coverLift_k1_fwd (p := u.length) (by simp) hxy hyz
          (getElem_triple_0 u v x z y) (getElem_triple_1 u v x z y) (getElem_triple_2 u v x z y)
          (getElem_triple_0 u v z x y) (getElem_triple_1 u v z x y) (getElem_triple_2 u v z x y)
          (fun i hi => getElem_triple_eq_outside u v z x y x z y _ _ hi) hmark1
      · intro r mark1 hmark1
        exact coverLift_k1_bwd (p := u.length) (by simp) hxy hyz
          (getElem_triple_0 u v z x y) (getElem_triple_1 u v z x y) (getElem_triple_2 u v z x y)
          (getElem_triple_0 u v x z y) (getElem_triple_1 u v x z y) (getElem_triple_2 u v x z y)
          (fun i hi => getElem_triple_eq_outside u v x z y z x y _ _ hi) hmark1
  | @k2 u v x y z hxy hyz =>
      have hlen : (u ++ [y, x, z] ++ v).length = (u ++ [y, z, x] ++ v).length := by simp
      refine sameCovers_of_vecLift hlen ?_ ?_
      · intro r mark1 hmark1
        exact coverLift_k2_fwd (p := u.length) (by simp) hxy hyz
          (getElem_triple_0 u v y x z) (getElem_triple_1 u v y x z) (getElem_triple_2 u v y x z)
          (getElem_triple_0 u v y z x) (getElem_triple_1 u v y z x) (getElem_triple_2 u v y z x)
          (fun i hi => getElem_triple_eq_outside u v y z x y x z _ _ hi) hmark1
      · intro r mark1 hmark1
        exact coverLift_k2_bwd (p := u.length) (by simp) hxy hyz
          (getElem_triple_0 u v y z x) (getElem_triple_1 u v y z x) (getElem_triple_2 u v y z x)
          (getElem_triple_0 u v y x z) (getElem_triple_1 u v y x z) (getElem_triple_2 u v y x z)
          (fun i hi => getElem_triple_eq_outside u v y x z y z x _ _ hi) hmark1

/-! ### Section 3: Schensted row insertion, `IsSSYT`, and Knuth equivalence -/

private def bumpRow : List ℕ → ℕ → List ℕ × Option ℕ
  | [], x => ([x], none)
  | a :: rest, x =>
      if x < a then
        (x :: rest, some a)
      else
        let res := bumpRow rest x
        (a :: res.1, res.2)

private lemma bumpRow_none_spec :
    ∀ (r : List ℕ) (x : ℕ) (r' : List ℕ),
      bumpRow r x = (r', none) → r' = r ++ [x] ∧ ∀ a ∈ r, a ≤ x
  | [], x, r', h => by
      simp [bumpRow] at h
      exact ⟨h.symm, by simp⟩
  | a :: rest, x, r', h => by
      unfold bumpRow at h
      split_ifs at h with hlt
      · simp at h
      · have h1 : (bumpRow rest x).2 = none := by
          have := congr_arg Prod.snd h
          exact this
        have heq : bumpRow rest x = ((bumpRow rest x).1, none) := Prod.ext rfl h1
        rcases bumpRow_none_spec rest x (bumpRow rest x).1 heq with ⟨hr', hall⟩
        have hr'_eq : a :: (bumpRow rest x).1 = r' := congr_arg Prod.fst h
        refine ⟨?_, ?_⟩
        · rw [← hr'_eq, hr']
          rfl
        · intro b hb
          rcases 𝒽.mp             hb with rfl | hb'
          · omega
          · exact hall b hb'

private lemma bumpRow_some_spec :
    ∀ (r : List ℕ) (x : ℕ) (r' : List ℕ) (y : ℕ),
      bumpRow r x = (r', some y) →
      ∃ (hlen : r'.length = r.length), x < y ∧
      ∃ j0 : ℕ, ∃ hj0 : j0 < r.length,
        r[j0]'hj0 = y ∧
        r'[j0]'(hlen ▸ hj0) = x ∧
        (∀ j (hj : j < j0), r[j]'(lt_trans hj hj0) ≤ x) ∧
        (∀ j (hj : j < r.length), j ≠ j0 → r'[j]'(hlen ▸ hj) = r[j]'hj)
  | [], x, r', y, h => by simp [bumpRow] at h
  | a :: rest, x, r', y, h => by
      unfold bumpRow at h
      split_ifs at h with hlt
      · rcases Prod.mk.inj h with ⟨hr', hy⟩
        subst hr'
        have hay : a = y := 𝒦               hy
        subst hay
        refine ⟨by simp, hlt, 0, by simp, rfl, rfl, fun j hj => by omega, ?_⟩
        intro j hj hne
        cases j with
        | zero => exact False.elim (hne rfl)
        | succ m => rfl
      · rcases Prod.mk.inj h with ⟨hr', hy⟩
        have hrec : bumpRow rest x = ((bumpRow rest x).1, some y) := Prod.ext rfl hy
        rcases bumpRow_some_spec rest x (bumpRow rest x).1 y hrec with
          ⟨hlen, hxy, j0, hj0, hget_r, hget_r', hlt_j0, hne_j0⟩
        subst hr'
        refine ⟨by simp [hlen], hxy, j0 + 1, by simp; omega, hget_r, hget_r', ?_, ?_⟩
        · intro j hj
          cases j with
          | zero => simp; omega
          | succ m => exact hlt_j0 m (by omega)
        · intro j hj hne
          cases j with
          | zero => rfl
          | succ m => exact hne_j0 m (by simp at hj; omega) (by omega)

private lemma bumpRow_pairwise {r : List ℕ} (hr : r.Pairwise (· ≤ ·)) (x : ℕ) :
    (bumpRow r x).1.Pairwise (· ≤ ·) := by
  induction r with
  | nil => simp [bumpRow]
  | cons a rest ih =>
      rcases 𝒵.mp                  hr with ⟨ha, hrest⟩
      unfold bumpRow
      split_ifs with hlt
      · exact 𝒵.mpr                  ⟨fun b hb => le_trans (le_of_lt hlt) (ha b hb), hrest⟩
      · refine 𝒵.mpr                  ⟨?_, ih hrest⟩
        intro b hb
        cases hres : bumpRow rest x with
        | mk r' ob =>
            rw [hres] at hb
            cases ob with
            | none =>
                rcases bumpRow_none_spec rest x r' hres with ⟨rfl, _⟩
                rcases 𝓫.mp               hb with hb1 | hb2
                · exact ha b hb1
                · simp at hb2; subst hb2; omega
            | some y =>
                rcases bumpRow_some_spec rest x r' y hres with
                  ⟨hlen, _, j0, hj0, _, hget_r', _, hne_j0⟩
                dsimp only at hb
                rcases 𝒴.mp                    hb with ⟨j, hj, rfl⟩
                by_cases hjj0 : j = j0
                · subst hjj0; rw [hget_r']; omega
                · rw [hne_j0 j (by omega) hjj0]
                  exact ha _ (𝒰                _)

private lemma pairwise_le_getElem {r : List ℕ} (hr : r.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < r.length) :
    r[i]'(lt_of_le_of_lt hij hj) ≤ r[j]'hj := by
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact 𝓍.mp                         hr i j (lt_trans hlt hj) hj hlt
  · exact le_rfl

private lemma slide_left_lt :
    ∀ (a x : ℕ) (rest : List ℕ), (a :: rest).Pairwise (· ≤ ·) → x < a →
      KnuthEquiv (a :: rest ++ [x]) (a :: x :: rest)
  | a, x, [], _, _ => KnuthEquiv.refl [a, x]
  | a, x, b :: t, hp, hxa => by
      rcases 𝒵.mp                  hp with ⟨ha, hbt⟩
      have hab : a ≤ b := ha b (by simp)
      have hxb : x < b := lt_of_lt_of_le hxa hab
      have hih : KnuthEquiv (b :: t ++ [x]) (b :: x :: t) := slide_left_lt b x t hbt hxb
      have h1 : KnuthEquiv (a :: (b :: t ++ [x])) (a :: b :: x :: t) :=
        knuthEquiv_append_left [a] hih
      have h2 : KnuthEquiv (a :: b :: x :: t) (a :: x :: b :: t) :=
        KnuthEquiv.symm (KnuthEquiv.k2 [] t hxa hab)
      exact KnuthEquiv.trans h1 h2

private lemma bumpRow_some_head :
    ∀ (r : List ℕ) (x : ℕ) (r' : List ℕ) (y : ℕ),
      bumpRow r x = (r', some y) →
      ∃ c t, r' = c :: t ∧ c ≤ x ∧ (c = x ∨ c ∈ r)
  | [], _, _, _, h => by simp [bumpRow] at h
  | a :: rest, x, r', y, h => by
      unfold bumpRow at h
      split_ifs at h with hlt
      · rcases Prod.mk.inj h with ⟨hr', _⟩
        subst hr'
        exact ⟨x, rest, rfl, le_rfl, Or.inl rfl⟩
      · rcases Prod.mk.inj h with ⟨hr', _⟩
        subst hr'
        exact ⟨a, (bumpRow rest x).1, rfl, by omega, Or.inr (by simp)⟩

private lemma bumpRow_knuth :
    ∀ (r : List ℕ) (x : ℕ) (r' : List ℕ) (y : ℕ),
      r.Pairwise (· ≤ ·) → bumpRow r x = (r', some y) →
      KnuthEquiv (r ++ [x]) (y :: r')
  | [], _, _, _, _, h => by simp [bumpRow] at h
  | a :: rest, x, r', y, hp, h => by
      unfold bumpRow at h
      split_ifs at h with hlt
      · rcases Prod.mk.inj h with ⟨hr', hy⟩
        subst hr'
        have hay : a = y := 𝒦               hy
        subst hay
        exact slide_left_lt a x rest hp hlt
      · rcases Prod.mk.inj h with ⟨hr', hy⟩
        subst hr'
        rcases 𝒵.mp                  hp with ⟨ha, hrest⟩
        have hrec : bumpRow rest x = ((bumpRow rest x).1, some y) := Prod.ext rfl hy
        have hih := bumpRow_knuth rest x (bumpRow rest x).1 y hrest hrec
        have h1 : KnuthEquiv (a :: rest ++ [x]) (a :: y :: (bumpRow rest x).1) :=
          knuthEquiv_append_left [a] hih
        rcases bumpRow_some_head rest x (bumpRow rest x).1 y hrec with ⟨c, t, ht, hcx, hc_cases⟩
        rcases bumpRow_some_spec rest x (bumpRow rest x).1 y hrec with ⟨_, hxy, _⟩
        have hac : a ≤ c := by
          rcases hc_cases with rfl | hcmem
          · omega
          · exact ha c hcmem
        have hcy : c < y := lt_of_le_of_lt hcx hxy
        rw [ht] at h1 ⊢
        have h2 : KnuthEquiv (a :: y :: c :: t) (y :: a :: c :: t) :=
          KnuthEquiv.k1 [] t hac hcy
        exact KnuthEquiv.trans h1 h2

private def insertT : List (List ℕ) → ℕ → List (List ℕ)
  | [], x => [[x]]
  | r :: rest, x =>
      match bumpRow r x with
      | (r', none) => r' :: rest
      | (r', some y) => r' :: insertT rest y

private structure IsSSYT (T : List (List ℕ)) : Prop where
  nonempty : ∀ r ∈ T, r ≠ []
  rows_sorted : ∀ r ∈ T, r.Pairwise (· ≤ ·)
  lens_anti : ∀ i (hi : i + 1 < T.length), T[i + 1].length ≤ T[i].length
  cols_strict : ∀ i (hi : i + 1 < T.length) (j : ℕ) (hj1 : j < T[i].length)
    (hj2 : j < T[i + 1].length), T[i][j]'hj1 < T[i + 1][j]'hj2

private lemma isSSYT_nil : IsSSYT [] where
  nonempty := by simp
  rows_sorted := by simp
  lens_anti := fun _ hi => by simp at hi
  cols_strict := fun _ hi => by simp at hi

private lemma isSSYT_tail {r : List ℕ} {rest : List (List ℕ)} (h : IsSSYT (r :: rest)) :
    IsSSYT rest where
  nonempty := fun s hs => h.nonempty s (𝒪                    r hs)
  rows_sorted := fun s hs => h.rows_sorted s (𝒪                    r hs)
  lens_anti := fun i hi => h.lens_anti (i + 1) (by simp; omega)
  cols_strict := fun i hi j hj1 hj2 => h.cols_strict (i + 1) (by simp; omega) j hj1 hj2

private lemma isSSYT_cons {r : List ℕ} {rest : List (List ℕ)}
    (hne : r ≠ []) (hsorted : r.Pairwise (· ≤ ·)) (hrest : IsSSYT rest)
    (hhead : ∀ s rest2, rest = s :: rest2 →
      s.length ≤ r.length ∧
      ∀ j (hj1 : j < r.length) (hj2 : j < s.length), r[j]'hj1 < s[j]'hj2) :
    IsSSYT (r :: rest) where
  nonempty := by
    intro s hs
    rcases 𝒽.mp             hs with rfl | hs'
    · exact hne
    · exact hrest.nonempty s hs'
  rows_sorted := by
    intro s hs
    rcases 𝒽.mp             hs with rfl | hs'
    · exact hsorted
    · exact hrest.rows_sorted s hs'
  lens_anti := by
    intro i hi
    cases i with
    | zero =>
        cases rest with
        | nil => simp at hi
        | cons s rest2 =>
            exact (hhead s rest2 rfl).1
    | succ m =>
        exact hrest.lens_anti m (by simp at hi; omega)
  cols_strict := by
    intro i hi j hj1 hj2
    cases i with
    | zero =>
        cases rest with
        | nil => simp at hi
        | cons s rest2 =>
            exact (hhead s rest2 rfl).2 j hj1 hj2
    | succ m =>
        exact hrest.cols_strict m (by simp at hi; omega) j hj1 hj2

private lemma isSSYT_lens_anti_all {T : List (List ℕ)} (hT : IsSSYT T) :
    ∀ {a b : ℕ} (hab : a ≤ b) (hb : b < T.length),
      T[b].length ≤ (T[a]'(lt_of_le_of_lt hab hb)).length := by
  intro a b hab hb
  induction h : b - a generalizing a b with
  | zero =>
      have : a = b := by omega
      subst this
      exact le_rfl
  | succ d ih =>
      have ha1 : a + 1 ≤ b := by omega
      have h1 : T[b].length ≤ (T[a + 1]'(lt_of_le_of_lt ha1 hb)).length :=
        ih ha1 hb (by omega)
      have h2 : (T[a + 1]'(lt_of_le_of_lt ha1 hb)).length ≤ (T[a]'(by omega)).length :=
        hT.lens_anti a (by omega)
      exact le_trans h1 h2

private lemma isSSYT_cols_strict_all {T : List (List ℕ)} (hT : IsSSYT T) :
    ∀ {a b : ℕ} (hab : a < b) (hb : b < T.length) (j : ℕ)
      (hja : j < (T[a]'(lt_trans hab hb)).length) (hjb : j < T[b].length),
      T[a][j]'hja < T[b][j]'hjb := by
  intro a b hab hb j hja hjb
  induction h : b - a - 1 generalizing a b with
  | zero =>
      have hba : b = a + 1 := by omega
      subst hba
      exact hT.cols_strict a hb j hja hjb
  | succ d ih =>
      have ha1 : a + 1 < b := by omega
      have hlen : T[b].length ≤ (T[a + 1]'(lt_trans ha1 hb)).length :=
        isSSYT_lens_anti_all hT (le_of_lt ha1) hb
      have hja1 : j < (T[a + 1]'(lt_trans ha1 hb)).length := lt_of_lt_of_le hjb hlen
      have h1 : T[a][j]'hja < T[a + 1][j]'hja1 := hT.cols_strict a (lt_trans ha1 hb) j hja hja1
      have h2 : T[a + 1][j]'hja1 < T[b][j]'hjb := ih ha1 hb hja1 hjb (by omega)
      exact lt_trans h1 h2

private lemma insertT_head :
    ∀ (T : List (List ℕ)) (x : ℕ) (s : List ℕ) (rest2 : List (List ℕ)),
      insertT T x = s :: rest2 →
      (T = [] ∧ s = [x] ∧ rest2 = []) ∨
      ∃ r rest, T = r :: rest ∧ s = (bumpRow r x).1
  | [], x, s, rest2, h => by
      simp [insertT] at h
      exact Or.inl ⟨rfl, h.1.symm, h.2⟩
  | r :: rest, x, s, rest2, h => by
      simp only [insertT] at h
      cases hres : bumpRow r x with
      | mk r' ob =>
          rw [hres] at h
          cases ob with
          | none =>
              rcases 𝒿             h with ⟨rfl, _⟩
              exact Or.inr ⟨r, rest, rfl, by rw [hres]⟩
          | some y =>
              rcases 𝒿             h with ⟨rfl, _⟩
              exact Or.inr ⟨r, rest, rfl, by rw [hres]⟩

private lemma isSSYT_insertT : ∀ (T : List (List ℕ)) (x : ℕ), IsSSYT T → IsSSYT (insertT T x)
  | [], x, _ => by
      refine isSSYT_cons (by simp) (by simp) isSSYT_nil ?_
      intro s rest2 h; simp at h
  | r :: rest, x, hT => by
      have hr_ne : r ≠ [] := hT.nonempty r (by simp)
      have hr_sorted : r.Pairwise (· ≤ ·) := hT.rows_sorted r (by simp)
      have hrest : IsSSYT rest := isSSYT_tail hT
      simp only [insertT]
      cases hres : bumpRow r x with
      | mk r' ob =>
          have hr'_sorted : r'.Pairwise (· ≤ ·) := by
            have := bumpRow_pairwise hr_sorted x
            rw [hres] at this
            exact this
          cases ob with
          | none =>
              rcases bumpRow_none_spec r x r' hres with ⟨rfl, _⟩
              refine isSSYT_cons (by simp) hr'_sorted hrest ?_
              intro s rest2 hreq
              subst hreq
              have hlen_sr : s.length ≤ r.length := hT.lens_anti 0 (by simp)
              refine ⟨by simp; omega, ?_⟩
              intro j hj1 hj2
              have hjr : j < r.length := lt_of_lt_of_le hj2 hlen_sr
              rw [𝒥                        hjr]
              exact hT.cols_strict 0 (by simp) j hjr hj2
          | some y =>
              rcases bumpRow_some_spec r x r' y hres with
                ⟨hlen_r', hxy, j0, hj0, hget_r, hget_r', hlt_j0, hne_j0⟩
              have hr'_ne : r' ≠ [] := by
                intro hemp
                have : r.length = 0 := by rw [← hlen_r', hemp]; rfl
                exact hr_ne (𝓪                             this)
              have hrest' : IsSSYT (insertT rest y) := isSSYT_insertT rest y hrest
              have hr'_le_r : ∀ j (hj : j < r.length), r'[j]'(by omega) ≤ r[j]'hj := by
                intro j hj
                by_cases hjj0 : j = j0
                · subst hjj0; rw [hget_r', hget_r]; exact le_of_lt hxy
                · rw [hne_j0 j hj hjj0]
              refine isSSYT_cons hr'_ne hr'_sorted hrest' ?_
              intro s' rest2' hreq'
              rcases insertT_head rest y s' rest2' hreq' with
                ⟨rfl, rfl, _⟩ | ⟨s, rest2, rfl, hs'_eq⟩
              · refine ⟨by simp; omega, ?_⟩
                intro j hj1 hj2
                have hjz : j = 0 := by simp at hj2; omega
                subst hjz
                have h0le : r'[0]'hj1 ≤ r'[j0]'(by omega) :=
                  pairwise_le_getElem hr'_sorted (𝓊           j0) (by omega)
                simp only [𝓇                     ]
                rw [hget_r'] at h0le
                exact lt_of_le_of_lt h0le hxy
              · have hlen_sr : s.length ≤ r.length := hT.lens_anti 0 (by simp)
                have hcol_rs : ∀ j (hj1 : j < r.length) (hj2 : j < s.length),
                    r[j]'hj1 < s[j]'hj2 := fun j hj1 hj2 => hT.cols_strict 0 (by simp) j hj1 hj2
                cases hsres : bumpRow s y with
                | mk s_new sob =>
                    have hs'_is : s' = s_new := by rw [hs'_eq, hsres]
                    subst hs'_is
                    cases sob with
                    | none =>
                        rcases bumpRow_none_spec s y s' hsres with ⟨rfl, hs_le_y⟩
                        have hslen_le_j0 : s.length ≤ j0 := by
                          by_contra hlt
                          have hj0_s : j0 < s.length := by omega
                          have h1 : y < s[j0]'hj0_s := by
                            rw [← hget_r]
                            exact hcol_rs j0 hj0 hj0_s
                          have h2 : s[j0]'hj0_s ≤ y := hs_le_y _ (𝒰                hj0_s)
                          omega
                        refine ⟨by simp; omega, ?_⟩
                        intro j hj1 hj2
                        by_cases hjs : j < s.length
                        · rw [𝒥                        hjs]
                          have hjr : j < r.length := lt_of_lt_of_le hjs hlen_sr
                          exact lt_of_le_of_lt (hr'_le_r j hjr) (hcol_rs j hjr hjs)
                        · have hjeq : j = s.length := by simp at hj2; omega
                          subst hjeq
                          rw [𝒯                         le_rfl]
                          simp only [Nat.sub_self, 𝓇                     ]
                          have hle_j0 : r'[s.length]'hj1 ≤ r'[j0]'(by omega) :=
                            pairwise_le_getElem hr'_sorted hslen_le_j0 (by omega)
                          rw [hget_r'] at hle_j0
                          exact lt_of_le_of_lt hle_j0 hxy
                    | some z =>
                        rcases bumpRow_some_spec s y s' z hsres with
                          ⟨hlen_s', hyz, k0, hk0, hget_s, hget_s', hlt_k0, hne_k0⟩
                        have hk0_le_j0 : k0 ≤ j0 := by
                          by_contra hlt
                          have hj0_k0 : j0 < k0 := by omega
                          have hj0_s : j0 < s.length := lt_trans hj0_k0 hk0
                          have h1 : y < s[j0]'hj0_s := by
                            rw [← hget_r]
                            exact hcol_rs j0 hj0 hj0_s
                          have h2 : s[j0]'hj0_s ≤ y := hlt_k0 j0 hj0_k0
                          omega
                        refine ⟨by omega, ?_⟩
                        intro j hj1 hj2
                        have hjs : j < s.length := by omega
                        by_cases hjk0 : j = k0
                        · subst hjk0
                          rw [hget_s']
                          have hle_j0 : r'[j]'hj1 ≤ r'[j0]'(by omega) :=
                            pairwise_le_getElem hr'_sorted hk0_le_j0 (by omega)
                          rw [hget_r'] at hle_j0
                          exact lt_of_le_of_lt hle_j0 hxy
                        · rw [hne_k0 j hjs hjk0]
                          have hjr : j < r.length := lt_of_lt_of_le hjs hlen_sr
                          exact lt_of_le_of_lt (hr'_le_r j hjr) (hcol_rs j hjr hjs)

private lemma insertT_sum_length :
    ∀ (T : List (List ℕ)) (x : ℕ),
      ((insertT T x).map 𝒞          ).sum = (T.map 𝒞          ).sum + 1
  | [], x => by simp [insertT]
  | r :: rest, x => by
      simp only [insertT]
      cases hres : bumpRow r x with
      | mk r' ob =>
          cases ob with
          | none =>
              rcases bumpRow_none_spec r x r' hres with ⟨rfl, _⟩
              simp only [𝓰            , 𝔴            , 𝓼                 , 𝓈                    ]
              omega
          | some y =>
              rcases bumpRow_some_spec r x r' y hres with ⟨hlen, _⟩
              have hih := insertT_sum_length rest y
              simp [hlen, hih, Nat.add_assoc]

private def readWord (T : List (List ℕ)) : List ℕ :=
  T.reverse.flatten

private lemma readWord_nil : readWord [] = [] := rfl

private lemma readWord_cons (r : List ℕ) (rest : List (List ℕ)) :
    readWord (r :: rest) = readWord rest ++ r := by
  simp [readWord]

private lemma insertT_knuth :
    ∀ (T : List (List ℕ)) (x : ℕ), (∀ r ∈ T, r.Pairwise (· ≤ ·)) →
      KnuthEquiv (readWord T ++ [x]) (readWord (insertT T x))
  | [], x, _ => KnuthEquiv.refl [x]
  | r :: rest, x, hsorted => by
      have hr : r.Pairwise (· ≤ ·) := hsorted r (by simp)
      have hrest : ∀ s ∈ rest, s.Pairwise (· ≤ ·) :=
        fun s hs => hsorted s (𝒪                    r hs)
      rw [readWord_cons, 𝒻                ]
      simp only [insertT]
      cases hres : bumpRow r x with
      | mk r' ob =>
          cases ob with
          | none =>
              rcases bumpRow_none_spec r x r' hres with ⟨rfl, _⟩
              rw [readWord_cons]
              exact KnuthEquiv.refl _
          | some y =>
              have hrow : KnuthEquiv (r ++ [x]) (y :: r') := bumpRow_knuth r x r' y hr hres
              have h1 : KnuthEquiv (readWord rest ++ (r ++ [x])) (readWord rest ++ (y :: r')) :=
                knuthEquiv_append_left (readWord rest) hrow
              have hreassoc : readWord rest ++ (y :: r') = (readWord rest ++ [y]) ++ r' := by
                simp [𝒻                ]
              rw [hreassoc] at h1
              have hih := insertT_knuth rest y hrest
              have h2 : KnuthEquiv ((readWord rest ++ [y]) ++ r')
                  (readWord (insertT rest y) ++ r') :=
                knuthEquiv_append_right r' hih
              rw [readWord_cons]
              exact KnuthEquiv.trans h1 h2

private def rskP (L : List ℕ) : List (List ℕ) :=
  L.foldl insertT []

private lemma foldl_insertT_props :
    ∀ (L : List ℕ) (T : List (List ℕ)), IsSSYT T →
      IsSSYT (L.foldl insertT T) ∧
      ((L.foldl insertT T).map 𝒞          ).sum = (T.map 𝒞          ).sum + L.length ∧
      KnuthEquiv (readWord T ++ L) (readWord (L.foldl insertT T))
  | [], T, hT => by
      refine ⟨hT, by simp, ?_⟩
      simpa using KnuthEquiv.refl (readWord T)
  | x :: xs, T, hT => by
      have hT1 : IsSSYT (insertT T x) := isSSYT_insertT T x hT
      rcases foldl_insertT_props xs (insertT T x) hT1 with ⟨hssyt, hsum, hknuth⟩
      refine ⟨hssyt, ?_, ?_⟩
      · rw [𝔄              , hsum, insertT_sum_length T x]
        simp only [𝕊               ]
        omega
      · rw [𝔄              ]
        have hstep : KnuthEquiv (readWord T ++ [x]) (readWord (insertT T x)) :=
          insertT_knuth T x hT.rows_sorted
        have h1 : KnuthEquiv ((readWord T ++ [x]) ++ xs) (readWord (insertT T x) ++ xs) :=
          knuthEquiv_append_right xs hstep
        have hreassoc : readWord T ++ (x :: xs) = (readWord T ++ [x]) ++ xs := by
          simp [𝒻                ]
        rw [hreassoc]
        exact KnuthEquiv.trans h1 hknuth

private lemma rskP_spec (L : List ℕ) :
    IsSSYT (rskP L) ∧
    ((rskP L).map 𝒞          ).sum = L.length ∧
    KnuthEquiv L (readWord (rskP L)) := by
  have h := foldl_insertT_props L [] isSSYT_nil
  simpa [rskP, readWord_nil] using h

/-! ### Section 4: Partition row formula and tableau cover bound -/

private def partitionOfSSYT {n : ℕ} (T : List (List ℕ)) (hT : IsSSYT T)
    (hsum : (T.map 𝒞          ).sum = n) : Nat.Partition n where
  parts := 𝒹               (T.map 𝒞          )
  parts_pos := by
    intro x hx
    rw [𝓸               ] at hx
    rcases 𝓅.mp            hx with ⟨r, hr, rfl⟩
    exact 𝓂.mpr                   (hT.nonempty r hr)
  parts_sum := by
    simpa using hsum

private lemma multiset_filter_card_eq_range (l : List ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((𝒹               l).filter p).card =
      ((𝒜            l.length).filter (fun k => p (l.getD k 0))).card := by
  refine 𝓽                 l ?_ ?_
  · simp
  · intro t a ih
    have hms : (𝒹               (t ++ [a])).filter p =
        (𝒹               t).filter p + (𝒹               [a]).filter p := by
      rw [← 𝔡               , 𝔙                  ]
    rw [hms, 𝓶                , ih]
    have hcard_a : ((𝒹               [a]).filter p).card = if p a then 1 else 0 := by
      change (𝔚               p ({a} : Multiset ℕ)).card = if p a then 1 else 0
      by_cases hpa : p a
      · simp [𝓩                        , hpa]
      · simp [𝓩                        , hpa]
    rw [hcard_a]
    have hlen : (t ++ [a]).length = t.length + 1 := by simp
    rw [hlen, 𝔪                   , 𝓴                   ]
    have hget_last : (t ++ [a]).getD t.length 0 = a := by
      simp [𝒲        ]
    have hcongr : (𝒜            t.length).filter (fun k => p ((t ++ [a]).getD k 0)) =
        (𝒜            t.length).filter (fun k => p (t.getD k 0)) := by
      apply 𝓷                  
      intro k hk
      rw [𝒩               ] at hk
      rw [𝒲        , 𝒲        , 𝓯                         hk]
    rw [hcongr, hget_last]
    have hnotmem : t.length ∉ (𝒜            t.length).filter (fun k => p (t.getD k 0)) := by
      simp
    split_ifs with hpa
    · rw [𝓨                            hnotmem]
    · omega

private lemma getD_map_length (T : List (List ℕ)) (i : ℕ) :
    (T.map 𝒞          ).getD i 0 = (T.getD i []).length := by
  by_cases hi : i < T.length
  · simp [𝒲        , hi]
  · simp [𝒲        , hi]

private lemma rowLen_le_sum (T : List (List ℕ)) (i : ℕ) :
    (T.getD i []).length ≤ (T.map 𝒞          ).sum := by
  by_cases hi : i < T.length
  · have hmem : (T.getD i []).length ∈ T.map 𝒞           := by
      rw [← getD_map_length]
      have hi' : i < (T.map 𝒞          ).length := by simp [hi]
      simp only [𝒲        , 𝒾                        hi', 𝓎               ]
      exact 𝒰                hi'
    exact 𝕌                  hmem
  · simp [𝒲        , hi]

private lemma rowLen_anti_getD {T : List (List ℕ)} (hT : IsSSYT T) {a b : ℕ} (hab : a ≤ b) :
    (T.getD b []).length ≤ (T.getD a []).length := by
  by_cases hb : b < T.length
  · have ha : a < T.length := lt_of_le_of_lt hab hb
    simp only [𝒲        , 𝒾                        hb, 𝒾                        ha, 𝓎               ]
    exact isSSYT_lens_anti_all hT hab hb
  · simp [𝒲        , hb]

private lemma row_partitionOfSSYT {n : ℕ} (T : List (List ℕ)) (hT : IsSSYT T)
    (hsum : (T.map 𝒞          ).sum = n) (i : ℕ) :
    row (partitionOfSSYT T hT hsum) i = (T.getD i []).length := by
  unfold row partitionOfSSYT
  dsimp only
  have hle_n : (T.getD i []).length ≤ n := hsum ▸ rowLen_le_sum T i
  have hset : (𝓃          1 n).filter
      (fun j => i < ((𝒹               (T.map 𝒞          )).filter (fun x => j ≤ x)).card) =
      𝓃          1 (T.getD i []).length := by
    ext j
    simp only [𝒢                , 𝒷             ]
    rw [multiset_filter_card_eq_range]
    simp only [𝔃              , getD_map_length]
    constructor
    · rintro ⟨⟨h1j, _⟩, hlt⟩
      refine ⟨h1j, ?_⟩
      by_contra hgt
      have hsub : (𝒜            T.length).filter (fun k => j ≤ (T.getD k []).length) ⊆
          𝒜            i := by
        intro k hk
        simp only [𝒢                , 𝒩               ] at hk ⊢
        by_contra hik
        have hanti := rowLen_anti_getD hT (show i ≤ k by omega)
        omega
      have hcard := 𝒳                   hsub
      rw [𝒶                ] at hcard
      omega
    · rintro ⟨h1j, hjle⟩
      refine ⟨⟨h1j, le_trans hjle hle_n⟩, ?_⟩
      have hi_lt : i < T.length := by
        by_contra hge
        have h0 : (T.getD i []).length = 0 := by simp [𝒲        , hge]
        omega
      have hsub : 𝒜            (i + 1) ⊆
          (𝒜            T.length).filter (fun k => j ≤ (T.getD k []).length) := by
        intro k hk
        rw [𝒩               ] at hk
        simp only [𝒢                , 𝒩               ]
        refine ⟨by omega, ?_⟩
        have hanti := rowLen_anti_getD hT (show k ≤ i by omega)
        omega
      have hcard := 𝒳                   hsub
      rw [𝒶                ] at hcard
      omega
  rw [hset, 𝓖           ]
  omega

/-! Coordinate map for `readWord T = T.reverse.flatten` -/

private def rowCoords (i : ℕ) (r : List ℕ) : List (ℕ × ℕ) :=
  (𝓭          r.length).map (fun j => (i, j))

private def readCoords : List (List ℕ) → List (ℕ × ℕ)
  | [] => []
  | r :: rest =>
      (readCoords rest).map (fun p => (p.1 + 1, p.2)) ++ rowCoords 0 r

private lemma readCoords_length : ∀ T : List (List ℕ), (readCoords T).length = (readWord T).length
  | [] => rfl
  | r :: rest => by
      rw [readCoords, readWord_cons]
      simp [rowCoords, readCoords_length rest]

private lemma readCoords_getElem :
    ∀ (T : List (List ℕ)) (k : ℕ) (hk : k < (readWord T).length),
      let p := (readCoords T)[k]'(by rw [readCoords_length]; exact hk)
      ∃ (hi : p.1 < T.length) (hj : p.2 < (T[p.1]'hi).length),
        (readWord T)[k]'hk = (T[p.1]'hi)[p.2]'hj
  | [], k, hk => by simp [readWord_nil] at hk
  | r :: rest, k, hk => by
      have hk' : k < (readWord rest).length + r.length := by
        simpa [readWord_cons] using hk
      by_cases hlt : k < (readWord rest).length
      · have hih := readCoords_getElem rest k hlt
        dsimp only at hih
        rcases hih with ⟨hi, hj, hval⟩
        have hcoord : (readCoords (r :: rest))[k]'(by rw [readCoords_length]; exact hk) =
            (((readCoords rest)[k]'(by rw [readCoords_length]; exact hlt)).1 + 1,
             ((readCoords rest)[k]'(by rw [readCoords_length]; exact hlt)).2) := by
          simp only [readCoords]
          rw [𝒥                        (by simp [readCoords_length]; exact hlt)]
          simp
        dsimp only
        rw [hcoord]
        refine ⟨by simp; omega, hj, ?_⟩
        simp only [readWord_cons]
        rw [𝒥                        hlt]
        exact hval
      · have hcoord : (readCoords (r :: rest))[k]'(by rw [readCoords_length]; exact hk) =
            (0, k - (readWord rest).length) := by
          simp only [readCoords]
          rw [𝒯                         (by simp [readCoords_length]; omega)]
          simp [rowCoords, readCoords_length]
        dsimp only
        rw [hcoord]
        refine ⟨by simp, by simp; omega, ?_⟩
        simp only [readWord_cons]
        rw [𝒯                         (by omega)]
        rfl

private lemma readCoords_nodup : ∀ T : List (List ℕ), (readCoords T).Nodup
  | [] => 𝕁             
  | r :: rest => by
      simp only [readCoords]
      rw [𝕂                ]
      refine ⟨?_, ?_, ?_⟩
      · refine (readCoords_nodup rest).map (fun a b h => ?_)
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (by omega) h2
      · exact 𝕀.map                (fun _ _ h => congr_arg Prod.snd h)
      · intro a ha b hb hab
        subst hab
        rcases 𝓅.mp            ha with ⟨p, _, rfl⟩
        rcases 𝓅.mp            hb with ⟨j, _, heq⟩
        have := congr_arg Prod.fst heq
        omega

private lemma mem_readCoords :
    ∀ (T : List (List ℕ)) (i j : ℕ),
      (i, j) ∈ readCoords T ↔ ∃ hi : i < T.length, j < (T[i]'hi).length
  | [], i, j => by simp [readCoords]
  | r :: rest, i, j => by
      simp only [readCoords, 𝓫              , 𝓅           , rowCoords, 𝕃             ]
      cases i with
      | zero =>
          constructor
          · rintro (⟨p, _, hp⟩ | ⟨j', hj', heq⟩)
            · have := congr_arg Prod.fst hp; omega
            · have := congr_arg Prod.snd heq; subst this
              exact ⟨by simp, hj'⟩
          · rintro ⟨_, hj⟩
            exact Or.inr ⟨j, hj, rfl⟩
      | succ m =>
          constructor
          · rintro (⟨⟨a, b⟩, hp, heq⟩ | ⟨j', _, heq⟩)
            · have h1 : a = m := by have := congr_arg Prod.fst heq; omega
              have h2 : b = j := congr_arg Prod.snd heq
              subst h1; subst h2
              rcases (mem_readCoords rest a b).mp hp with ⟨hi, hj⟩
              exact ⟨by simp; omega, hj⟩
            · have := congr_arg Prod.fst heq; omega
          · rintro ⟨hi, hj⟩
            refine Or.inl ⟨(m, j), (mem_readCoords rest m j).mpr ⟨by simp at hi; omega, hj⟩, rfl⟩

private lemma readCoords_order :
    ∀ (T : List (List ℕ)) {k1 k2 : ℕ} (h12 : k1 < k2) (hk2 : k2 < (readCoords T).length),
      let p1 := (readCoords T)[k1]'(lt_trans h12 hk2)
      let p2 := (readCoords T)[k2]'hk2
      p2.1 ≤ p1.1 ∧ (p1.1 = p2.1 → p1.2 < p2.2)
  | [], _, _, _, hk2 => by simp [readCoords] at hk2
  | r :: rest, k1, k2, h12, hk2 => by
      let m := (readCoords rest).length
      have hm_eq : ((readCoords rest).map (fun p => (p.1 + 1, p.2))).length = m := by simp [m]
      by_cases hk2m : k2 < m
      · have hk1m : k1 < m := lt_trans h12 hk2m
        have hp1 : (readCoords (r :: rest))[k1]'(lt_trans h12 hk2) =
            (((readCoords rest)[k1]'hk1m).1 + 1, ((readCoords rest)[k1]'hk1m).2) := by
          simp only [readCoords]
          rw [𝒥                        (by rw [hm_eq]; exact hk1m)]
          simp
        have hp2 : (readCoords (r :: rest))[k2]'hk2 =
            (((readCoords rest)[k2]'hk2m).1 + 1, ((readCoords rest)[k2]'hk2m).2) := by
          simp only [readCoords]
          rw [𝒥                        (by rw [hm_eq]; exact hk2m)]
          simp
        dsimp only
        rw [hp1, hp2]
        have hih := readCoords_order rest h12 hk2m
        exact ⟨by omega, fun heq => hih.2 (by omega)⟩
      · have hp2 : (readCoords (r :: rest))[k2]'hk2 = (0, k2 - m) := by
          simp only [readCoords]
          rw [𝒯                         (by rw [hm_eq]; omega)]
          simp [rowCoords, hm_eq]
        by_cases hk1m : k1 < m
        · have hp1 : (readCoords (r :: rest))[k1]'(lt_trans h12 hk2) =
              (((readCoords rest)[k1]'hk1m).1 + 1, ((readCoords rest)[k1]'hk1m).2) := by
            simp only [readCoords]
            rw [𝒥                        (by rw [hm_eq]; exact hk1m)]
            simp
          dsimp only
          rw [hp1, hp2]
          exact ⟨𝓊           _, fun heq => by omega⟩
        · have hp1 : (readCoords (r :: rest))[k1]'(lt_trans h12 hk2) = (0, k1 - m) := by
            simp only [readCoords]
            rw [𝒯                         (by rw [hm_eq]; omega)]
            simp [rowCoords, hm_eq]
          dsimp only
          rw [hp1, hp2]
          exact ⟨le_rfl, fun _ => by omega⟩

private lemma coverBound_readWord_lower (T : List (List ℕ)) (hT : IsSSYT T) (r : ℕ) :
    ∃ mark : Fin (readWord T).length → Option (Fin r),
      IsListCover (readWord T) r mark ∧
      coveredCard mark = ∑ i ∈ 𝒜            r, (T.getD i []).length := by
  let coord : Fin (readWord T).length → ℕ × ℕ :=
    fun k => (readCoords T)[k.val]'(by rw [readCoords_length]; exact k.isLt)
  let mark : Fin (readWord T).length → Option (Fin r) := fun k =>
    if h : (coord k).1 < r then some ⟨(coord k).1, h⟩ else none
  refine ⟨mark, ?_, ?_⟩
  · intro k1 k2 t h12 hm1 hm2
    have h1 : (coord k1).1 = t.val := by
      dsimp only [mark] at hm1
      split_ifs at hm1 with hlt
      exact congr_arg Fin.val (𝒦               hm1)
    have h2 : (coord k2).1 = t.val := by
      dsimp only [mark] at hm2
      split_ifs at hm2 with hlt
      exact congr_arg Fin.val (𝒦               hm2)
    have hord := readCoords_order T h12 (by rw [readCoords_length]; exact k2.isLt)
    have hjlt : (coord k1).2 < (coord k2).2 := hord.2 (h1.trans h2.symm)
    rcases readCoords_getElem T k1.val k1.isLt with ⟨hi1, hj1, hval1⟩
    rcases readCoords_getElem T k2.val k2.isLt with ⟨hi2, hj2, hval2⟩
    change (readWord T)[k1.val]'k1.isLt ≤ (readWord T)[k2.val]'k2.isLt
    rw [hval1, hval2]
    dsimp only [coord] at h1 h2 hjlt
    have hi1' : t.val < T.length := h1 ▸ hi1
    have hrow_sorted : (T[t.val]'hi1').Pairwise (· ≤ ·) :=
      hT.rows_sorted _ (𝒰                hi1')
    have hj1' : ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).2 <
        (T[t.val]'hi1').length := by
      have hlen_eq : (T[(readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt) |>.1]'hi1).length =
          (T[t.val]'hi1').length := by simp [h1]
      omega
    have hj2' : ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).2 <
        (T[t.val]'hi1').length := by
      have hlen_eq : (T[(readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt) |>.1]'hi2).length =
          (T[t.val]'hi1').length := by simp [h2]
      omega
    have hrow_get1 :
        (T[(readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt) |>.1]'hi1)[
          ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).2]'hj1 =
        (T[t.val]'hi1')[((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).2]'hj1' := by
      simp [h1]
    have hrow_get2 :
        (T[(readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt) |>.1]'hi2)[
          ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).2]'hj2 =
        (T[t.val]'hi1')[((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).2]'hj2' := by
      simp [h2]
    rw [hrow_get1, hrow_get2]
    exact pairwise_le_getElem hrow_sorted (le_of_lt hjlt) hj2'
  · unfold coveredCard
    let target : Finset (Σ _ : ℕ, ℕ) :=
      (𝒜            r).sigma (fun i => 𝒜            (T.getD i []).length)
    have htarget_card : target.card = ∑ i ∈ 𝒜            r, (T.getD i []).length := by
      simp [target, 𝓻                ]
    rw [← htarget_card]
    refine 𝓓               (fun k _ => (⟨(coord k).1, (coord k).2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
    · intro k hk
      simp only [𝒢                , 𝒱              , true_and] at hk
      have hlt_r : (coord k).1 < r := by
        dsimp only [mark] at hk
        split_ifs at hk with h
        · exact h
        · simp at hk
      rcases readCoords_getElem T k.val k.isLt with ⟨hi, hj, _⟩
      simp only [target, 𝓐               , 𝒩               ]
      refine ⟨hlt_r, ?_⟩
      dsimp only [coord]
      simpa [𝒲        , hi] using hj
    · intro k1 _ k2 _ heq
      have hfst : (coord k1).1 = (coord k2).1 := congr_arg Sigma.fst heq
      have hsnd : (coord k1).2 = (coord k2).2 := by
        have := congr_arg (fun p : Σ _ : ℕ, ℕ => p.2) heq
        exact this
      have hpair : coord k1 = coord k2 := Prod.ext hfst hsnd
      have hnodup := 𝓠.mp                                (readCoords_nodup T)
      have hfin : (⟨k1.val, by rw [readCoords_length]; exact k1.isLt⟩ : Fin (readCoords T).length) =
          ⟨k2.val, by rw [readCoords_length]; exact k2.isLt⟩ := hnodup hpair
      exact Fin.ext (Fin.mk.inj hfin)
    · intro ⟨i, j⟩ hij
      simp only [target, 𝓐               , 𝒩               ] at hij
      rcases hij with ⟨hir, hjlen⟩
      have hiT : i < T.length := by
        by_contra hge
        simp [𝒲        , hge] at hjlen
      have hjT : j < (T[i]'hiT).length := by simpa [𝒲        , hiT] using hjlen
      have hmem : (i, j) ∈ readCoords T := (mem_readCoords T i j).mpr ⟨hiT, hjT⟩
      rcases 𝒴.mp                    hmem with ⟨k, hk, hget⟩
      have hk' : k < (readWord T).length := by rw [← readCoords_length]; exact hk
      refine ⟨⟨k, hk'⟩, ?_, ?_⟩
      · simp only [𝒢                , 𝒱              , true_and, mark, coord, hget, hir,
          ↓reduceDIte, 𝔧                 ]
      · simp [coord, hget]

private lemma min_colLen_eq_filter_range {T : List (List ℕ)} (hT : IsSSYT T) (r j : ℕ) :
    min r ((𝒜            T.length).filter (fun i => j < (T.getD i []).length)).card =
      ((𝒜            r).filter (fun i => j < (T.getD i []).length)).card := by
  let colSet := (𝒜            T.length).filter (fun i => j < (T.getD i []).length)
  by_cases hrc : r ≤ colSet.card
  · rw [Nat.min_eq_left hrc]
    have hall : (𝒜            r).filter (fun i => j < (T.getD i []).length) = 𝒜            r := by
      apply 𝔬                        
      intro i hi
      rw [𝒩               ] at hi
      by_contra hle
      have hsub : colSet ⊆ 𝒜            i := by
        intro k hk
        simp only [colSet, 𝒢                , 𝒩               ] at hk
        rw [𝒩               ]
        by_contra hik
        have hanti := rowLen_anti_getD hT (show i ≤ k by omega)
        omega
      have hcard := 𝒳                   hsub
      rw [𝒶                ] at hcard
      omega
    rw [hall, 𝒶                ]
  · rw [Nat.min_eq_right (le_of_not_ge hrc)]
    have heq : colSet = (𝒜            r).filter (fun i => j < (T.getD i []).length) := by
      ext i
      simp only [colSet, 𝒢                , 𝒩               ]
      constructor
      · rintro ⟨hiT, hjlt⟩
        refine ⟨?_, hjlt⟩
        by_contra hge
        have hsub : 𝒜            r ⊆ colSet := by
          intro k hk
          rw [𝒩               ] at hk
          simp only [colSet, 𝒢                , 𝒩               ]
          refine ⟨by omega, ?_⟩
          have hanti := rowLen_anti_getD hT (show k ≤ i by omega)
          omega
        have hcard := 𝒳                   hsub
        rw [𝒶                ] at hcard
        omega
      · rintro ⟨_, hjlt⟩
        refine ⟨?_, hjlt⟩
        by_contra hge
        simp [𝒲        , hge] at hjlt
    rw [heq]

private lemma coverBound_readWord_upper (T : List (List ℕ)) (hT : IsSSYT T) (r : ℕ)
    (mark : Fin (readWord T).length → Option (Fin r))
    (hcov : IsListCover (readWord T) r mark) :
    coveredCard mark ≤ ∑ i ∈ 𝒜            r, (T.getD i []).length := by
  let coord : Fin (readWord T).length → ℕ × ℕ :=
    fun k => (readCoords T)[k.val]'(by rw [readCoords_length]; exact k.isLt)
  let S : Finset (Fin (readWord T).length) :=
    𝒬.filter           (fun k => (mark k).isSome = true)
  let C := (T.getD 0 []).length
  have hmaps : ∀ k ∈ S, (coord k).2 ∈ 𝒜            C := by
    intro k _
    rcases readCoords_getElem T k.val k.isLt with ⟨hi, hj, _⟩
    rw [𝒩               ]
    dsimp only [coord]
    have hanti := rowLen_anti_getD hT
      (𝓊           ((readCoords T)[k.val]'(by rw [readCoords_length]; exact k.isLt)).1)
    have hget : (T.getD ((readCoords T)[k.val]'(by rw [readCoords_length]; exact k.isLt)).1 []).length =
        (T[((readCoords T)[k.val]'(by rw [readCoords_length]; exact k.isLt)).1]'hi).length := by
      simp [𝒲        , hi]
    omega
  have hfiber := 𝔲                                 (s := S) (t := 𝒜            C)
    (f := fun k => (coord k).2) hmaps
  have hcol_bound : ∀ j ∈ 𝒜            C,
      (S.filter (fun k => (coord k).2 = j)).card ≤
        ((𝒜            r).filter (fun i => j < (T.getD i []).length)).card := by
    intro j _
    rw [← min_colLen_eq_filter_range hT r j]
    apply le_min
    · -- Bound by `r`: no two cells in column `j` share the same color
      have hinj : 𝔈         (fun k : Fin (readWord T).length =>
          match mark k with | some t => t.val | none => 0)
          (S.filter (fun k => (coord k).2 = j) : Set _) := by
        intro k1 hk1 k2 hk2 hcol
        simp only [𝓗             , 𝒢                , S, 𝒱              , true_and] at hk1 hk2
        rcases 𝓌.mp                        hk1.1 with ⟨t1, ht1⟩
        rcases 𝓌.mp                        hk2.1 with ⟨t2, ht2⟩
        simp only [ht1, ht2] at hcol
        have ht_eq : t1 = t2 := Fin.ext hcol
        subst ht_eq
        have hk1c : ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).2 = j := hk1.2
        have hk2c : ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).2 = j := hk2.2
        rcases lt_trichotomy k1 k2 with hlt | heq | hgt
        · have hord := readCoords_order T hlt (by rw [readCoords_length]; exact k2.isLt)
          dsimp only at hord
          have hi_lt : ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1 <
              ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1 := by
            by_contra hge
            have heqi : ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1 =
                ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1 := by omega
            have hjlt := hord.2 heqi
            omega
          rcases readCoords_getElem T k1.val k1.isLt with ⟨hi1, hj1, hval1⟩
          rcases readCoords_getElem T k2.val k2.isLt with ⟨hi2, hj2, hval2⟩
          have hle := hcov k1 k2 t1 hlt ht1 ht2
          change (readWord T)[k1.val]'k1.isLt ≤ (readWord T)[k2.val]'k2.isLt at hle
          rw [hval1, hval2] at hle
          have hj1' : j < (T[((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1]'hi1).length :=
            hk1c ▸ hj1
          have hj2' : j < (T[((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1]'hi2).length :=
            hk2c ▸ hj2
          have hstrict := isSSYT_cols_strict_all hT hi_lt hi1 j hj2' hj1'
          have h1eq : (T[((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1]'hi1)[
              ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).2]'hj1 =
              (T[((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1]'hi1)[j]'hj1' := by
            congr 1
          have h2eq : (T[((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1]'hi2)[
              ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).2]'hj2 =
              (T[((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1]'hi2)[j]'hj2' := by
            congr 1
          rw [h1eq, h2eq] at hle
          omega
        · exact heq
        · have hord := readCoords_order T hgt (by rw [readCoords_length]; exact k1.isLt)
          dsimp only at hord
          have hi_lt : ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1 <
              ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1 := by
            by_contra hge
            have heqi : ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1 =
                ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1 := by omega
            have hjlt := hord.2 heqi
            omega
          rcases readCoords_getElem T k1.val k1.isLt with ⟨hi1, hj1, hval1⟩
          rcases readCoords_getElem T k2.val k2.isLt with ⟨hi2, hj2, hval2⟩
          have hle := hcov k2 k1 t1 hgt ht2 ht1
          change (readWord T)[k2.val]'k2.isLt ≤ (readWord T)[k1.val]'k1.isLt at hle
          rw [hval1, hval2] at hle
          have hj1' : j < (T[((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1]'hi1).length :=
            hk1c ▸ hj1
          have hj2' : j < (T[((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1]'hi2).length :=
            hk2c ▸ hj2
          have hstrict := isSSYT_cols_strict_all hT hi_lt hi2 j hj1' hj2'
          have h1eq : (T[((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1]'hi1)[
              ((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).2]'hj1 =
              (T[((readCoords T)[k1.val]'(by rw [readCoords_length]; exact k1.isLt)).1]'hi1)[j]'hj1' := by
            congr 1
          have h2eq : (T[((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1]'hi2)[
              ((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).2]'hj2 =
              (T[((readCoords T)[k2.val]'(by rw [readCoords_length]; exact k2.isLt)).1]'hi2)[j]'hj2' := by
            congr 1
          rw [h1eq, h2eq] at hle
          omega
      have hmaps_r : 𝔇          (fun k : Fin (readWord T).length =>
          match mark k with | some t => t.val | none => 0)
          (S.filter (fun k => (coord k).2 = j) : Set _) (𝒜            r : Set ℕ) := by
        intro k hk
        simp only [𝓗             , 𝒢                , S, 𝒱              , true_and] at hk
        rcases 𝓌.mp                        hk.1 with ⟨t, ht⟩
        simp [ht, t.isLt]
      have hle_r := 𝓧                            _ hmaps_r hinj
      simpa using hle_r
    · -- Bound by column length: `k ↦ (coord k).1` is injective on column `j`
      have hinj : 𝔈         (fun k => (coord k).1)
          (S.filter (fun k => (coord k).2 = j) : Set _) := by
        intro k1 hk1 k2 hk2 hfst
        simp only [𝓗             , 𝒢                ] at hk1 hk2
        have hpair : coord k1 = coord k2 := Prod.ext hfst (hk1.2.trans hk2.2.symm)
        have hnodup := 𝓠.mp                                (readCoords_nodup T)
        have hfin : (⟨k1.val, by rw [readCoords_length]; exact k1.isLt⟩ : Fin (readCoords T).length) =
            ⟨k2.val, by rw [readCoords_length]; exact k2.isLt⟩ := hnodup hpair
        exact Fin.ext (Fin.mk.inj hfin)
      have hmaps_c : 𝔇          (fun k => (coord k).1)
          (S.filter (fun k => (coord k).2 = j) : Set _)
          (((𝒜            T.length).filter (fun i => j < (T.getD i []).length)) : Set ℕ) := by
        intro k hk
        simp only [𝓗             , 𝒢                ] at hk ⊢
        rcases readCoords_getElem T k.val k.isLt with ⟨hi, hj, _⟩
        rw [𝒩               ]
        refine ⟨hi, ?_⟩
        rw [← hk.2]
        dsimp only [coord]
        simpa [𝒲        , hi] using hj
      exact 𝓧                            _ hmaps_c hinj
  have hsum_eq :
      ∑ j ∈ 𝒜            C, ((𝒜            r).filter (fun i => j < (T.getD i []).length)).card =
      ∑ i ∈ 𝒜            r, (T.getD i []).length := by
    calc
      ∑ j ∈ 𝒜            C, ((𝒜            r).filter (fun i => j < (T.getD i []).length)).card
        = ∑ j ∈ 𝒜            C, ∑ i ∈ 𝒜            r,
            if j < (T.getD i []).length then 1 else 0 := by
          apply 𝓁                rfl
          intro j _
          rw [𝓹                 ]
      _ = ∑ i ∈ 𝒜            r, ∑ j ∈ 𝒜            C,
            if j < (T.getD i []).length then 1 else 0 := 𝔩              
      _ = ∑ i ∈ 𝒜            r, ((𝒜            C).filter (fun j => j < (T.getD i []).length)).card := by
          apply 𝓁                rfl
          intro i _
          rw [𝓹                 ]
      _ = ∑ i ∈ 𝒜            r, (T.getD i []).length := by
          apply 𝓁                rfl
          intro i _
          have hleC : (T.getD i []).length ≤ C := rowLen_anti_getD hT (𝓊           i)
          have hfilt : (𝒜            C).filter (fun j => j < (T.getD i []).length) =
              𝒜            (T.getD i []).length := by
            ext j
            simp only [𝒢                , 𝒩               ]
            omega
          rw [hfilt, 𝒶                ]
  change S.card ≤ ∑ i ∈ 𝒜            r, (T.getD i []).length
  rw [hfiber, ← hsum_eq]
  exact 𝔨                 hcol_bound

private lemma coverBound_readWord (T : List (List ℕ)) (hT : IsSSYT T) (r : ℕ) :
    CoverBound (readWord T) r (∑ i ∈ 𝒜            r, (T.getD i []).length) :=
  ⟨coverBound_readWord_upper T hT r, coverBound_readWord_lower T hT r⟩


/-! ### Section 5: Uniqueness of Greene shape (`shape w = rskShape w`) -/

private def rskShape {n : ℕ} (w : Fin n → Fin n) : Nat.Partition n :=
  let L : List ℕ := 𝓢         (fun i : Fin n => (w i).val)
  partitionOfSSYT (rskP L) (rskP_spec L).1 ((rskP_spec L).2.1.trans 𝔀               )

private lemma rskShape_covers {n : ℕ} (w : Fin n → Fin n) (r : ℕ) :
    let isCover := fun (mark : Fin n → Option (Fin r)) =>
      ∀ i j t, i < j → mark i = some t → mark j = some t → w i ≤ w j
    let covered := fun (mark : Fin n → Option (Fin r)) =>
      (𝒬.filter           fun i => (mark i).isSome = true).card
    (∀ mark, isCover mark → covered mark ≤ ∑ i ∈ 𝒜            r, row (rskShape w) i) ∧
      ∃ mark, isCover mark ∧ covered mark = ∑ i ∈ 𝒜            r, row (rskShape w) i := by
  let L : List ℕ := 𝓢         (fun i : Fin n => (w i).val)
  have hLlen : L.length = n := 𝔀               
  have hT : IsSSYT (rskP L) := (rskP_spec L).1
  have hsum_n : ((rskP L).map 𝒞          ).sum = n := (rskP_spec L).2.1.trans hLlen
  have hknuth : KnuthEquiv L (readWord (rskP L)) := (rskP_spec L).2.2
  have hrow_sum : ∑ i ∈ 𝒜            r, row (rskShape w) i =
      ∑ i ∈ 𝒜            r, ((rskP L).getD i []).length := by
    apply 𝓁                rfl
    intro i _
    exact row_partitionOfSSYT (rskP L) hT hsum_n i
  have hcb : CoverBound L r (∑ i ∈ 𝒜            r, row (rskShape w) i) := by
    rw [hrow_sum]
    exact coverBound_of_sameCovers (sameCovers_of_knuthEquiv hknuth)
      (coverBound_readWord (rskP L) hT r)
  have hget : ∀ i : Fin L.length, L[i.val] = (w (i.cast hLlen)).val := by
    intro i
    simp [L, 𝕍                ]
    rfl
  constructor
  · intro mark hmark
    dsimp only
    let markL : Fin L.length → Option (Fin r) := fun i => mark (i.cast hLlen)
    have hmarkL : IsListCover L r markL := by
      intro i j t hij hi hj
      change L[i.val] ≤ L[j.val]
      rw [hget i, hget j]
      exact hmark (i.cast hLlen) (j.cast hLlen) t hij hi hj
    have hcard_eq : coveredCard markL =
        (𝒬.filter           fun i : Fin n => (mark i).isSome = true).card :=
      coveredCard_eq_of_cast hLlen.symm mark
    rw [← hcard_eq]
    exact hcb.1 markL hmarkL
  · rcases hcb.2 with ⟨markL, hmarkL, hcardL⟩
    let mark : Fin n → Option (Fin r) := fun i => markL (i.cast hLlen.symm)
    refine ⟨mark, ?_, ?_⟩
    · intro i j t hij hi hj
      have hle : L[(i.cast hLlen.symm).val] ≤ L[(j.cast hLlen.symm).val] :=
        hmarkL (i.cast hLlen.symm) (j.cast hLlen.symm) t hij hi hj
      rw [hget (i.cast hLlen.symm), hget (j.cast hLlen.symm)] at hle
      simpa using hle
    · dsimp only
      have hcard_eq : (𝒬.filter           fun i : Fin n => (mark i).isSome = true).card =
          coveredCard markL :=
        coveredCard_eq_of_cast hLlen markL
      rw [hcard_eq, hcardL]

private lemma multiset_card_le_sum (s : Multiset ℕ) (h : ∀ x ∈ s, 1 ≤ x) :
    s.card ≤ s.sum := by
  induction s using 𝓲                  with
  | empty => simp
  | cons a t ih =>
      have ha : 1 ≤ a := h a (𝔏                      a t)
      have ht : t.card ≤ t.sum := ih (fun x hx => h x (𝔐                        hx))
      simp only [𝔤                 , 𝔉                ]
      omega

private lemma multiset_count_eq_card_filter (s : Multiset ℕ) (j : ℕ) :
    (s.filter (fun x => x = j)).card = s.count j := by
  induction s using 𝓲                  with
  | empty => simp
  | cons a t ih =>
      by_cases h : a = j
      · subst h
        simp [𝔗                          , ih]
      · simp [𝔘                          , h, 𝔜                         (Ne.symm h), ih]

private def partCountGe {n : ℕ} (p : Nat.Partition n) (j : ℕ) : ℕ :=
  (p.parts.filter (fun x => j ≤ x)).card

private lemma partCountGe_anti {n : ℕ} (p : Nat.Partition n) {j1 j2 : ℕ} (h : j1 ≤ j2) :
    partCountGe p j2 ≤ partCountGe p j1 := by
  unfold partCountGe
  apply 𝔢                    
  rw [𝔓                    ]
  intro x
  by_cases h2 : j2 ≤ x
  · have h1 : j1 ≤ x := le_trans h h2
    simp [𝓜                            h2, 𝓜                            h1]
  · simp [𝔛                            h2]

private lemma partCountGe_le_n {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    partCountGe p j ≤ n := by
  have h1 : (p.parts.filter (fun x => j ≤ x)).card ≤ (p.parts.filter (fun x => j ≤ x)).sum :=
    multiset_card_le_sum _ (fun x hx => p.parts_pos (𝔎                          hx))
  have h2 : (p.parts.filter (fun x => j ≤ x)).sum ≤ p.parts.sum := by
    rcases 𝔒.mp                          (𝔔                  (fun x => j ≤ x) p.parts) with ⟨t, ht⟩
    calc (p.parts.filter (fun x => j ≤ x)).sum
        ≤ (p.parts.filter (fun x => j ≤ x)).sum + t.sum := Nat.le_add_right _ _
      _ = (p.parts.filter (fun x => j ≤ x) + t).sum := (𝔊                _ _).symm
      _ = p.parts.sum := congr_arg 𝔍            ht.symm
  rw [p.parts_sum] at h2
  exact le_trans h1 h2

private lemma partCountGe_eq_zero_of_gt {n : ℕ} (p : Nat.Partition n) {j : ℕ} (hj : n < j) :
    partCountGe p j = 0 := by
  unfold partCountGe
  rw [𝔣                    , 𝔖                     ]
  intro x hx
  have hx_le : x ≤ n := by
    have := 𝔑                      hx
    rw [p.parts_sum] at this
    exact this
  omega

private lemma row_eq_zero_of_ge {n : ℕ} (p : Nat.Partition n) {i : ℕ} (hi : n ≤ i) :
    row p i = 0 := by
  unfold row
  rw [𝔱                  , 𝔮                         ]
  intro j _
  have hle : partCountGe p j ≤ n := partCountGe_le_n p j
  change ¬ i < partCountGe p j
  omega

private lemma row_filter_eq_Icc {n : ℕ} (p : Nat.Partition n) (i : ℕ) :
    (𝓃          1 n).filter (fun j => i < partCountGe p j) = 𝓃          1 (row p i) := by
  let S := (𝓃          1 n).filter (fun j => i < partCountGe p j)
  have hScard : S.card = row p i := rfl
  ext j
  rw [← hScard]
  constructor
  · intro hj
    have hj' : (1 ≤ j ∧ j ≤ n) ∧ i < partCountGe p j := by
      simpa [S, 𝒢                , 𝒷             ] using hj
    rw [𝒷             ]
    refine ⟨hj'.1.1, ?_⟩
    have hsub : 𝓃          1 j ⊆ S := by
      intro k hk
      simp only [𝒷             ] at hk
      simp only [S, 𝒢                , 𝒷             ]
      refine ⟨⟨hk.1, by omega⟩, lt_of_lt_of_le hj'.2 (partCountGe_anti p hk.2)⟩
    have hcard := 𝒳                   hsub
    rw [𝓖           ] at hcard
    omega
  · intro hj
    rw [𝒷             ] at hj
    have hrow_le_n : S.card ≤ n := by
      have hcard := 𝒳                  
        (𝓘                    (fun j => i < partCountGe p j) (𝓃          1 n))
      rw [𝓖           ] at hcard
      change S.card ≤ n + 1 - 1 at hcard
      omega
    simp only [𝒢                , 𝒷             ]
    refine ⟨⟨hj.1, le_trans hj.2 hrow_le_n⟩, ?_⟩
    by_contra hnot
    have hsub : S ⊆ 𝓃          1 (j - 1) := by
      intro k hk
      simp only [S, 𝒢                , 𝒷             ] at hk
      simp only [𝒷             ]
      refine ⟨hk.1.1, ?_⟩
      by_contra hkge
      have hanti := partCountGe_anti p (show j ≤ k by omega)
      omega
    have hcard := 𝒳                   hsub
    rw [𝓖           ] at hcard
    omega

private lemma lt_partCountGe_iff_le_row {n : ℕ} (p : Nat.Partition n) (i : ℕ) {j : ℕ}
    (h1j : 1 ≤ j) (hjn : j ≤ n) :
    i < partCountGe p j ↔ j ≤ row p i := by
  have hmem := 𝔂.mp              (row_filter_eq_Icc p i) j
  simp only [𝒢                , 𝒷             , h1j, hjn, and_self, true_and] at hmem
  exact hmem

private lemma partCountGe_eq_range_row {n : ℕ} (p : Nat.Partition n) {j : ℕ}
    (h1j : 1 ≤ j) (hjn : j ≤ n) :
    partCountGe p j = ((𝒜            n).filter (fun i => j ≤ row p i)).card := by
  have hle : partCountGe p j ≤ n := partCountGe_le_n p j
  have hset : (𝒜            n).filter (fun i => j ≤ row p i) = 𝒜            (partCountGe p j) := by
    ext i
    simp only [𝒢                , 𝒩               ]
    rw [← lt_partCountGe_iff_le_row p i h1j hjn]
    omega
  rw [hset, 𝒶                ]

private lemma partCountGe_succ {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    partCountGe p j = p.parts.count j + partCountGe p (j + 1) := by
  unfold partCountGe
  have hsplit : p.parts.filter (fun x => j ≤ x) =
      p.parts.filter (fun x => x = j) + p.parts.filter (fun x => j + 1 ≤ x) := by
    ext x
    rw [𝔞                 , 𝓒                    , 𝓒                    , 𝓒                    ]
    split_ifs <;> omega
  rw [hsplit, 𝓶                , multiset_count_eq_card_filter]

private lemma partition_eq_of_row_eq {n : ℕ} {p q : Nat.Partition n}
    (hrow : ∀ i : ℕ, row p i = row q i) : p = q := by
  have hge : ∀ j : ℕ, 1 ≤ j → partCountGe p j = partCountGe q j := by
    intro j h1j
    by_cases hjn : j ≤ n
    · rw [partCountGe_eq_range_row p h1j hjn, partCountGe_eq_range_row q h1j hjn]
      congr 1
      apply 𝓷                  
      intro i _
      rw [hrow i]
    · rw [partCountGe_eq_zero_of_gt p (by omega), partCountGe_eq_zero_of_gt q (by omega)]
  have hparts : p.parts = q.parts := by
    ext j
    cases j with
    | zero =>
        have hp0 : 0 ∉ p.parts := fun h => 𝓱             0 (p.parts_pos h)
        have hq0 : 0 ∉ q.parts := fun h => 𝓱             0 (q.parts_pos h)
        rw [𝓮.mpr                      hp0, 𝓮.mpr                      hq0]
    | succ m =>
        have h1 := partCountGe_succ p (m + 1)
        have h2 := partCountGe_succ q (m + 1)
        have hc1 := hge (m + 1) (by omega)
        have hc2 := hge (m + 1 + 1) (by omega)
        omega
  cases p
  cases q
  simp only [Nat.Partition.mk.injEq]
  exact hparts

private lemma shape_eq_rskShape {n : ℕ} (shape : (Fin n → Fin n) → Nat.Partition n)
    (hshape : ∀ w r, r ≤ n →
      let isCover := fun (mark : Fin n → Option (Fin r)) =>
        ∀ i j t, i < j → mark i = some t → mark j = some t → w i ≤ w j
      let covered := fun (mark : Fin n → Option (Fin r)) =>
        (𝒬.filter           fun i => (mark i).isSome = true).card
      (∀ mark, isCover mark → covered mark ≤ ∑ i ∈ 𝒜            r, row (shape w) i) ∧
        ∃ mark, isCover mark ∧ covered mark = ∑ i ∈ 𝒜            r, row (shape w) i)
    (w : Fin n → Fin n) :
    shape w = rskShape w := by
  have hsum_eq : ∀ r ≤ n,
      ∑ i ∈ 𝒜            r, row (shape w) i = ∑ i ∈ 𝒜            r, row (rskShape w) i := by
    intro r hr
    rcases hshape w r hr with ⟨h1_le, mark1, hm1, hc1⟩
    rcases rskShape_covers w r with ⟨h2_le, mark2, hm2, hc2⟩
    have hle1 : ∑ i ∈ 𝒜            r, row (shape w) i ≤ ∑ i ∈ 𝒜            r, row (rskShape w) i := by
      rw [← hc1]
      exact h2_le mark1 hm1
    have hle2 : ∑ i ∈ 𝒜            r, row (rskShape w) i ≤ ∑ i ∈ 𝒜            r, row (shape w) i := by
      rw [← hc2]
      exact h1_le mark2 hm2
    omega
  apply partition_eq_of_row_eq
  intro i
  by_cases hi : i < n
  · have h1 := hsum_eq i (le_of_lt hi)
    have h2 := hsum_eq (i + 1) hi
    rw [𝓔                    , 𝓔                    ] at h2
    omega
  · rw [row_eq_zero_of_ge (shape w) (by omega), row_eq_zero_of_ge (rskShape w) (by omega)]

/-! ### Section 6: Reverse bumping, `insertTWithRow`, and `extractT` -/

private lemma bumpRow_of_forall_le :
    ∀ (r : List ℕ) (x : ℕ), (∀ a ∈ r, a ≤ x) → bumpRow r x = (r ++ [x], none)
  | [], _, _ => rfl
  | a :: rest, x, hall => by
      have ha : a ≤ x := hall a (by simp)
      have hrest : ∀ b ∈ rest, b ≤ x := fun b hb => hall b (𝒪                    a hb)
      unfold bumpRow
      rw [if_neg (by omega), bumpRow_of_forall_le rest x hrest]
      rfl

private lemma bumpRow_mem_x : ∀ (r : List ℕ) (x : ℕ), x ∈ (bumpRow r x).1
  | [], x => by simp [bumpRow]
  | a :: rest, x => by
      unfold bumpRow
      split_ifs
      · simp
      · exact 𝒪                    a (bumpRow_mem_x rest x)

private lemma bumpRow_count :
    ∀ (r : List ℕ) (x v : ℕ),
      match bumpRow r x with
      | (r', none) => r'.count v = r.count v + (if v = x then 1 else 0)
      | (r', some y) => r'.count v + (if v = y then 1 else 0) = r.count v + (if v = x then 1 else 0)
  | [], x, v => by
      simp only [bumpRow, 𝓀              , 𝓙             , beq_iff_eq, 𝓵           ]
      split_ifs <;> omega
  | a :: rest, x, v => by
      unfold bumpRow
      by_cases hlt : x < a
      · rw [if_pos hlt]
        dsimp only
        simp only [𝓀              , beq_iff_eq]
        split_ifs <;> omega
      · rw [if_neg hlt]
        have hih := bumpRow_count rest x v
        cases hres : bumpRow rest x with
        | mk r' ob =>
            rw [hres] at hih
            cases ob with
            | none =>
                dsimp only at hih ⊢
                simp only [𝓀              , beq_iff_eq]
                omega
            | some y =>
                dsimp only at hih ⊢
                simp only [𝓀              , beq_iff_eq]
                omega

private def unbumpRow : List ℕ → ℕ → List ℕ × ℕ
  | [], y => ([], y)
  | [a], y => ([y], a)
  | a :: b :: rest, y =>
      if b < y then
        let res := unbumpRow (b :: rest) y
        (a :: res.1, res.2)
      else
        (y :: b :: rest, a)

private lemma unbumpRow_spec :
    ∀ (r' : List ℕ) (y : ℕ), r'.Pairwise (· ≤ ·) →
      ∀ (a : ℕ) (t : List ℕ), r' = a :: t → a < y →
      (unbumpRow r' y).1.Pairwise (· ≤ ·) ∧
      bumpRow (unbumpRow r' y).1 (unbumpRow r' y).2 = (r', some y) ∧
      a ≤ (unbumpRow r' y).2
  | [], _, _, _, _, h, _ => by simp at h
  | [a], y, _, a0, t, h, hay => by
      rcases 𝒿             h with ⟨rfl, rfl⟩
      refine ⟨by simp [unbumpRow], ?_, le_rfl⟩
      simp [unbumpRow, bumpRow, hay]
  | a :: b :: rest, y, hpw, a0, t, h, hay => by
      rcases 𝒿             h with ⟨rfl, rfl⟩
      rcases 𝒵.mp                  hpw with ⟨ha_le, hbrest⟩
      have hab : a ≤ b := ha_le b (by simp)
      unfold unbumpRow
      split_ifs with hby
      · rcases unbumpRow_spec (b :: rest) y hbrest b rest rfl hby with ⟨hres_pw, hres_bump, hb_le⟩
        have ha_le_res : a ≤ (unbumpRow (b :: rest) y).2 := le_trans hab hb_le
        refine ⟨?_, ?_, ha_le_res⟩
        · refine 𝒵.mpr                  ⟨?_, hres_pw⟩
          intro z hz
          rcases bumpRow_some_spec (unbumpRow (b :: rest) y).1 (unbumpRow (b :: rest) y).2
              (b :: rest) y hres_bump with ⟨hlen, _, j0, hj0, hget_r, _, _, hne_j0⟩
          rcases 𝒴.mp                    hz with ⟨j, hj, rfl⟩
          by_cases hjj0 : j = j0
          · subst hjj0; rw [hget_r]; exact le_of_lt hay
          · rw [← hne_j0 j hj hjj0]
            exact ha_le _ (𝒰                _)
        · dsimp only
          unfold bumpRow
          rw [if_neg (by omega), hres_bump]
      · refine ⟨?_, ?_, le_rfl⟩
        · refine 𝒵.mpr                  ⟨?_, hbrest⟩
          intro z hz
          rcases 𝒽.mp             hz with rfl | hz'
          · omega
          · have hbz : b ≤ z := (𝒵.mp                  hbrest).1 z hz'
            omega
        · unfold bumpRow
          rw [if_pos hay]

private lemma unbumpRow_bumpRow :
    ∀ (r : List ℕ) (x : ℕ) (r' : List ℕ) (y : ℕ),
      r.Pairwise (· ≤ ·) → bumpRow r x = (r', some y) → unbumpRow r' y = (r, x)
  | [], _, _, _, _, h => by simp [bumpRow] at h
  | a :: rest, x, r', y, hpw, h => by
      rcases 𝒵.mp                  hpw with ⟨ha_le, hrest⟩
      unfold bumpRow at h
      split_ifs at h with hxa
      · rcases Prod.mk.inj h with ⟨rfl, hy⟩
        have hay : a = y := 𝒦               hy
        subst hay
        cases rest with
        | nil => rfl
        | cons b t =>
            have hab : a ≤ b := ha_le b (by simp)
            unfold unbumpRow
            rw [if_neg (by omega)]
      · rcases Prod.mk.inj h with ⟨rfl, hy⟩
        have hrec : bumpRow rest x = ((bumpRow rest x).1, some y) := Prod.ext rfl hy
        have hih := unbumpRow_bumpRow rest x (bumpRow rest x).1 y hrest hrec
        rcases bumpRow_some_head rest x (bumpRow rest x).1 y hrec with ⟨c, t, ht, hcx, _⟩
        rcases bumpRow_some_spec rest x (bumpRow rest x).1 y hrec with ⟨_, hxy, _⟩
        have hcy : c < y := lt_of_le_of_lt hcx hxy
        rw [ht] at hih ⊢
        unfold unbumpRow
        rw [if_pos hcy, hih]

private def insertTWithRow : List (List ℕ) → ℕ → List (List ℕ) × ℕ
  | [], x => ([[x]], 0)
  | r :: rest, x =>
      match bumpRow r x with
      | (r', none) => (r' :: rest, 0)
      | (r', some y) =>
          let res := insertTWithRow rest y
          (r' :: res.1, res.2 + 1)

private lemma insertTWithRow_fst : ∀ (T : List (List ℕ)) (x : ℕ),
    (insertTWithRow T x).1 = insertT T x
  | [], _ => rfl
  | r :: rest, x => by
      simp only [insertTWithRow, insertT]
      cases bumpRow r x with
      | mk r' ob =>
          cases ob with
          | none => rfl
          | some y =>
              dsimp only
              rw [insertTWithRow_fst rest y]

private lemma insertTWithRow_snd_le : ∀ (T : List (List ℕ)) (x : ℕ),
    (insertTWithRow T x).2 ≤ T.length
  | [], _ => le_rfl
  | r :: rest, x => by
      simp only [insertTWithRow]
      cases bumpRow r x with
      | mk r' ob =>
          cases ob with
          | none => exact 𝓊           _
          | some y =>
              dsimp only
              have := insertTWithRow_snd_le rest y
              simp; omega

private lemma insertT_flatten_count : ∀ (T : List (List ℕ)) (x v : ℕ),
    (insertT T x).flatten.count v = T.flatten.count v + (if v = x then 1 else 0)
  | [], x, v => by
      simp only [insertT, 𝒸                , 𝓥               , 𝓬              ,
        𝓀              , 𝓙             , 𝓵           ]
      by_cases h : v = x
      · subst h; simp
      · simp [h, beq_false_of_ne (Ne.symm h)]
  | r :: rest, x, v => by
      simp only [insertT]
      have hcnt := bumpRow_count r x v
      cases hres : bumpRow r x with
      | mk r' ob =>
          rw [hres] at hcnt
          cases ob with
          | none =>
              dsimp only at hcnt ⊢
              simp only [𝒸                , 𝓆                ]
              omega
          | some y =>
              dsimp only at hcnt ⊢
              simp only [𝒸                , 𝓆                ]
              have hih := insertT_flatten_count rest y v
              omega

private lemma mem_insertT_head : ∀ (T : List (List ℕ)) (x : ℕ) (s : List ℕ) (rest2 : List (List ℕ)),
    insertT T x = s :: rest2 → x ∈ s
  | [], x, s, rest2, h => by
      simp [insertT] at h
      rw [← h.1]
      simp
  | r :: rest, x, s, rest2, h => by
      rcases insertT_head (r :: rest) x s rest2 h with ⟨hnil, _⟩ | ⟨r0, rest0, heq, hs⟩
      · simp at hnil
      · rcases 𝒿             heq with ⟨rfl, rfl⟩
        rw [hs]
        exact bumpRow_mem_x r x

private def extractT : List (List ℕ) → ℕ → List (List ℕ) × ℕ
  | [], _ => ([], 0)
  | r :: rest, 0 =>
      match r.reverse with
      | [] => (rest, 0)
      | x :: revInit =>
          let init := revInit.reverse
          if init = [] then (rest, x) else (init :: rest, x)
  | r :: rest, k + 1 =>
      let res := extractT rest k
      let u := unbumpRow r res.2
      (u.1 :: res.1, u.2)

private lemma extractT_insertTWithRow : ∀ (T : List (List ℕ)) (x : ℕ), IsSSYT T →
    extractT (insertTWithRow T x).1 (insertTWithRow T x).2 = (T, x)
  | [], x, _ => by
      simp [insertTWithRow, extractT]
  | r :: rest, x, hT => by
      have hr_ne : r ≠ [] := hT.nonempty r (by simp)
      have hr_pw : r.Pairwise (· ≤ ·) := hT.rows_sorted r (by simp)
      have hrest : IsSSYT rest := isSSYT_tail hT
      simp only [insertTWithRow]
      cases hres : bumpRow r x with
      | mk r' ob =>
          cases ob with
          | none =>
              rcases bumpRow_none_spec r x r' hres with ⟨rfl, _⟩
              dsimp only [extractT]
              rw [𝓺                  ]
              simp [hr_ne]
          | some y =>
              dsimp only [extractT]
              rw [extractT_insertTWithRow rest y hrest]
              dsimp only
              rw [unbumpRow_bumpRow r x r' y hr_pw hres]

private def IsCorner (P : List (List ℕ)) (k : ℕ) : Prop :=
  k < P.length ∧ ∀ (hk1 : k + 1 < P.length), P[k + 1].length < (P[k]'(by omega)).length

private lemma extractT_spec : ∀ (k : ℕ) (P : List (List ℕ)),
    IsSSYT P → IsCorner P k →
    IsSSYT (extractT P k).1 ∧ insertTWithRow (extractT P k).1 (extractT P k).2 = (P, k)
  | _, [], _, hc => by
      have := hc.1
      simp at this
  | 0, r :: rest, hP, hc => by
      have hr_ne : r ≠ [] := hP.nonempty r (by simp)
      have hr_pw : r.Pairwise (· ≤ ·) := hP.rows_sorted r (by simp)
      have hrest : IsSSYT rest := isSSYT_tail hP
      cases hrev : r.reverse with
      | nil =>
          exact False.elim (hr_ne (𝔸.mp                       hrev))
      | cons x revInit =>
          have hr_eq : r = revInit.reverse ++ [x] := by
            have := congr_arg 𝔹            hrev
            simpa using this
          have hinit_pw : revInit.reverse.Pairwise (· ≤ ·) := by
            rw [hr_eq] at hr_pw
            exact (𝓉.mp                    hr_pw).1
          have hinit_le : ∀ a ∈ revInit.reverse, a ≤ x := by
            rw [hr_eq] at hr_pw
            intro a ha
            exact (𝓉.mp                    hr_pw).2.2 a ha x (by simp)
          dsimp only [extractT]
          rw [hrev]
          dsimp only
          split_ifs with hinit_nil
          · have hr_sing : r = [x] := by rw [hr_eq, hinit_nil]; rfl
            have hrest_nil : rest = [] := by
              cases hreq : rest with
              | nil => rfl
              | cons s rest2 =>
                  have hs_ne : s ≠ [] := hrest.nonempty s (by rw [hreq]; simp)
                  have hlt : s.length < r.length := by
                    have h := hc.2 (by rw [hreq]; simp)
                    simpa [hreq] using h
                  rw [hr_sing] at hlt
                  exact False.elim (hs_ne (by simpa using hlt))
            subst hrest_nil
            refine ⟨isSSYT_nil, ?_⟩
            simp [insertTWithRow, hr_sing]
          · refine ⟨?_, ?_⟩
            · refine isSSYT_cons hinit_nil hinit_pw hrest ?_
              intro s rest2 hreq
              subst hreq
              have hlt : s.length < r.length := by
                have h := hc.2 (by simp)
                simpa using h
              have hlen_r : r.length = revInit.reverse.length + 1 := by rw [hr_eq]; simp
              refine ⟨by omega, ?_⟩
              intro j hj1 hj2
              have hjr : j < r.length := by omega
              have hget : revInit.reverse[j]'hj1 = r[j]'hjr := by
                simp only [hr_eq]
                rw [𝒥                        hj1]
              rw [hget]
              exact hP.cols_strict 0 (by simp) j hjr hj2
            · simp only [insertTWithRow]
              rw [bumpRow_of_forall_le revInit.reverse x hinit_le, ← hr_eq]
  | k + 1, r :: rest, hP, hc => by
      have hr_ne : r ≠ [] := hP.nonempty r (by simp)
      have hr_pw : r.Pairwise (· ≤ ·) := hP.rows_sorted r (by simp)
      have hrest : IsSSYT rest := isSSYT_tail hP
      have hcrest : IsCorner rest k :=
        ⟨by have := hc.1; simp at this; omega,
         fun hk1 => hc.2 (by simp; omega)⟩
      rcases extractT_spec k rest hrest hcrest with ⟨hrest'_ssyt, hrest'_ins⟩
      let rest' := (extractT rest k).1
      let y := (extractT rest k).2
      have hrest_eq : insertT rest' y = rest := by
        rw [← insertTWithRow_fst, hrest'_ins]
      have hrest_ne : rest ≠ [] := by
        intro hnil
        have := hcrest.1
        simp [hnil] at this
      cases hreq : rest with
      | nil => exact False.elim (hrest_ne hreq)
      | cons s rest2 =>
          have hy_mem_s : y ∈ s := mem_insertT_head rest' y s rest2 (by rw [hrest_eq, hreq])
          rcases 𝒴.mp                    hy_mem_s with ⟨jy, hjy, hget_jy⟩
          have hlen_sr : s.length ≤ r.length := by
            have := hP.lens_anti 0 (by rw [hreq]; simp)
            simpa [hreq] using this
          have hcol_rs : ∀ j (hj1 : j < r.length) (hj2 : j < s.length), r[j]'hj1 < s[j]'hj2 := by
            intro j hj1 hj2
            have := hP.cols_strict 0 (by rw [hreq]; simp) j hj1 (by simpa [hreq] using hj2)
            simpa [hreq] using this
          cases hreq_r : r with
          | nil => exact False.elim (hr_ne hreq_r)
          | cons a rt =>
              have hay : a < y := by
                have hjyr : jy < (a :: rt).length := by rw [← hreq_r]; exact lt_of_lt_of_le hjy hlen_sr
                have h0le : a ≤ (a :: rt)[jy]'hjyr := by
                  have hpw' : (a :: rt).Pairwise (· ≤ ·) := hreq_r ▸ hr_pw
                  exact pairwise_le_getElem hpw' (𝓊           jy) hjyr
                have hlt : (a :: rt)[jy]'hjyr < s[jy]'hjy := by
                  have := hcol_rs jy (hreq_r.symm ▸ hjyr) hjy
                  simpa [hreq_r] using this
                rw [hget_jy] at hlt
                exact lt_of_le_of_lt h0le hlt
              have hr_pw' : (a :: rt).Pairwise (· ≤ ·) := hreq_r ▸ hr_pw
              rcases unbumpRow_spec (a :: rt) y hr_pw' a rt rfl hay with
                ⟨hr'_pw, hr'_bump, _⟩
              let r' := (unbumpRow (a :: rt) y).1
              let x := (unbumpRow (a :: rt) y).2
              rcases bumpRow_some_spec r' x (a :: rt) y hr'_bump with
                ⟨hlen_r', hxy, j0, hj0, hget_r', hget_r, _, hne_j0⟩
              have hr'_ne : r' ≠ [] := by
                intro hnil
                simp [hnil] at hlen_r'
              have hr'_gt_j0 : ∀ t (ht : t < (a :: rt).length), j0 < t → y ≤ (a :: rt)[t]'ht := by
                intro t ht hlt
                have ht' : t < r'.length := hlen_r' ▸ ht
                have hle := pairwise_le_getElem hr'_pw (le_of_lt hlt) ht'
                rw [hget_r'] at hle
                rw [hne_j0 t ht' (by omega)]
                exact hle
              dsimp only [extractT]
              rw [hreq_r] at hr_ne hr_pw hlen_sr hcol_rs
              rw [← hreq]
              change IsSSYT (r' :: rest') ∧ insertTWithRow (r' :: rest') x = ((a :: rt) :: rest, k + 1)
              have hins_eq : insertTWithRow (r' :: rest') x = ((a :: rt) :: rest, k + 1) := by
                simp only [insertTWithRow]
                dsimp only [r', x]
                rw [hr'_bump]
                dsimp only
                rw [hrest'_ins]
              refine ⟨?_, hins_eq⟩
              have hrest'_ssyt' : IsSSYT rest' := hrest'_ssyt
              refine isSSYT_cons hr'_ne hr'_pw hrest'_ssyt' ?_
              intro s' rest2' hrest'_eq
              have hs'_pw : s'.Pairwise (· ≤ ·) := hrest'_ssyt'.rows_sorted s' (by rw [hrest'_eq]; simp)
              have hs_eq : s = (bumpRow s' y).1 := by
                have htmp : insertT (s' :: rest2') y = s :: rest2 := by
                  rw [← hrest'_eq, hrest_eq, hreq]
                rcases insertT_head (s' :: rest2') y s rest2 htmp with ⟨hnil, _⟩ | ⟨s0, r0, heq, hs0⟩
                · simp at hnil
                · rcases 𝒿             heq with ⟨rfl, rfl⟩
                  exact hs0
              cases hsres : bumpRow s' y with
              | mk s_new sob =>
                  have hs_is : s = s_new := by rw [hs_eq, hsres]
                  subst hs_is
                  cases sob with
                  | none =>
                      rcases bumpRow_none_spec s' y s hsres with ⟨hs_app, hs'_le_y⟩
                      have hs'_le_j0 : s'.length ≤ j0 := by
                        by_contra hlt
                        have hj1_lt_s : j0 + 1 < s.length := by rw [hs_app]; simp; omega
                        have hj1_lt_r : j0 + 1 < (a :: rt).length := lt_of_lt_of_le hj1_lt_s hlen_sr
                        have h1 : y ≤ (a :: rt)[j0 + 1]'hj1_lt_r :=
                          hr'_gt_j0 (j0 + 1) hj1_lt_r (by omega)
                        have h2 : (a :: rt)[j0 + 1]'hj1_lt_r < s[j0 + 1]'hj1_lt_s :=
                          hcol_rs (j0 + 1) hj1_lt_r hj1_lt_s
                        have h3 : s[j0 + 1]'hj1_lt_s ≤ y := by
                          simp only [hs_app]
                          by_cases hlt' : j0 + 1 < s'.length
                          · rw [𝒥                        hlt']
                            exact hs'_le_y _ (𝒰                hlt')
                          · have heq : j0 + 1 = s'.length := by omega
                            simp [heq]
                        omega
                      refine ⟨by rw [hs_app] at hlen_sr; simp at hlen_sr; omega, ?_⟩
                      intro j hj1 hj2
                      have hjne : j ≠ j0 := by omega
                      have hjr : j < (a :: rt).length := hlen_r' ▸ hj1
                      have hjs : j < s.length := by rw [hs_app]; simp; omega
                      have hget_r_eq : r'[j]'hj1 = (a :: rt)[j]'hjr := (hne_j0 j hj1 hjne).symm
                      have hget_s_eq : s'[j]'hj2 = s[j]'hjs := by
                        simp only [hs_app]
                        rw [𝒥                        hj2]
                      rw [hget_r_eq, hget_s_eq]
                      exact hcol_rs j hjr hjs
                  | some z =>
                      rcases bumpRow_some_spec s' y s z hsres with
                        ⟨hlen_s, hyz, k0, hk0, hget_s', hget_s, hlt_k0, hne_k0⟩
                      have hk0_le_j0 : k0 ≤ j0 := by
                        by_contra hlt
                        have hj1_le_k0 : j0 + 1 ≤ k0 := by omega
                        have hj1_lt_s' : j0 + 1 < s'.length := lt_of_le_of_lt hj1_le_k0 hk0
                        have hj1_lt_s : j0 + 1 < s.length := hlen_s.symm ▸ hj1_lt_s'
                        have hj1_lt_r : j0 + 1 < (a :: rt).length := lt_of_lt_of_le hj1_lt_s hlen_sr
                        have h1 : y ≤ (a :: rt)[j0 + 1]'hj1_lt_r :=
                          hr'_gt_j0 (j0 + 1) hj1_lt_r (by omega)
                        have h2 : (a :: rt)[j0 + 1]'hj1_lt_r < s[j0 + 1]'hj1_lt_s :=
                          hcol_rs (j0 + 1) hj1_lt_r hj1_lt_s
                        have h3 : s[j0 + 1]'hj1_lt_s ≤ y := by
                          rcases lt_or_eq_of_le hj1_le_k0 with hlt' | heq'
                          · rw [hne_k0 (j0 + 1) hj1_lt_s' (by omega)]
                            exact hlt_k0 (j0 + 1) hlt'
                          · simp only [heq', hget_s]
                            exact le_rfl
                        omega
                      refine ⟨by omega, ?_⟩
                      intro j hj1 hj2
                      by_cases hjj0 : j = j0
                      · subst hjj0
                        rw [hget_r']
                        have hle_s' : s'[k0]'hk0 ≤ s'[j]'hj2 :=
                          pairwise_le_getElem hs'_pw hk0_le_j0 hj2
                        rw [hget_s'] at hle_s'
                        exact lt_of_lt_of_le hyz hle_s'
                      · have hjr : j < (a :: rt).length := hlen_r' ▸ hj1
                        have hjs : j < s.length := hlen_s.symm ▸ hj2
                        have hget_r_eq : r'[j]'hj1 = (a :: rt)[j]'hjr := (hne_j0 j hj1 hjj0).symm
                        have hs_le_s' : s[j]'hjs ≤ s'[j]'hj2 := by
                          by_cases hjk0 : j = k0
                          · subst hjk0; rw [hget_s, hget_s']; exact le_of_lt hyz
                          · rw [hne_k0 j hj2 hjk0]
                        rw [hget_r_eq]
                        exact lt_of_lt_of_le (hcol_rs j hjr hjs) hs_le_s'

/-! ### Section 7: Recording tableau `Q`, `IsSYT`, and the RSK bijection -/

private def appendAtRow : List (List ℕ) → ℕ → ℕ → List (List ℕ)
  | [], _, v => [[v]]
  | r :: rest, 0, v => (r ++ [v]) :: rest
  | r :: rest, k + 1, v => r :: appendAtRow rest k v

private def popAtRow : List (List ℕ) → ℕ → List (List ℕ)
  | [], _ => []
  | r :: rest, 0 =>
      match r.reverse with
      | [] => rest
      | _ :: revInit =>
          let init := revInit.reverse
          if init = [] then rest else init :: rest
  | r :: rest, k + 1 => r :: popAtRow rest k

private def incLen : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | a :: rest, 0 => (a + 1) :: rest
  | a :: rest, k + 1 => a :: incLen rest k

private lemma insertTWithRow_shape :
    ∀ (P : List (List ℕ)) (x : ℕ),
      (insertTWithRow P x).1.map 𝒞           = incLen (P.map 𝒞          ) (insertTWithRow P x).2
  | [], x => rfl
  | r :: rest, x => by
      simp only [insertTWithRow]
      cases hres : bumpRow r x with
      | mk r' ob =>
          cases ob with
          | none =>
              rcases bumpRow_none_spec r x r' hres with ⟨rfl, _⟩
              simp [incLen]
          | some y =>
              rcases bumpRow_some_spec r x r' y hres with ⟨hlen, _⟩
              dsimp only
              simp only [𝓰            , incLen, hlen]
              congr 1
              exact insertTWithRow_shape rest y

private lemma appendAtRow_shape :
    ∀ (Q : List (List ℕ)) (k v : ℕ),
      (appendAtRow Q k v).map 𝒞           = incLen (Q.map 𝒞          ) k
  | [], _, _ => rfl
  | r :: rest, 0, v => by simp [appendAtRow, incLen]
  | r :: rest, k + 1, v => by
      simp only [appendAtRow, 𝓰            , incLen]
      congr 1
      exact appendAtRow_shape rest k v

private lemma incLen_inj :
    ∀ (k : ℕ) (L1 L2 : List ℕ),
      (∀ a ∈ L1, 0 < a) → (∀ a ∈ L2, 0 < a) →
      k ≤ L1.length → k ≤ L2.length →
      incLen L1 k = incLen L2 k → L1 = L2
  | _, [], [], _, _, _, _, _ => rfl
  | 0, [], b :: t2, _, h2, _, _, heq => by
      simp only [incLen, 𝓏              ] at heq
      have hb : 0 < b := h2 b (by simp)
      omega
  | 0, a :: t1, [], h1, _, _, _, heq => by
      simp only [incLen, 𝓏              ] at heq
      have ha : 0 < a := h1 a (by simp)
      omega
  | 0, a :: t1, b :: t2, _, _, _, _, heq => by
      simp only [incLen, 𝓏              ] at heq
      exact congrArg₂ List.cons (by omega) heq.2
  | k + 1, [], _, _, _, hk1, _, _ => by simp at hk1
  | k + 1, _, [], _, _, _, hk2, _ => by simp at hk2
  | k + 1, a :: t1, b :: t2, h1, h2, hk1, hk2, heq => by
      simp only [incLen, 𝓏              ] at heq
      have ht := incLen_inj k t1 t2
        (fun x hx => h1 x (𝒪                    a hx))
        (fun x hx => h2 x (𝒪                    b hx))
        (by simp at hk1; omega) (by simp at hk2; omega) heq.2
      exact congrArg₂ List.cons heq.1 ht

private lemma appendAtRow_flatten_count :
    ∀ (Q : List (List ℕ)) (k v w : ℕ),
      (appendAtRow Q k v).flatten.count w = Q.flatten.count w + (if w = v then 1 else 0)
  | [], _, v, w => by
      simp only [appendAtRow, 𝒸                , 𝓥               , 𝓬              ,
        𝓀              , 𝓙             , 𝓵           ]
      by_cases h : w = v
      · subst h; simp
      · simp [h, beq_false_of_ne (Ne.symm h)]
  | r :: rest, 0, v, w => by
      simp only [appendAtRow, 𝒸                , 𝓆                , 𝓀              , 𝓙             ,
        beq_iff_eq]
      split_ifs <;> omega
  | r :: rest, k + 1, v, w => by
      simp only [appendAtRow, 𝒸                , 𝓆                ]
      rw [appendAtRow_flatten_count rest k v w]
      omega

private lemma appendAtRow_mem_rows :
    ∀ (Q : List (List ℕ)) (k v : ℕ) (r : List ℕ),
      r ∈ appendAtRow Q k v → r ∈ Q ∨ r = [v] ∨ ∃ r0 ∈ Q, r = r0 ++ [v]
  | [], _, v, r, hr => by
      simp [appendAtRow] at hr
      exact Or.inr (Or.inl hr)
  | a :: rest, 0, v, r, hr => by
      simp only [appendAtRow, 𝒽            ] at hr
      rcases hr with rfl | hrest
      · exact Or.inr (Or.inr ⟨a, by simp, rfl⟩)
      · exact Or.inl (𝒪                    a hrest)
  | a :: rest, k + 1, v, r, hr => by
      simp only [appendAtRow, 𝒽            ] at hr
      rcases hr with rfl | hrest
      · exact Or.inl (by simp)
      · rcases appendAtRow_mem_rows rest k v r hrest with h1 | h2 | ⟨r0, hr0, h3⟩
        · exact Or.inl (𝒪                    a h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨r0, 𝒪                    a hr0, h3⟩)

private lemma getElem_appendAtRow :
    ∀ (Q : List (List ℕ)) (k : ℕ), k ≤ Q.length →
    ∀ (v i j : ℕ)
      (hi : i < (appendAtRow Q k v).length)
      (hj : j < ((appendAtRow Q k v)[i]'hi).length),
      (∃ (hiQ : i < Q.length) (hjQ : j < (Q[i]'hiQ).length),
        ((appendAtRow Q k v)[i]'hi)[j]'hj = (Q[i]'hiQ)[j]'hjQ) ∨
      (i = k ∧ (∀ hkQ : k < Q.length, j = (Q[k]'hkQ).length) ∧
        ((appendAtRow Q k v)[i]'hi)[j]'hj = v)
  | [], k, hk, v, i, j, hi, hj => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [appendAtRow, 𝓈                    ] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [appendAtRow, 𝓇                     , 𝓈                    ] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      exact Or.inr ⟨rfl, fun h => by simp at h, rfl⟩
  | r :: rest, 0, _, v, i, j, hi, hj => by
      cases i with
      | zero =>
          simp only [appendAtRow, 𝓇                     ] at hj ⊢
          by_cases hjr : j < r.length
          · refine Or.inl ⟨by simp, hjr, ?_⟩
            rw [𝒥                        hjr]
          · have hjeq : j = r.length := by simp at hj; omega
            subst hjeq
            refine Or.inr ⟨trivial, fun _ => rfl, ?_⟩
            rw [𝒯                         le_rfl]
            simp
      | succ m =>
          exact Or.inl ⟨by simp [appendAtRow] at hi; simp; omega, by simpa [appendAtRow] using hj, rfl⟩
  | r :: rest, k + 1, hk, v, i, j, hi, hj => by
      cases i with
      | zero =>
          exact Or.inl ⟨by simp, hj, rfl⟩
      | succ m =>
          have hk' : k ≤ rest.length := by simp at hk; omega
          have hi' : m < (appendAtRow rest k v).length := by simp [appendAtRow] at hi; omega
          have hj' : j < ((appendAtRow rest k v)[m]'hi').length := hj
          rcases getElem_appendAtRow rest k hk' v m j hi' hj' with
            ⟨hiQ, hjQ, hval⟩ | ⟨rfl, hlen, hval⟩
          · exact Or.inl ⟨by simp; omega, hjQ, hval⟩
          · refine Or.inr ⟨rfl, fun hkQ => hlen (by simp at hkQ; omega), hval⟩

private structure IsSYT (Q : List (List ℕ)) (m : ℕ) : Prop where
  ssyt : IsSSYT Q
  rows_strict : ∀ r ∈ Q, r.Pairwise (· < ·)
  content : ∀ v : ℕ, Q.flatten.count v = if v < m then 1 else 0

private lemma isSYT_nil : IsSYT [] 0 where
  ssyt := isSSYT_nil
  rows_strict := by simp
  content := fun v => by simp

private lemma isSYT_mem_lt {Q : List (List ℕ)} {m : ℕ} (hQ : IsSYT Q m)
    {r : List ℕ} (hr : r ∈ Q) {a : ℕ} (ha : a ∈ r) : a < m := by
  have hmem : a ∈ Q.flatten := 𝓑.mpr                ⟨r, hr, ha⟩
  have hpos : 0 < Q.flatten.count a := 𝓋.mpr                  hmem
  rw [hQ.content a] at hpos
  split_ifs at hpos with hlt
  · exact hlt
  · omega

private lemma isSYT_zero_eq_nil {Q : List (List ℕ)} (hQ : IsSYT Q 0) : Q = [] := by
  cases Q with
  | nil => rfl
  | cons r rest =>
      have hne : r ≠ [] := hQ.ssyt.nonempty r (by simp)
      cases r with
      | nil => exact False.elim (hne rfl)
      | cons a t =>
          have hlt := isSYT_mem_lt hQ (by simp) (by simp : a ∈ a :: t)
          omega

private lemma isSYT_appendAtRow {P Q : List (List ℕ)} {m x : ℕ}
    (hP : IsSSYT P) (hQ : IsSYT Q m) (hshape : P.map 𝒞           = Q.map 𝒞          ) :
    IsSYT (appendAtRow Q (insertTWithRow P x).2 m) (m + 1) := by
  let k := (insertTWithRow P x).2
  let P' := (insertTWithRow P x).1
  let Q' := appendAtRow Q k m
  have hP'_ssyt : IsSSYT P' := by
    change IsSSYT (insertTWithRow P x).1
    rw [insertTWithRow_fst]
    exact isSSYT_insertT P x hP
  have hshape' : P'.map 𝒞           = Q'.map 𝒞           := by
    change (insertTWithRow P x).1.map 𝒞           = (appendAtRow Q k m).map 𝒞          
    rw [insertTWithRow_shape, appendAtRow_shape, hshape]
  have hlen_eq : P'.length = Q'.length := by
    have := congr_arg 𝒞           hshape'
    simpa using this
  have hlen_i : ∀ i (hi : i < Q'.length), Q'[i].length = (P'[i]'(hlen_eq.symm ▸ hi)).length := by
    intro i hi
    have h1 : (Q'.map 𝒞          )[i]'(by simp [hi]) = Q'[i].length := by simp
    have h2 : (P'.map 𝒞          )[i]'(by simp [hlen_eq, hi]) =
        (P'[i]'(hlen_eq.symm ▸ hi)).length := by simp
    rw [← h1, ← h2]
    congr 1
    exact hshape'.symm
  have hk_le : k ≤ Q.length := by
    have hPQ : P.length = Q.length := by
      have := congr_arg 𝒞           hshape
      simpa using this
    rw [← hPQ]
    exact insertTWithRow_snd_le P x
  have hrows_strict : ∀ r ∈ Q', r.Pairwise (· < ·) := by
    intro r hr
    rcases appendAtRow_mem_rows Q k m r hr with h1 | rfl | ⟨r0, hr0, rfl⟩
    · exact hQ.rows_strict r h1
    · simp
    · rw [𝓉                   ]
      refine ⟨hQ.rows_strict r0 hr0, by simp, ?_⟩
      intro a ha b hb
      simp at hb; subst hb
      exact isSYT_mem_lt hQ hr0 ha
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hrows_strict, ?_⟩
  · intro r hr
    rcases 𝒴.mp                    hr with ⟨i, hi, rfl⟩
    have hne : P'[i]'(hlen_eq.symm ▸ hi) ≠ [] := hP'_ssyt.nonempty _ (𝒰                _)
    intro hemp
    have : (P'[i]'(hlen_eq.symm ▸ hi)).length = 0 := by
      rw [← hlen_i i hi, hemp]; rfl
    exact hne (𝓪                             this)
  · intro r hr
    exact (hrows_strict r hr).imp (fun h => le_of_lt h)
  · intro i hi
    rw [hlen_i (i + 1) hi, hlen_i i (𝓿                 hi)]
    exact hP'_ssyt.lens_anti i (hlen_eq.symm ▸ hi)
  · intro i hi j hj1 hj2
    have h1 := getElem_appendAtRow Q k hk_le m i j (𝓿                 hi) hj1
    have h2 := getElem_appendAtRow Q k hk_le m (i + 1) j hi hj2
    rcases h1 with ⟨hiQ1, hjQ1, hval1⟩ | ⟨rfl, hlen1, _⟩
    · rcases h2 with ⟨hiQ2, hjQ2, hval2⟩ | ⟨_, _, hval2⟩
      · rw [hval1, hval2]
        exact hQ.ssyt.cols_strict i hiQ2 j hjQ1 hjQ2
      · rw [hval1, hval2]
        exact isSYT_mem_lt hQ (𝒰                hiQ1) (𝒰                hjQ1)
    · exfalso
      rcases h2 with ⟨hiQ2, hjQ2, _⟩ | ⟨heq, _, _⟩
      · have hkQ : k < Q.length := by omega
        have hjeq : j = (Q[k]'hkQ).length := hlen1 hkQ
        have hanti : (Q[k + 1]'hiQ2).length ≤ (Q[k]'hkQ).length := hQ.ssyt.lens_anti k hiQ2
        omega
      · omega
  · intro v
    change (appendAtRow Q k m).flatten.count v = if v < m + 1 then 1 else 0
    rw [appendAtRow_flatten_count, hQ.content v]
    by_cases hvm : v < m
    · have hne : v ≠ m := by omega
      have hlt : v < m + 1 := by omega
      simp [hvm, hne, hlt]
    · by_cases heq : v = m
      · subst heq
        simp
      · have hnot : ¬ v < m + 1 := by omega
        simp [hvm, heq, hnot]

private def findMaxRow : List (List ℕ) → ℕ → ℕ
  | [], _ => 0
  | r :: rest, m => if m ∈ r then 0 else findMaxRow rest m + 1

private lemma findMaxRow_appendAtRow :
    ∀ (Q : List (List ℕ)) (k m : ℕ),
      (∀ r ∈ Q, m ∉ r) → k ≤ Q.length → findMaxRow (appendAtRow Q k m) m = k
  | [], k, m, _, hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp [appendAtRow, findMaxRow]
  | r :: rest, 0, m, _, _ => by
      simp [appendAtRow, findMaxRow]
  | r :: rest, k + 1, m, hnot, hk => by
      have hr : m ∉ r := hnot r (by simp)
      have hrest : ∀ s ∈ rest, m ∉ s := fun s hs => hnot s (𝒪                    r hs)
      simp only [appendAtRow, findMaxRow, hr, ↓reduceIte]
      rw [findMaxRow_appendAtRow rest k m hrest (by simp at hk; omega)]

private lemma popAtRow_appendAtRow :
    ∀ (Q : List (List ℕ)) (k m : ℕ),
      (∀ r ∈ Q, r ≠ []) → k ≤ Q.length → popAtRow (appendAtRow Q k m) k = Q
  | [], k, m, _, hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp [appendAtRow, popAtRow]
  | r :: rest, 0, m, hne, _ => by
      have hr : r ≠ [] := hne r (by simp)
      simp [appendAtRow, popAtRow, hr]
  | r :: rest, k + 1, m, hne, hk => by
      have hrest : ∀ s ∈ rest, s ≠ [] := fun s hs => hne s (𝒪                    r hs)
      simp only [appendAtRow, popAtRow]
      rw [popAtRow_appendAtRow rest k m hrest (by simp at hk; omega)]

private lemma findMaxRow_mem :
    ∀ (Q : List (List ℕ)) (m : ℕ), m ∈ Q.flatten →
      ∃ hk : findMaxRow Q m < Q.length, m ∈ Q[findMaxRow Q m]'hk
  | [], m, hm => by simp at hm
  | r :: rest, m, hm => by
      simp only [findMaxRow]
      by_cases hmr : m ∈ r
      · simp only [hmr, ↓reduceIte]
        exact ⟨by simp, hmr⟩
      · simp only [hmr, ↓reduceIte]
        have hm' : m ∈ rest.flatten := by
          simp only [𝒸                , 𝓫              ] at hm
          rcases hm with h1 | h2
          · exact False.elim (hmr h1)
          · exact h2
        rcases findMaxRow_mem rest m hm' with ⟨hk, hmem⟩
        exact ⟨by simp; omega, hmem⟩

private lemma last_eq_of_strict_max {r : List ℕ} {m : ℕ}
    (hpw : r.Pairwise (· < ·)) (hmem : m ∈ r) (hle : ∀ a ∈ r, a ≤ m) :
    ∃ init, r = init ++ [m] := by
  induction r with
  | nil => simp at hmem
  | cons a t ih =>
      rcases 𝒵.mp                  hpw with ⟨ha_lt, ht_pw⟩
      rcases 𝒽.mp             hmem with rfl | hmt
      · cases t with
        | nil => exact ⟨[], rfl⟩
        | cons b t' =>
            have h1 : m < b := ha_lt b (by simp)
            have h2 : b ≤ m := hle b (by simp)
            omega
      · rcases ih ht_pw hmt (fun x hx => hle x (𝒪                    a hx)) with ⟨init, rfl⟩
        exact ⟨a :: init, rfl⟩

private lemma appendAtRow_popAtRow_and_isSYT :
    ∀ (k : ℕ) (Q : List (List ℕ)) (m : ℕ), IsSSYT Q →
      (∀ r ∈ Q, r.Pairwise (· < ·)) →
      (hc : IsCorner Q k) →
      (∃ init, Q[k]'hc.1 = init ++ [m]) →
      IsSSYT (popAtRow Q k) ∧
      (∀ r ∈ popAtRow Q k, r.Pairwise (· < ·)) ∧
      appendAtRow (popAtRow Q k) k m = Q ∧
      k ≤ (popAtRow Q k).length
  | _, [], _, _, _, hc, _ => by have := hc.1; simp at this
  | 0, r :: rest, m, hQ, hstrict, hc, ⟨init, hinit⟩ => by
      have hr_strict : r.Pairwise (· < ·) := hstrict r (by simp)
      have hrest_ssyt : IsSSYT rest := isSSYT_tail hQ
      have hrest_strict : ∀ s ∈ rest, s.Pairwise (· < ·) :=
        fun s hs => hstrict s (𝒪                    r hs)
      have hr_eq : r = init ++ [m] := hinit
      have hinit_strict : init.Pairwise (· < ·) := by
        rw [hr_eq] at hr_strict
        exact (𝓉.mp                    hr_strict).1
      simp only [popAtRow, hr_eq, 𝓺                  , 𝔶                     , 𝔵                    ,
        𝔷                   ]
      split_ifs with hnil
      · subst hnil
        have hrest_nil : rest = [] := by
          cases hreq : rest with
          | nil => rfl
          | cons s rest2 =>
              have hs_ne : s ≠ [] := hrest_ssyt.nonempty s (by rw [hreq]; simp)
              have hlt : s.length < r.length := by
                have := hc.2 (by rw [hreq]; simp)
                simpa [hreq] using this
              rw [hr_eq] at hlt
              exact False.elim (hs_ne (by simpa using hlt))
        subst hrest_nil
        refine ⟨isSSYT_nil, by simp, ?_, le_rfl⟩
        simp [appendAtRow]
      · refine ⟨?_, ?_, ?_, 𝓊           _⟩
        · refine isSSYT_cons hnil (hinit_strict.imp (fun h => le_of_lt h)) hrest_ssyt ?_
          intro s rest2 hreq
          subst hreq
          have hlt : s.length < r.length := by
            have := hc.2 (by simp)
            simpa using this
          have hlen_r : r.length = init.length + 1 := by rw [hr_eq]; simp
          refine ⟨by omega, ?_⟩
          intro j hj1 hj2
          have hjr : j < r.length := by omega
          have hget : init[j]'hj1 = r[j]'hjr := by
            simp only [hr_eq]
            rw [𝒥                        hj1]
          rw [hget]
          exact hQ.cols_strict 0 (by simp) j hjr hj2
        · intro s hs
          rcases 𝒽.mp             hs with rfl | hs'
          · exact hinit_strict
          · exact hrest_strict s hs'
        · simp [appendAtRow]
  | k + 1, r :: rest, m, hQ, hstrict, hc, ⟨init, hinit⟩ => by
      have hr_ne : r ≠ [] := hQ.nonempty r (by simp)
      have hr_strict : r.Pairwise (· < ·) := hstrict r (by simp)
      have hrest_ssyt : IsSSYT rest := isSSYT_tail hQ
      have hrest_strict : ∀ s ∈ rest, s.Pairwise (· < ·) :=
        fun s hs => hstrict s (𝒪                    r hs)
      have hcrest : IsCorner rest k :=
        ⟨by have := hc.1; simp at this; omega,
         fun hk1 => hc.2 (by simp; omega)⟩
      rcases appendAtRow_popAtRow_and_isSYT k rest m hrest_ssyt hrest_strict hcrest ⟨init, hinit⟩ with
        ⟨hp_ssyt, hp_strict, hp_app, hp_kle⟩
      refine ⟨?_, ?_, ?_, by simp [popAtRow]; omega⟩
      · refine isSSYT_cons hr_ne (hr_strict.imp (fun h => le_of_lt h)) hp_ssyt ?_
        intro s' rest2' hreq'
        have hrest_eq : rest = appendAtRow (s' :: rest2') k m := by
          rw [← hreq', hp_app]
        have hrest_ne : rest ≠ [] := by
          intro hnil; have := hcrest.1; simp [hnil] at this
        cases hrest_c : rest with
        | nil => exact False.elim (hrest_ne hrest_c)
        | cons s rest2 =>
            have hlen_sr : s.length ≤ r.length := by
              have := hQ.lens_anti 0 (by rw [hrest_c]; simp)
              simpa [hrest_c] using this
            have hcol_rs : ∀ j (hj1 : j < r.length) (hj2 : j < s.length), r[j]'hj1 < s[j]'hj2 := by
              intro j hj1 hj2
              have := hQ.cols_strict 0 (by rw [hrest_c]; simp) j hj1 (by simpa [hrest_c] using hj2)
              simpa [hrest_c] using this
            have hs_rel : s = s' ∨ s = s' ++ [m] := by
              cases k with
              | zero =>
                  simp only [appendAtRow] at hrest_eq
                  rw [hrest_c] at hrest_eq
                  exact Or.inr (𝒿             hrest_eq).1
              | succ k' =>
                  simp only [appendAtRow] at hrest_eq
                  rw [hrest_c] at hrest_eq
                  exact Or.inl (𝒿             hrest_eq).1
            rcases hs_rel with rfl | rfl
            · exact ⟨hlen_sr, hcol_rs⟩
            · refine ⟨by simp at hlen_sr; omega, ?_⟩
              intro j hj1 hj2
              have hjs : j < (s' ++ [m]).length := by simp; omega
              have hget : s'[j]'hj2 = (s' ++ [m])[j]'hjs := by
                rw [𝒥                        hj2]
              rw [hget]
              exact hcol_rs j hj1 hjs
      · intro s hs
        simp only [popAtRow, 𝒽            ] at hs
        rcases hs with rfl | hs'
        · exact hr_strict
        · exact hp_strict s hs'
      · simp only [popAtRow, appendAtRow, hp_app]

private lemma findMaxRow_spec {Q : List (List ℕ)} {m : ℕ} (hQ : IsSYT Q (m + 1)) :
    let k := findMaxRow Q m
    IsCorner Q k ∧ IsSYT (popAtRow Q k) m ∧
    appendAtRow (popAtRow Q k) k m = Q ∧ k ≤ (popAtRow Q k).length := by
  have hm_cnt : Q.flatten.count m = 1 := by simp [hQ.content m]
  have hm_mem : m ∈ Q.flatten := 𝓋.mp                  (by omega)
  rcases findMaxRow_mem Q m hm_mem with ⟨hk_lt, hm_row⟩
  let k := findMaxRow Q m
  have hrow_strict : (Q[k]'hk_lt).Pairwise (· < ·) := hQ.rows_strict _ (𝒰                hk_lt)
  have hrow_le : ∀ a ∈ Q[k]'hk_lt, a ≤ m := by
    intro a ha
    have := isSYT_mem_lt hQ (𝒰                hk_lt) ha
    omega
  rcases last_eq_of_strict_max hrow_strict hm_row hrow_le with ⟨init, hinit⟩
  have hcorner : IsCorner Q k := by
    refine ⟨hk_lt, ?_⟩
    intro hk1
    by_contra hge
    have hle : (Q[k]'hk_lt).length ≤ (Q[k + 1]'hk1).length := by omega
    have hj_lt_k : init.length < (Q[k]'hk_lt).length := by rw [hinit]; simp
    have hj_lt_k1 : init.length < (Q[k + 1]'hk1).length := lt_of_lt_of_le hj_lt_k hle
    have hlt := hQ.ssyt.cols_strict k hk1 init.length hj_lt_k hj_lt_k1
    have hget : (Q[k]'hk_lt)[init.length]'hj_lt_k = m := by
      simp [hinit]
    rw [hget] at hlt
    have hbound := isSYT_mem_lt hQ (𝒰                hk1) (𝒰                hj_lt_k1)
    omega
  rcases appendAtRow_popAtRow_and_isSYT k Q m hQ.ssyt hQ.rows_strict hcorner ⟨init, hinit⟩ with
    ⟨hp_ssyt, hp_strict, hp_app, hp_kle⟩
  refine ⟨hcorner, ⟨hp_ssyt, hp_strict, ?_⟩, hp_app, hp_kle⟩
  intro v
  have hcnt := appendAtRow_flatten_count (popAtRow Q k) k m v
  rw [hp_app, hQ.content v] at hcnt
  dsimp only [k] at hcnt
  by_cases hvm : v < m
  · have hne : v ≠ m := by omega
    have hlt : v < m + 1 := by omega
    simp [hvm, hne, hlt] at hcnt ⊢
    omega
  · by_cases heq : v = m
    · subst heq
      simp at hcnt ⊢
      omega
    · have hnot : ¬ v < m + 1 := by omega
      simp [hvm, heq, hnot] at hcnt ⊢
      omega

private def rskForward : ∀ (m : ℕ), (Fin m → ℕ) → List (List ℕ) × List (List ℕ)
  | 0, _ => ([], [])
  | m + 1, f =>
      let prev := rskForward m (fun i => f i.castSucc)
      let ins := insertTWithRow prev.1 (f (Fin.last m))
      (ins.1, appendAtRow prev.2 ins.2 m)

private def rskBackward : ∀ (m : ℕ), List (List ℕ) × List (List ℕ) → Fin m → ℕ
  | 0, _, i => Fin.elim0 i
  | m + 1, pq, i =>
      let k := findMaxRow pq.2 m
      let ext := extractT pq.1 k
      let Q' := popAtRow pq.2 k
      Fin.lastCases ext.2 (fun j => rskBackward m (ext.1, Q') j) i

private lemma rskForward_fst_eq_rskP :
    ∀ (m : ℕ) (f : Fin m → ℕ), (rskForward m f).1 = rskP (𝓢         f)
  | 0, _ => by simp [rskForward, rskP]
  | m + 1, f => by
      simp only [rskForward, insertTWithRow_fst]
      rw [rskForward_fst_eq_rskP m (fun i => f i.castSucc)]
      rw [𝔾              ]
      simp [rskP]

private lemma rskForward_spec :
    ∀ (m : ℕ) (f : Fin m → ℕ),
      IsSSYT (rskForward m f).1 ∧
      IsSYT (rskForward m f).2 m ∧
      (rskForward m f).1.map 𝒞           = (rskForward m f).2.map 𝒞           ∧
      ∀ v : ℕ, (rskForward m f).1.flatten.count v = (𝒬.filter           (fun i : Fin m => f i = v)).card
  | 0, f => by
      refine ⟨isSSYT_nil, isSYT_nil, rfl, fun v => by simp [rskForward]⟩
  | m + 1, f => by
      rcases rskForward_spec m (fun i => f i.castSucc) with ⟨hP, hQ, hsh, hcnt⟩
      simp only [rskForward]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [insertTWithRow_fst]
        exact isSSYT_insertT _ _ hP
      · exact isSYT_appendAtRow hP hQ hsh
      · rw [insertTWithRow_shape, appendAtRow_shape, hsh]
      · intro v
        rw [insertTWithRow_fst, insertT_flatten_count, hcnt v]
        have hsplit : (𝒬.filter           (fun i : Fin (m + 1) => f i = v)).card =
            (𝒬.filter           (fun i : Fin m => f i.castSucc = v)).card +
            (if v = f (Fin.last m) then 1 else 0) := by
          have huniv : (𝒬           : Finset (Fin (m + 1))) =
              insert (Fin.last m) (𝒬.map           Fin.castSuccEmb) := by
            ext i
            simp only [𝒱              , 𝔫                , 𝔁             , Fin.castSuccEmb_apply,
              true_iff]
            exact Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, trivial, rfl⟩) i
          rw [huniv, 𝓴                   ]
          have hnot : Fin.last m ∉ (𝒬.map           Fin.castSuccEmb).filter (fun i => f i = v) := by
            simp only [𝒢                , 𝔁             , 𝒱              , true_and,
              Fin.castSuccEmb_apply, not_and]
            intro ⟨j, hj⟩ _
            exact Fin.castSucc_ne_last j hj
          have hmap_card : ((𝒬.map           Fin.castSuccEmb).filter (fun i => f i = v)).card =
              (𝒬.filter           (fun i : Fin m => f i.castSucc = v)).card := by
            rw [𝔭                , 𝔰              ]
            rfl
          by_cases hfv : f (Fin.last m) = v
          · have hvf : v = f (Fin.last m) := hfv.symm
            rw [if_pos hfv, if_pos hvf, 𝓨                            hnot, hmap_card]
          · have hvf : v ≠ f (Fin.last m) := Ne.symm hfv
            rw [if_neg hfv, if_neg hvf, hmap_card, Nat.add_zero]
        exact hsplit.symm

private lemma rskBackward_rskForward :
    ∀ (m : ℕ) (f : Fin m → ℕ), rskBackward m (rskForward m f) = f
  | 0, f => by
      funext i
      exact Fin.elim0 i
  | m + 1, f => by
      rcases rskForward_spec m (fun i => f i.castSucc) with ⟨hP, hQ, hsh, _⟩
      let prev := rskForward m (fun i => f i.castSucc)
      let ins := insertTWithRow prev.1 (f (Fin.last m))
      have hPQ_len : prev.1.length = prev.2.length := by
        have := congr_arg 𝒞           hsh
        simpa using this
      have hk_le : ins.2 ≤ prev.2.length := by
        rw [← hPQ_len]
        exact insertTWithRow_snd_le prev.1 (f (Fin.last m))
      have hnot_m : ∀ r ∈ prev.2, m ∉ r := fun r hr hm =>
        𝓱             m (isSYT_mem_lt hQ hr hm)
      have hfind : findMaxRow (appendAtRow prev.2 ins.2 m) m = ins.2 :=
        findMaxRow_appendAtRow prev.2 ins.2 m hnot_m hk_le
      have hext : extractT ins.1 ins.2 = (prev.1, f (Fin.last m)) :=
        extractT_insertTWithRow prev.1 (f (Fin.last m)) hP
      have hpop : popAtRow (appendAtRow prev.2 ins.2 m) ins.2 = prev.2 :=
        popAtRow_appendAtRow prev.2 ins.2 m hQ.ssyt.nonempty hk_le
      have hih : rskBackward m prev = fun j => f j.castSucc :=
        rskBackward_rskForward m (fun j => f j.castSucc)
      funext i
      change Fin.lastCases (extractT ins.1 (findMaxRow (appendAtRow prev.2 ins.2 m) m)).2
        (fun j => rskBackward m
          ((extractT ins.1 (findMaxRow (appendAtRow prev.2 ins.2 m) m)).1,
           popAtRow (appendAtRow prev.2 ins.2 m) (findMaxRow (appendAtRow prev.2 ins.2 m) m)) j) i = f i
      rw [hfind, hext, hpop]
      dsimp only
      have hih' : ∀ j : Fin m, rskBackward m (prev.1, prev.2) j = f j.castSucc :=
        fun j => congr_fun hih j
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        simp [hih' j]

private lemma isCorner_of_same_shape {P Q : List (List ℕ)} {k : ℕ}
    (hsh : P.map 𝒞           = Q.map 𝒞          ) (hc : IsCorner Q k) : IsCorner P k := by
  have hlen : P.length = Q.length := by
    have := congr_arg 𝒞           hsh
    simpa using this
  have hget : ∀ i (hi : i < P.length), P[i].length = (Q[i]'(hlen ▸ hi)).length := by
    intro i hi
    have h1 : (P.map 𝒞          )[i]'(by simp [hi]) = P[i].length := by simp
    have hiQ : i < Q.length := hlen ▸ hi
    have h2 : (Q.map 𝒞          )[i]'(by simp [hiQ]) = (Q[i]'hiQ).length := by simp
    rw [← h1, ← h2]
    congr 1
  refine ⟨hlen.symm ▸ hc.1, fun hk1 => ?_⟩
  rw [hget (k + 1) hk1, hget k (by omega)]
  exact hc.2 (by omega)

private lemma rskForward_rskBackward :
    ∀ (m : ℕ) (P Q : List (List ℕ)),
      IsSSYT P → IsSYT Q m → P.map 𝒞           = Q.map 𝒞           →
      rskForward m (rskBackward m (P, Q)) = (P, Q)
  | 0, P, Q, _, hQ, hsh => by
      have hQ0 : Q = [] := isSYT_zero_eq_nil hQ
      subst hQ0
      have hP0 : P = [] := 𝕄.mp                   hsh
      subst hP0
      rfl
  | m + 1, P, Q, hP, hQ, hsh => by
      rcases findMaxRow_spec hQ with ⟨hcQ, hQ'_syt, hQ_app, hk_le_Q'⟩
      let k := findMaxRow Q m
      have hcP : IsCorner P k := isCorner_of_same_shape hsh hcQ
      rcases extractT_spec k P hP hcP with ⟨hP'_ssyt, hP'_ins⟩
      let P' := (extractT P k).1
      let x := (extractT P k).2
      let Q' := popAtRow Q k
      have hk_le_P' : k ≤ P'.length := by
        have h1 : k = (insertTWithRow P' x).2 := (congr_arg Prod.snd hP'_ins).symm
        rw [h1]
        exact insertTWithRow_snd_le P' x
      have hsh' : P'.map 𝒞           = Q'.map 𝒞           := by
        have hinc : incLen (P'.map 𝒞          ) k = incLen (Q'.map 𝒞          ) k := by
          have h1 : P.map 𝒞           = incLen (P'.map 𝒞          ) k := by
            have := insertTWithRow_shape P' x
            rw [hP'_ins] at this
            exact this
          have h2 : Q.map 𝒞           = incLen (Q'.map 𝒞          ) k := by
            have := appendAtRow_shape Q' k m
            rw [hQ_app] at this
            exact this
          rw [← h1, ← h2, hsh]
        refine incLen_inj k (P'.map 𝒞          ) (Q'.map 𝒞          ) ?_ ?_
          (by simp; exact hk_le_P') (by simp; exact hk_le_Q') hinc
        · intro a ha
          rcases 𝓅.mp            ha with ⟨r, hr, rfl⟩
          exact 𝓂.mpr                   (hP'_ssyt.nonempty r hr)
        · intro a ha
          rcases 𝓅.mp            ha with ⟨r, hr, rfl⟩
          exact 𝓂.mpr                   (hQ'_syt.ssyt.nonempty r hr)
      have hih : rskForward m (rskBackward m (P', Q')) = (P', Q') :=
        rskForward_rskBackward m P' Q' hP'_ssyt hQ'_syt hsh'
      have hcast : (fun j : Fin m => rskBackward (m + 1) (P, Q) j.castSucc) =
          rskBackward m (P', Q') := by
        funext j
        simp [rskBackward, k, P', Q']
      have hlast : rskBackward (m + 1) (P, Q) (Fin.last m) = x := by
        simp [rskBackward, k, x]
      simp only [rskForward, hcast, hlast, hih]
      change ((insertTWithRow P' x).1, appendAtRow Q' (insertTWithRow P' x).2 m) = (P, Q)
      rw [hP'_ins]
      exact Prod.ext rfl hQ_app

/-! ### Section 8: Bridge to `cells`, `kostka`, `numSYT`, and `OMA.solution` -/

private lemma row_anti {n : ℕ} (μ : Nat.Partition n) {i1 i2 : ℕ} (h : i1 ≤ i2) :
    row μ i2 ≤ row μ i1 := by
  unfold row
  apply 𝒳                  
  intro j hj
  simp only [𝒢                ] at hj ⊢
  exact ⟨hj.1, lt_of_le_of_lt h hj.2⟩

private lemma row_le_n {n : ℕ} (μ : Nat.Partition n) (i : ℕ) : row μ i ≤ n := by
  unfold row
  have h := 𝒳                  
    (𝓘                    (fun j => i < (μ.parts.filter (fun x => j ≤ x)).card) (𝓃          1 n))
  rw [𝓖           ] at h
  omega

private def numRows {n : ℕ} (μ : Nat.Partition n) : ℕ :=
  ((𝒜            n).filter (fun i => 0 < row μ i)).card

private def shapeList {n : ℕ} (μ : Nat.Partition n) : List ℕ :=
  (𝓭          (numRows μ)).map (row μ)

private lemma numRows_le_n {n : ℕ} (μ : Nat.Partition n) : numRows μ ≤ n := by
  unfold numRows
  have h := 𝒳                   (𝓘                    (fun i => 0 < row μ i) (𝒜            n))
  rw [𝒶                ] at h
  exact h

private lemma lt_numRows_iff {n : ℕ} (μ : Nat.Partition n) (i : ℕ) :
    i < numRows μ ↔ 0 < row μ i := by
  let S := (𝒜            n).filter (fun k => 0 < row μ k)
  have hScard : S.card = numRows μ := rfl
  have hS : S = 𝒜            (numRows μ) := by
    rw [← hScard]
    ext k
    constructor
    · intro hk
      have hk' : k < n ∧ 0 < row μ k := by
        simpa [S, 𝒢                , 𝒩               ] using hk
      rw [𝒩               ]
      have hsub : 𝒜            (k + 1) ⊆ S := by
        intro j hj
        rw [𝒩               ] at hj
        simp only [S, 𝒢                , 𝒩               ]
        exact ⟨by omega, lt_of_lt_of_le hk'.2 (row_anti μ (by omega))⟩
      have hcard := 𝒳                   hsub
      rw [𝒶                ] at hcard
      omega
    · intro hk
      rw [𝒩               ] at hk
      have hkn : k < n := lt_of_lt_of_le hk (by rw [hScard]; exact numRows_le_n μ)
      simp only [S, 𝒢                , 𝒩               ]
      refine ⟨hkn, ?_⟩
      by_contra hzero
      have hsub : S ⊆ 𝒜            k := by
        intro j hj
        simp only [S, 𝒢                , 𝒩               ] at hj
        rw [𝒩               ]
        by_contra hjk
        have hanti := row_anti μ (show k ≤ j by omega)
        omega
      have hcard := 𝒳                   hsub
      rw [𝒶                ] at hcard
      omega
  have hmem := 𝔂.mp              hS i
  simp only [S, 𝒢                , 𝒩               ] at hmem
  constructor
  · intro hi
    exact (hmem.mpr hi).2
  · intro hpos
    have hin : i < n := by
      by_contra hge
      have h0 := row_eq_zero_of_ge μ (show n ≤ i by omega)
      omega
    exact hmem.mp ⟨hin, hpos⟩

private lemma mem_cells_iff {n : ℕ} (μ : Nat.Partition n) (c : ℕ × ℕ) :
    c ∈ cells μ ↔ c.1 < numRows μ ∧ c.2 < row μ c.1 := by
  unfold cells
  simp only [𝒢                , 𝓚                 , 𝒩               ]
  constructor
  · rintro ⟨_, h2⟩
    exact ⟨(lt_numRows_iff μ c.1).mpr (by omega), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨lt_of_lt_of_le h1 (numRows_le_n μ), lt_of_lt_of_le h2 (row_le_n μ c.1)⟩, h2⟩

private lemma partitionOfSSYT_eq_iff {n : ℕ} (T : List (List ℕ)) (hT : IsSSYT T)
    (hsum : (T.map 𝒞          ).sum = n) (μ : Nat.Partition n) :
    partitionOfSSYT T hT hsum = μ ↔ T.map 𝒞           = shapeList μ := by
  constructor
  · intro heq
    have hrow : ∀ i, (T.getD i []).length = row μ i := by
      intro i
      rw [← heq, row_partitionOfSSYT T hT hsum i]
    have hlen : T.length = numRows μ := by
      have hset : (𝒜            n).filter (fun i => 0 < row μ i) = 𝒜            T.length := by
        ext i
        simp only [𝒢                , 𝒩               , ← hrow i]
        constructor
        · rintro ⟨_, hpos⟩
          by_contra hge
          simp [𝒲        , hge] at hpos
        · intro hiT
          have hpos : 0 < (T.getD i []).length := by
            simp only [𝒲        , 𝒾                        hiT, 𝓎               ]
            exact 𝓂.mpr                   (hT.nonempty _ (𝒰                hiT))
          have hin : i < n := by
            have hle : T.length ≤ (T.map 𝒞          ).sum := by
              have h1 := multiset_card_le_sum (𝒹               (T.map 𝒞          )) (by
                intro x hx
                rw [𝓸               ] at hx
                rcases 𝓅.mp            hx with ⟨r, hr, rfl⟩
                exact 𝓂.mpr                   (hT.nonempty r hr))
              simpa using h1
            omega
          exact ⟨hin, hpos⟩
      unfold numRows
      rw [hset, 𝒶                ]
    apply 𝓦                (by simp [shapeList, hlen])
    intro i hi1 hi2
    have hiT : i < T.length := by simp at hi1; exact hi1
    simp only [shapeList, 𝓣               , 𝓛                 ]
    rw [← hrow i]
    simp [𝒲        , hiT]
  · intro hsh
    apply partition_eq_of_row_eq
    intro i
    rw [row_partitionOfSSYT T hT hsum i]
    have hlen : T.length = numRows μ := by
      have := congr_arg 𝒞           hsh
      simpa [shapeList] using this
    by_cases hi : i < numRows μ
    · have hiT : i < T.length := hlen.symm ▸ hi
      have h1 : (T.map 𝒞          )[i]'(by simp [hiT]) = (shapeList μ)[i]'(by simp [shapeList, hi]) := by
        congr 1
      simp only [shapeList, 𝓣               , 𝓛                 ] at h1
      simp only [𝒲        , 𝒾                        hiT, 𝓎               ]
      exact h1
    · have h0 : row μ i = 0 := by
        by_contra hne
        have hpos : 0 < row μ i := by omega
        exact hi ((lt_numRows_iff μ i).mpr hpos)
      rw [h0]
      simp [𝒲        , hlen, hi]

private lemma list_count_eq_filter_range (r : List ℕ) (v : ℕ) :
    r.count v = ((𝒜            r.length).filter (fun j => r.getD j 0 = v)).card := by
  rw [← 𝔟                 , ← multiset_count_eq_card_filter, multiset_filter_card_eq_range]

private lemma flatten_count_eq_sum_range (T : List (List ℕ)) (v : ℕ) :
    T.flatten.count v = ∑ i ∈ 𝒜            T.length, (T.getD i []).count v := by
  refine 𝓽                 T ?_ ?_
  · simp
  · intro rest r ih
    simp only [𝕎                  , 𝒸                , 𝓥               , 𝓬              ,
      𝓆                , 𝓼                 , 𝓈                    , 𝓔                    , ih]
    have hcongr : ∑ i ∈ 𝒜            rest.length, ((rest ++ [r]).getD i []).count v =
        ∑ i ∈ 𝒜            rest.length, (rest.getD i []).count v := by
      apply 𝓁                rfl
      intro i hi
      rw [𝒩               ] at hi
      simp [𝒲        , 𝓯                         hi]
    have hlast : (rest ++ [r]).getD rest.length [] = r := by simp [𝒲        ]
    rw [hcongr, hlast]

private def fillPred {n : ℕ} (μ : Nat.Partition n) (w : ℕ → ℕ)
    (F : cells μ → Fin n) : Prop :=
  (∀ c d : cells μ, c.1.1 = d.1.1 → c.1.2 ≤ d.1.2 → F c ≤ F d) ∧
  (∀ c d : cells μ, c.1.2 = d.1.2 → c.1.1 < d.1.1 → F c < F d) ∧
  (∀ k : Fin n, (𝒬.filter           (fun c => F c = k)).card = w k)

private def fillToList {n : ℕ} {μ : Nat.Partition n} (F : cells μ → Fin n) : List (List ℕ) :=
  (𝓭          (numRows μ)).map fun i =>
    (𝓭          (row μ i)).map fun j =>
      if h : (i, j) ∈ cells μ then (F ⟨(i, j), h⟩).val else 0

private lemma fillToList_shape {n : ℕ} {μ : Nat.Partition n} (F : cells μ → Fin n) :
    (fillToList F).map 𝒞           = shapeList μ := by
  simp [fillToList, shapeList, Function.comp_def]

private lemma fillToList_getElem {n : ℕ} {μ : Nat.Partition n} (F : cells μ → Fin n)
    {i j : ℕ} (hi : i < (fillToList F).length) (hj : j < ((fillToList F)[i]'hi).length) :
    ((fillToList F)[i]'hi)[j]'hj =
      (F ⟨(i, j), (mem_cells_iff μ (i, j)).mpr
        ⟨by simp [fillToList] at hi; exact hi, by simp [fillToList] at hj; exact hj⟩⟩).val := by
  have hi' : i < numRows μ := by simp [fillToList] at hi; exact hi
  have hj' : j < row μ i := by simp [fillToList] at hj; exact hj
  have hmem : (i, j) ∈ cells μ := (mem_cells_iff μ (i, j)).mpr ⟨hi', hj'⟩
  simp [fillToList, hmem]

private lemma fillToList_mem_lt {n : ℕ} {μ : Nat.Partition n} (F : cells μ → Fin n)
    {v : ℕ} (hv : v ∈ (fillToList F).flatten) : v < n := by
  rcases 𝓑.mp                hv with ⟨r, hr, hvr⟩
  rcases 𝒴.mp                    hr with ⟨i, hi, rfl⟩
  rcases 𝒴.mp                    hvr with ⟨j, hj, rfl⟩
  rw [fillToList_getElem F hi hj]
  exact (F _).isLt

private lemma flatten_count_eq_fill_card {n : ℕ} {μ : Nat.Partition n}
    (T : List (List ℕ)) (hsh : T.map 𝒞           = shapeList μ)
    (F : cells μ → Fin n)
    (hagree : ∀ c : cells μ, ∀ (hi : c.1.1 < T.length) (hj : c.1.2 < (T[c.1.1]'hi).length),
      (F c).val = (T[c.1.1]'hi)[c.1.2]'hj)
    (k : Fin n) :
    (𝒬.filter           (fun c : cells μ => F c = k)).card = T.flatten.count k.val := by
  have hlen : T.length = numRows μ := by
    have := congr_arg 𝒞           hsh
    simpa [shapeList] using this
  have hrow : ∀ i (hi : i < numRows μ), (T[i]'(hlen.symm ▸ hi)).length = row μ i := by
    intro i hi
    have h1 : (T.map 𝒞          )[i]'(by simp [hlen, hi]) =
        (shapeList μ)[i]'(by simp [shapeList, hi]) := by congr 1
    simpa [shapeList] using h1
  rw [flatten_count_eq_sum_range, hlen]
  let target : Finset (Σ _ : ℕ, ℕ) :=
    (𝒜            (numRows μ)).sigma fun i =>
      (𝒜            (T.getD i []).length).filter (fun j => (T.getD i []).getD j 0 = k.val)
  have htarget_card : target.card = ∑ i ∈ 𝒜            (numRows μ), (T.getD i []).count k.val := by
    rw [𝓻                ]
    apply 𝓁                rfl
    intro i _
    exact (list_count_eq_filter_range (T.getD i []) k.val).symm
  rw [← htarget_card]
  refine 𝓓               (fun c _ => (⟨c.1.1, c.1.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
  · intro c hc
    simp only [𝒢                , 𝒱              , true_and] at hc
    rcases (mem_cells_iff μ c.1).mp c.2 with ⟨h1, h2⟩
    have hiT : c.1.1 < T.length := hlen.symm ▸ h1
    have hjT : c.1.2 < (T[c.1.1]'hiT).length := (hrow c.1.1 h1).symm ▸ h2
    simp only [target, 𝓐               , 𝒢                , 𝒩               ]
    refine ⟨h1, ?_, ?_⟩
    · simpa [𝒲        , hiT] using hjT
    · have ha := hagree c hiT hjT
      rw [hc] at ha
      simpa [𝒲        , hiT, hjT] using ha.symm
  · intro c1 _ c2 _ heq
    have h1 : c1.1.1 = c2.1.1 := congr_arg Sigma.fst heq
    have h2 : c1.1.2 = c2.1.2 := by
      have := congr_arg (fun p : Σ _ : ℕ, ℕ => p.2) heq
      exact this
    exact Subtype.ext (Prod.ext h1 h2)
  · intro ⟨i, j⟩ hij
    simp only [target, 𝓐               , 𝒢                , 𝒩               ] at hij
    rcases hij with ⟨hi, hjlen, hval⟩
    have hiT : i < T.length := hlen.symm ▸ hi
    have hjT : j < (T[i]'hiT).length := by simpa [𝒲        , hiT] using hjlen
    have hjrow : j < row μ i := hrow i hi ▸ hjT
    have hmem : (i, j) ∈ cells μ := (mem_cells_iff μ (i, j)).mpr ⟨hi, hjrow⟩
    refine ⟨⟨(i, j), hmem⟩, ?_, rfl⟩
    simp only [𝒢                , 𝒱              , true_and]
    apply Fin.ext
    rw [hagree ⟨(i, j), hmem⟩ hiT hjT]
    simpa [𝒲        , hiT, hjT] using hval

private lemma fillToList_spec {n : ℕ} {μ : Nat.Partition n} {w : ℕ → ℕ}
    {F : cells μ → Fin n} (hF : fillPred μ w F) :
    IsSSYT (fillToList F) ∧
    (fillToList F).map 𝒞           = shapeList μ ∧
    (∀ k : Fin n, (fillToList F).flatten.count k.val = w k.val) ∧
    (∀ v ∈ (fillToList F).flatten, v < n) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fillToList_shape F, ?_, fun v hv => fillToList_mem_lt F hv⟩
  · intro r hr
    rcases 𝒴.mp                    hr with ⟨i, hi, rfl⟩
    have hi' : i < numRows μ := by simp [fillToList] at hi; exact hi
    have hpos : 0 < row μ i := (lt_numRows_iff μ i).mp hi'
    intro hemp
    have : row μ i = 0 := by
      have := congr_arg 𝒞           hemp
      simpa [fillToList] using this
    omega
  · intro r hr
    rcases 𝒴.mp                    hr with ⟨i, hi, rfl⟩
    rw [𝓍                        ]
    intro j1 j2 hj1 hj2 hlt
    rw [fillToList_getElem F hi hj1, fillToList_getElem F hi hj2]
    exact hF.1 _ _ rfl (le_of_lt hlt)
  · intro i hi
    simp only [fillToList, 𝓣               , 𝓛                 , 𝔃              , 𝕆                ]
    exact row_anti μ (Nat.le_succ i)
  · intro i hi j hj1 hj2
    rw [fillToList_getElem F (by omega) hj1, fillToList_getElem F hi hj2]
    exact hF.2.1 _ _ rfl (Nat.lt_succ_self i)
  · intro k
    rw [← flatten_count_eq_fill_card (fillToList F) (fillToList_shape F) F
      (fun c hi hj => (fillToList_getElem F hi hj).symm) k]
    exact hF.2.2 k

private lemma fillToList_isSYT {n : ℕ} {μ : Nat.Partition n} {F : cells μ → Fin n}
    (hF : fillPred μ (fun k => if k < n then 1 else 0) F) :
    IsSYT (fillToList F) n := by
  rcases fillToList_spec hF with ⟨hssyt, _, hcnt, hlt⟩
  have hF_inj : Function.Injective F := by
    intro c1 c2 heq
    have hcard : (𝒬.filter           (fun c : cells μ => F c = F c1)).card = 1 := by
      have := hF.2.2 (F c1)
      simpa [(F c1).isLt] using this
    rcases 𝔳.mp                  hcard with ⟨c0, hc0⟩
    have h1 : c1 ∈ ({c0} : Finset (cells μ)) := by
      rw [← hc0]
      simp
    have h2 : c2 ∈ ({c0} : Finset (cells μ)) := by
      rw [← hc0]
      simp [heq]
    rw [𝓳.mp                    h1, 𝓳.mp                    h2]
  refine ⟨hssyt, ?_, ?_⟩
  · intro r hr
    rcases 𝒴.mp                    hr with ⟨i, hi, rfl⟩
    rw [𝓍                        ]
    intro j1 j2 hj1 hj2 hltj
    have hi' : i < numRows μ := by simp [fillToList] at hi; exact hi
    have hj1' : j1 < row μ i := by simp [fillToList] at hj1; exact hj1
    have hj2' : j2 < row μ i := by simp [fillToList] at hj2; exact hj2
    let c1 : cells μ := ⟨(i, j1), (mem_cells_iff μ (i, j1)).mpr ⟨hi', hj1'⟩⟩
    let c2 : cells μ := ⟨(i, j2), (mem_cells_iff μ (i, j2)).mpr ⟨hi', hj2'⟩⟩
    rw [fillToList_getElem F hi hj1, fillToList_getElem F hi hj2]
    have hle : F c1 ≤ F c2 := hF.1 c1 c2 rfl (le_of_lt hltj)
    have hne : F c1 ≠ F c2 := by
      intro heq
      have hc := hF_inj heq
      have := congr_arg (fun c : cells μ => c.1.2) hc
      dsimp only [c1, c2] at this
      omega
    exact show F c1 < F c2 from lt_of_le_of_ne hle hne
  · intro v
    by_cases hvn : v < n
    · have := hcnt ⟨v, hvn⟩
      simpa [hvn] using this
    · simp only [hvn, ↓reduceIte]
      rw [𝕏                 ]
      intro hmem
      exact hvn (hlt v hmem)

private def listToFill {n : ℕ} {μ : Nat.Partition n}
    (T : List (List ℕ)) (hsh : T.map 𝒞           = shapeList μ)
    (hbnd : ∀ v ∈ T.flatten, v < n) : cells μ → Fin n := fun c =>
  have hlen : T.length = numRows μ := by
    have := congr_arg 𝒞           hsh
    simpa [shapeList] using this
  have h1 : c.1.1 < T.length := hlen.symm ▸ ((mem_cells_iff μ c.1).mp c.2).1
  have hrow : (T[c.1.1]'h1).length = row μ c.1.1 := by
    have h := congr_arg (fun l : List ℕ => l.getD c.1.1 0) hsh
    have hc1 : c.1.1 < numRows μ := ((mem_cells_iff μ c.1).mp c.2).1
    simpa [𝒲        , shapeList, h1, hc1] using h
  have h2 : c.1.2 < (T[c.1.1]'h1).length := hrow.symm ▸ ((mem_cells_iff μ c.1).mp c.2).2
  ⟨(T[c.1.1]'h1)[c.1.2]'h2,
    hbnd _ (𝓑.mpr                ⟨T[c.1.1]'h1, 𝒰                h1, 𝒰                h2⟩)⟩

private lemma listToFill_spec {n : ℕ} {μ : Nat.Partition n} {w : ℕ → ℕ}
    (T : List (List ℕ)) (hT : IsSSYT T) (hsh : T.map 𝒞           = shapeList μ)
    (hbnd : ∀ v ∈ T.flatten, v < n)
    (hcnt : ∀ k : Fin n, T.flatten.count k.val = w k.val) :
    fillPred μ w (listToFill T hsh hbnd) := by
  have hlen : T.length = numRows μ := by
    have := congr_arg 𝒞           hsh
    simpa [shapeList] using this
  have hrow_len : ∀ i (hi : i < numRows μ), (T[i]'(hlen.symm ▸ hi)).length = row μ i := by
    intro i hi
    have h1 : (T.map 𝒞          )[i]'(by simp [hlen.symm ▸ hi]) =
        (shapeList μ)[i]'(by simp [shapeList, hi]) := by congr 1
    simpa [shapeList] using h1
  refine ⟨?_, ?_, ?_⟩
  · intro c d hrow hcol
    have hc1 : c.1.1 < T.length := hlen.symm ▸ ((mem_cells_iff μ c.1).mp c.2).1
    have hd1 : d.1.1 < T.length := hlen.symm ▸ ((mem_cells_iff μ d.1).mp d.2).1
    have hc2 : c.1.2 < (T[c.1.1]'hc1).length :=
      (hrow_len c.1.1 ((mem_cells_iff μ c.1).mp c.2).1).symm ▸ ((mem_cells_iff μ c.1).mp c.2).2
    have hd2 : d.1.2 < (T[d.1.1]'hd1).length :=
      (hrow_len d.1.1 ((mem_cells_iff μ d.1).mp d.2).1).symm ▸ ((mem_cells_iff μ d.1).mp d.2).2
    have hd2' : d.1.2 < (T[c.1.1]'hc1).length := by
      have : (T[c.1.1]'hc1).length = (T[d.1.1]'hd1).length := by simp [hrow]
      omega
    change (T[c.1.1]'hc1)[c.1.2]'hc2 ≤ (T[d.1.1]'hd1)[d.1.2]'hd2
    have hrow_pw : (T[c.1.1]'hc1).Pairwise (· ≤ ·) := hT.rows_sorted _ (𝒰                hc1)
    have hd_eq : (T[d.1.1]'hd1)[d.1.2]'hd2 = (T[c.1.1]'hc1)[d.1.2]'hd2' := by
      simp [hrow]
    rw [hd_eq]
    exact pairwise_le_getElem hrow_pw hcol hd2'
  · intro c d hcol hrow
    have hc1 : c.1.1 < T.length := hlen.symm ▸ ((mem_cells_iff μ c.1).mp c.2).1
    have hd1 : d.1.1 < T.length := hlen.symm ▸ ((mem_cells_iff μ d.1).mp d.2).1
    have hc2 : c.1.2 < (T[c.1.1]'hc1).length :=
      (hrow_len c.1.1 ((mem_cells_iff μ c.1).mp c.2).1).symm ▸ ((mem_cells_iff μ c.1).mp c.2).2
    have hd2 : d.1.2 < (T[d.1.1]'hd1).length :=
      (hrow_len d.1.1 ((mem_cells_iff μ d.1).mp d.2).1).symm ▸ ((mem_cells_iff μ d.1).mp d.2).2
    have hd2' : c.1.2 < (T[d.1.1]'hd1).length := hcol ▸ hd2
    change (T[c.1.1]'hc1)[c.1.2]'hc2 < (T[d.1.1]'hd1)[d.1.2]'hd2
    have hd_eq : (T[d.1.1]'hd1)[d.1.2]'hd2 = (T[d.1.1]'hd1)[c.1.2]'hd2' := by
      simp [hcol]
    rw [hd_eq]
    exact isSSYT_cols_strict_all hT hrow hd1 c.1.2 hc2 hd2'
  · intro k
    rw [flatten_count_eq_fill_card T hsh (listToFill T hsh hbnd) (fun _ _ _ => rfl) k]
    exact hcnt k

private lemma fillToList_listToFill {n : ℕ} {μ : Nat.Partition n}
    (T : List (List ℕ)) (hsh : T.map 𝒞           = shapeList μ)
    (hbnd : ∀ v ∈ T.flatten, v < n) :
    fillToList (listToFill T hsh hbnd) = T := by
  have hlen : T.length = numRows μ := by
    have := congr_arg 𝒞           hsh
    simpa [shapeList] using this
  have hrow : ∀ i (hi : i < numRows μ), (T[i]'(hlen.symm ▸ hi)).length = row μ i := by
    intro i hi
    have h1 : (T.map 𝒞          )[i]'(by simp [hlen, hi]) =
        (shapeList μ)[i]'(by simp [shapeList, hi]) := by congr 1
    simpa [shapeList] using h1
  apply 𝓦                (by simp [fillToList, hlen])
  intro i hi1 hi2
  have hi' : i < numRows μ := hlen ▸ hi2
  apply 𝓦                (by simp [fillToList, hrow i hi'])
  intro j hj1 hj2
  rw [fillToList_getElem (listToFill T hsh hbnd) hi1 hj1]
  rfl

private lemma listToFill_fillToList {n : ℕ} {μ : Nat.Partition n}
    (F : cells μ → Fin n) :
    listToFill (fillToList F) (fillToList_shape F) (fun _ hv => fillToList_mem_lt F hv) = F := by
  funext c
  apply Fin.ext
  exact fillToList_getElem F _ _

private lemma listToFill_eq_of_eq {n : ℕ} {μ : Nat.Partition n}
    {T1 T2 : List (List ℕ)} (h : T1 = T2)
    (hsh1 : T1.map 𝒞           = shapeList μ) (hbnd1 : ∀ v ∈ T1.flatten, v < n)
    (hsh2 : T2.map 𝒞           = shapeList μ) (hbnd2 : ∀ v ∈ T2.flatten, v < n) :
    listToFill T1 hsh1 hbnd1 = listToFill T2 hsh2 hbnd2 := by
  subst h
  rfl

open Classical in
private lemma main_proof : OMA.R_mo_506584_R3.H2 := by
  intro n shape hshape q μ
  let wP : ℕ → ℕ := fun i => if hi : i < n then q ⟨i, hi⟩ else 0
  let wQ : ℕ → ℕ := fun k => if k < n then 1 else 0
  let Wset : Finset (Fin n → Fin n) :=
    𝒬.filter           fun w : Fin n → Fin n =>
      (∀ k, (𝒬.filter           fun i => w i = k).card = q k) ∧ shape w = μ
  let Qset : Finset (cells μ → Fin n) := 𝒬.filter           (fillPred μ wQ)
  let Pset : Finset (cells μ → Fin n) := 𝒬.filter           (fillPred μ wP)
  have hWset : (𝒬.filter           fun w : Fin n → Fin n =>
      (∀ k, (𝒬.filter           fun i => w i = k).card = q k) ∧ shape w = μ).card = Wset.card := rfl
  have hnumSYT : numSYT μ = Qset.card := by
    unfold numSYT kostka
    congr 1
    ext F
    simp only [Qset, fillPred, wQ, 𝒢                , 𝒱              , true_and]
  have hkostka : kostka μ (fun i => if hi : i < n then q ⟨i, hi⟩ else 0) = Pset.card := by
    unfold kostka
    congr 1
    ext F
    simp only [Pset, fillPred, wP, 𝒢                , 𝒱              , true_and]
  rw [hWset, hnumSYT, hkostka, ← 𝔯                  ]
  let fwd : (w : Fin n → Fin n) → w ∈ Wset → (cells μ → Fin n) × (cells μ → Fin n) :=
    fun w hw =>
      have hw' := (𝒢.mp                 hw).2
      let f : Fin n → ℕ := fun i => (w i).val
      let pq := rskForward n f
      have hspec := rskForward_spec n f
      have hPeq : pq.1 = rskP (𝓢         f) := rskForward_fst_eq_rskP n f
      have hshape_eq : rskShape w = μ := (shape_eq_rskShape shape hshape w).symm.trans hw'.2
      have hPsh : pq.1.map 𝒞           = shapeList μ := by
        rw [hPeq]
        unfold rskShape at hshape_eq
        exact (partitionOfSSYT_eq_iff _ _ _ μ).mp hshape_eq
      have hQsh : pq.2.map 𝒞           = shapeList μ := hspec.2.2.1.symm.trans hPsh
      have hPbnd : ∀ v ∈ pq.1.flatten, v < n := by
        intro v hv
        have hpos : 0 < pq.1.flatten.count v := 𝓋.mpr                  hv
        rw [hspec.2.2.2 v] at hpos
        rcases 𝓾.mp               hpos with ⟨i, hi⟩
        simp only [𝒢                , 𝒱              , true_and] at hi
        rw [← hi]
        exact (w i).isLt
      have hQbnd : ∀ v ∈ pq.2.flatten, v < n := by
        intro v hv
        rcases 𝓑.mp                hv with ⟨r, hr, hvr⟩
        exact isSYT_mem_lt hspec.2.1 hr hvr
      (listToFill pq.2 hQsh hQbnd, listToFill pq.1 hPsh hPbnd)
  refine 𝓓               fwd ?_ ?_ ?_
  · -- Maps into `Qset ×ˢ Pset`
    intro w hw
    have hw' := (𝒢.mp                 hw).2
    let f : Fin n → ℕ := fun i => (w i).val
    let pq := rskForward n f
    have hspec := rskForward_spec n f
    rw [𝓚                 ]
    constructor
    · simp only [Qset, 𝒢                , 𝒱              , true_and, fwd]
      refine listToFill_spec pq.2 hspec.2.1.ssyt _ _ (fun k => ?_)
      have hq : pq.2.flatten.count k.val = if k.val < n then 1 else 0 := hspec.2.1.content k.val
      simp [wQ, hq, k.isLt]
    · simp only [Pset, 𝒢                , 𝒱              , true_and, fwd]
      refine listToFill_spec pq.1 hspec.1 _ _ (fun k => ?_)
      rw [hspec.2.2.2 k.val]
      have hfilt : (𝒬.filter           (fun i : Fin n => f i = k.val)) =
          𝒬.filter           (fun i : Fin n => w i = k) := by
        ext i
        simp [f, Fin.ext_iff]
      rw [hfilt, hw'.1 k]
      simp [wP, k.isLt]
  · -- Injectivity of `fwd`
    intro w1 hw1 w2 hw2 heq
    have hQeq : (fwd w1 hw1).1 = (fwd w2 hw2).1 := congr_arg Prod.fst heq
    have hPeq : (fwd w1 hw1).2 = (fwd w2 hw2).2 := congr_arg Prod.snd heq
    have hQlist : (rskForward n (fun i => (w1 i).val)).2 =
        (rskForward n (fun i => (w2 i).val)).2 := by
      have h1 := congr_arg fillToList hQeq
      dsimp only [fwd] at h1
      rw [fillToList_listToFill, fillToList_listToFill] at h1
      exact h1
    have hPlist : (rskForward n (fun i => (w1 i).val)).1 =
        (rskForward n (fun i => (w2 i).val)).1 := by
      have h1 := congr_arg fillToList hPeq
      dsimp only [fwd] at h1
      rw [fillToList_listToFill, fillToList_listToFill] at h1
      exact h1
    have hpq_eq : rskForward n (fun i => (w1 i).val) = rskForward n (fun i => (w2 i).val) :=
      Prod.ext hPlist hQlist
    have hback := congr_arg (rskBackward n) hpq_eq
    rw [rskBackward_rskForward, rskBackward_rskForward] at hback
    funext i
    exact Fin.ext (congr_fun hback i)
  · -- Surjectivity of `fwd`
    rintro ⟨FQ, FP⟩ hQP
    rw [𝓚                 ] at hQP
    have hFQ : fillPred μ wQ FQ := (𝒢.mp                 hQP.1).2
    have hFP : fillPred μ wP FP := (𝒢.mp                 hQP.2).2
    let Q := fillToList FQ
    let P := fillToList FP
    have hQsyt : IsSYT Q n := fillToList_isSYT hFQ
    rcases fillToList_spec hFP with ⟨hPssyt, hPsh, hPcnt, hPbnd⟩
    have hQsh : Q.map 𝒞           = shapeList μ := fillToList_shape FQ
    have hPQsh : P.map 𝒞           = Q.map 𝒞           := hPsh.trans hQsh.symm
    let f : Fin n → ℕ := rskBackward n (P, Q)
    have hfb : rskForward n f = (P, Q) := rskForward_rskBackward n P Q hPssyt hQsyt hPQsh
    have hfspec := rskForward_spec n f
    have hflt : ∀ i : Fin n, f i < n := by
      intro i
      have hpos : 0 < (𝒬.filter           (fun j : Fin n => f j = f i)).card :=
        𝓾.mpr               ⟨i, by simp⟩
      rw [← hfspec.2.2.2 (f i), hfb] at hpos
      exact hPbnd (f i) (𝓋.mp                  hpos)
    let w : Fin n → Fin n := fun i => ⟨f i, hflt i⟩
    have hw_val : (fun i : Fin n => (w i).val) = f := rfl
    have hw_mem : w ∈ Wset := by
      simp only [Wset, 𝒢                , 𝒱              , true_and]
      constructor
      · intro k
        have hfilt : (𝒬.filter           (fun i : Fin n => w i = k)) =
            𝒬.filter           (fun i : Fin n => f i = k.val) := by
          ext i
          simp [w, Fin.ext_iff]
        rw [hfilt, ← hfspec.2.2.2 k.val, hfb]
        dsimp only
        have := hPcnt k
        simpa [wP, k.isLt] using this
      · rw [shape_eq_rskShape shape hshape w]
        unfold rskShape
        rw [partitionOfSSYT_eq_iff]
        have hPeq : rskP (𝓢         (fun i : Fin n => (w i).val)) = P := by
          rw [hw_val, ← rskForward_fst_eq_rskP n f, hfb]
        rw [hPeq]
        exact hPsh
    refine ⟨w, hw_mem, ?_⟩
    apply Prod.ext
    · dsimp only [fwd]
      have hQeq : (rskForward n (fun i : Fin n => (w i).val)).2 = Q := by
        rw [hw_val, hfb]
      exact (listToFill_eq_of_eq hQeq _ _ hQsh (fun _ hv => fillToList_mem_lt FQ hv)).trans
        (listToFill_fillToList FQ)
    · dsimp only [fwd]
      have hPeq : (rskForward n (fun i : Fin n => (w i).val)).1 = P := by
        rw [hw_val, hfb]
      exact (listToFill_eq_of_eq hPeq _ _ hPsh (fun _ hv => fillToList_mem_lt FP hv)).trans
        (listToFill_fillToList FP)

end MO506584R3H2

theorem OMA.solution : OMA.R_mo_506584_R3.H2 := MO506584R3H2.main_proof

