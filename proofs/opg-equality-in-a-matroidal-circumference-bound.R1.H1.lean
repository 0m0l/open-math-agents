import OMAReductions.R_opg_equality_in_a_matroidal_circumference_bound_R1
open Finset renaming mem_filter → 𝒪,mem_image → 𝒵,card_insert_of_notMem → 𝒶,sum_filter_add_sum_filter_not → 𝒷,sum_insert → 𝒽,card_insert_le → 𝒿,sum_eq_zero → 𝓁,mem_attach → 𝓂,sum_congr → 𝓃,eq_of_subset_of_card_le → 𝓅,univ → 𝓆,card_pos → 𝓇,mem_singleton → 𝓌,card_eq_two → 𝓎,mem_insert → 𝓏,sum_image → 𝓑,sum_pair → 𝓒,sum_singleton → 𝓠,sum_const → 𝓢,sum_bij → 𝓣,sum_add_distrib → 𝓥,notMem_erase → 𝓦,mem_univ → 𝓧,mem_insert_self → 𝓨,insert_subset → 𝓩,erase_subset → 𝓪,coe_singleton → 𝓫,coe_insert → 𝓬,card_singleton → 𝓭,card_le_card → 𝓮,card_image_of_injective → 𝓯,card_image_of_injOn → 𝓰,card_erase_of_mem → 𝓱,card_bij → 𝓲
open Nat renaming dvd_of_mod_eq_zero → 𝓍,succ_le_succ → 𝓗
open Set renaming mem_singleton_iff → 𝒜,mem_insert_iff → 𝒞,insert_subset → 𝒢,singleton_subset_iff → 𝒥,diff_subset → 𝒦,union_subset → 𝒩,subset_insert → 𝒬,inter_subset_right → 𝒱,diff_diff_cancel_left → 𝒲,inter_subset_left → 𝒳,exists_of_ssubset → 𝒴,mem_diff → 𝒸,disjoint_iff_inter_eq_empty → 𝒹,empty_subset → 𝒻,subset_diff_singleton → 𝒾,encard_le_encard → 𝓀,eq_empty_iff_forall_notMem → 𝓈,not_nonempty_iff_eq_empty → 𝓉,mem_empty_iff_false → 𝓋,singleton_union → 𝓐,mem_inter_iff → 𝓓,disjoint_left → 𝓔,diff_eq_empty → 𝓖,union_comm → 𝓘
open Set.Subset renaming antisymm → 𝒯,rfl → 𝒰
open ZMod renaming natCast_eq_zero_iff → 𝓊


/-!
Proof of `OMA.R_opg_equality_in_a_matroidal_circumference_bound_R1.H1`: every finite Tutte
3-connected matroid `M` with `6 ≤ |E(M)| ≤ 9`, `|E(M)| ≠ 7`, `3 ≤ c(M)`, `3 ≤ c(M✶)`, and
`2 |E(M)| = c(M) c(M✶)` is isomorphic to the binary affine cube `AG(3, 2)`.

Proof architecture:
1. Natural-number rank and cardinality wrappers (`rkN`, `cardN`) on `[M.Finite]` translating
   Tutte 3-connectivity, duality, submodularity, and circumference bounds into `ℕ` arithmetic.
2. Circumference-3 rigidity (`no_circumference_three`): any finite 3-connected matroid with
   `6 ≤ |E(M)|` and `c(M) = 3` has `r(M) = 2` and `c(M✶) ≥ |E(M)| - 1`, immediately ruling out
   `|E(M)| = 6` (`{c, c*} = {3, 4}`) and `|E(M)| = 9` (`{c, c*} = {3, 6}`), and forcing
   `|E(M)| = 8`, `c(M) = 4`, and `c(M✶) = 4`.
3. Rank determination (`rank_eq_four_of_eight`): on `|E(M)| = 8` with `c(M) = c(M✶) = 4`,
   `r(M) ≤ 2` forbids 4-circuits and `r(M) = 3` forces every line to have size at least `4`
   (yielding `≥ 13 > 8` elements), so `r(M) = r(M✶) = 4`.
4. Elimination of 3-circuits (`no_three_circuit_of_eight`): if `T` is a 3-circuit with flat
   `F = cl(T)`, 3-connectivity forces `|F| ∈ {3, 4}` and `r(E \ F) = 4`. For every independent
   triple `S ⊆ E \ F`, at most one element of `F` lies in `cl(S)`, so picking two elements of
   `F \ cl(S)` yields a dependent 5-set containing no 5-circuit, forcing a small cocircuit inside
   `E \ F`. This directly contradicts 3-connectivity when `|F| = 4`, and forces at least 9 of the
   10 pairs in the rank-3 dual restriction `(M✶ | (E \ F))` to lie on lines of size `≥ 3` when
   `|F| = 3`, which is impossible on 5 points.
5. Explicit `AG(3, 2)` isomorphism (`isoAG32_of_eight_no_three_circuits`): with no 1-, 2-, or
   3-circuits in `M` or `M✶`, every 3-subset spans a unique 4-element hyperplane. Starting from a
   basis `{e₀, e₁, e₂, e₃}`, the remaining 4 elements `e₁₂, e₁₃, e₂₃, e₁₂₃` and all 14 hyperplanes
   are uniquely determined, matching the affine planes of `(ZMod 2)³`.
-/

namespace MatroidCircEq

open Set OMA.S_opg_equality_in_a_matroidal_circumference_bound

/- ### Part 1: Natural-Number Rank and Cardinality Helpers -/

private noncomputable def rkN {α : Type} (M : Matroid α) (X : Set α) : ℕ :=
  (M.eRk X).toNat

private noncomputable def cardN {α : Type} (X : Set α) : ℕ :=
  X.encard.toNat

private lemma encard_ne_top_of_sub {α : Type} {M : Matroid α} [M.Finite]
    {X : Set α} (hX : X ⊆ M.E) : X.encard ≠ ⊤ :=
  (M.ground_finite.subset hX).encard_lt_top.ne

private lemma eRk_ne_top {α : Type} (M : Matroid α) [M.Finite] (X : Set α) :
    M.eRk X ≠ ⊤ :=
  ((M.eRk_le_eRank X).trans_lt (M.eRank_le_encard_ground.trans_lt M.ground_finite.encard_lt_top)).ne

private lemma coe_cardN {α : Type} {M : Matroid α} [M.Finite]
    {X : Set α} (hX : X ⊆ M.E) : (cardN X : ℕ∞) = X.encard :=
  ENat.coe_toNat (encard_ne_top_of_sub hX)

private lemma coe_rkN {α : Type} (M : Matroid α) [M.Finite] (X : Set α) :
    (rkN M X : ℕ∞) = M.eRk X :=
  ENat.coe_toNat (eRk_ne_top M X)

private lemma coe_rkN_ground {α : Type} (M : Matroid α) [M.Finite] :
    (rkN M M.E : ℕ∞) = M.eRank := by
  rw [coe_rkN, Matroid.eRk_ground]

private lemma cardN_mono {α : Type} {M : Matroid α} [M.Finite]
    {X Y : Set α} (hXY : X ⊆ Y) (hY : Y ⊆ M.E) : cardN X ≤ cardN Y := by
  have h1 : (cardN X : ℕ∞) ≤ (cardN Y : ℕ∞) := by
    rw [coe_cardN (hXY.trans hY), coe_cardN hY]
    exact 𝓀                    hXY
  exact_mod_cast h1

private lemma cardN_lt_of_ssubset {α : Type} {M : Matroid α} [M.Finite]
    {X Y : Set α} (hXY : X ⊂ Y) (hY : Y ⊆ M.E) : cardN X < cardN Y := by
  have hfin : X.Finite := M.ground_finite.subset (hXY.subset.trans hY)
  have h1 : X.encard < Y.encard := hfin.encard_lt_encard hXY
  rw [← coe_cardN (hXY.subset.trans hY), ← coe_cardN hY] at h1
  exact_mod_cast h1

private lemma cardN_eq_zero_iff {α : Type} {M : Matroid α} [M.Finite]
    {X : Set α} (hX : X ⊆ M.E) : cardN X = 0 ↔ X = ∅ := by
  rw [← Set.encard_eq_zero, ← coe_cardN hX]
  exact_mod_cast Iff.rfl

private lemma cardN_insert_of_notMem {α : Type} {M : Matroid α} [M.Finite]
    {e : α} {X : Set α} (he : e ∈ M.E) (heX : e ∉ X) (hX : X ⊆ M.E) :
    cardN (insert e X) = cardN X + 1 := by
  have hsub : insert e X ⊆ M.E := 𝒢                 he hX
  have h1 : (cardN (insert e X) : ℕ∞) = (cardN X : ℕ∞) + 1 := by
    rw [coe_cardN hsub, coe_cardN hX, Set.encard_insert_of_notMem heX]
  exact_mod_cast h1

private lemma cardN_sdiff_add {α : Type} {M : Matroid α} [M.Finite]
    {X Y : Set α} (hXY : X ⊆ Y) (hY : Y ⊆ M.E) :
    cardN (Y \ X) + cardN X = cardN Y := by
  have h1 : ((cardN (Y \ X) : ℕ∞) + (cardN X : ℕ∞)) = (cardN Y : ℕ∞) := by
    rw [coe_cardN (𝒦.trans               hY), coe_cardN (hXY.trans hY), coe_cardN hY,
      Set.encard_sdiff_add_encard_of_subset hXY]
  exact_mod_cast h1

private lemma cardN_union_add_inter {α : Type} {M : Matroid α} [M.Finite]
    {X Y : Set α} (hX : X ⊆ M.E) (hY : Y ⊆ M.E) :
    cardN (X ∪ Y) + cardN (X ∩ Y) = cardN X + cardN Y := by
  have h1 : ((cardN (X ∪ Y) : ℕ∞) + (cardN (X ∩ Y) : ℕ∞)) =
      (cardN X : ℕ∞) + (cardN Y : ℕ∞) := by
    rw [coe_cardN (𝒩                hX hY), coe_cardN (𝒳.trans                     hX),
      coe_cardN hX, coe_cardN hY, Set.encard_union_add_encard_inter]
  exact_mod_cast h1

private lemma cardN_singleton {α : Type} {M : Matroid α} [M.Finite]
    {e : α} (he : e ∈ M.E) : cardN ({e} : Set α) = 1 := by
  have h1 : (cardN ({e} : Set α) : ℕ∞) = 1 := by
    rw [coe_cardN (𝒥.mpr                        he), Set.encard_singleton]
  exact_mod_cast h1

private lemma cardN_pair {α : Type} {M : Matroid α} [M.Finite]
    {a b : α} (ha : a ∈ M.E) (hb : b ∈ M.E) (hab : a ≠ b) :
    cardN ({a, b} : Set α) = 2 := by
  rw [cardN_insert_of_notMem ha (by simp [hab]) (𝒥.mpr                        hb),
    cardN_singleton hb]

private lemma cardN_triple {α : Type} {M : Matroid α} [M.Finite]
    {a b c : α} (ha : a ∈ M.E) (hb : b ∈ M.E) (hc : c ∈ M.E)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cardN ({a, b, c} : Set α) = 3 := by
  rw [cardN_insert_of_notMem ha (by simp [hab, hac])
    (𝒢                 hb (𝒥.mpr                        hc)),
    cardN_pair hb hc hbc]

private lemma rkN_mono {α : Type} (M : Matroid α) [M.Finite] {X Y : Set α} (hXY : X ⊆ Y) :
    rkN M X ≤ rkN M Y := by
  have h1 : (rkN M X : ℕ∞) ≤ (rkN M Y : ℕ∞) := by
    rw [coe_rkN, coe_rkN]
    exact M.eRk_mono hXY
  exact_mod_cast h1

private lemma rkN_le_cardN {α : Type} (M : Matroid α) [M.Finite] {X : Set α} (hX : X ⊆ M.E) :
    rkN M X ≤ cardN X := by
  have h1 : (rkN M X : ℕ∞) ≤ (cardN X : ℕ∞) := by
    rw [coe_rkN, coe_cardN hX]
    exact M.eRk_le_encard X
  exact_mod_cast h1

private lemma rkN_le_rankN {α : Type} (M : Matroid α) [M.Finite] (X : Set α) :
    rkN M X ≤ rkN M M.E := by
  have h1 : (rkN M X : ℕ∞) ≤ (rkN M M.E : ℕ∞) := by
    rw [coe_rkN, coe_rkN_ground]
    exact M.eRk_le_eRank X
  exact_mod_cast h1

private lemma rkN_closure {α : Type} (M : Matroid α) [M.Finite] (X : Set α) :
    rkN M (M.closure X) = rkN M X := by
  have h1 : (rkN M (M.closure X) : ℕ∞) = (rkN M X : ℕ∞) := by
    rw [coe_rkN, coe_rkN, M.eRk_closure_eq]
  exact_mod_cast h1

private lemma rkN_submod {α : Type} (M : Matroid α) [M.Finite] (X Y : Set α) :
    rkN M (X ∩ Y) + rkN M (X ∪ Y) ≤ rkN M X + rkN M Y := by
  have h1 : (rkN M (X ∩ Y) : ℕ∞) + (rkN M (X ∪ Y) : ℕ∞) ≤
      (rkN M X : ℕ∞) + (rkN M Y : ℕ∞) := by
    rw [coe_rkN, coe_rkN, coe_rkN, coe_rkN]
    exact M.eRk_inter_add_eRk_union_le X Y
  exact_mod_cast h1

private lemma rkN_insert_le {α : Type} (M : Matroid α) [M.Finite] (e : α) (X : Set α) :
    rkN M (insert e X) ≤ rkN M X + 1 := by
  have h1 : (rkN M (insert e X) : ℕ∞) ≤ (rkN M X : ℕ∞) + 1 := by
    rw [coe_rkN, coe_rkN]
    exact M.eRk_insert_le_add_one e X
  exact_mod_cast h1

private lemma rkN_insert_of_notMem_closure {α : Type} (M : Matroid α) [M.Finite]
    {e : α} {X : Set α} (he : e ∈ M.E) (hecl : e ∉ M.closure X) :
    rkN M (insert e X) = rkN M X + 1 := by
  have h1 : (rkN M (insert e X) : ℕ∞) = (rkN M X : ℕ∞) + 1 := by
    rw [coe_rkN, coe_rkN]
    exact M.eRk_insert_eq_add_one ⟨he, hecl⟩
  exact_mod_cast h1

private lemma mem_closure_of_mem {α : Type} (M : Matroid α) {X : Set α} {x : α}
    (hx : x ∈ X) (hxE : x ∈ M.E) : x ∈ M.closure X :=
  M.closure_subset_closure (𝒥.mpr                        hx)
    (M.subset_closure {x} (𝒥.mpr                        hxE) rfl)

private lemma mem_closure_iff_rkN_insert {α : Type} (M : Matroid α) [M.Finite]
    {e : α} {X : Set α} (he : e ∈ M.E) :
    e ∈ M.closure X ↔ rkN M (insert e X) = rkN M X := by
  constructor
  · intro hmem
    have h1 : M.eRk (insert e X) = M.eRk (insert e (X ∩ M.E)) := by
      rw [← M.eRk_inter_ground (insert e X), Set.insert_inter_of_mem he]
    have hsub : insert e (X ∩ M.E) ⊆ M.closure (X ∩ M.E) :=
      𝒢                 (by simpa [Matroid.closure_inter_ground] using hmem) (M.subset_closure (X ∩ M.E))
    have hle : rkN M (insert e X) ≤ rkN M X := by
      have h2 : M.eRk (insert e X) ≤ M.eRk X := by
        rw [h1]
        exact (M.eRk_mono hsub).trans (by rw [M.eRk_closure_eq, M.eRk_inter_ground])
      rw [← coe_rkN, ← coe_rkN] at h2
      exact_mod_cast h2
    exact le_antisymm hle (rkN_mono M (𝒬                 e X))
  · intro heq
    by_contra hnot
    have h1 := rkN_insert_of_notMem_closure M he hnot
    omega

private lemma rkN_indep_iff {α : Type} (M : Matroid α) [M.Finite]
    {X : Set α} (hX : X ⊆ M.E) :
    M.Indep X ↔ rkN M X = cardN X := by
  constructor
  · intro hI
    have h1 : (rkN M X : ℕ∞) = (cardN X : ℕ∞) := by
      rw [coe_rkN, coe_cardN hX, hI.eRk_eq_encard]
    exact_mod_cast h1
  · intro heq
    obtain ⟨I, hI⟩ := M.exists_isBasis X
    have hIX : I ⊆ X := hI.subset
    have hIcard : cardN I = rkN M X := by
      have h1 : (cardN I : ℕ∞) = (rkN M X : ℕ∞) := by
        rw [coe_cardN (hIX.trans hX), coe_rkN, hI.encard_eq_eRk]
      exact_mod_cast h1
    have hIeq : I = X := by
      by_contra hne
      have hlt := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hIX, hne⟩) hX
      omega
    exact hIeq ▸ hI.indep

private lemma rkN_circuit {α : Type} (M : Matroid α) [M.Finite]
    {C : Set α} (hC : M.IsCircuit C) :
    rkN M C + 1 = cardN C := by
  have h1 : (rkN M C : ℕ∞) + 1 = (cardN C : ℕ∞) := by
    rw [coe_rkN, coe_cardN hC.subset_ground, hC.eRk_add_one_eq]
  exact_mod_cast h1

private lemma rkN_dual {α : Type} (M : Matroid α) [M.Finite]
    {X : Set α} (hX : X ⊆ M.E) :
    rkN M✶ X + rkN M M.E = rkN M (M.E \ X) + cardN X := by
  have h1 : (rkN M✶ X : ℕ∞) + (rkN M M.E : ℕ∞) =
      (rkN M (M.E \ X) : ℕ∞) + (cardN X : ℕ∞) := by
    rw [coe_rkN, coe_rkN_ground, coe_rkN, coe_cardN hX]
    exact Matroid.eRk_dual_add_eRank M X hX
  exact_mod_cast h1

private lemma rkN_total_dual {α : Type} (M : Matroid α) [M.Finite] :
    rkN M M.E + rkN M✶ M.E = cardN M.E := by
  have h := rkN_dual M (𝒰              : M.E ⊆ M.E)
  have hempty : rkN M (M.E \ M.E) = 0 := by
    simp [rkN]
  rw [hempty, zero_add] at h
  omega

private lemma rkN_closure_union {α : Type} (M : Matroid α) [M.Finite] (X Y : Set α) :
    rkN M (M.closure X ∪ Y) = rkN M (X ∪ Y) := by
  have h1 : M.closure (M.closure X ∪ Y) = M.closure (X ∪ Y) := by
    rw [Matroid.closure_union_closure_left_eq]
  rw [← rkN_closure M (M.closure X ∪ Y), h1, rkN_closure]

private lemma cardN_circuit_le_circ {α : Type} (M : Matroid α) [M.Finite]
    {c : ℕ} (hc : circumference M = c) {C : Set α} (hC : M.IsCircuit C) :
    cardN C ≤ c := by
  have hle : C.encard ≤ circumference M :=
    le_iSup₂ (f := fun (S : Set α) (_ : S ∈ {S : Set α | M.IsCircuit S}) => S.encard) C hC
  rw [hc, ← coe_cardN hC.subset_ground] at hle
  exact_mod_cast hle

private lemma exists_circuit_of_circ {α : Type} (M : Matroid α) [M.Finite]
    {c : ℕ} (hc : circumference M = c) (hcpos : 0 < c) :
    ∃ C : Set α, M.IsCircuit C ∧ cardN C = c := by
  by_contra hno
  have hlt : ∀ C : Set α, M.IsCircuit C → C.encard ≤ ((c - 1 : ℕ) : ℕ∞) := by
    intro C hC
    have hle := cardN_circuit_le_circ M hc hC
    have hne : cardN C ≠ c := fun h => hno ⟨C, hC, h⟩
    rw [← coe_cardN hC.subset_ground]
    exact_mod_cast (show cardN C ≤ c - 1 by omega)
  have hsup : circumference M ≤ ((c - 1 : ℕ) : ℕ∞) := iSup₂_le hlt
  rw [hc] at hsup
  have hle' : c ≤ c - 1 := by exact_mod_cast hsup
  omega

private lemma threeConnected_rkN_one {α : Type} (M : Matroid α) [M.Finite]
    (h3c : ThreeConnected M) {X : Set α} (hX : X ⊆ M.E)
    (h1 : 1 ≤ cardN X) (h2 : 1 ≤ cardN (M.E \ X)) :
    rkN M M.E + 1 ≤ rkN M X + rkN M (M.E \ X) := by
  by_contra hlt
  apply h3c.1
  refine ⟨X, hX, ?_, ?_, ?_⟩
  · rw [← coe_cardN hX]; exact_mod_cast h1
  · rw [← coe_cardN 𝒦              ]; exact_mod_cast h2
  · rw [← coe_rkN, ← coe_rkN, ← coe_rkN_ground]; exact_mod_cast (show rkN M X + rkN M (M.E \ X) < rkN M M.E + 1 by omega)

private lemma threeConnected_rkN_two {α : Type} (M : Matroid α) [M.Finite]
    (h3c : ThreeConnected M) {X : Set α} (hX : X ⊆ M.E)
    (h1 : 2 ≤ cardN X) (h2 : 2 ≤ cardN (M.E \ X)) :
    rkN M M.E + 2 ≤ rkN M X + rkN M (M.E \ X) := by
  by_contra hlt
  apply h3c.2
  refine ⟨X, hX, ?_, ?_, ?_⟩
  · rw [← coe_cardN hX]; exact_mod_cast h1
  · rw [← coe_cardN 𝒦              ]; exact_mod_cast h2
  · rw [← coe_rkN, ← coe_rkN, ← coe_rkN_ground]; exact_mod_cast (show rkN M X + rkN M (M.E \ X) < rkN M M.E + 2 by omega)

private lemma three_le_cardN_circuit {α : Type} (M : Matroid α) [M.Finite]
    (h4 : 4 ≤ cardN M.E) (h3c : ThreeConnected M) {C : Set α} (hC : M.IsCircuit C) :
    3 ≤ cardN C := by
  have hsub := hC.subset_ground
  have hrkC := rkN_circuit M hC
  have hne : 1 ≤ cardN C := by
    by_contra h0
    have hC0 : C = ∅ := (cardN_eq_zero_iff hsub).mp (by omega)
    exact hC.nonempty.ne_empty hC0
  have hpart := cardN_sdiff_add hsub 𝒰             
  have hrkCompl := rkN_le_rankN M (M.E \ C)
  by_contra hlt3
  have h12 : cardN C = 1 ∨ cardN C = 2 := by omega
  rcases h12 with hc1 | hc2
  · have := threeConnected_rkN_one M h3c hsub (by omega) (by omega)
    omega
  · have := threeConnected_rkN_two M h3c hsub (by omega) (by omega)
    omega

private lemma indep_of_cardN_le_two {α : Type} (M : Matroid α) [M.Finite]
    (h4 : 4 ≤ cardN M.E) (h3c : ThreeConnected M)
    {X : Set α} (hX : X ⊆ M.E) (hcard : cardN X ≤ 2) :
    M.Indep X := by
  by_contra hdep
  obtain ⟨C, hCX, hC⟩ := (M.not_indep_iff hX).mp hdep |>.exists_isCircuit_subset
  have h3 := three_le_cardN_circuit M h4 h3c hC
  have hle := cardN_mono hCX hX
  omega

private lemma rkN_eq_cardN_of_le_two {α : Type} (M : Matroid α) [M.Finite]
    (h4 : 4 ≤ cardN M.E) (h3c : ThreeConnected M)
    {X : Set α} (hX : X ⊆ M.E) (hcard : cardN X ≤ 2) :
    rkN M X = cardN X :=
  (rkN_indep_iff M hX).mp (indep_of_cardN_le_two M h4 h3c hX hcard)

private lemma exists_two_mem_sdiff {α : Type} {M : Matroid α} [M.Finite]
    {X : Set α} (hX : X ⊆ M.E) (hcard : 2 ≤ cardN X) :
    ∃ a b : α, a ∈ X ∧ b ∈ X ∧ a ≠ b := by
  have hne : X.Nonempty := by
    by_contra hemp
    rw [𝓉                            ] at hemp
    have := (cardN_eq_zero_iff hX).mpr hemp
    omega
  obtain ⟨a, ha⟩ := hne
  have hne2 : (X \ {a}).Nonempty := by
    by_contra hemp
    rw [𝓉                            ] at hemp
    have h1 := cardN_sdiff_add (𝒥.mpr                        ha) hX
    rw [hemp, (cardN_eq_zero_iff (𝒻                M.E)).mpr rfl, cardN_singleton (hX ha)] at h1
    omega
  obtain ⟨b, hbX, hba⟩ := hne2
  exact ⟨a, b, ha, hbX, Ne.symm hba⟩

private lemma exists_mem_of_cardN_pos {α : Type} {M : Matroid α} [M.Finite]
    {X : Set α} (hX : X ⊆ M.E) (hcard : 1 ≤ cardN X) :
    ∃ a : α, a ∈ X := by
  by_contra hno
  have hemp : X = ∅ := 𝓈.mpr                              fun a ha => hno ⟨a, ha⟩
  have := (cardN_eq_zero_iff hX).mpr hemp
  omega

/- ### Part 2: Circumference-3 Rigidity (Eliminating `|E| = 6` and `|E| = 9`) -/

private lemma rkN_eq_two_of_circ_three {α : Type} (M : Matroid α) [M.Finite]
    (h4 : 4 ≤ cardN M.E) (h3c : ThreeConnected M) (hc3 : circumference M = 3) :
    rkN M M.E = 2 := by
  obtain ⟨C₁, hC₁, hC₁card⟩ := exists_circuit_of_circ M (c := 3) hc3 (by omega)
  have hC₁rk : rkN M C₁ = 2 := by have := rkN_circuit M hC₁; omega
  let F : Set α := M.closure C₁
  have hFsub : F ⊆ M.E := M.closure_subset_ground C₁
  have hFrk : rkN M F = 2 := by rw [rkN_closure, hC₁rk]
  have hFcard : 3 ≤ cardN F := by
    rw [← hC₁card]; exact cardN_mono (M.subset_closure C₁) hFsub
  have hrank_ge2 : 2 ≤ rkN M M.E := by
    rw [← hFrk]; exact rkN_le_rankN M F
  by_contra hne2
  have hrank_ge3 : 3 ≤ rkN M M.E := by omega
  have hFcompl_ne : 1 ≤ cardN (M.E \ F) := by
    by_contra h0
    have hEeq : F = M.E := by
      have hcard0 : cardN (M.E \ F) = 0 := by omega
      have hemp := (cardN_eq_zero_iff (M := M) (𝒦               : M.E \ F ⊆ M.E)).mp hcard0
      exact 𝒯                   hFsub (𝓖.mp                 hemp)
    rw [hEeq] at hFrk; omega
  -- By 1-connectivity (`¬ HasSeparation M 1`), `rkN M F + rkN M (M.E \ F) ≥ rkN M M.E + 1`
  have hsep := threeConnected_rkN_one M h3c hFsub (by omega) hFcompl_ne
  obtain ⟨I₁, hI₁⟩ := M.exists_isBasis F hFsub
  obtain ⟨I₂, hI₂⟩ := M.exists_isBasis (M.E \ F) 𝒦              
  have hI₁sub : I₁ ⊆ M.E := hI₁.subset.trans hFsub
  have hI₂sub : I₂ ⊆ M.E := hI₂.subset.trans 𝒦              
  have hdisj : I₁ ∩ I₂ = ∅ := by
    ext x; simp only [𝓓                , 𝓋                      , iff_false]
    rintro ⟨hx1, hx2⟩
    exact (hI₂.subset hx2).2 (hI₁.subset hx1)
  have hI₁card : cardN I₁ = rkN M F := by
    have := (rkN_indep_iff M hI₁sub).mp hI₁.indep
    have hrk : rkN M I₁ = rkN M F := by
      have h1 : (rkN M I₁ : ℕ∞) = (rkN M F : ℕ∞) := by
        rw [coe_rkN, coe_rkN, hI₁.eRk_eq_eRk]
      exact_mod_cast h1
    omega
  have hI₂card : cardN I₂ = rkN M (M.E \ F) := by
    have := (rkN_indep_iff M hI₂sub).mp hI₂.indep
    have hrk : rkN M I₂ = rkN M (M.E \ F) := by
      have h1 : (rkN M I₂ : ℕ∞) = (rkN M (M.E \ F) : ℕ∞) := by
        rw [coe_rkN, coe_rkN, hI₂.eRk_eq_eRk]
      exact_mod_cast h1
    omega
  have hUdep : ¬ M.Indep (I₁ ∪ I₂) := by
    intro hind
    have hcard := (rkN_indep_iff M (𝒩                hI₁sub hI₂sub)).mp hind
    have hsum := cardN_union_add_inter hI₁sub hI₂sub
    rw [hdisj, (cardN_eq_zero_iff (𝒻                M.E)).mpr rfl, add_zero] at hsum
    have hle := rkN_le_rankN M (I₁ ∪ I₂)
    omega
  obtain ⟨C₂, hC₂sub, hC₂⟩ :=
    ((M.not_indep_iff (𝒩                hI₁sub hI₂sub)).mp hUdep).exists_isCircuit_subset
  have hC₂card : cardN C₂ = 3 :=
    le_antisymm (cardN_circuit_le_circ M hc3 hC₂) (three_le_cardN_circuit M h4 h3c hC₂)
  have hC₂not1 : ¬ C₂ ⊆ F := fun hsub => by
    have hsub1 : C₂ ⊆ I₁ := fun x hx => by
      rcases hC₂sub hx with hx1 | hx2
      · exact hx1
      · exact absurd (hsub hx) (hI₂.subset hx2).2
    exact hC₂.dep.not_indep (hI₁.indep.subset hsub1)
  have hC₂not2 : ¬ C₂ ⊆ M.E \ F := fun hsub => by
    have hsub2 : C₂ ⊆ I₂ := fun x hx => by
      rcases hC₂sub hx with hx1 | hx2
      · exact absurd (hI₁.subset hx1) (hsub hx).2
      · exact hx2
    exact hC₂.dep.not_indep (hI₂.indep.subset hsub2)
  have hC₂F_sub : C₂ ∩ F ⊆ C₂ := 𝒳                    
  have hC₂F_pos : 1 ≤ cardN (C₂ ∩ F) := by
    by_contra h0
    have hcard0 : cardN (C₂ ∩ F) = 0 := by omega
    have hemp := (cardN_eq_zero_iff (M := M) (hC₂F_sub.trans hC₂.subset_ground)).mp hcard0
    apply hC₂not2
    intro x hx
    exact ⟨hC₂.subset_ground hx, fun hxF => 𝓈.mp                              hemp x ⟨hx, hxF⟩⟩
  have hC₂dF_pos : 1 ≤ cardN (C₂ \ F) := by
    by_contra h0
    have hcard0 : cardN (C₂ \ F) = 0 := by omega
    have hemp := (cardN_eq_zero_iff (M := M) (𝒦.trans               hC₂.subset_ground)).mp hcard0
    exact hC₂not1 (𝓖.mp                 hemp)
  have hsplit : cardN (C₂ \ F) + cardN (C₂ ∩ F) = 3 := by
    have h1 := cardN_sdiff_add hC₂F_sub hC₂.subset_ground
    have hdiff : C₂ \ (C₂ ∩ F) = C₂ \ F := by ext x; simp
    rw [hdiff, hC₂card] at h1
    exact h1
  -- Cannot have `cardN (C₂ ∩ F) = 2` since the remaining element would lie in `M.closure F = F`
  have hnot2 : cardN (C₂ ∩ F) ≠ 2 := by
    intro h2
    have h1 : cardN (C₂ \ F) = 1 := by omega
    obtain ⟨y, hyC₂, hyF⟩ := exists_mem_of_cardN_pos (M := M) (X := C₂ \ F) (𝒦.trans               hC₂.subset_ground) (by omega)
    have hdiff_eq : C₂ \ {y} = C₂ ∩ F := by
      have hsub : C₂ ∩ F ⊆ C₂ \ {y} := fun z ⟨hzC, hzF⟩ => ⟨hzC, fun hzy => hyF (hzy ▸ hzF)⟩
      by_contra hne
      have hlt := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)
        (𝒦.trans               hC₂.subset_ground)
      have hcard_d := cardN_sdiff_add (𝒥.mpr                        hyC₂) hC₂.subset_ground
      rw [cardN_singleton (hC₂.subset_ground hyC₂), hC₂card] at hcard_d
      omega
    have hy_cl : y ∈ M.closure (C₂ \ {y}) := hC₂.mem_closure_diff_singleton_of_mem hyC₂
    rw [hdiff_eq] at hy_cl
    have hmemF : y ∈ F := by
      have := M.closure_subset_closure (𝒱                      : C₂ ∩ F ⊆ F) hy_cl
      simpa [F] using this
    exact hyF hmemF
  have hC₂F_one : cardN (C₂ ∩ F) = 1 := by omega
  have hC₂dF_two : cardN (C₂ \ F) = 2 := by omega
  obtain ⟨x, hxC₂, hxF⟩ := exists_mem_of_cardN_pos (M := M) (X := C₂ ∩ F) (hC₂F_sub.trans hC₂.subset_ground) (by omega)
  obtain ⟨u, v, ⟨huC₂, huF⟩, ⟨hvC₂, hvF⟩, huv⟩ :=
    exists_two_mem_sdiff (M := M) (X := C₂ \ F) (𝒦.trans               hC₂.subset_ground) (by omega)
  have hC₂_eq : C₂ = {x, u, v} := by
    have hsub : ({x, u, v} : Set α) ⊆ C₂ := by
      intro z hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : cardN ({x, u, v} : Set α) = 3 :=
      cardN_triple (hC₂.subset_ground hxC₂) (hC₂.subset_ground huC₂) (hC₂.subset_ground hvC₂)
        (fun h => huF (h ▸ hxF)) (fun h => hvF (h ▸ hxF)) huv
    by_contra hne
    have hlt := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩) hC₂.subset_ground
    omega
  -- Pick two distinct elements `a, b ∈ F \ {x}` so `{x, a, b}` is a 3-circuit in `F`
  have hFx_ge2 : 2 ≤ cardN (F \ {x}) := by
    have h1 := cardN_sdiff_add (𝒥.mpr                        hxF) hFsub
    rw [cardN_singleton (hFsub hxF)] at h1
    omega
  obtain ⟨a, b, ⟨haF, hax⟩, ⟨hbF, hbx⟩, hab⟩ :=
    exists_two_mem_sdiff (𝒦.trans               hFsub) hFx_ge2
  have hT_sub : ({x, a, b} : Set α) ⊆ F := by
    intro z hz; rcases hz with rfl | rfl | rfl <;> assumption
  have hT_card : cardN ({x, a, b} : Set α) = 3 :=
    cardN_triple (hFsub hxF) (hFsub haF) (hFsub hbF) (Ne.symm hax) (Ne.symm hbx) hab
  have hT_dep : ¬ M.Indep ({x, a, b} : Set α) := by
    intro hind
    have h1 := (rkN_indep_iff M (hT_sub.trans hFsub)).mp hind
    have h2 := rkN_mono M hT_sub
    omega
  obtain ⟨C₀, hC₀sub, hC₀⟩ := ((M.not_indep_iff (hT_sub.trans hFsub)).mp hT_dep).exists_isCircuit_subset
  have hC₀card : cardN C₀ = 3 :=
    le_antisymm (cardN_circuit_le_circ M hc3 hC₀) (three_le_cardN_circuit M h4 h3c hC₀)
  have hC₀_eq : C₀ = {x, a, b} := by
    by_contra hne
    have hlt := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hC₀sub, hne⟩) (hT_sub.trans hFsub)
    omega
  rw [hC₀_eq] at hC₀
  -- Eliminate `x` between `C₀ = {x, a, b}` and `C₂ = {x, u, v}`
  have hne_circ : ({x, a, b} : Set α) ≠ C₂ := fun h => huF (hT_sub (h ▸ huC₂))
  obtain ⟨C₃, hC₃sub, hC₃⟩ := hC₀.elimination hC₂ hne_circ x
  have hC₃card : cardN C₃ = 3 :=
    le_antisymm (cardN_circuit_le_circ M hc3 hC₃) (three_le_cardN_circuit M h4 h3c hC₃)
  have hC₃_in : C₃ ⊆ {a, b, u, v} := by
    intro z hz
    obtain ⟨hzU, hzx⟩ := hC₃sub hz
    rcases hzU with hz0 | hz2
    · rcases hz0 with rfl | rfl | rfl
      · exact absurd rfl hzx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rw [hC₂_eq] at hz2
      rcases hz2 with rfl | rfl | rfl
      · exact absurd rfl hzx
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  -- Either `{a, b} ⊆ C₃` (impossible since `u, v ∉ F`), or `{u, v} ⊆ C₃` and one of `a, b ∈ C₃`
  by_cases hab_in : a ∈ C₃ ∧ b ∈ C₃
  · have hC₃_ne_ab : ({a, b} : Set α) ⊂ C₃ := by
      refine ssubset_iff_subset_ne.mpr ⟨fun z hz => by rcases hz with rfl | rfl; exact hab_in.1; exact hab_in.2, ?_⟩
      intro heq
      have h2 := cardN_pair (hFsub haF) (hFsub hbF) hab
      rw [heq, hC₃card] at h2; omega
    obtain ⟨w, hwC₃, hwab⟩ := 𝒴                     hC₃_ne_ab
    have hw_uv : w = u ∨ w = v := by
      rcases hC₃_in hwC₃ with rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hwab
      · exact absurd (Or.inr rfl) hwab
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hdiff_ab : C₃ \ {w} = {a, b} := by
      have hsub : ({a, b} : Set α) ⊆ C₃ \ {w} := fun z hz => by
        refine ⟨?_, fun hzw => hwab (hzw ▸ hz)⟩
        rcases hz with rfl | rfl; exact hab_in.1; exact hab_in.2
      by_contra hne
      have hlt := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)
        (𝒦.trans               hC₃.subset_ground)
      have h1 := cardN_sdiff_add (𝒥.mpr                        hwC₃) hC₃.subset_ground
      rw [cardN_singleton (hC₃.subset_ground hwC₃), hC₃card] at h1
      have h2 := cardN_pair (hFsub haF) (hFsub hbF) hab
      omega
    have hw_cl : w ∈ M.closure {a, b} := by
      rw [← hdiff_ab]; exact hC₃.mem_closure_diff_singleton_of_mem hwC₃
    have hwF : w ∈ F := by
      have hsub : ({a, b} : Set α) ⊆ F := fun z hz => by rcases hz with rfl | rfl; exact haF; exact hbF
      simpa [F] using M.closure_subset_closure hsub hw_cl
    rcases hw_uv with rfl | rfl
    · exact huF hwF
    · exact hvF hwF
  · -- At least one of `a, b` is missing from `C₃`, so `{u, v} ⊆ C₃` and one of `a, b` is in `C₃`
    have hex_ab : ∃ c ∈ ({a, b} : Set α), C₃ = {c, u, v} := by
      by_cases ha3 : a ∈ C₃
      · have hb3 : b ∉ C₃ := fun h => hab_in ⟨ha3, h⟩
        have hsub : C₃ ⊆ {a, u, v} := fun z hz => by
          rcases hC₃_in hz with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hz hb3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hcard3 : cardN ({a, u, v} : Set α) = 3 :=
          cardN_triple (hFsub haF) (hC₂.subset_ground huC₂) (hC₂.subset_ground hvC₂)
            (fun h => huF (h ▸ haF)) (fun h => hvF (h ▸ haF)) huv
        have heq : C₃ = {a, u, v} := by
          by_contra hne
          have hlt := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
            (𝒢                 (hFsub haF) (𝒢                 (hC₂.subset_ground huC₂)
              (𝒥.mpr                        (hC₂.subset_ground hvC₂))))
          omega
        exact ⟨a, Or.inl rfl, heq⟩
      · have hsub : C₃ ⊆ {b, u, v} := fun z hz => by
          rcases hC₃_in hz with rfl | rfl | rfl | rfl
          · exact absurd hz ha3
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hcard3 : cardN ({b, u, v} : Set α) = 3 :=
          cardN_triple (hFsub hbF) (hC₂.subset_ground huC₂) (hC₂.subset_ground hvC₂)
            (fun h => huF (h ▸ hbF)) (fun h => hvF (h ▸ hbF)) huv
        have heq : C₃ = {b, u, v} := by
          by_contra hne
          have hlt := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
            (𝒢                 (hFsub hbF) (𝒢                 (hC₂.subset_ground huC₂)
              (𝒥.mpr                        (hC₂.subset_ground hvC₂))))
          omega
        exact ⟨b, Or.inr rfl, heq⟩
    obtain ⟨c, hc_ab, hC₃eq⟩ := hex_ab
    have hcF : c ∈ F := by rcases hc_ab with rfl | rfl; exact haF; exact hbF
    have hcx : c ≠ x := by rcases hc_ab with rfl | rfl; exact hax; exact hbx
    -- Both `x` and `c` lie in `M.closure {u, v}`, forcing `u ∈ F`!
    have hx_cl : x ∈ M.closure {u, v} := by
      have h1 := hC₂.mem_closure_diff_singleton_of_mem hxC₂
      have hdiff : C₂ \ {x} = {u, v} := by
        rw [hC₂_eq]; ext z; simp only [𝒸           , 𝒞                 , 𝒜                    ]
        constructor
        · rintro ⟨rfl | rfl | rfl, hzx⟩
          · exact absurd rfl hzx
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), fun h => huF (h ▸ hxF)⟩
          · exact ⟨Or.inr (Or.inr rfl), fun h => hvF (h ▸ hxF)⟩
      rwa [hdiff] at h1
    have hc_cl : c ∈ M.closure {u, v} := by
      have hcC₃ : c ∈ C₃ := by rw [hC₃eq]; exact Or.inl rfl
      have h1 := hC₃.mem_closure_diff_singleton_of_mem hcC₃
      have hdiff : C₃ \ {c} = {u, v} := by
        rw [hC₃eq]; ext z; simp only [𝒸           , 𝒞                 , 𝒜                    ]
        constructor
        · rintro ⟨rfl | rfl | rfl, hzc⟩
          · exact absurd rfl hzc
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), fun h => huF (h ▸ hcF)⟩
          · exact ⟨Or.inr (Or.inr rfl), fun h => hvF (h ▸ hcF)⟩
      rwa [hdiff] at h1
    -- `rkN M {x, c} = 2 = rkN M F` and `{x, c} ⊆ F` gives `F = M.closure {x, c} ⊆ M.closure {u, v}`
    have hxc_sub : ({x, c} : Set α) ⊆ M.closure {u, v} := by
      intro z hz; rcases hz with rfl | rfl; exact hx_cl; exact hc_cl
    have hxc_rk : rkN M ({x, c} : Set α) = 2 := by
      rw [rkN_eq_cardN_of_le_two M h4 h3c (𝒢                 (hFsub hxF) (𝒥.mpr                        (hFsub hcF)))
        (by rw [cardN_pair (hFsub hxF) (hFsub hcF) (Ne.symm hcx)]),
        cardN_pair (hFsub hxF) (hFsub hcF) (Ne.symm hcx)]
    have hcl_xc : M.closure {x, c} = F := by
      refine 𝒯                   ?_ ?_
      · have hsub : ({x, c} : Set α) ⊆ F := fun z hz => by rcases hz with rfl | rfl; exact hxF; exact hcF
        simpa [F] using M.closure_subset_closure hsub
      · intro z hzF
        rw [mem_closure_iff_rkN_insert M (hFsub hzF)]
        have hsub : insert z {x, c} ⊆ F := 𝒢                 hzF (fun w hw => by rcases hw with rfl | rfl; exact hxF; exact hcF)
        have hle := rkN_mono M hsub
        have hge := rkN_mono M (𝒬                 z ({x, c} : Set α))
        omega
    have hu_in_cl : insert u F ⊆ M.closure {u, v} := by
      refine 𝒢                 (mem_closure_of_mem M (Or.inl rfl) (hC₂.subset_ground huC₂)) ?_
      rw [← hcl_xc]
      simpa using M.closure_subset_closure hxc_sub
    have hu_rk : rkN M (insert u F) = rkN M F := by
      have hle : rkN M (insert u F) ≤ rkN M (M.closure {u, v}) := rkN_mono M hu_in_cl
      rw [rkN_closure] at hle
      have huv_le : rkN M ({u, v} : Set α) ≤ 2 := by
        have := rkN_le_cardN M (𝒢                 (hC₂.subset_ground huC₂)
          (𝒥.mpr                        (hC₂.subset_ground hvC₂)))
        rw [cardN_pair (hC₂.subset_ground huC₂) (hC₂.subset_ground hvC₂) huv] at this
        exact this
      have hge := rkN_mono M (𝒬                 u F)
      omega
    have hu_mem : u ∈ F := by
      have := (mem_closure_iff_rkN_insert M (hC₂.subset_ground huC₂)).mpr hu_rk
      simpa [F] using this
    exact huF hu_mem

private lemma dual_circ_ge_pred_of_circ_three {α : Type} (M : Matroid α) [M.Finite]
    (h4 : 4 ≤ cardN M.E) (h3c : ThreeConnected M) (hc3 : circumference M = 3)
    {cd : ℕ} (hcd : circumference M✶ = cd) :
    cardN M.E - 1 ≤ cd := by
  have hrk2 : rkN M M.E = 2 := rkN_eq_two_of_circ_three M h4 h3c hc3
  obtain ⟨e, he⟩ := exists_mem_of_cardN_pos 𝒰              (by omega : 1 ≤ cardN M.E)
  let C : Set α := M.E \ {e}
  have hCsub : C ⊆ M.E := 𝒦              
  have hCcard : cardN C = cardN M.E - 1 := by
    have h1 := cardN_sdiff_add (𝒥.mpr                        he) 𝒰             
    rw [cardN_singleton he] at h1
    change cardN C + 1 = cardN M.E at h1
    omega
  have hCrk : rkN M✶ C = cardN M.E - 2 := by
    have h1 := rkN_dual M hCsub
    have hdiff : M.E \ C = {e} := by
      ext x; simp only [C, 𝒸           , 𝒜                    , not_and, not_not]
      exact ⟨fun ⟨hxE, h⟩ => h hxE, fun h => by rw [h]; exact ⟨he, fun _ => rfl⟩⟩
    rw [hdiff, hrk2, rkN_eq_cardN_of_le_two M h4 h3c (𝒥.mpr                        he)
      (by rw [cardN_singleton he]; omega), cardN_singleton he, hCcard] at h1
    omega
  have hCdep : M✶.Dep C := (M✶.not_indep_iff (by simpa [Matroid.dual_ground] using hCsub)).mp fun hind => by
    have := (rkN_indep_iff M✶ (by simpa [Matroid.dual_ground] using hCsub)).mp hind
    omega
  have hCssub : ∀ x ∈ C, M✶.Indep (C \ {x}) := by
    intro x hxC
    have hxsub : C \ {x} ⊆ M.E := 𝒦.trans               hCsub
    rw [rkN_indep_iff M✶ (by simpa [Matroid.dual_ground] using hxsub)]
    have hcard_x : cardN (C \ {x}) = cardN M.E - 2 := by
      have h1 := cardN_sdiff_add (𝒥.mpr                        hxC) hCsub
      rw [cardN_singleton (hCsub hxC), hCcard] at h1
      omega
    have hxe : x ≠ e := hxC.2
    have hdiff : M.E \ (C \ {x}) = {x, e} := by
      ext z; simp only [C, 𝒸           , 𝒞                 , 𝒜                    ]
      constructor
      · intro ⟨hzE, hnot⟩
        by_cases hze : z = e
        · exact Or.inr hze
        · by_cases hzx : z = x
          · exact Or.inl hzx
          · exact absurd ⟨⟨hzE, hze⟩, hzx⟩ hnot
      · rintro (rfl | rfl)
        · exact ⟨hCsub hxC, fun h => h.2 rfl⟩
        · exact ⟨he, fun h => h.1.2 rfl⟩
    have h1 := rkN_dual M hxsub
    rw [hdiff, hrk2, rkN_eq_cardN_of_le_two M h4 h3c
      (𝒢                 (hCsub hxC) (𝒥.mpr                        he))
      (by rw [cardN_pair (hCsub hxC) he hxe]),
      cardN_pair (hCsub hxC) he hxe, hcard_x] at h1
    omega
  have hCcirc : M✶.IsCircuit C := by
    obtain ⟨C', hC'sub, hC'⟩ := hCdep.exists_isCircuit_subset
    have hC'eq : C' = C := by
      by_contra hne
      obtain ⟨x, hxC, hxC'⟩ := 𝒴                     (ssubset_iff_subset_ne.mpr ⟨hC'sub, hne⟩)
      exact hC'.dep.not_indep ((hCssub x hxC).subset (𝒾                         hC'sub hxC'))
    rwa [← hC'eq]
  have hle := cardN_circuit_le_circ M✶ hcd hCcirc
  omega

/- ### Part 3: Rank Determination on `|E| = 8` (`r(M) = r(M✶) = 4`) -/

private lemma rkN_ge_four_of_eight {α : Type} (M : Matroid α) [M.Finite]
    (h8 : cardN M.E = 8) (h3c : ThreeConnected M)
    (hc4 : circumference M = 4) (hcd4 : circumference M✶ = 4) :
    4 ≤ rkN M M.E := by
  have h4 : 4 ≤ cardN M.E := by omega
  obtain ⟨C₄, hC₄, hC₄card⟩ := exists_circuit_of_circ M (c := 4) hc4 (by omega)
  have hC₄rk : rkN M C₄ = 3 := by have := rkN_circuit M hC₄; omega
  have hge3 : 3 ≤ rkN M M.E := by rw [← hC₄rk]; exact rkN_le_rankN M C₄
  by_contra hlt4
  have hrk3 : rkN M M.E = 3 := by omega
  -- Every line `L = M.closure {a, b}` (`a ≠ b`) has `rkN M L = 2`, hence `M.E \ L` is a cocircuit, hence `cardN L ≥ 4`!
  have hline_ge4 : ∀ a b : α, a ∈ M.E → b ∈ M.E → a ≠ b →
      4 ≤ cardN (M.closure {a, b}) := by
    intro a b ha hb hab
    let L : Set α := M.closure {a, b}
    have hLsub : L ⊆ M.E := M.closure_subset_ground _
    have hLrk : rkN M L = 2 := by
      rw [rkN_closure, rkN_eq_cardN_of_le_two M h4 h3c
        (𝒢                 ha (𝒥.mpr                        hb))
        (by rw [cardN_pair ha hb hab]), cardN_pair ha hb hab]
    let D : Set α := M.E \ L
    have hDsub : D ⊆ M.E := 𝒦              
    have hDrk : rkN M✶ D + 1 = cardN D := by
      have h1 := rkN_dual M hDsub
      have hdiff : M.E \ D = L := 𝒲                         hLsub
      rw [hdiff, hrk3, hLrk] at h1
      omega
    have hDdep : M✶.Dep D := (M✶.not_indep_iff (by simpa [Matroid.dual_ground] using hDsub)).mp fun hind => by
      have := (rkN_indep_iff M✶ (by simpa [Matroid.dual_ground] using hDsub)).mp hind
      omega
    have hDssub : ∀ x ∈ D, M✶.Indep (D \ {x}) := by
      intro x hxD
      have hxsub : D \ {x} ⊆ M.E := 𝒦.trans               hDsub
      rw [rkN_indep_iff M✶ (by simpa [Matroid.dual_ground] using hxsub)]
      have hdiff : M.E \ (D \ {x}) = insert x L := by
        ext z; simp only [D, 𝒸           , 𝒞                 ]
        constructor
        · intro ⟨hzE, hnot⟩
          by_cases hzx : z = x
          · exact Or.inl hzx
          · by_cases hzL : z ∈ L
            · exact Or.inr hzL
            · exact absurd ⟨⟨hzE, hzL⟩, hzx⟩ hnot
        · rintro (rfl | hzL)
          · exact ⟨hDsub hxD, fun h => h.2 rfl⟩
          · exact ⟨hLsub hzL, fun h => h.1.2 hzL⟩
      have h1 := rkN_dual M hxsub
      have hins_rk : rkN M (insert x L) = 3 := by
        have hnotcl : x ∉ M.closure L := by simpa [L] using hxD.2
        rw [rkN_insert_of_notMem_closure M (hDsub hxD) hnotcl, hLrk]
      rw [hdiff, hrk3, hins_rk] at h1
      omega
    have hDcirc : M✶.IsCircuit D := by
      obtain ⟨C', hC'sub, hC'⟩ := hDdep.exists_isCircuit_subset
      have hC'eq : C' = D := by
        by_contra hne
        obtain ⟨x, hxD, hxC'⟩ := 𝒴                     (ssubset_iff_subset_ne.mpr ⟨hC'sub, hne⟩)
        exact hC'.dep.not_indep ((hDssub x hxD).subset (𝒾                         hC'sub hxC'))
      rwa [← hC'eq]
    have hDle4 : cardN D ≤ 4 := cardN_circuit_le_circ M✶ hcd4 hDcirc
    have hpart := cardN_sdiff_add hLsub 𝒰             
    change cardN D + cardN L = cardN M.E at hpart
    change 4 ≤ cardN L
    omega
  -- Pick a line `L` (`cardN L ≥ 4`) and a point `p ∈ M.E \ L`; the lines `M.closure {p, x}` (`x ∈ L`) force `≥ 13` points!
  obtain ⟨a, b, ha, hb, hab⟩ := exists_two_mem_sdiff 𝒰              (by omega : 2 ≤ cardN M.E)
  let L : Set α := M.closure {a, b}
  have hLsub : L ⊆ M.E := M.closure_subset_ground _
  have hLrk : rkN M L = 2 := by
    rw [rkN_closure, rkN_eq_cardN_of_le_two M h4 h3c
      (𝒢                 ha (𝒥.mpr                        hb))
      (by rw [cardN_pair ha hb hab]), cardN_pair ha hb hab]
  have hLge4 : 4 ≤ cardN L := hline_ge4 a b ha hb hab
  have hLne : L ≠ M.E := fun h => by rw [h] at hLrk; omega
  obtain ⟨p, hpE, hpL⟩ := 𝒴                     (ssubset_iff_subset_ne.mpr ⟨hLsub, hLne⟩)
  -- Pick 3 distinct points `x₁, x₂, x₃ ∈ L` (even 3 points give `cardN ≥ 5 + 3 * 2 = 11 > 8`!)
  obtain ⟨x₁, x₂, hx₁L, hx₂L, hx₁₂⟩ := exists_two_mem_sdiff hLsub (by omega : 2 ≤ cardN L)
  have hLrem : 2 ≤ cardN (L \ {x₁, x₂}) := by
    have hsub : ({x₁, x₂} : Set α) ⊆ L := fun z hz => by rcases hz with rfl | rfl; exact hx₁L; exact hx₂L
    have h1 := cardN_sdiff_add hsub hLsub
    rw [cardN_pair (hLsub hx₁L) (hLsub hx₂L) hx₁₂] at h1
    omega
  obtain ⟨x₃, _, ⟨hx₃L, hx₃not⟩, _, _⟩ := exists_two_mem_sdiff (𝒦.trans               hLsub) hLrem
  have hx₁₃ : x₁ ≠ x₃ := fun h => hx₃not (Or.inl h.symm)
  have hx₂₃ : x₂ ≠ x₃ := fun h => hx₃not (Or.inr h.symm)
  have hpx_ne : ∀ x ∈ L, p ≠ x := fun x hx h => hpL (h ▸ hx)
  -- For any `x ∈ L`, `L_x \ {p, x}` is disjoint from `insert p L` and has size `≥ 2`
  have hdisj_base : ∀ x ∈ L, Disjoint (M.closure {p, x} \ {p, x}) (insert p L) := by
    intro x hxL
    rw [𝓔                ]
    intro z ⟨hzcl, hzpx⟩ hz_in
    rcases hz_in with rfl | hzL
    · exact hzpx (Or.inl rfl)
    · have hzx : z ≠ x := fun h => hzpx (Or.inr h)
      have hxz_sub : ({x, z} : Set α) ⊆ M.closure {p, x} := fun w hw => by
        rcases hw with rfl | rfl
        · exact mem_closure_of_mem M (Or.inr rfl) (hLsub hxL)
        · exact hzcl
      have hxz_L : M.closure {x, z} = L := by
        have hsubL : ({x, z} : Set α) ⊆ L := fun w hw => by rcases hw with rfl | rfl; exact hxL; exact hzL
        refine 𝒯                   (by simpa [L] using M.closure_subset_closure hsubL) fun w hwL => ?_
        rw [mem_closure_iff_rkN_insert M (hLsub hwL)]
        have hle := rkN_mono M (𝒢                 hwL hsubL)
        have hge := rkN_mono M (𝒬                 w ({x, z} : Set α))
        have hrk2 : rkN M ({x, z} : Set α) = 2 := by
          rw [rkN_eq_cardN_of_le_two M h4 h3c (hsubL.trans hLsub)
            (by rw [cardN_pair (hLsub hxL) (hLsub hzL) (Ne.symm hzx)]),
            cardN_pair (hLsub hxL) (hLsub hzL) (Ne.symm hzx)]
        omega
      have hp_rk : rkN M (insert p L) ≤ 2 := by
        have hsub : insert p L ⊆ M.closure {p, x} := 𝒢                 (mem_closure_of_mem M (Or.inl rfl) hpE)
          (by rw [← hxz_L]; simpa using M.closure_subset_closure hxz_sub)
        have hle := rkN_mono M hsub
        rw [rkN_closure] at hle
        have h2 := rkN_le_cardN M (𝒢                 hpE (𝒥.mpr                        (hLsub hxL)))
        rw [cardN_pair hpE (hLsub hxL) (hpx_ne x hxL)] at h2
        omega
      have hp_rk3 := rkN_insert_of_notMem_closure M hpE
        (show p ∉ M.closure L from by rwa [show M.closure L = L from M.closure_closure {a, b}])
      rw [hLrk] at hp_rk3
      omega
  have hdisj_pair : ∀ x ∈ L, ∀ y ∈ L, x ≠ y →
      Disjoint (M.closure {p, x} \ {p, x}) (M.closure {p, y} \ {p, y}) := by
    intro x hxL y hyL hxy
    rw [𝓔                ]
    intro z ⟨hzx, hzpx⟩ ⟨hzy, _⟩
    have hzp : z ≠ p := fun h => hzpx (Or.inl h)
    have hpz_sub : ({p, z} : Set α) ⊆ M.closure {p, x} := fun w hw => by
      rcases hw with rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) hpE; exact hzx
    have hpx_rk : rkN M (M.closure {p, x}) = 2 := by
      rw [rkN_closure, rkN_eq_cardN_of_le_two M h4 h3c
        (𝒢                 hpE (𝒥.mpr                        (hLsub hxL)))
        (by rw [cardN_pair hpE (hLsub hxL) (hpx_ne x hxL)]),
        cardN_pair hpE (hLsub hxL) (hpx_ne x hxL)]
    have hpz_rk : rkN M ({p, z} : Set α) = 2 := by
      have hzE := M.closure_subset_ground _ hzx
      rw [rkN_eq_cardN_of_le_two M h4 h3c (𝒢                 hpE (𝒥.mpr                        hzE))
        (by rw [cardN_pair hpE hzE (Ne.symm hzp)]),
        cardN_pair hpE hzE (Ne.symm hzp)]
    have hcl_eq1 : M.closure {p, z} = M.closure {p, x} := by
      refine 𝒯                   (by simpa using M.closure_subset_closure hpz_sub) fun w hw => ?_
      rw [mem_closure_iff_rkN_insert M (M.closure_subset_ground _ hw)]
      have hle := rkN_mono M (𝒢                 hw hpz_sub)
      have hge := rkN_mono M (𝒬                 w ({p, z} : Set α))
      omega
    have hcl_eq2 : M.closure {p, z} = M.closure {p, y} := by
      have hpz_sub2 : ({p, z} : Set α) ⊆ M.closure {p, y} := fun w hw => by
        rcases hw with rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) hpE; exact hzy
      have hpy_rk : rkN M (M.closure {p, y}) = 2 := by
        rw [rkN_closure, rkN_eq_cardN_of_le_two M h4 h3c
          (𝒢                 hpE (𝒥.mpr                        (hLsub hyL)))
          (by rw [cardN_pair hpE (hLsub hyL) (hpx_ne y hyL)]),
          cardN_pair hpE (hLsub hyL) (hpx_ne y hyL)]
      refine 𝒯                   (by simpa using M.closure_subset_closure hpz_sub2) fun w hw => ?_
      rw [mem_closure_iff_rkN_insert M (M.closure_subset_ground _ hw)]
      have hle := rkN_mono M (𝒢                 hw hpz_sub2)
      have hge := rkN_mono M (𝒬                 w ({p, z} : Set α))
      omega
    have hy_in_x : y ∈ M.closure {p, x} := by
      rw [← hcl_eq1, hcl_eq2]; exact mem_closure_of_mem M (Or.inr rfl) (hLsub hyL)
    have hxy_sub : ({x, y} : Set α) ⊆ M.closure {p, x} := fun w hw => by
      rcases hw with rfl | rfl; exact mem_closure_of_mem M (Or.inr rfl) (hLsub hxL); exact hy_in_x
    have hxy_L : M.closure {x, y} = L := by
      have hsubL : ({x, y} : Set α) ⊆ L := fun w hw => by rcases hw with rfl | rfl; exact hxL; exact hyL
      refine 𝒯                   (by simpa [L] using M.closure_subset_closure hsubL) fun w hwL => ?_
      rw [mem_closure_iff_rkN_insert M (hLsub hwL)]
      have hle := rkN_mono M (𝒢                 hwL hsubL)
      have hge := rkN_mono M (𝒬                 w ({x, y} : Set α))
      have hrk2 : rkN M ({x, y} : Set α) = 2 := by
        rw [rkN_eq_cardN_of_le_two M h4 h3c (hsubL.trans hLsub)
          (by rw [cardN_pair (hLsub hxL) (hLsub hyL) hxy]),
          cardN_pair (hLsub hxL) (hLsub hyL) hxy]
      omega
    have hp_rk : rkN M (insert p L) ≤ 2 := by
      have hsub : insert p L ⊆ M.closure {p, x} := 𝒢                 (mem_closure_of_mem M (Or.inl rfl) hpE)
        (by rw [← hxy_L]; simpa using M.closure_subset_closure hxy_sub)
      have hle := rkN_mono M hsub
      omega
    have hp_rk3 := rkN_insert_of_notMem_closure M hpE
      (show p ∉ M.closure L from by rwa [show M.closure L = L from M.closure_closure {a, b}])
    rw [hLrk] at hp_rk3
    omega
  have hbranch_ge2 : ∀ x ∈ L, 2 ≤ cardN (M.closure {p, x} \ {p, x}) := by
    intro x hxL
    have hge4 := hline_ge4 p x hpE (hLsub hxL) (hpx_ne x hxL)
    have h1 := cardN_sdiff_add (M.subset_closure {p, x} (𝒢                 hpE (𝒥.mpr                        (hLsub hxL)))) (M.closure_subset_ground _)
    rw [cardN_pair hpE (hLsub hxL) (hpx_ne x hxL)] at h1
    omega
  -- Sum cardinalities of `insert p L`, `B₁`, `B₂` (`5 + 2 + 2 = 9 > 8`)!
  let B₀ : Set α := insert p L
  let B₁ : Set α := M.closure {p, x₁} \ {p, x₁}
  let B₂ : Set α := M.closure {p, x₂} \ {p, x₂}
  have hB₀sub : B₀ ⊆ M.E := 𝒢                 hpE hLsub
  have hB₁sub : B₁ ⊆ M.E := 𝒦.trans               (M.closure_subset_ground _)
  have hB₂sub : B₂ ⊆ M.E := 𝒦.trans               (M.closure_subset_ground _)
  have hB₀card : 5 ≤ cardN B₀ := by
    rw [cardN_insert_of_notMem hpE hpL hLsub]; omega
  have hB₁card : 2 ≤ cardN B₁ := hbranch_ge2 x₁ hx₁L
  have hB₂card : 2 ≤ cardN B₂ := hbranch_ge2 x₂ hx₂L
  have hd01 : B₀ ∩ B₁ = ∅ := 𝒹.mp                               (hdisj_base x₁ hx₁L).symm
  have hd01_2 : (B₀ ∪ B₁) ∩ B₂ = ∅ := by
    rw [Set.union_inter_distrib_right,
      𝒹.mp                               (hdisj_base x₂ hx₂L).symm,
      𝒹.mp                               (hdisj_pair x₁ hx₁L x₂ hx₂L hx₁₂), Set.empty_union]
  have hu1 := cardN_union_add_inter hB₀sub hB₁sub
  rw [hd01, (cardN_eq_zero_iff (𝒻                M.E)).mpr rfl, add_zero] at hu1
  have hu2 := cardN_union_add_inter (𝒩                hB₀sub hB₁sub) hB₂sub
  rw [hd01_2, (cardN_eq_zero_iff (𝒻                M.E)).mpr rfl, add_zero] at hu2
  have hle8 := cardN_mono (𝒩                (𝒩                hB₀sub hB₁sub) hB₂sub) 𝒰             
  omega

private lemma rank_eq_four_of_eight {α : Type} (M : Matroid α) [M.Finite]
    (h8 : cardN M.E = 8) (h3c : ThreeConnected M) (h3cd : ThreeConnected M✶)
    (hc4 : circumference M = 4) (hcd4 : circumference M✶ = 4) :
    rkN M M.E = 4 ∧ rkN M✶ M.E = 4 := by
  have h1 := rkN_ge_four_of_eight M h8 h3c hc4 hcd4
  have h8d : cardN M✶.E = 8 := by simpa [Matroid.dual_ground] using h8
  have h2 := rkN_ge_four_of_eight M✶ h8d h3cd hcd4 (by simpa [Matroid.dual_dual] using hc4)
  rw [Matroid.dual_ground] at h2
  have htot := rkN_total_dual M
  omega

/- ### Part 4: Elimination of 3-Circuits on `|E| = 8` -/

private lemma no_three_circuit_of_eight {α : Type} (M : Matroid α) [M.Finite]
    (h8 : cardN M.E = 8) (hrk4 : rkN M M.E = 4)
    (h3c : ThreeConnected M) (h3cd : ThreeConnected M✶)
    (hc4 : circumference M = 4) (hcd4 : circumference M✶ = 4) :
    ∀ T : Set α, M.IsCircuit T → cardN T ≠ 3 := by
  have h4 : 4 ≤ cardN M.E := by omega
  have h4d : 4 ≤ cardN M✶.E := by simpa [Matroid.dual_ground] using h4
  intro T hT hT3
  have hTrk : rkN M T = 2 := by have := rkN_circuit M hT; omega
  let F : Set α := M.closure T
  have hFsub : F ⊆ M.E := M.closure_subset_ground T
  have hFrk : rkN M F = 2 := by rw [rkN_closure, hTrk]
  have hFge3 : 3 ≤ cardN F := by rw [← hT3]; exact cardN_mono (M.subset_closure T) hFsub
  let Y : Set α := M.E \ F
  have hYsub : Y ⊆ M.E := 𝒦              
  have hFY_sum : cardN Y + cardN F = 8 := by
    have h1 := cardN_sdiff_add hFsub 𝒰             
    change cardN Y + cardN F = cardN M.E at h1
    omega
  -- `cardN F ≤ 4` by 3-connectivity!
  have hFle4 : cardN F ≤ 4 := by
    by_contra hge5
    have hYle3 : cardN Y ≤ 3 := by omega
    by_cases hYge2 : 2 ≤ cardN Y
    · have hsep := threeConnected_rkN_two M h3c hFsub (by omega) hYge2
      change rkN M M.E + 2 ≤ rkN M F + rkN M Y at hsep
      have hYrk := rkN_le_cardN M hYsub
      omega
    · -- `cardN Y ≤ 1`: then `rkN M M.E ≤ rkN M F + cardN Y ≤ 3 < 4`!
      have hYrk := rkN_le_cardN M hYsub
      have hsubm := rkN_submod M F Y
      have hu : F ∪ Y = M.E := Set.union_diff_cancel hFsub
      rw [hu] at hsubm
      omega
  -- `rkN M Y = 4` by 3-connectivity!
  have hYrk4 : rkN M Y = 4 := by
    have hsep := threeConnected_rkN_two M h3c hFsub (by omega) (show 2 ≤ cardN (M.E \ F) by change 2 ≤ cardN Y; omega)
    change rkN M M.E + 2 ≤ rkN M F + rkN M Y at hsep
    have hle := rkN_le_rankN M Y
    omega
  -- Key lemma: for any independent triple `S ⊆ Y`, some `s ∈ S` puts `Y \ S ∪ {s}` dependent in `M✶`!
  have hkey : ∀ S : Set α, S ⊆ Y → cardN S = 3 → M.Indep S →
      ∃ s ∈ S, rkN M✶ ((Y \ S) ∪ {s}) < cardN ((Y \ S) ∪ {s}) := by
    intro S hSY hS3 hSind
    have hSsub : S ⊆ M.E := hSY.trans hYsub
    have hSrk : rkN M S = 3 := by rw [(rkN_indep_iff M hSsub).mp hSind, hS3]
    -- At most one element of `F` lies in `M.closure S`
    have hFcl_le1 : cardN (F ∩ M.closure S) ≤ 1 := by
      by_contra hge2
      obtain ⟨a, b, ⟨haF, hacl⟩, ⟨hbF, hbcl⟩, hab⟩ :=
        exists_two_mem_sdiff (𝒳.trans                     hFsub) (by omega : 2 ≤ cardN (F ∩ M.closure S))
      have hab_sub : ({a, b} : Set α) ⊆ F := fun z hz => by rcases hz with rfl | rfl; exact haF; exact hbF
      have hab_rk : rkN M ({a, b} : Set α) = 2 := by
        rw [rkN_eq_cardN_of_le_two M h4 h3c (hab_sub.trans hFsub)
          (by rw [cardN_pair (hFsub haF) (hFsub hbF) hab]),
          cardN_pair (hFsub haF) (hFsub hbF) hab]
      have hF_eq : F = M.closure {a, b} := by
        refine 𝒯                   (fun z hzF => ?_) (by simpa [F] using M.closure_subset_closure hab_sub)
        rw [mem_closure_iff_rkN_insert M (hFsub hzF)]
        have hle := rkN_mono M (𝒢                 hzF hab_sub)
        have hge := rkN_mono M (𝒬                 z ({a, b} : Set α))
        omega
      have hFS_sub : F ∪ S ⊆ M.closure S := 𝒩               
        (by
          rw [hF_eq]
          exact (M.closure_subset_closure (fun z hz => by rcases hz with rfl | rfl; exact hacl; exact hbcl)).trans
            (M.closure_closure S).subset)
        (M.subset_closure S hSsub)
      have hFS_rk : rkN M (F ∪ S) ≤ 3 := by
        have hle := rkN_mono M hFS_sub
        rw [rkN_closure] at hle; omega
      have hdisjFS : F ∩ S = ∅ := by
        ext z; simp only [𝓓                , 𝓋                      , iff_false]
        rintro ⟨hzF, hzS⟩; exact (hSY hzS).2 hzF
      have hFScard : cardN (F ∪ S) = cardN F + 3 := by
        have h1 := cardN_union_add_inter hFsub hSsub
        rw [hdisjFS, (cardN_eq_zero_iff (𝒻                M.E)).mpr rfl, add_zero, hS3] at h1
        exact h1
      have hCcard : cardN (M.E \ (F ∪ S)) ≤ 2 := by
        have h1 := cardN_sdiff_add (𝒩                hFsub hSsub) 𝒰             
        omega
      have hCrk_d : rkN M✶ (M.E \ (F ∪ S)) = cardN (M.E \ (F ∪ S)) :=
        rkN_eq_cardN_of_le_two M✶ h4d h3cd (by simpa [Matroid.dual_ground] using 𝒦              ) hCcard
      have hdu := rkN_dual M (𝒦               : M.E \ (F ∪ S) ⊆ M.E)
      rw [𝒲                         (𝒩                hFsub hSsub), hrk4, hCrk_d] at hdu
      omega
    -- Pick two distinct `a, b ∈ F \ M.closure S`
    have hFrem : 2 ≤ cardN (F \ M.closure S) := by
      have h1 := cardN_sdiff_add (𝒳                     : F ∩ M.closure S ⊆ F) hFsub
      have hdiff : F \ (F ∩ M.closure S) = F \ M.closure S := by ext z; simp
      rw [hdiff] at h1
      omega
    obtain ⟨a, b, ⟨haF, hacl⟩, ⟨hbF, hbcl⟩, hab⟩ :=
      exists_two_mem_sdiff (𝒦.trans               hFsub) hFrem
    have haS : a ∉ S := fun h => hacl (mem_closure_of_mem M h (hSsub h))
    have hbS : b ∉ S := fun h => hbcl (mem_closure_of_mem M h (hSsub h))
    let U : Set α := insert a (insert b S)
    have hUsub : U ⊆ M.E := 𝒢                 (hFsub haF) (𝒢                 (hFsub hbF) hSsub)
    have hUcard : cardN U = 5 := by
      rw [cardN_insert_of_notMem (hFsub haF) (by simp [hab, haS]) (𝒢                 (hFsub hbF) hSsub),
        cardN_insert_of_notMem (hFsub hbF) hbS hSsub, hS3]
    have hUdep : M.Dep U := (M.not_indep_iff hUsub).mp fun hind => by
      have := (rkN_indep_iff M hUsub).mp hind
      have := rkN_le_rankN M U
      omega
    obtain ⟨C, hCU, hC⟩ := hUdep.exists_isCircuit_subset
    have hCle4 : cardN C ≤ 4 := cardN_circuit_le_circ M hc4 hC
    have hCne : C ≠ U := fun h => by rw [h, hUcard] at hCle4; omega
    obtain ⟨w, hwU, hwC⟩ := 𝒴                     (ssubset_iff_subset_ne.mpr ⟨hCU, hCne⟩)
    have hw_not_a : w ≠ a := by
      rintro rfl
      have hsub : C ⊆ insert b S := fun z hz => by
        rcases hCU hz with rfl | hz'
        · exact absurd hz hwC
        · exact hz'
      have hind : M.Indep (insert b S) := by
        rw [rkN_indep_iff M (𝒢                 (hFsub hbF) hSsub),
          rkN_insert_of_notMem_closure M (hFsub hbF) hbcl,
          cardN_insert_of_notMem (hFsub hbF) hbS hSsub, hSrk, hS3]
      exact hC.dep.not_indep (hind.subset hsub)
    have hw_not_b : w ≠ b := by
      rintro rfl
      have hsub : C ⊆ insert a S := fun z hz => by
        rcases hCU hz with rfl | rfl | hz'
        · exact Or.inl rfl
        · exact absurd hz hwC
        · exact Or.inr hz'
      have hind : M.Indep (insert a S) := by
        rw [rkN_indep_iff M (𝒢                 (hFsub haF) hSsub),
          rkN_insert_of_notMem_closure M (hFsub haF) hacl,
          cardN_insert_of_notMem (hFsub haF) haS hSsub, hSrk, hS3]
      exact hC.dep.not_indep (hind.subset hsub)
    have hwS : w ∈ S := by
      rcases hwU with rfl | rfl | hwS'
      · exact absurd rfl hw_not_a
      · exact absurd rfl hw_not_b
      · exact hwS'
    -- So `C ⊆ insert a (insert b (S \ {w}))`, hence `rkN M (F ∪ (S \ {w})) ≤ 3`!
    have hVsub : insert a (insert b (S \ {w})) ⊆ M.E :=
      𝒢                 (hFsub haF) (𝒢                 (hFsub hbF) (𝒦.trans               hSsub))
    have hVdep : ¬ M.Indep (insert a (insert b (S \ {w}))) := fun hind =>
      hC.dep.not_indep (hind.subset fun z hz => by
        rcases hCU hz with rfl | rfl | hzS
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hzS, fun hzw => hwC (hzw ▸ hz)⟩))
    have hVcard : cardN (insert a (insert b (S \ {w}))) = 4 := by
      have hSw : cardN (S \ {w}) = 2 := by
        have h1 := cardN_sdiff_add (𝒥.mpr                        hwS) hSsub
        rw [cardN_singleton (hSsub hwS), hS3] at h1; omega
      rw [cardN_insert_of_notMem (hFsub haF) (by simp [hab, haS])
        (𝒢                 (hFsub hbF) (𝒦.trans               hSsub)),
        cardN_insert_of_notMem (hFsub hbF) (fun h => hbS h.1) (𝒦.trans               hSsub), hSw]
    have hVrk : rkN M (insert a (insert b (S \ {w}))) ≤ 3 := by
      have hle := rkN_le_cardN M hVsub
      have hne : rkN M (insert a (insert b (S \ {w}))) ≠ 4 := fun h =>
        hVdep ((rkN_indep_iff M hVsub).mpr (by omega))
      omega
    have hF_eq : F = M.closure {a, b} := by
      have hab_sub : ({a, b} : Set α) ⊆ F := fun z hz => by rcases hz with rfl | rfl; exact haF; exact hbF
      have hab_rk : rkN M ({a, b} : Set α) = 2 := by
        rw [rkN_eq_cardN_of_le_two M h4 h3c (hab_sub.trans hFsub)
          (by rw [cardN_pair (hFsub haF) (hFsub hbF) hab]),
          cardN_pair (hFsub haF) (hFsub hbF) hab]
      refine 𝒯                   (fun z hzF => ?_) (by simpa [F] using M.closure_subset_closure hab_sub)
      rw [mem_closure_iff_rkN_insert M (hFsub hzF)]
      have hle := rkN_mono M (𝒢                 hzF hab_sub)
      have hge := rkN_mono M (𝒬                 z ({a, b} : Set α))
      omega
    have hFSw_rk : rkN M (F ∪ (S \ {w})) ≤ 3 := by
      have heq1 : insert a (insert b (S \ {w})) = ({a, b} : Set α) ∪ (S \ {w}) := by
        ext z; simp [or_assoc]
      rw [hF_eq, rkN_closure_union, ← heq1]
      exact hVrk
    -- Take the complement `W := (Y \ S) ∪ {w} = M.E \ (F ∪ (S \ {w}))`
    refine ⟨w, hwS, ?_⟩
    have hWsub : (Y \ S) ∪ {w} ⊆ M.E :=
      𝒩                (𝒦.trans               hYsub) (𝒥.mpr                        (hSsub hwS))
    have hcomp : M.E \ ((Y \ S) ∪ {w}) = F ∪ (S \ {w}) := by
      ext z
      simp only [Y, 𝒸           , Set.mem_union, 𝒜                    ]
      constructor
      · intro ⟨hzE, hnot⟩
        by_cases hzF : z ∈ F
        · exact Or.inl hzF
        · by_cases hzS : z ∈ S
          · exact Or.inr ⟨hzS, fun hzw => hnot (Or.inr hzw)⟩
          · exact absurd (Or.inl ⟨⟨hzE, hzF⟩, hzS⟩) hnot
      · rintro (hzF | ⟨hzS, hzw⟩)
        · refine ⟨hFsub hzF, ?_⟩
          rintro (⟨⟨_, hnotF⟩, _⟩ | rfl)
          · exact hnotF hzF
          · exact (hSY hwS).2 hzF
        · refine ⟨hSsub hzS, ?_⟩
          rintro (⟨_, hnotS⟩ | rfl)
          · exact hnotS hzS
          · exact hzw rfl
    have hdu := rkN_dual M hWsub
    rw [hcomp, hrk4] at hdu
    omega
  -- Split into `cardN F = 4` (immediate!) and `cardN F = 3` (5-point rank-3 dual counting!)
  by_cases hF4 : cardN F = 4
  · have hY4 : cardN Y = 4 := by omega
    have hYind : M.Indep Y := (rkN_indep_iff M hYsub).mpr (by omega)
    obtain ⟨y₀, hy₀⟩ := exists_mem_of_cardN_pos hYsub (by omega : 1 ≤ cardN Y)
    let S : Set α := Y \ {y₀}
    have hS3 : cardN S = 3 := by
      have h1 := cardN_sdiff_add (𝒥.mpr                        hy₀) hYsub
      rw [cardN_singleton (hYsub hy₀), hY4] at h1
      change cardN S + 1 = 4 at h1; omega
    obtain ⟨s, hsS, hdepW⟩ := hkey S 𝒦               hS3 (hYind.subset 𝒦              )
    have hYS : Y \ S = {y₀} := 𝒲                         (𝒥.mpr                        hy₀)
    have hWsub : (Y \ S) ∪ {s} ⊆ M.E :=
      𝒩                (𝒦.trans               hYsub) (𝒥.mpr                        (hYsub hsS.1))
    have hWcard : cardN ((Y \ S) ∪ {s}) = 2 := by
      rw [hYS, 𝓘             , 𝓐                  ]
      exact cardN_pair (hYsub hsS.1) (hYsub hy₀) hsS.2
    have hWrk := rkN_eq_cardN_of_le_two M✶ h4d h3cd (X := (Y \ S) ∪ {s})
      (by simpa [Matroid.dual_ground] using hWsub) (le_of_eq hWcard)
    omega
  · have hF3 : cardN F = 3 := by omega
    have hY5 : cardN Y = 5 := by omega
    -- At most ONE 3-subset `S ⊆ Y` is dependent in `M` (since `rkN M Y = 4` and `cardN Y = 5`)!
    have huniq_dep3 : ∀ S₁ S₂ : Set α, S₁ ⊆ Y → S₂ ⊆ Y → cardN S₁ = 3 → cardN S₂ = 3 →
        ¬ M.Indep S₁ → ¬ M.Indep S₂ → S₁ = S₂ := by
      intro S₁ S₂ h1Y h2Y h1c h2c h1d h2d
      by_contra hne
      have h1sub := h1Y.trans hYsub
      have h2sub := h2Y.trans hYsub
      have h1rk : rkN M S₁ = 2 := by
        obtain ⟨C, hCS, hC⟩ := ((M.not_indep_iff h1sub).mp h1d).exists_isCircuit_subset
        have h3 := three_le_cardN_circuit M h4 h3c hC
        have hle := cardN_mono hCS h1sub
        have hCeq : C = S₁ := by
          by_contra h
          have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hCS, h⟩) h1sub
          omega
        rw [← hCeq]; have := rkN_circuit M hC; omega
      have h2rk : rkN M S₂ = 2 := by
        obtain ⟨C, hCS, hC⟩ := ((M.not_indep_iff h2sub).mp h2d).exists_isCircuit_subset
        have h3 := three_le_cardN_circuit M h4 h3c hC
        have hle := cardN_mono hCS h2sub
        have hCeq : C = S₂ := by
          by_contra h
          have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hCS, h⟩) h2sub
          omega
        rw [← hCeq]; have := rkN_circuit M hC; omega
      have hUsum := cardN_union_add_inter h1sub h2sub
      have hUle5 : cardN (S₁ ∪ S₂) ≤ 5 := by
        rw [← hY5]; exact cardN_mono (𝒩                h1Y h2Y) hYsub
      have hUge4 : 4 ≤ cardN (S₁ ∪ S₂) := by
        by_contra hlt4
        have hS1eq : S₁ = S₁ ∪ S₂ := by
          by_contra h
          have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨Set.subset_union_left, h⟩)
            (𝒩                h1sub h2sub)
          omega
        have hS2eq : S₂ = S₁ ∪ S₂ := by
          by_contra h
          have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨Set.subset_union_right, h⟩)
            (𝒩                h1sub h2sub)
          omega
        exact hne (hS1eq.trans hS2eq.symm)
      have hinter_ge1 : 1 ≤ cardN (S₁ ∩ S₂) := by omega
      have hinter_le2 : cardN (S₁ ∩ S₂) ≤ 2 := by omega
      have hinter_rk : rkN M (S₁ ∩ S₂) = cardN (S₁ ∩ S₂) :=
        rkN_eq_cardN_of_le_two M h4 h3c (𝒳.trans                     h1sub) hinter_le2
      have hsubm := rkN_submod M S₁ S₂
      -- If `cardN (S₁ ∪ S₂) = 5`, then `S₁ ∪ S₂ = Y`, giving `rkN M Y ≤ 3 < 4`!
      -- If `cardN (S₁ ∪ S₂) = 4`, then `rkN M (S₁ ∪ S₂) = 2`, so `rkN M Y ≤ 2 + 1 = 3 < 4`!
      by_cases hU5 : cardN (S₁ ∪ S₂) = 5
      · have hUY : S₁ ∪ S₂ = Y := by
          by_contra h
          have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨𝒩                h1Y h2Y, h⟩) hYsub
          omega
        rw [hUY] at hsubm; omega
      · have hU4 : cardN (S₁ ∪ S₂) = 4 := by omega
        have hUrk2 : rkN M (S₁ ∪ S₂) ≤ 2 := by omega
        have hrem1 : cardN (Y \ (S₁ ∪ S₂)) = 1 := by
          have := cardN_sdiff_add (𝒩                h1Y h2Y) hYsub; omega
        obtain ⟨y₀, hy₀⟩ := exists_mem_of_cardN_pos (M := M) (X := Y \ (S₁ ∪ S₂)) (𝒦.trans               hYsub) (by omega)
        have hYeq : insert y₀ (S₁ ∪ S₂) = Y := by
          have hsub : insert y₀ (S₁ ∪ S₂) ⊆ Y := 𝒢                 hy₀.1 (𝒩                h1Y h2Y)
          have hc5 : cardN (insert y₀ (S₁ ∪ S₂)) = 5 := by
            rw [cardN_insert_of_notMem (hYsub hy₀.1) hy₀.2 (𝒩                h1sub h2sub), hU4]
          by_contra h
          have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, h⟩) hYsub
          omega
        have hle := rkN_insert_le M y₀ (S₁ ∪ S₂)
        rw [hYeq] at hle
        omega
    -- In `M✶`, `rkN M✶ Y = 3`, and for every pair `P ⊆ Y` with `M.Indep (Y \ P)`, `cardN (M✶.closure P ∩ Y) ≥ 3`!
    have hYrk_d : rkN M✶ Y = 3 := by
      have h1 := rkN_dual M hYsub
      rw [𝒲                         hFsub, hrk4, hFrk, hY5] at h1
      omega
    have hpair_line : ∀ u v : α, u ∈ Y → v ∈ Y → u ≠ v → M.Indep (Y \ {u, v}) →
        3 ≤ cardN (M✶.closure {u, v} ∩ Y) := by
      intro u v huY hvY huv hind
      have huv_sub : ({u, v} : Set α) ⊆ Y := fun z hz => by rcases hz with rfl | rfl; exact huY; exact hvY
      have hS3 : cardN (Y \ {u, v}) = 3 := by
        have h1 := cardN_sdiff_add huv_sub hYsub
        rw [cardN_pair (hYsub huY) (hYsub hvY) huv, hY5] at h1; omega
      obtain ⟨s, hsS, hdepW⟩ := hkey (Y \ {u, v}) 𝒦               hS3 hind
      have hYS : Y \ (Y \ {u, v}) = {u, v} := 𝒲                         huv_sub
      rw [hYS, 𝓘             , 𝓐                  ] at hdepW
      have hsnot : s ∉ ({u, v} : Set α) := hsS.2
      have hcard3 : cardN (insert s ({u, v} : Set α)) = 3 := by
        rw [cardN_insert_of_notMem (hYsub hsS.1) hsnot (huv_sub.trans hYsub),
          cardN_pair (hYsub huY) (hYsub hvY) huv]
      have huv_rk : rkN M✶ ({u, v} : Set α) = 2 := by
        rw [rkN_eq_cardN_of_le_two M✶ h4d h3cd (by simpa [Matroid.dual_ground] using huv_sub.trans hYsub)
          (by rw [cardN_pair (hYsub huY) (hYsub hvY) huv]),
          cardN_pair (hYsub huY) (hYsub hvY) huv]
      have hs_rk : rkN M✶ (insert s ({u, v} : Set α)) = 2 := by
        have hge := rkN_mono M✶ (𝒬                 s ({u, v} : Set α))
        omega
      have hs_cl : s ∈ M✶.closure {u, v} :=
        (mem_closure_iff_rkN_insert M✶ (by simpa [Matroid.dual_ground] using hYsub hsS.1)).mpr (by omega)
      have hsub3 : insert s ({u, v} : Set α) ⊆ M✶.closure {u, v} ∩ Y :=
        𝒢                 ⟨hs_cl, hsS.1⟩ (fun z hz => ⟨mem_closure_of_mem M✶ hz (by simpa [Matroid.dual_ground] using hYsub (huv_sub hz)), huv_sub hz⟩)
      rw [← hcard3]
      exact cardN_mono hsub3 (𝒱.trans                      hYsub)
    -- Pick a pair `{u₀, v₀} ⊆ Y` with `M.Indep (Y \ {u₀, v₀})` (any basis of `Y` has size 4, so drop 1 element!)
    obtain ⟨B, hB⟩ := M.exists_isBasis Y hYsub
    have hBcard : cardN B = 4 := by
      have h1 : (cardN B : ℕ∞) = (rkN M Y : ℕ∞) := by
        rw [coe_cardN (hB.subset.trans hYsub), coe_rkN, hB.encard_eq_eRk]
      have : cardN B = rkN M Y := by exact_mod_cast h1
      omega
    have hBrem : cardN (Y \ B) = 1 := by
      have := cardN_sdiff_add hB.subset hYsub; omega
    obtain ⟨u₀, hu₀Y, hu₀B⟩ := exists_mem_of_cardN_pos (M := M) (X := Y \ B) (𝒦.trans               hYsub) (by omega)
    obtain ⟨v₀, hv₀B⟩ := exists_mem_of_cardN_pos (hB.subset.trans hYsub) (by omega : 1 ≤ cardN B)
    have hu₀v₀ : u₀ ≠ v₀ := fun h => hu₀B (h ▸ hv₀B)
    have hind0 : M.Indep (Y \ {u₀, v₀}) := by
      refine hB.indep.subset fun z ⟨hzY, hznot⟩ => ?_
      by_contra hzB
      have hzu : z = u₀ := by
        have hsub : ({u₀, z} : Set α) ⊆ Y \ B := fun w hw => by
          rcases hw with rfl | rfl; exact ⟨hu₀Y, hu₀B⟩; exact ⟨hzY, hzB⟩
        by_contra hne
        have hle := cardN_mono hsub (𝒦.trans               hYsub)
        rw [cardN_pair (hYsub hu₀Y) (hYsub hzY) (Ne.symm hne)] at hle; omega
      exact hznot (Or.inl hzu)
    let L : Set α := M✶.closure {u₀, v₀} ∩ Y
    have hLY : L ⊆ Y := 𝒱                     
    have hLsub : L ⊆ M.E := hLY.trans hYsub
    have hLge3 : 3 ≤ cardN L := hpair_line u₀ v₀ hu₀Y (hB.subset hv₀B) hu₀v₀ hind0
    have hLrk2 : rkN M✶ L = 2 := by
      have hle : rkN M✶ L ≤ rkN M✶ (M✶.closure {u₀, v₀}) := rkN_mono M✶ 𝒳                    
      rw [rkN_closure] at hle
      have huv_sub : ({u₀, v₀} : Set α) ⊆ L := fun z hz => by
        rcases hz with rfl | rfl
        · exact ⟨mem_closure_of_mem M✶ (Or.inl rfl) (by rw [Matroid.dual_ground]; exact hYsub (by assumption)), hu₀Y⟩
        · exact ⟨mem_closure_of_mem M✶ (Or.inr rfl) (by rw [Matroid.dual_ground]; exact hYsub (by first | assumption | exact hB.subset hv₀B | exact hLY hy₁L | exact hLY hy₂L | exact hLY hyL)), hB.subset hv₀B⟩
      have hge := rkN_mono M✶ huv_sub
      have huv_rk : rkN M✶ ({u₀, v₀} : Set α) = 2 := by
        rw [rkN_eq_cardN_of_le_two M✶ h4d h3cd
          (by simpa [Matroid.dual_ground] using huv_sub.trans hLsub)
          (by rw [cardN_pair (hYsub hu₀Y) (hYsub (hB.subset hv₀B)) hu₀v₀]),
          cardN_pair (hYsub hu₀Y) (hYsub (hB.subset hv₀B)) hu₀v₀]
      omega
    have hLneY : L ≠ Y := fun h => by rw [h] at hLrk2; omega
    obtain ⟨q, hqY, hqL⟩ := 𝒴                     (ssubset_iff_subset_ne.mpr ⟨hLY, hLneY⟩)
    -- Pick 3 distinct elements `x₁, x₂, x₃ ∈ L`!
    obtain ⟨x₁, x₂, hx₁L, hx₂L, hx₁₂⟩ := exists_two_mem_sdiff hLsub (by omega : 2 ≤ cardN L)
    have hLrem3 : 1 ≤ cardN (L \ {x₁, x₂}) := by
      have hsub : ({x₁, x₂} : Set α) ⊆ L := fun z hz => by rcases hz with rfl | rfl; exact hx₁L; exact hx₂L
      have h1 := cardN_sdiff_add hsub hLsub
      rw [cardN_pair (hLsub hx₁L) (hLsub hx₂L) hx₁₂] at h1; omega
    obtain ⟨x₃, hx₃L, hx₃not⟩ := exists_mem_of_cardN_pos (𝒦.trans               hLsub) hLrem3
    have hx₁₃ : x₁ ≠ x₃ := fun h => hx₃not (Or.inl h.symm)
    have hx₂₃ : x₂ ≠ x₃ := fun h => hx₃not (Or.inr h.symm)
    have hqx_ne : ∀ x ∈ L, q ≠ x := fun x hx h => hqL (h ▸ hx)
    -- Among the 3 pairs `{q, x₁}, {q, x₂}, {q, x₃}`, at most ONE has `Y \ {q, x_i}` dependent in `M` (by `huniq_dep3`)!
    have hex_two_ind : ∃ y₁ y₂ : α, y₁ ∈ L ∧ y₂ ∈ L ∧ y₁ ≠ y₂ ∧
        M.Indep (Y \ {q, y₁}) ∧ M.Indep (Y \ {q, y₂}) := by
      by_cases h1 : M.Indep (Y \ {q, x₁})
      · by_cases h2 : M.Indep (Y \ {q, x₂})
        · exact ⟨x₁, x₂, hx₁L, hx₂L, hx₁₂, h1, h2⟩
        · refine ⟨x₁, x₃, hx₁L, hx₃L, hx₁₃, h1, ?_⟩
          by_contra h3
          have h2c : cardN (Y \ {q, x₂}) = 3 := by
            have := cardN_sdiff_add (X := {q, x₂}) (fun z hz => by rcases hz with rfl | rfl; exact hqY; exact hLY hx₂L) hYsub
            rw [cardN_pair (hYsub hqY) (hLsub hx₂L) (hqx_ne x₂ hx₂L), hY5] at this; omega
          have h3c' : cardN (Y \ {q, x₃}) = 3 := by
            have := cardN_sdiff_add (X := {q, x₃}) (fun z hz => by rcases hz with rfl | rfl; exact hqY; exact hLY hx₃L) hYsub
            rw [cardN_pair (hYsub hqY) (hLsub hx₃L) (hqx_ne x₃ hx₃L), hY5] at this; omega
          have heq := huniq_dep3 _ _ 𝒦               𝒦               h2c h3c' h2 h3
          have hx₂_in : x₂ ∈ Y \ {q, x₃} := ⟨hLY hx₂L, by simp [Ne.symm (hqx_ne x₂ hx₂L), hx₂₃]⟩
          rw [← heq] at hx₂_in; exact hx₂_in.2 (Or.inr rfl)
      · refine ⟨x₂, x₃, hx₂L, hx₃L, hx₂₃, ?_, ?_⟩
        · by_contra h2
          have h1c : cardN (Y \ {q, x₁}) = 3 := by
            have := cardN_sdiff_add (X := {q, x₁}) (fun z hz => by rcases hz with rfl | rfl; exact hqY; exact hLY hx₁L) hYsub
            rw [cardN_pair (hYsub hqY) (hLsub hx₁L) (hqx_ne x₁ hx₁L), hY5] at this; omega
          have h2c : cardN (Y \ {q, x₂}) = 3 := by
            have := cardN_sdiff_add (X := {q, x₂}) (fun z hz => by rcases hz with rfl | rfl; exact hqY; exact hLY hx₂L) hYsub
            rw [cardN_pair (hYsub hqY) (hLsub hx₂L) (hqx_ne x₂ hx₂L), hY5] at this; omega
          have heq := huniq_dep3 _ _ 𝒦               𝒦               h1c h2c h1 h2
          have hx₁_in : x₁ ∈ Y \ {q, x₂} := ⟨hLY hx₁L, by simp [Ne.symm (hqx_ne x₁ hx₁L), hx₁₂]⟩
          rw [← heq] at hx₁_in; exact hx₁_in.2 (Or.inr rfl)
        · by_contra h3
          have h1c : cardN (Y \ {q, x₁}) = 3 := by
            have := cardN_sdiff_add (X := {q, x₁}) (fun z hz => by rcases hz with rfl | rfl; exact hqY; exact hLY hx₁L) hYsub
            rw [cardN_pair (hYsub hqY) (hLsub hx₁L) (hqx_ne x₁ hx₁L), hY5] at this; omega
          have h3c' : cardN (Y \ {q, x₃}) = 3 := by
            have := cardN_sdiff_add (X := {q, x₃}) (fun z hz => by rcases hz with rfl | rfl; exact hqY; exact hLY hx₃L) hYsub
            rw [cardN_pair (hYsub hqY) (hLsub hx₃L) (hqx_ne x₃ hx₃L), hY5] at this; omega
          have heq := huniq_dep3 _ _ 𝒦               𝒦               h1c h3c' h1 h3
          have hx₁_in : x₁ ∈ Y \ {q, x₃} := ⟨hLY hx₁L, by simp [Ne.symm (hqx_ne x₁ hx₁L), hx₁₃]⟩
          rw [← heq] at hx₁_in; exact hx₁_in.2 (Or.inr rfl)
    obtain ⟨y₁, y₂, hy₁L, hy₂L, hy₁₂, hind1, hind2⟩ := hex_two_ind
    -- Both `M✶.closure {q, y₁} ∩ Y` and `M✶.closure {q, y₂} ∩ Y` have size `≥ 3`, so each has a 3rd point `z₁, z₂ ∈ Y \ insert q L`!
    have h1ge3 := hpair_line q y₁ hqY (hLY hy₁L) (hqx_ne y₁ hy₁L) hind1
    have h2ge3 := hpair_line q y₂ hqY (hLY hy₂L) (hqx_ne y₂ hy₂L) hind2
    have hrem1 : 1 ≤ cardN ((M✶.closure {q, y₁} ∩ Y) \ {q, y₁}) := by
      have hsub : ({q, y₁} : Set α) ⊆ M✶.closure {q, y₁} ∩ Y := fun z hz => by
        rcases hz with rfl | rfl
        · exact ⟨mem_closure_of_mem M✶ (Or.inl rfl) (by rw [Matroid.dual_ground]; exact hYsub (by assumption)), hqY⟩
        · exact ⟨mem_closure_of_mem M✶ (Or.inr rfl) (by rw [Matroid.dual_ground]; exact hYsub (by first | assumption | exact hB.subset hv₀B | exact hLY hy₁L | exact hLY hy₂L | exact hLY hyL)), hLY hy₁L⟩
      have h1 := cardN_sdiff_add hsub (𝒱.trans                      hYsub)
      rw [cardN_pair (hYsub hqY) (hLsub hy₁L) (hqx_ne y₁ hy₁L)] at h1; omega
    have hrem2 : 1 ≤ cardN ((M✶.closure {q, y₂} ∩ Y) \ {q, y₂}) := by
      have hsub : ({q, y₂} : Set α) ⊆ M✶.closure {q, y₂} ∩ Y := fun z hz => by
        rcases hz with rfl | rfl
        · exact ⟨mem_closure_of_mem M✶ (Or.inl rfl) (by rw [Matroid.dual_ground]; exact hYsub (by assumption)), hqY⟩
        · exact ⟨mem_closure_of_mem M✶ (Or.inr rfl) (by rw [Matroid.dual_ground]; exact hYsub (by first | assumption | exact hB.subset hv₀B | exact hLY hy₁L | exact hLY hy₂L | exact hLY hyL)), hLY hy₂L⟩
      have h1 := cardN_sdiff_add hsub (𝒱.trans                      hYsub)
      rw [cardN_pair (hYsub hqY) (hLsub hy₂L) (hqx_ne y₂ hy₂L)] at h1; omega
    obtain ⟨z₁, ⟨hz₁cl, hz₁Y⟩, hz₁not⟩ :=
      exists_mem_of_cardN_pos (𝒦.trans               (𝒱.trans                      hYsub)) hrem1
    obtain ⟨z₂, ⟨hz₂cl, hz₂Y⟩, hz₂not⟩ :=
      exists_mem_of_cardN_pos (𝒦.trans               (𝒱.trans                      hYsub)) hrem2
    -- Neither `z₁` nor `z₂` lies in `L` (else `L ⊆ M✶.closure {q, y_i}`, contradicting `q ∉ L`)
    have hnotL : ∀ y ∈ L, ∀ z ∈ Y, z ∈ M✶.closure {q, y} → z ∉ ({q, y} : Set α) → z ∉ L := by
      intro y hyL z hzY hzcl hznot hzL
      have hzy : z ≠ y := fun h => hznot (Or.inr h)
      have hyz_sub : ({y, z} : Set α) ⊆ L := fun w hw => by rcases hw with rfl | rfl; exact hyL; exact hzL
      have hyz_rk : rkN M✶ ({y, z} : Set α) = 2 := by
        rw [rkN_eq_cardN_of_le_two M✶ h4d h3cd
          (by simpa [Matroid.dual_ground] using hyz_sub.trans hLsub)
          (by rw [cardN_pair (hLsub hyL) (hLsub hzL) (Ne.symm hzy)]),
          cardN_pair (hLsub hyL) (hLsub hzL) (Ne.symm hzy)]
      have hq_rk_le : rkN M✶ (insert q L) ≤ 2 := by
        have hL_cl : L ⊆ M✶.closure {y, z} := fun w hwL => by
          rw [mem_closure_iff_rkN_insert M✶ (by simpa [Matroid.dual_ground] using hLsub hwL)]
          have hle := rkN_mono M✶ (𝒢                 hwL hyz_sub)
          have hge := rkN_mono M✶ (𝒬                 w ({y, z} : Set α))
          omega
        have hyz_in : ({y, z} : Set α) ⊆ M✶.closure {q, y} := fun w hw => by
          rcases hw with rfl | rfl; exact mem_closure_of_mem M✶ (Or.inr rfl) (by rw [Matroid.dual_ground]; exact hYsub (by first | assumption | exact hB.subset hv₀B | exact hLY hy₁L | exact hLY hy₂L | exact hLY hyL)); exact hzcl
        have hsub : insert q L ⊆ M✶.closure {q, y} :=
          𝒢                 (mem_closure_of_mem M✶ (Or.inl rfl) (by rw [Matroid.dual_ground]; exact hYsub (by assumption)))
            (hL_cl.trans (by simpa using M✶.closure_subset_closure hyz_in))
        have hle := rkN_mono M✶ hsub
        rw [rkN_closure] at hle
        have h2 := rkN_le_cardN M✶ (by simpa [Matroid.dual_ground] using 𝒢                 (hYsub hqY) (𝒥.mpr                        (hLsub hyL)))
        rw [cardN_pair (hYsub hqY) (hLsub hyL) (hqx_ne y hyL)] at h2
        omega
      have hq_not_cl : q ∉ M✶.closure L := fun h => hqL ⟨by
        have hsub : L ⊆ M✶.closure {u₀, v₀} := 𝒳                    
        simpa using M✶.closure_subset_closure hsub h, hqY⟩
      have hq_rk3 := rkN_insert_of_notMem_closure M✶ (by simpa [Matroid.dual_ground] using hYsub hqY) hq_not_cl
      omega
    have hz₁L : z₁ ∉ L := hnotL y₁ hy₁L z₁ hz₁Y hz₁cl hz₁not
    have hz₂L : z₂ ∉ L := hnotL y₂ hy₂L z₂ hz₂Y hz₂cl hz₂not
    -- And `Y \ insert q L` has size `≤ 5 - 4 = 1`, so `z₁ = z₂`!
    have hz12 : z₁ = z₂ := by
      have hcard_in : cardN (insert q L) ≥ 4 := by
        rw [cardN_insert_of_notMem (hYsub hqY) hqL hLsub]; omega
      have hrem_le1 : cardN (Y \ insert q L) ≤ 1 := by
        have := cardN_sdiff_add (𝒢                 hqY hLY) hYsub; omega
      by_contra hne
      have hsub : ({z₁, z₂} : Set α) ⊆ Y \ insert q L := fun w hw => by
        rcases hw with rfl | rfl
        · exact ⟨hz₁Y, fun h => by rcases h with rfl | hL; exact hz₁not (Or.inl rfl); exact hz₁L hL⟩
        · exact ⟨hz₂Y, fun h => by rcases h with rfl | hL; exact hz₂not (Or.inl rfl); exact hz₂L hL⟩
      have hle := cardN_mono hsub (𝒦.trans               hYsub)
      rw [cardN_pair (hYsub hz₁Y) (hYsub hz₂Y) hne] at hle; omega
    -- But `z₁ = z₂ ∈ M✶.closure {q, y₁} ∩ M✶.closure {q, y₂}` with `z₁ ≠ q` forces `y₂ ∈ M✶.closure {q, y₁}`, hence `q ∈ L`, contradiction!
    subst hz12
    have hzq : z₁ ≠ q := fun h => hz₁not (Or.inl h)
    have hqz_rk : rkN M✶ ({q, z₁} : Set α) = 2 := by
      rw [rkN_eq_cardN_of_le_two M✶ h4d h3cd
        (by simpa [Matroid.dual_ground] using 𝒢                 (hYsub hqY) (𝒥.mpr                        (hYsub hz₁Y)))
        (by rw [cardN_pair (hYsub hqY) (hYsub hz₁Y) (Ne.symm hzq)]),
        cardN_pair (hYsub hqY) (hYsub hz₁Y) (Ne.symm hzq)]
    have hcl1 : M✶.closure {q, z₁} = M✶.closure {q, y₁} := by
      have hsub : ({q, z₁} : Set α) ⊆ M✶.closure {q, y₁} := fun w hw => by
        rcases hw with rfl | rfl; exact mem_closure_of_mem M✶ (Or.inl rfl) (by rw [Matroid.dual_ground]; exact hYsub (by assumption)); exact hz₁cl
      have hrk2 : rkN M✶ (M✶.closure {q, y₁}) = 2 := by
        rw [rkN_closure, rkN_eq_cardN_of_le_two M✶ h4d h3cd
          (by simpa [Matroid.dual_ground] using 𝒢                 (hYsub hqY) (𝒥.mpr                        (hLsub hy₁L)))
          (by rw [cardN_pair (hYsub hqY) (hLsub hy₁L) (hqx_ne y₁ hy₁L)]),
          cardN_pair (hYsub hqY) (hLsub hy₁L) (hqx_ne y₁ hy₁L)]
      refine 𝒯                   (by simpa using M✶.closure_subset_closure hsub) fun w hw => ?_
      rw [mem_closure_iff_rkN_insert M✶ (M✶.closure_subset_ground _ hw)]
      have hle := rkN_mono M✶ (𝒢                 hw hsub)
      have hge := rkN_mono M✶ (𝒬                 w ({q, z₁} : Set α))
      omega
    have hcl2 : M✶.closure {q, z₁} = M✶.closure {q, y₂} := by
      have hsub : ({q, z₁} : Set α) ⊆ M✶.closure {q, y₂} := fun w hw => by
        rcases hw with rfl | rfl; exact mem_closure_of_mem M✶ (Or.inl rfl) (by rw [Matroid.dual_ground]; exact hYsub (by assumption)); exact hz₂cl
      have hrk2 : rkN M✶ (M✶.closure {q, y₂}) = 2 := by
        rw [rkN_closure, rkN_eq_cardN_of_le_two M✶ h4d h3cd
          (by simpa [Matroid.dual_ground] using 𝒢                 (hYsub hqY) (𝒥.mpr                        (hLsub hy₂L)))
          (by rw [cardN_pair (hYsub hqY) (hLsub hy₂L) (hqx_ne y₂ hy₂L)]),
          cardN_pair (hYsub hqY) (hLsub hy₂L) (hqx_ne y₂ hy₂L)]
      refine 𝒯                   (by simpa using M✶.closure_subset_closure hsub) fun w hw => ?_
      rw [mem_closure_iff_rkN_insert M✶ (M✶.closure_subset_ground _ hw)]
      have hle := rkN_mono M✶ (𝒢                 hw hsub)
      have hge := rkN_mono M✶ (𝒬                 w ({q, z₁} : Set α))
      omega
    have hy₂_in : y₂ ∈ M✶.closure {q, y₁} := by
      rw [← hcl1, hcl2]; exact mem_closure_of_mem M✶ (Or.inr rfl) (by rw [Matroid.dual_ground]; exact hYsub (by first | assumption | exact hB.subset hv₀B | exact hLY hy₁L | exact hLY hy₂L | exact hLY hyL))
    exact hnotL y₁ hy₁L y₂ (hLY hy₂L) hy₂_in (by simp [Ne.symm (hqx_ne y₂ hy₂L), Ne.symm hy₁₂]) hy₂L

/- ### Part 5: Explicit Isomorphism with `AG(3, 2)` -/

private lemma zmod2_finset_even_sum_iff :
    ∀ S : Finset (Fin 3 → ZMod 2),
      (∀ T ⊆ S, T.card % 2 = 0 → T.Nonempty → ∑ x ∈ T, x ≠ 0) ↔
        S.card ≤ 3 ∨ (S.card = 4 ∧ ∑ x ∈ S, x ≠ 0) := by
  intro S
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hadd_self : ∀ v : Fin 3 → ZMod 2, v + v = 0 := fun v => by
    ext i; rcases h01 (v i) with h | h <;> simp [h]; rfl
  constructor
  · intro hno
    by_cases hle3 : S.card ≤ 3
    · exact Or.inl hle3
    · by_cases h4 : S.card = 4
      · refine Or.inr ⟨h4, hno S (Finset.Subset.refl S) (by omega) ?_⟩
        exact 𝓇.mp               (by omega)
      · exfalso
        have hge5 : 5 ≤ S.card := by omega
        obtain ⟨a₀, ha₀⟩ := 𝓇.mp               (by omega : 0 < S.card)
        let S' : Finset (Fin 3 → ZMod 2) := S.erase a₀
        have hS'card : 4 ≤ S'.card := by
          have h1 := 𝓱                        ha₀
          change S'.card = S.card - 1 at h1
          omega
        have hdep : ¬ LinearIndependent (ZMod 2) (fun x : S' => (x : Fin 3 → ZMod 2) - a₀) := by
          intro hli
          have hle := hli.fintype_card_le_finrank
          simp only [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] at hle
          omega
        rw [Fintype.not_linearIndependent_iff] at hdep
        obtain ⟨c, hsum, x₀, hx₀⟩ := hdep
        let U : Finset (Fin 3 → ZMod 2) := (𝓆.filter           fun x : S' => c x = 1).image Subtype.val
        have hUS' : U ⊆ S' := fun y hy => by
          obtain ⟨x, _, rfl⟩ := 𝒵.mp                hy; exact x.2
        have hUS : U ⊆ S := hUS'.trans (𝓪                   a₀ S)
        have ha₀U : a₀ ∉ U := fun h => (𝓦                   a₀ S) (hUS' h)
        have hUne : U.Nonempty := ⟨x₀.1, 𝒵.mpr               
          ⟨x₀, 𝒪.mpr                 ⟨𝓧               _, (h01 (c x₀)).resolve_left hx₀⟩, rfl⟩⟩
        have hUsum : ∑ y ∈ U, (y - a₀) = 0 := by
          rw [← 𝒷                                    𝓆           (fun x : S' => c x = 1)] at hsum
          have h0 : ∑ x ∈ 𝓆.filter           (fun x : S' => ¬ c x = 1), c x • ((x : Fin 3 → ZMod 2) - a₀) = 0 := by
            refine 𝓁                  fun x hx => ?_
            rw [(h01 (c x)).resolve_right (𝒪.mp                 hx).2, zero_smul]
          rw [h0, add_zero] at hsum
          have heq : ∑ y ∈ U, (y - a₀) = ∑ x ∈ 𝓆.filter           (fun x : S' => c x = 1),
              c x • ((x : Fin 3 → ZMod 2) - a₀) := by
            rw [𝓑                (fun _ _ _ _ h => Subtype.ext h)]
            refine 𝓃                rfl fun x hx => ?_
            rw [(𝒪.mp                 hx).2, one_smul]
          rw [heq, hsum]
        have hsub_eq : ∀ y : Fin 3 → ZMod 2, y - a₀ = y + a₀ := fun y => by
          ext i; rcases h01 (y i) with hy | hy <;> rcases h01 (a₀ i) with ha | ha <;> simp [hy, ha] <;> decide
        have hUadd : (∑ y ∈ U, y) + U.card • a₀ = 0 := by
          have : ∑ y ∈ U, (y + a₀) = 0 := by
            simpa only [← hsub_eq] using hUsum
          simpa [𝓥                     ] using this
        have h2k : ∀ k : ℕ, (2 * k) • a₀ = 0 := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [Nat.mul_succ, add_nsmul, ih, zero_add, two_nsmul, hadd_self]
        by_cases hev : U.card % 2 = 0
        · have hcard0 : U.card • a₀ = 0 := by
            rcases 𝓍                      hev with ⟨k, hk⟩
            rw [hk, h2k k]
          rw [hcard0, add_zero] at hUadd
          exact hno U hUS hev hUne hUadd
        · have hodd : U.card % 2 = 1 := by omega
          have hcard1 : U.card • a₀ = a₀ := by
            have hk : U.card = 2 * (U.card / 2) + 1 := by omega
            rw [hk, add_nsmul, h2k (U.card / 2), zero_add, one_nsmul]
          rw [hcard1] at hUadd
          have hins_sub : insert a₀ U ⊆ S := 𝓩                    ha₀ hUS
          have hins_even : (insert a₀ U).card % 2 = 0 := by
            rw [𝒶                            ha₀U]; omega
          have hins_sum : ∑ y ∈ insert a₀ U, y = 0 := by
            rw [𝒽                 ha₀U, add_comm]; exact hUadd
          exact hno (insert a₀ U) hins_sub hins_even ⟨a₀, 𝓨                      a₀ U⟩ hins_sum
  · intro hS T hTS hTev hTne
    have hTle : T.card ≤ S.card := 𝓮                   hTS
    have hTpos : 0 < T.card := 𝓇.mpr               hTne
    rcases hS with hle3 | ⟨h4, hSsum⟩
    · have hT2 : T.card = 2 := by omega
      obtain ⟨a, b, hab, rfl⟩ := 𝓎.mp                  hT2
      rw [𝓒               hab]
      intro h0
      apply hab
      calc a = a + (a + b) := by rw [h0, add_zero]
        _ = (a + a) + b := by abel
        _ = b := by rw [hadd_self, zero_add]
    · have hT24 : T.card = 2 ∨ T.card = 4 := by omega
      rcases hT24 with hT2 | hT4
      · obtain ⟨a, b, hab, rfl⟩ := 𝓎.mp                  hT2
        rw [𝓒               hab]
        intro h0
        apply hab
        calc a = a + (a + b) := by rw [h0, add_zero]
          _ = (a + a) + b := by abel
          _ = b := by rw [hadd_self, zero_add]
      · have hTeq : T = S := 𝓅                              hTS (by omega)
        rw [hTeq]; exact hSsum

private lemma affineIndependent_zmod2_iff (S : Finset (Fin 3 → ZMod 2)) :
    AffineIndependent (ZMod 2) (fun x : S => (x : Fin 3 → ZMod 2)) ↔
      S.card ≤ 3 ∨ (S.card = 4 ∧ ∑ x ∈ S, x ≠ 0) := by
  -- Characterize `AffineIndependent (ZMod 2)` via even-cardinality zero-sum sub-finsets!
  have hchar : AffineIndependent (ZMod 2) (fun x : S => (x : Fin 3 → ZMod 2)) ↔
      ∀ T ⊆ S, T.card % 2 = 0 → T.Nonempty → ∑ x ∈ T, x ≠ 0 := by
    rw [affineIndependent_iff]
    constructor
    · intro haff T hTS hTeven hTne hsum
      let s : Finset S := S.attach.filter fun x => x.1 ∈ T
      let w : S → ZMod 2 := fun _ => 1
      have hs_card : s.card = T.card := by
        refine 𝓲               (fun x _ => x.1) (fun x hx => (𝒪.mp                 hx).2)
          (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, hTS hy⟩, 𝒪.mpr                 ⟨𝓂                 _ _, hy⟩, rfl⟩)
      have hw_sum : ∑ x ∈ s, w x = 0 := by
        simp only [w, 𝓢               , nsmul_eq_mul, mul_one, hs_card]
        exact (𝓊                        T.card 2).mpr (𝓍                      hTeven)
      have hw_vsub : ∑ x ∈ s, w x • (x : Fin 3 → ZMod 2) = 0 := by
        have heq : (∑ x ∈ s, w x • (x : Fin 3 → ZMod 2)) = ∑ y ∈ T, y := by
          refine 𝓣              (fun x _ => x.1) (fun x hx => (𝒪.mp                 hx).2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun y hy => ⟨⟨y, hTS hy⟩, 𝒪.mpr                 ⟨𝓂                 _ _, hy⟩, rfl⟩)
            (fun x _ => by simp [w])
        rw [heq, hsum]
      obtain ⟨y, hyT⟩ := hTne
      have hy_s : (⟨y, hTS hyT⟩ : S) ∈ s := 𝒪.mpr                 ⟨𝓂                 _ _, hyT⟩
      have h10 := haff s w hw_sum hw_vsub ⟨y, hTS hyT⟩ hy_s
      exact one_ne_zero h10
    · intro hno s w hw_sum hw_vsub i hi
      by_contra hwi
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      have hwi1 : w i = 1 := (h01 (w i)).resolve_left hwi
      let t : Finset S := s.filter fun x => w x = 1
      let T : Finset (Fin 3 → ZMod 2) := t.image Subtype.val
      have hTS : T ⊆ S := fun y hy => by
        obtain ⟨x, _, rfl⟩ := 𝒵.mp                hy
        exact x.2
      have ht_card : T.card = t.card :=
        𝓯                              t Subtype.val_injective
      have hw_t : ∑ x ∈ s, w x = (t.card : ZMod 2) := by
        rw [← 𝒷                                    s (fun x => w x = 1)]
        have h0 : ∑ x ∈ s.filter (fun x => ¬ w x = 1), w x = 0 := by
          refine 𝓁                  fun x hx => (h01 (w x)).resolve_right (𝒪.mp                 hx).2
        have h1 : ∑ x ∈ s.filter (fun x => w x = 1), w x = (t.card : ZMod 2) := by
          calc ∑ x ∈ t, w x = ∑ _x ∈ t, (1 : ZMod 2) :=
                𝓃                rfl fun x hx => (𝒪.mp                 hx).2
            _ = (t.card : ZMod 2) := by simp
        rw [h0, add_zero]; exact h1
      have hTeven : T.card % 2 = 0 := by
        rw [ht_card]
        have h0 : (t.card : ZMod 2) = 0 := by rw [← hw_t, hw_sum]
        exact Nat.mod_eq_zero_of_dvd ((𝓊                        t.card 2).mp h0)
      have hTne : T.Nonempty := ⟨i.1, 𝒵.mpr                ⟨i, 𝒪.mpr                 ⟨hi, hwi1⟩, rfl⟩⟩
      have hTsum : ∑ y ∈ T, y = 0 := by
        rw [← 𝒷                                    s (fun x => w x = 1)] at hw_vsub
        have h0 : ∑ x ∈ s.filter (fun x => ¬ w x = 1), w x • (x : Fin 3 → ZMod 2) = 0 := by
          refine 𝓁                  fun x hx => ?_
          rw [(h01 (w x)).resolve_right (𝒪.mp                 hx).2, zero_smul]
        rw [h0, add_zero] at hw_vsub
        have heq : ∑ y ∈ T, y = ∑ x ∈ t, w x • (x : Fin 3 → ZMod 2) := by
          rw [𝓑                (fun _ _ _ _ h => Subtype.ext h)]
          refine 𝓃                rfl fun x hx => ?_
          rw [(𝒪.mp                 hx).2, one_smul]
        rw [heq, hw_vsub]
      exact hno T hTS hTeven hTne hTsum
  rw [hchar]
  exact zmod2_finset_even_sum_iff S

private lemma zmod2_vec_cases (v : Fin 3 → ZMod 2) :
    v = ![0, 0, 0] ∨ v = ![1, 0, 0] ∨ v = ![0, 1, 0] ∨ v = ![0, 0, 1] ∨
    v = ![1, 1, 0] ∨ v = ![1, 0, 1] ∨ v = ![0, 1, 1] ∨ v = ![1, 1, 1] := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := fun c => by fin_cases c; exact Or.inl rfl; exact Or.inr rfl
  rcases h01 (v 0) with h0 | h0 <;> rcases h01 (v 1) with h1 | h1 <;> rcases h01 (v 2) with h2 | h2
  · left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; right; right; right; right; ext i; fin_cases i <;> simp [h0, h1, h2]

private lemma zmod2_cross_zero (x₀ x₁ x₂ y₀ y₁ y₂ : ZMod 2)
    (hx : x₀ ≠ 0 ∨ x₁ ≠ 0 ∨ x₂ ≠ 0) (hy : y₀ ≠ 0 ∨ y₁ ≠ 0 ∨ y₂ ≠ 0)
    (h0 : x₁ * y₂ + x₂ * y₁ = 0) (h1 : x₂ * y₀ + x₀ * y₂ = 0) (h2 : x₀ * y₁ + x₁ * y₀ = 0) :
    x₀ = y₀ ∧ x₁ = y₁ ∧ x₂ = y₂ := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := fun c => by fin_cases c; exact Or.inl rfl; exact Or.inr rfl
  have heq : ∀ a b : ZMod 2, a + b = 0 → a = b := fun a b h => by
    rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> simp_all
  rcases h01 x₀ with rfl | rfl
  · rcases h01 x₁ with rfl | rfl
    · have hx2 : x₂ = 1 := (h01 x₂).resolve_left (by rcases hx with h | h | h; exact absurd rfl h; exact absurd rfl h; exact h)
      subst hx2
      have hy0 : y₀ = 0 := by simpa using h1
      have hy1 : y₁ = 0 := by simpa using h0
      have hy2 : y₂ = 1 := (h01 y₂).resolve_left (by rcases hy with h | h | h; exact absurd hy0 h; exact absurd hy1 h; exact h)
      exact ⟨hy0.symm, hy1.symm, hy2.symm⟩
    · have hy0 : y₀ = 0 := by simpa using h2
      subst hy0
      have hy2 : y₂ = x₂ * y₁ := heq _ _ (by simpa using h0)
      have hy1 : y₁ = 1 := (h01 y₁).resolve_left fun h => by
        subst h; simp at hy2; rcases hy with h | h | h; exact h rfl; exact h rfl; exact h hy2
      subst hy1
      exact ⟨rfl, rfl, by simpa using hy2.symm⟩
  · have hy1 : y₁ = x₁ * y₀ := heq _ _ (by simpa using h2)
    have hy2 : y₂ = x₂ * y₀ := heq _ _ (by simpa [add_comm] using h1)
    have hy0 : y₀ = 1 := (h01 y₀).resolve_left fun h => by
      subst h; simp at hy1 hy2; rcases hy with h | h | h; exact h rfl; exact h hy1; exact h hy2
    subst hy0
    exact ⟨rfl, by simpa using hy1.symm, by simpa using hy2.symm⟩

private lemma zmod2_plane_mem_of_decide (b₀ b₁ b₂ d : ZMod 2) (x₁ x₂ x₃ x₄ : Fin 3 → ZMod 2)
    (h : ∀ x : Fin 3 → ZMod 2, b₀ * x 0 + b₁ * x 1 + b₂ * x 2 = d →
      x = x₁ ∨ x = x₂ ∨ x = x₃ ∨ x = x₄)
    (x : Fin 3 → ZMod 2) (hx : b₀ * x 0 + b₁ * x 1 + b₂ * x 2 = d) :
    x ∈ ({x₁, x₂, x₃, x₄} : Finset (Fin 3 → ZMod 2)) := by
  rcases h x hx with rfl | rfl | rfl | rfl <;> simp

private lemma zmod2_three_in_14_planes (u v w : Fin 3 → ZMod 2)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 0, 0], ![0, 0, 1], ![1, 1, 0], ![1, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![1, 0, 0], ![0, 1, 0], ![1, 0, 1], ![0, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![1, 0, 0], ![0, 0, 1], ![1, 1, 0], ![0, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![1, 0, 0], ![1, 1, 0], ![1, 0, 1], ![1, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 1, 0], ![1, 1, 0], ![0, 1, 1], ![1, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 0, 1], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> rfl
  have h4card : ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)).card = 4 := by
    have hu4 : u ≠ u + v + w := fun h => hvw (by
      ext i; have hi := congr_fun h i; simp only [Pi.add_apply] at hi
      have h1 : v i + w i = 0 := by
        calc v i + w i = (u i + u i) + (v i + w i) := by rw [h2, zero_add]
          _ = u i + (u i + v i + w i) := by ring
          _ = u i + u i := by rw [← hi]
          _ = 0 := h2 _
      calc v i = v i + 0 := (add_zero _).symm
        _ = v i + (v i + w i) := by rw [h1]
        _ = (v i + v i) + w i := by ring
        _ = w i := by rw [h2, zero_add])
    have hv4 : v ≠ u + v + w := fun h => huw (by
      ext i; have hi := congr_fun h i; simp only [Pi.add_apply] at hi
      have h1 : u i + w i = 0 := by
        calc u i + w i = (v i + v i) + (u i + w i) := by rw [h2, zero_add]
          _ = v i + (u i + v i + w i) := by ring
          _ = v i + v i := by rw [← hi]
          _ = 0 := h2 _
      calc u i = u i + 0 := (add_zero _).symm
        _ = u i + (u i + w i) := by rw [h1]
        _ = (u i + u i) + w i := by ring
        _ = w i := by rw [h2, zero_add])
    have hw4 : w ≠ u + v + w := fun h => huv (by
      ext i; have hi := congr_fun h i; simp only [Pi.add_apply] at hi
      have h1 : u i + v i = 0 := by
        calc u i + v i = (w i + w i) + (u i + v i) := by rw [h2, zero_add]
          _ = w i + (u i + v i + w i) := by ring
          _ = w i + w i := by rw [← hi]
          _ = 0 := h2 _
      calc u i = u i + 0 := (add_zero _).symm
        _ = u i + (u i + v i) := by rw [h1]
        _ = (u i + u i) + v i := by ring
        _ = v i := by rw [h2, zero_add])
    rw [𝒶                            (by simp [huv, huw, hu4]),
      𝒶                            (by simp [hvw, hv4]),
      𝒶                            (by simp [hw4]), 𝓭                    ]
  -- Helper: if `ℓ` is linear over `ZMod 2` and `P` has 4 elements with `ℓ x = c → x ∈ P`, then `{u,v,w,u+v+w} = P`!
  have hmatch : ∀ (a₀ a₁ a₂ c : ZMod 2) (P : Finset (Fin 3 → ZMod 2)),
      P.card ≤ 4 →
      (∀ x : Fin 3 → ZMod 2, a₀ * x 0 + a₁ * x 1 + a₂ * x 2 = c → x ∈ P) →
      a₀ * u 0 + a₁ * u 1 + a₂ * u 2 = c →
      a₀ * v 0 + a₁ * v 1 + a₂ * v 2 = c →
      a₀ * w 0 + a₁ * w 1 + a₂ * w 2 = c →
      ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = P := by
    intro a₀ a₁ a₂ c P hPcard hP hu hv hw
    refine 𝓅                              (fun x hx => ?_) (by omega)
    simp only [𝓏                , 𝓌                   ] at hx
    rcases hx with hx | hx | hx | hx <;> subst x
    · exact hP u hu
    · exact hP v hv
    · exact hP w hw
    · refine hP (u + v + w) ?_
      simp only [Pi.add_apply]
      calc a₀ * (u 0 + v 0 + w 0) + a₁ * (u 1 + v 1 + w 1) + a₂ * (u 2 + v 2 + w 2)
          = (a₀ * u 0 + a₁ * u 1 + a₂ * u 2) + (a₀ * v 0 + a₁ * v 1 + a₂ * v 2) +
            (a₀ * w 0 + a₁ * w 1 + a₂ * w 2) := by ring
        _ = c + c + c := by rw [hu, hv, hw]
        _ = c := by rw [h2 c, zero_add]
  -- Cross product `a = (v + u) × (w + u)` is orthogonal to `v + u` and `w + u` and is nonzero!
  let du0 := v 0 + u 0; let du1 := v 1 + u 1; let du2 := v 2 + u 2
  let dw0 := w 0 + u 0; let dw1 := w 1 + u 1; let dw2 := w 2 + u 2
  let a0 := du1 * dw2 + du2 * dw1
  let a1 := du2 * dw0 + du0 * dw2
  let a2 := du0 * dw1 + du1 * dw0
  have hne0 : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 := by
    by_contra hall0
    have ha0 : a0 = 0 := by by_contra h; exact hall0 (Or.inl h)
    have ha1 : a1 = 0 := by by_contra h; exact hall0 (Or.inr (Or.inl h))
    have ha2 : a2 = 0 := by by_contra h; exact hall0 (Or.inr (Or.inr h))
    have hdu_ne : du0 ≠ 0 ∨ du1 ≠ 0 ∨ du2 ≠ 0 := by
      by_contra h
      have h0 : v 0 + u 0 = 0 := by by_contra hn; exact h (Or.inl hn)
      have h1 : v 1 + u 1 = 0 := by by_contra hn; exact h (Or.inr (Or.inl hn))
      have h2' : v 2 + u 2 = 0 := by by_contra hn; exact h (Or.inr (Or.inr hn))
      apply huv; ext i; fin_cases i
      · calc u 0 = u 0 + 0 := (add_zero _).symm
          _ = u 0 + (v 0 + u 0) := by rw [h0]
          _ = (u 0 + u 0) + v 0 := by ring
          _ = v 0 := by rw [h2, zero_add]
      · calc u 1 = u 1 + 0 := (add_zero _).symm
          _ = u 1 + (v 1 + u 1) := by rw [h1]
          _ = (u 1 + u 1) + v 1 := by ring
          _ = v 1 := by rw [h2, zero_add]
      · calc u 2 = u 2 + 0 := (add_zero _).symm
          _ = u 2 + (v 2 + u 2) := by rw [h2']
          _ = (u 2 + u 2) + v 2 := by ring
          _ = v 2 := by rw [h2, zero_add]
    have hdw_ne : dw0 ≠ 0 ∨ dw1 ≠ 0 ∨ dw2 ≠ 0 := by
      by_contra h
      have h0 : w 0 + u 0 = 0 := by by_contra hn; exact h (Or.inl hn)
      have h1 : w 1 + u 1 = 0 := by by_contra hn; exact h (Or.inr (Or.inl hn))
      have h2' : w 2 + u 2 = 0 := by by_contra hn; exact h (Or.inr (Or.inr hn))
      apply huw; ext i; fin_cases i
      · calc u 0 = u 0 + 0 := (add_zero _).symm
          _ = u 0 + (w 0 + u 0) := by rw [h0]
          _ = (u 0 + u 0) + w 0 := by ring
          _ = w 0 := by rw [h2, zero_add]
      · calc u 1 = u 1 + 0 := (add_zero _).symm
          _ = u 1 + (w 1 + u 1) := by rw [h1]
          _ = (u 1 + u 1) + w 1 := by ring
          _ = w 1 := by rw [h2, zero_add]
      · calc u 2 = u 2 + 0 := (add_zero _).symm
          _ = u 2 + (w 2 + u 2) := by rw [h2']
          _ = (u 2 + u 2) + w 2 := by ring
          _ = w 2 := by rw [h2, zero_add]
    have hdu_eq_dw : du0 = dw0 ∧ du1 = dw1 ∧ du2 = dw2 :=
      zmod2_cross_zero du0 du1 du2 dw0 dw1 dw2 hdu_ne hdw_ne ha0 ha1 ha2
    apply hvw; ext i; fin_cases i
    · have h : v 0 + u 0 = w 0 + u 0 := hdu_eq_dw.1
      calc v 0 = (v 0 + u 0) + u 0 := by rw [add_assoc, h2, add_zero]
        _ = (w 0 + u 0) + u 0 := by rw [h]
        _ = w 0 := by rw [add_assoc, h2, add_zero]
    · have h : v 1 + u 1 = w 1 + u 1 := hdu_eq_dw.2.1
      calc v 1 = (v 1 + u 1) + u 1 := by rw [add_assoc, h2, add_zero]
        _ = (w 1 + u 1) + u 1 := by rw [h]
        _ = w 1 := by rw [add_assoc, h2, add_zero]
    · have h : v 2 + u 2 = w 2 + u 2 := hdu_eq_dw.2.2
      calc v 2 = (v 2 + u 2) + u 2 := by rw [add_assoc, h2, add_zero]
        _ = (w 2 + u 2) + u 2 := by rw [h]
        _ = w 2 := by rw [add_assoc, h2, add_zero]
  have hdot_v : a0 * v 0 + a1 * v 1 + a2 * v 2 = a0 * u 0 + a1 * u 1 + a2 * u 2 := by
    have h0 : a0 * du0 + a1 * du1 + a2 * du2 = 0 := by
      dsimp only [a0, a1, a2]
      calc (du1 * dw2 + du2 * dw1) * du0 + (du2 * dw0 + du0 * dw2) * du1 + (du0 * dw1 + du1 * dw0) * du2
          = (du0 * du1 * dw2 + du0 * du1 * dw2) + (du0 * du2 * dw1 + du0 * du2 * dw1) +
            (du1 * du2 * dw0 + du1 * du2 * dw0) := by ring
        _ = 0 := by simp only [h2, add_zero]
    calc a0 * v 0 + a1 * v 1 + a2 * v 2
        = (a0 * u 0 + a1 * u 1 + a2 * u 2) + (a0 * du0 + a1 * du1 + a2 * du2) := by
            dsimp only [du0, du1, du2]
            calc a0 * v 0 + a1 * v 1 + a2 * v 2
                = a0 * v 0 + a1 * v 1 + a2 * v 2 + (a0 * u 0 + a0 * u 0) + (a1 * u 1 + a1 * u 1) + (a2 * u 2 + a2 * u 2) := by
                    rw [h2, h2, h2, add_zero, add_zero, add_zero]
              _ = (a0 * u 0 + a1 * u 1 + a2 * u 2) + (a0 * (v 0 + u 0) + a1 * (v 1 + u 1) + a2 * (v 2 + u 2)) := by ring
      _ = a0 * u 0 + a1 * u 1 + a2 * u 2 := by rw [h0, add_zero]
  have hdot_w : a0 * w 0 + a1 * w 1 + a2 * w 2 = a0 * u 0 + a1 * u 1 + a2 * u 2 := by
    have h0 : a0 * dw0 + a1 * dw1 + a2 * dw2 = 0 := by
      dsimp only [a0, a1, a2]
      calc (du1 * dw2 + du2 * dw1) * dw0 + (du2 * dw0 + du0 * dw2) * dw1 + (du0 * dw1 + du1 * dw0) * dw2
          = (dw0 * dw1 * du2 + dw0 * dw1 * du2) + (dw0 * dw2 * du1 + dw0 * dw2 * du1) +
            (dw1 * dw2 * du0 + dw1 * dw2 * du0) := by ring
        _ = 0 := by simp only [h2, add_zero]
    calc a0 * w 0 + a1 * w 1 + a2 * w 2
        = (a0 * u 0 + a1 * u 1 + a2 * u 2) + (a0 * dw0 + a1 * dw1 + a2 * dw2) := by
            dsimp only [dw0, dw1, dw2]
            calc a0 * w 0 + a1 * w 1 + a2 * w 2
                = a0 * w 0 + a1 * w 1 + a2 * w 2 + (a0 * u 0 + a0 * u 0) + (a1 * u 1 + a1 * u 1) + (a2 * u 2 + a2 * u 2) := by
                    rw [h2, h2, h2, add_zero, add_zero, add_zero]
              _ = (a0 * u 0 + a1 * u 1 + a2 * u 2) + (a0 * (w 0 + u 0) + a1 * (w 1 + u 1) + a2 * (w 2 + u 2)) := by ring
      _ = a0 * u 0 + a1 * u 1 + a2 * u 2 := by rw [h0, add_zero]
  set c := a0 * u 0 + a1 * u 1 + a2 * u 2 with hc_def
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by fin_cases x; exact Or.inl rfl; exact Or.inr rfl
  have hcard4 : ∀ (x₁ x₂ x₃ x₄ : Fin 3 → ZMod 2), ({x₁, x₂, x₃, x₄} : Finset (Fin 3 → ZMod 2)).card ≤ 4 :=
    fun x₁ x₂ x₃ x₄ => (𝒿                     _ _).trans (𝓗               
      ((𝒿                     _ _).trans (𝓗               
        ((𝒿                     _ _).trans (by simp)))))
  rcases h01 a0 with ha0 | ha0 <;> rcases h01 a1 with ha1 | ha1 <;> rcases h01 a2 with ha2 | ha2 <;>
    rcases h01 c with hc | hc
  · exfalso; rcases hne0 with h | h | h <;> exact h (by assumption)
  · exfalso; rcases hne0 with h | h | h <;> exact h (by assumption)
  · left
    exact hmatch 0 0 1 0 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 0 0 1 0 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; right; right; right; right; right; right; right; left
    exact hmatch 0 0 1 1 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 0 0 1 1 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; left
    exact hmatch 0 1 0 0 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 0 1 0 0 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; right; right; right; right; right; right; left
    exact hmatch 0 1 0 1 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 0 1 0 1 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; left
    exact hmatch 0 1 1 0 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 0 1 1 0 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; right; right; right; right; left
    exact hmatch 0 1 1 1 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 0 1 1 1 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; left
    exact hmatch 1 0 0 0 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 1 0 0 0 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; right; right; right; right; right; left
    exact hmatch 1 0 0 1 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 1 0 0 1 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; left
    exact hmatch 1 0 1 0 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 1 0 1 0 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; right; right; right; left
    exact hmatch 1 0 1 1 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 1 0 1 1 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; right; left
    exact hmatch 1 1 0 0 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 1 1 0 0 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; right; right; left
    exact hmatch 1 1 0 1 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 1 1 0 1 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; right; right; right; right; right; right; right; right
    exact hmatch 1 1 1 0 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 1 1 1 0 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; left
    exact hmatch 1 1 1 1 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 1 1 1 1 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)

private structure AG32Frame {α : Type} (M : Matroid α) where
  e₀ : α
  e₁ : α
  e₂ : α
  e₃ : α
  e₁₂ : α
  e₁₃ : α
  e₂₃ : α
  e₁₂₃ : α
  he₀E : e₀ ∈ M.E
  he₁E : e₁ ∈ M.E
  he₂E : e₂ ∈ M.E
  he₃E : e₃ ∈ M.E
  he₁₂E : e₁₂ ∈ M.E
  he₁₃E : e₁₃ ∈ M.E
  he₂₃E : e₂₃ ∈ M.E
  he₁₂₃E : e₁₂₃ ∈ M.E
  h01 : e₀ ≠ e₁
  h02 : e₀ ≠ e₂
  h03 : e₀ ≠ e₃
  h12 : e₁ ≠ e₂
  h13 : e₁ ≠ e₃
  h23 : e₂ ≠ e₃
  h12_0 : e₁₂ ≠ e₀
  h12_1 : e₁₂ ≠ e₁
  h12_2 : e₁₂ ≠ e₂
  h12_3 : e₁₂ ≠ e₃
  h13_0 : e₁₃ ≠ e₀
  h13_1 : e₁₃ ≠ e₁
  h13_2 : e₁₃ ≠ e₂
  h13_3 : e₁₃ ≠ e₃
  h23_0 : e₂₃ ≠ e₀
  h23_1 : e₂₃ ≠ e₁
  h23_2 : e₂₃ ≠ e₂
  h23_3 : e₂₃ ≠ e₃
  h12_13 : e₁₂ ≠ e₁₃
  h12_23 : e₁₂ ≠ e₂₃
  h13_23 : e₁₃ ≠ e₂₃
  h123_0 : e₁₂₃ ≠ e₀
  h123_1 : e₁₂₃ ≠ e₁
  h123_2 : e₁₂₃ ≠ e₂
  h123_3 : e₁₂₃ ≠ e₃
  h123_12 : e₁₂₃ ≠ e₁₂
  h123_13 : e₁₂₃ ≠ e₁₃
  h123_23 : e₁₂₃ ≠ e₂₃
  hE_eq : M.E = {e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃}
  hind3 : ∀ X : Set α, X ⊆ M.E → cardN X ≤ 3 → M.Indep X
  hcl3_card4 : ∀ X : Set α, X ⊆ M.E → cardN X = 3 → cardN (M.closure X) = 4
  hcl_eq_of_sub3 : ∀ (X Y : Set α), X ⊆ M.E → Y ⊆ M.closure X → cardN X = 3 → cardN Y = 3 → M.closure Y = M.closure X
  hcl012 : M.closure {e₀, e₁, e₂} = {e₀, e₁, e₂, e₁₂}
  hcl013 : M.closure {e₀, e₁, e₃} = {e₀, e₁, e₃, e₁₃}
  hcl023 : M.closure {e₀, e₂, e₃} = {e₀, e₂, e₃, e₂₃}
  hcl123 : M.closure {e₁, e₂, e₃} = {e₁, e₂, e₃, e₁₂₃}
  hcl01_23 : M.closure {e₀, e₁, e₂₃} = {e₀, e₁, e₂₃, e₁₂₃}
  hcl02_13 : M.closure {e₀, e₂, e₁₃} = {e₀, e₂, e₁₃, e₁₂₃}
  hcl03_12 : M.closure {e₀, e₃, e₁₂} = {e₀, e₃, e₁₂, e₁₂₃}
  hcl12_13 : M.closure {e₁, e₂, e₁₃} = {e₁, e₂, e₁₃, e₂₃}
  hcl13_12 : M.closure {e₁, e₃, e₁₂} = {e₁, e₃, e₁₂, e₂₃}
  hcl23_12 : M.closure {e₂, e₃, e₁₂} = {e₂, e₃, e₁₂, e₁₃}
  hcl1_12_13 : M.closure {e₁, e₁₂, e₁₃} = {e₁, e₁₂, e₁₃, e₁₂₃}
  hcl2_12_23 : M.closure {e₂, e₁₂, e₂₃} = {e₂, e₁₂, e₂₃, e₁₂₃}
  hcl3_13_23 : M.closure {e₃, e₁₃, e₂₃} = {e₃, e₁₃, e₂₃, e₁₂₃}
  hcl0_12_13 : M.closure {e₀, e₁₂, e₁₃} = {e₀, e₁₂, e₁₃, e₂₃}

private lemma exists_ag32_frame {α : Type} (M : Matroid α) [M.Finite]
    (h8 : cardN M.E = 8) (hrk4 : rkN M M.E = 4)
    (h3c : ThreeConnected M) (h3cd : ThreeConnected M✶)
    (hc4 : circumference M = 4) (hcd4 : circumference M✶ = 4)
    (hno3 : ∀ T : Set α, M.IsCircuit T → cardN T ≠ 3)
    (hno3d : ∀ T : Set α, M✶.IsCircuit T → cardN T ≠ 3) :
    Nonempty (AG32Frame M) := by
  classical
  have h4 : 4 ≤ cardN M.E := by omega
  have h4d : 4 ≤ cardN M✶.E := by simpa [Matroid.dual_ground] using h4
  -- Every subset of size `≤ 3` is independent in `M` (and `M✶`)
  have hind3 : ∀ X : Set α, X ⊆ M.E → cardN X ≤ 3 → M.Indep X := fun X hX hle => by
    by_contra hdep
    obtain ⟨C, hCX, hC⟩ := ((M.not_indep_iff hX).mp hdep).exists_isCircuit_subset
    have hge3 := three_le_cardN_circuit M h4 h3c hC
    have hCle := cardN_mono hCX hX
    exact hno3 C hC (by omega)
  have hind3d : ∀ X : Set α, X ⊆ M.E → cardN X ≤ 3 → M✶.Indep X := fun X hX hle => by
    by_contra hdep
    obtain ⟨C, hCX, hC⟩ := ((M✶.not_indep_iff (by simpa [Matroid.dual_ground] using hX)).mp hdep).exists_isCircuit_subset
    have hge3 := three_le_cardN_circuit M✶ h4d h3cd hC
    have hCle := cardN_mono hCX hX
    exact hno3d C hC (by omega)
  -- Every 3-subset `X ⊆ M.E` has `cardN (M.closure X) = 4`!
  have hcl3_card4 : ∀ X : Set α, X ⊆ M.E → cardN X = 3 → cardN (M.closure X) = 4 := by
    intro X hX hX3
    let H : Set α := M.closure X
    have hHsub : H ⊆ M.E := M.closure_subset_ground X
    have hHrk : rkN M H = 3 := by
      rw [rkN_closure, (rkN_indep_iff M hX).mp (hind3 X hX (by omega)), hX3]
    let D : Set α := M.E \ H
    have hDsub : D ⊆ M.E := 𝒦              
    have hDrk : rkN M✶ D + 1 = cardN D := by
      have h1 := rkN_dual M hDsub
      rw [𝒲                         hHsub, hrk4, hHrk] at h1
      omega
    have hDdep : M✶.Dep D := (M✶.not_indep_iff (by simpa [Matroid.dual_ground] using hDsub)).mp fun hind => by
      have := (rkN_indep_iff M✶ (by simpa [Matroid.dual_ground] using hDsub)).mp hind
      omega
    have hDssub : ∀ x ∈ D, M✶.Indep (D \ {x}) := by
      intro x hxD
      have hxsub : D \ {x} ⊆ M.E := 𝒦.trans               hDsub
      rw [rkN_indep_iff M✶ (by simpa [Matroid.dual_ground] using hxsub)]
      have hdiff : M.E \ (D \ {x}) = insert x H := by
        ext z; simp only [D, 𝒸           , 𝒞                 ]
        constructor
        · intro ⟨hzE, hnot⟩
          by_cases hzx : z = x
          · exact Or.inl hzx
          · by_cases hzH : z ∈ H
            · exact Or.inr hzH
            · exact absurd ⟨⟨hzE, hzH⟩, hzx⟩ hnot
        · rintro (rfl | hzH)
          · exact ⟨hDsub hxD, fun h => h.2 rfl⟩
          · exact ⟨hHsub hzH, fun h => h.1.2 hzH⟩
      have h1 := rkN_dual M hxsub
      have hins_rk : rkN M (insert x H) = 4 := by
        rw [rkN_insert_of_notMem_closure M (hDsub hxD) (by simpa [H] using hxD.2), hHrk]
      rw [hdiff, hrk4, hins_rk] at h1
      omega
    have hDcirc : M✶.IsCircuit D := by
      obtain ⟨C', hC'sub, hC'⟩ := hDdep.exists_isCircuit_subset
      have hC'eq : C' = D := by
        by_contra hne
        obtain ⟨x, hxD, hxC'⟩ := 𝒴                     (ssubset_iff_subset_ne.mpr ⟨hC'sub, hne⟩)
        exact hC'.dep.not_indep ((hDssub x hxD).subset (𝒾                         hC'sub hxC'))
      rwa [← hC'eq]
    have hDge3 : 3 ≤ cardN D := three_le_cardN_circuit M✶ h4d h3cd hDcirc
    have hDne3 : cardN D ≠ 3 := hno3d D hDcirc
    have hDle4 : cardN D ≤ 4 := cardN_circuit_le_circ M✶ hcd4 hDcirc
    have hD4 : cardN D = 4 := by omega
    have hpart := cardN_sdiff_add hHsub 𝒰             
    change cardN D + cardN H = cardN M.E at hpart
    change cardN H = 4
    omega
  -- Helper: any 3 distinct elements of a 4-element hyperplane `H = M.closure X` span `H`!
  have hcl_eq_of_sub3 : ∀ (X Y : Set α), X ⊆ M.E → Y ⊆ M.closure X →
      cardN X = 3 → cardN Y = 3 → M.closure Y = M.closure X := by
    intro X Y hX hY hX3 hY3
    have hYsub : Y ⊆ M.E := hY.trans (M.closure_subset_ground X)
    have hsub : M.closure Y ⊆ M.closure X := by simpa using M.closure_subset_closure hY
    by_contra hne
    have hlt := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) (M.closure_subset_ground X)
    rw [hcl3_card4 X hX hX3, hcl3_card4 Y hYsub hY3] at hlt
    omega
  -- Helper: for any 3 distinct elements `a, b, c ∈ M.E`, there is a unique 4th element `d ∈ M.closure {a, b, c} \ {a, b, c}`
  have hex_fourth : ∀ a b c : α, a ∈ M.E → b ∈ M.E → c ∈ M.E → a ≠ b → a ≠ c → b ≠ c →
      ∃ d ∈ M.E, d ∉ ({a, b, c} : Set α) ∧ M.closure {a, b, c} = {a, b, c, d} := by
    intro a b c ha hb hc hab hac hbc
    have hsub : ({a, b, c} : Set α) ⊆ M.E := fun z hz => by rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : cardN ({a, b, c} : Set α) = 3 := cardN_triple ha hb hc hab hac hbc
    have hcl4 : cardN (M.closure {a, b, c}) = 4 := hcl3_card4 _ hsub hcard3
    have hrem1 : cardN (M.closure {a, b, c} \ {a, b, c}) = 1 := by
      have := cardN_sdiff_add (M.subset_closure {a, b, c} hsub) (M.closure_subset_ground _); omega
    obtain ⟨d, hdcl, hdnot⟩ := exists_mem_of_cardN_pos (M := M) (X := M.closure {a, b, c} \ {a, b, c}) (𝒦.trans               (M.closure_subset_ground _)) (by omega)
    have hdE : d ∈ M.E := M.closure_subset_ground _ hdcl
    refine ⟨d, hdE, hdnot, ?_⟩
    have h4sub : ({a, b, c, d} : Set α) ⊆ M.closure {a, b, c} := fun z hz => by
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_closure_of_mem M (Or.inl rfl) (by assumption)
      · exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
      · exact mem_closure_of_mem M (Or.inr (Or.inr rfl)) (by assumption)
      · exact hdcl
    have h4card : cardN ({a, b, c, d} : Set α) = 4 := by
      have heq : ({a, b, c, d} : Set α) = insert d {a, b, c} := by ext z; simp [or_comm, or_left_comm]
      rw [heq, cardN_insert_of_notMem hdE hdnot hsub, hcard3]
    by_contra hne
    have hlt := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨h4sub, Ne.symm hne⟩) (M.closure_subset_ground _)
    omega
  -- Pick a basis `B = {e₀, e₁, e₂, e₃}` of `M`!
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBsub : B ⊆ M.E := hB.subset_ground
  have hBcard : cardN B = 4 := by
    have h1 : (cardN B : ℕ∞) = (rkN M M.E : ℕ∞) := by
      rw [coe_cardN hBsub, coe_rkN_ground, hB.encard_eq_eRank]
    have : cardN B = rkN M M.E := by exact_mod_cast h1
    omega
  obtain ⟨e₀, e₁, he₀B, he₁B, h01⟩ := exists_two_mem_sdiff hBsub (by omega : 2 ≤ cardN B)
  have hBrem2 : cardN (B \ {e₀, e₁}) = 2 := by
    have hsub : ({e₀, e₁} : Set α) ⊆ B := fun z hz => by rcases hz with rfl | rfl; exact he₀B; exact he₁B
    have h1 := cardN_sdiff_add hsub hBsub
    rw [cardN_pair (hBsub he₀B) (hBsub he₁B) h01, hBcard] at h1; omega
  obtain ⟨e₂, e₃, ⟨he₂B, h2not⟩, ⟨he₃B, h3not⟩, h23⟩ :=
    exists_two_mem_sdiff (M := M) (X := B \ {e₀, e₁}) (𝒦.trans               hBsub) (by omega)
  have h02 : e₀ ≠ e₂ := fun h => h2not (Or.inl h.symm)
  have h12 : e₁ ≠ e₂ := fun h => h2not (Or.inr h.symm)
  have h03 : e₀ ≠ e₃ := fun h => h3not (Or.inl h.symm)
  have h13 : e₁ ≠ e₃ := fun h => h3not (Or.inr h.symm)
  have he₀E : e₀ ∈ M.E := hBsub he₀B
  have he₁E : e₁ ∈ M.E := hBsub he₁B
  have he₂E : e₂ ∈ M.E := hBsub he₂B
  have he₃E : e₃ ∈ M.E := hBsub he₃B
  have hBeq : B = {e₀, e₁, e₂, e₃} := by
    have hsub : ({e₀, e₁, e₂, e₃} : Set α) ⊆ B := fun z hz => by rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have h4c : cardN ({e₀, e₁, e₂, e₃} : Set α) = 4 := by
      rw [cardN_insert_of_notMem he₀E (by simp [h01, h02, h03])
        (𝒢                 he₁E (𝒢                 he₂E (𝒥.mpr                        he₃E))),
        cardN_triple he₁E he₂E he₃E h12 h13 h23]
    by_contra hne
    have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩) hBsub
    omega
  have hBind : M.Indep ({e₀, e₁, e₂, e₃} : Set α) := hBeq ▸ hB.indep
  -- Useful: no 4th element of `{e₀, e₁, e₂, e₃}` lies in the closure of the other 3!
  have hnot_in_cl : ∀ a b c d : α, ({a, b, c, d} : Set α) = {e₀, e₁, e₂, e₃} →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → d ∉ M.closure {a, b, c} := by
    intro a b c d heq hab hac had hbc hbd hcd hdcl
    have hind4 : M.Indep ({a, b, c, d} : Set α) := heq ▸ hBind
    have hsub4 : ({a, b, c, d} : Set α) ⊆ M.E := hind4.subset_ground
    have hcard4 : cardN ({a, b, c, d} : Set α) = 4 := by
      rw [cardN_insert_of_notMem (hsub4 (Or.inl rfl)) (by simp [hab, hac, had])
        (fun z hz => hsub4 (Or.inr hz)),
        cardN_triple (hsub4 (Or.inr (Or.inl rfl))) (hsub4 (Or.inr (Or.inr (Or.inl rfl))))
          (hsub4 (Or.inr (Or.inr (Or.inr rfl)))) hbc hbd hcd]
    have hsub_cl : ({a, b, c, d} : Set α) ⊆ M.closure {a, b, c} := fun z hz => by
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_closure_of_mem M (Or.inl rfl) (hsub4 (Or.inl rfl))
      · exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (hsub4 (Or.inr (Or.inl rfl)))
      · exact mem_closure_of_mem M (Or.inr (Or.inr rfl)) (hsub4 (Or.inr (Or.inr (Or.inl rfl))))
      · exact hdcl
    have hrk4' := (rkN_indep_iff M hsub4).mp hind4
    have hle := rkN_mono M hsub_cl
    rw [rkN_closure] at hle
    have h3 := rkN_le_cardN M (X := {a, b, c}) (fun z hz => hsub4 (by rcases hz with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))))
    rw [cardN_triple (hsub4 (Or.inl rfl)) (hsub4 (Or.inr (Or.inl rfl))) (hsub4 (Or.inr (Or.inr (Or.inl rfl)))) hab hac hbc] at h3
    omega
  -- Define `e₁₂, e₁₃, e₂₃` as the unique 4th points of `cl{e₀,e₁,e₂}`, `cl{e₀,e₁,e₃}`, `cl{e₀,e₂,e₃}`!
  obtain ⟨e₁₂, he₁₂E, h12not, hcl012⟩ := hex_fourth e₀ e₁ e₂ he₀E he₁E he₂E h01 h02 h12
  obtain ⟨e₁₃, he₁₃E, h13not, hcl013⟩ := hex_fourth e₀ e₁ e₃ he₀E he₁E he₃E h01 h03 h13
  obtain ⟨e₂₃, he₂₃E, h23not, hcl023⟩ := hex_fourth e₀ e₂ e₃ he₀E he₂E he₃E h02 h03 h23
  -- Check pairwise distinctness of `{e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃}`!
  have h12_0 : e₁₂ ≠ e₀ := fun h => h12not (Or.inl h)
  have h12_1 : e₁₂ ≠ e₁ := fun h => h12not (Or.inr (Or.inl h))
  have h12_2 : e₁₂ ≠ e₂ := fun h => h12not (Or.inr (Or.inr h))
  have h12_3 : e₁₂ ≠ e₃ := fun h => hnot_in_cl e₀ e₁ e₂ e₃ rfl h01 h02 h03 h12 h13 h23 (by rw [hcl012, ← h]; simp)
  have h13_0 : e₁₃ ≠ e₀ := fun h => h13not (Or.inl h)
  have h13_1 : e₁₃ ≠ e₁ := fun h => h13not (Or.inr (Or.inl h))
  have h13_3 : e₁₃ ≠ e₃ := fun h => h13not (Or.inr (Or.inr h))
  have h13_2 : e₁₃ ≠ e₂ := fun h => hnot_in_cl e₀ e₁ e₃ e₂ (by ext z; simp [or_comm, or_left_comm])
    h01 h03 h02 h13 h12 h23.symm (by rw [hcl013, ← h]; simp)
  have h23_0 : e₂₃ ≠ e₀ := fun h => h23not (Or.inl h)
  have h23_2 : e₂₃ ≠ e₂ := fun h => h23not (Or.inr (Or.inl h))
  have h23_3 : e₂₃ ≠ e₃ := fun h => h23not (Or.inr (Or.inr h))
  have h23_1 : e₂₃ ≠ e₁ := fun h => hnot_in_cl e₀ e₂ e₃ e₁ (by ext z; simp [or_comm, or_left_comm])
    h02 h03 h01 h23 h12.symm h13.symm (by rw [hcl023, ← h]; simp)
  have h12_13 : e₁₂ ≠ e₁₃ := by
    intro heq
    have hsub : ({e₀, e₁, e₁₂} : Set α) ⊆ M.closure {e₀, e₁, e₃} := fun z hz => by
      rcases hz with rfl | rfl | rfl <;> rw [hcl013]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [heq]; exact Or.inr (Or.inr (Or.inr rfl))
    have hsub2 : ({e₀, e₁, e₁₂} : Set α) ⊆ M.closure {e₀, e₁, e₂} := fun z hz => by
      rcases hz with rfl | rfl | rfl <;> rw [hcl012]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
    have heq_cl1 := hcl_eq_of_sub3 {e₀, e₁, e₃} {e₀, e₁, e₁₂}
      (fun z hz => by rcases hz with rfl | rfl | rfl <;> assumption) hsub
      (cardN_triple he₀E he₁E he₃E h01 h03 h13) (cardN_triple he₀E he₁E he₁₂E h01 h12_0.symm h12_1.symm)
    have heq_cl2 := hcl_eq_of_sub3 {e₀, e₁, e₂} {e₀, e₁, e₁₂}
      (fun z hz => by rcases hz with rfl | rfl | rfl <;> assumption) hsub2
      (cardN_triple he₀E he₁E he₂E h01 h02 h12) (cardN_triple he₀E he₁E he₁₂E h01 h12_0.symm h12_1.symm)
    have h3in : e₃ ∈ M.closure {e₀, e₁, e₂} := by rw [← heq_cl2, heq_cl1]; exact mem_closure_of_mem M (Or.inr (Or.inr rfl)) (by assumption)
    exact hnot_in_cl e₀ e₁ e₂ e₃ rfl h01 h02 h03 h12 h13 h23 h3in
  have h12_23 : e₁₂ ≠ e₂₃ := by
    intro heq
    have hsub : ({e₀, e₂, e₁₂} : Set α) ⊆ M.closure {e₀, e₂, e₃} := fun z hz => by
      rcases hz with rfl | rfl | rfl <;> rw [hcl023]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [heq]; exact Or.inr (Or.inr (Or.inr rfl))
    have hsub2 : ({e₀, e₂, e₁₂} : Set α) ⊆ M.closure {e₀, e₁, e₂} := fun z hz => by
      rcases hz with rfl | rfl | rfl <;> rw [hcl012]
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have heq_cl1 := hcl_eq_of_sub3 {e₀, e₂, e₃} {e₀, e₂, e₁₂}
      (fun z hz => by rcases hz with rfl | rfl | rfl <;> assumption) hsub
      (cardN_triple he₀E he₂E he₃E h02 h03 h23) (cardN_triple he₀E he₂E he₁₂E h02 h12_0.symm h12_2.symm)
    have heq_cl2 := hcl_eq_of_sub3 {e₀, e₁, e₂} {e₀, e₂, e₁₂}
      (fun z hz => by rcases hz with rfl | rfl | rfl <;> assumption) hsub2
      (cardN_triple he₀E he₁E he₂E h01 h02 h12) (cardN_triple he₀E he₂E he₁₂E h02 h12_0.symm h12_2.symm)
    have h3in : e₃ ∈ M.closure {e₀, e₁, e₂} := by rw [← heq_cl2, heq_cl1]; exact mem_closure_of_mem M (Or.inr (Or.inr rfl)) (by assumption)
    exact hnot_in_cl e₀ e₁ e₂ e₃ rfl h01 h02 h03 h12 h13 h23 h3in
  have h13_23 : e₁₃ ≠ e₂₃ := by
    intro heq
    have hsub : ({e₀, e₃, e₁₃} : Set α) ⊆ M.closure {e₀, e₂, e₃} := fun z hz => by
      rcases hz with rfl | rfl | rfl <;> rw [hcl023]
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rw [heq]; exact Or.inr (Or.inr (Or.inr rfl))
    have hsub2 : ({e₀, e₃, e₁₃} : Set α) ⊆ M.closure {e₀, e₁, e₃} := fun z hz => by
      rcases hz with rfl | rfl | rfl <;> rw [hcl013]
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have heq_cl1 := hcl_eq_of_sub3 {e₀, e₂, e₃} {e₀, e₃, e₁₃}
      (fun z hz => by rcases hz with rfl | rfl | rfl <;> assumption) hsub
      (cardN_triple he₀E he₂E he₃E h02 h03 h23) (cardN_triple he₀E he₃E he₁₃E h03 h13_0.symm h13_3.symm)
    have heq_cl2 := hcl_eq_of_sub3 {e₀, e₁, e₃} {e₀, e₃, e₁₃}
      (fun z hz => by rcases hz with rfl | rfl | rfl <;> assumption) hsub2
      (cardN_triple he₀E he₁E he₃E h01 h03 h13) (cardN_triple he₀E he₃E he₁₃E h03 h13_0.symm h13_3.symm)
    have h2in : e₂ ∈ M.closure {e₀, e₁, e₃} := by rw [← heq_cl2, heq_cl1]; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    exact hnot_in_cl e₀ e₁ e₃ e₂ (by ext z; simp [or_comm, or_left_comm])
      h01 h03 h02 h13 h12 h23.symm h2in
  -- Define `e₁₂₃` as the unique 8th element of `M.E`!
  let S7 : Set α := {e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃}
  have hS7sub : S7 ⊆ M.E := fun z hz => by rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hS7card : cardN S7 = 7 := by
    rw [cardN_insert_of_notMem he₀E (by simp [h01, h02, h03, h12_0.symm, h13_0.symm, h23_0.symm]) (fun z hz => hS7sub (Or.inr hz)),
      cardN_insert_of_notMem he₁E (by simp [h12, h13, h12_1.symm, h13_1.symm, h23_1.symm]) (fun z hz => hS7sub (Or.inr (Or.inr hz))),
      cardN_insert_of_notMem he₂E (by simp [h23, h12_2.symm, h13_2.symm, h23_2.symm]) (fun z hz => hS7sub (Or.inr (Or.inr (Or.inr hz)))),
      cardN_insert_of_notMem he₃E (by simp [h12_3.symm, h13_3.symm, h23_3.symm]) (fun z hz => hS7sub (Or.inr (Or.inr (Or.inr (Or.inr hz))))),
      cardN_triple he₁₂E he₁₃E he₂₃E h12_13 h12_23 h13_23]
  have hrem8 : cardN (M.E \ S7) = 1 := by
    have := cardN_sdiff_add hS7sub 𝒰             ; omega
  obtain ⟨e₁₂₃, he₁₂₃E, h123not⟩ := exists_mem_of_cardN_pos (M := M) (X := M.E \ S7) 𝒦               (by omega)
  have h123_0 : e₁₂₃ ≠ e₀ := fun h => h123not (Or.inl h)
  have h123_1 : e₁₂₃ ≠ e₁ := fun h => h123not (Or.inr (Or.inl h))
  have h123_2 : e₁₂₃ ≠ e₂ := fun h => h123not (Or.inr (Or.inr (Or.inl h)))
  have h123_3 : e₁₂₃ ≠ e₃ := fun h => h123not (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have h123_12 : e₁₂₃ ≠ e₁₂ := fun h => h123not (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have h123_13 : e₁₂₃ ≠ e₁₃ := fun h => h123not (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have h123_23 : e₁₂₃ ≠ e₂₃ := fun h => h123not (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  have hE_eq : M.E = {e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃} := by
    have hsub : ({e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃} : Set α) ⊆ M.E :=
      fun z hz => by rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hcard8 : cardN ({e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃} : Set α) = 8 := by
      have heq : ({e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃} : Set α) = insert e₁₂₃ S7 := by
        ext z; simp only [S7, 𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
      rw [heq, cardN_insert_of_notMem he₁₂₃E h123not hS7sub, hS7card]
    by_contra hne
    have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩) 𝒰             
    omega
  -- Helper to force a 4th hyperplane point by eliminating the other 4 points of `M.E`:
  have hcl_force : ∀ (a b c d : α), a ∈ M.E → b ∈ M.E → c ∈ M.E → d ∈ M.E →
      a ≠ b → a ≠ c → b ≠ c → d ∉ ({a, b, c} : Set α) →
      (∀ z ∈ M.E, z ≠ a → z ≠ b → z ≠ c → z ≠ d → z ∉ M.closure {a, b, c}) →
      M.closure {a, b, c} = {a, b, c, d} := by
    intro a b c d ha hb hc hd hab hac hbc hdnot hkill
    obtain ⟨w, hwE, hwnot, hclw⟩ := hex_fourth a b c ha hb hc hab hac hbc
    have hwd : w = d := by
      by_contra hne
      have hwa : w ≠ a := fun h => hwnot (Or.inl h)
      have hwb : w ≠ b := fun h => hwnot (Or.inr (Or.inl h))
      have hwc : w ≠ c := fun h => hwnot (Or.inr (Or.inr h))
      exact hkill w hwE hwa hwb hwc hne (by rw [hclw]; simp)
    rw [hclw, hwd]
  -- Helper: if `z ∈ cl{a, b, c}` and `u, v, w ∈ cl{a, b, c}` (3 distinct) then `cl{u, v, w} = cl{a, b, c}`!
  -- Now force the remaining 11 hyperplanes of `AG(3, 2)`!
  -- Convenience: given `hcl : M.closure {p, q, r} = {p, q, r, s}`, `z ∈ cl{a, b, c}` cannot hold if 3 elements of `{p, q, r, s}` lie in `{a, b, c, z}` and the 4th is not in `cl{a, b, c}`!
  have hcl_mem_contra : ∀ (p q r s a b c z : α),
      p ∈ M.E → q ∈ M.E → r ∈ M.E →
      p ≠ q → p ≠ r → q ≠ r →
      M.closure {p, q, r} = {p, q, r, s} →
      ∀ (u v w t : α), ({u, v, w, t} : Set α) = {p, q, r, s} →
      u ≠ v → u ≠ w → v ≠ w →
      u ∈ ({a, b, c, z} : Set α) → v ∈ ({a, b, c, z} : Set α) → w ∈ ({a, b, c, z} : Set α) →
      z ∈ M.closure {a, b, c} → t ∈ M.closure {a, b, c} := by
    intro p q r s a b c z hp hq hr hpq hpr hqr hcl u v w t hset huv huw hvw hu hv hw hzcl
    have hsub_pqr : ({u, v, w} : Set α) ⊆ M.closure {p, q, r} := by
      rw [hcl, ← hset]; intro x hx; rcases hx with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))
    have hsub_abc : ({u, v, w} : Set α) ⊆ M.closure {a, b, c} := fun x hx => by
      have hxE : x ∈ M.E := M.closure_subset_ground _ (hsub_pqr hx)
      have hx4 : x ∈ ({a, b, c, z} : Set α) := by rcases hx with rfl | rfl | rfl; exact hu; exact hv; exact hw
      rcases hx4 with rfl | rfl | rfl | rfl
      · exact mem_closure_of_mem M (Or.inl rfl) hxE
      · exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) hxE
      · exact mem_closure_of_mem M (Or.inr (Or.inr rfl)) hxE
      · exact hzcl
    have hpqr_sub : ({p, q, r} : Set α) ⊆ M.E := fun x hx => by rcases hx with rfl | rfl | rfl <;> assumption
    have huvw_sub : ({u, v, w} : Set α) ⊆ M.E := hsub_pqr.trans (M.closure_subset_ground _)
    have heq_cl := hcl_eq_of_sub3 {p, q, r} {u, v, w} hpqr_sub hsub_pqr
      (cardN_triple hp hq hr hpq hpr hqr)
      (cardN_triple (huvw_sub (Or.inl rfl)) (huvw_sub (Or.inr (Or.inl rfl))) (huvw_sub (Or.inr (Or.inr rfl))) huv huw hvw)
    have ht_in : t ∈ M.closure {u, v, w} := by
      rw [heq_cl, hcl, ← hset]; exact Or.inr (Or.inr (Or.inr rfl))
    have hcl_sub : M.closure {u, v, w} ⊆ M.closure {a, b, c} :=
      (M.closure_subset_closure hsub_abc).trans (M.closure_closure _).subset
    exact hcl_sub ht_in
  -- Hyperplane 4: `M.closure {e₁, e₂, e₃} = {e₁, e₂, e₃, e₁₂₃}`
  have hcl123 : M.closure {e₁, e₂, e₃} = {e₁, e₂, e₃, e₁₂₃} := by
    refine hcl_force e₁ e₂ e₃ e₁₂₃ he₁E he₂E he₃E he₁₂₃E h12 h13 h23
      (by simp [h123_1, h123_2, h123_3]) fun z hzE h1 h2 h3 h123 hzcl => ?_
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · exact hnot_in_cl e₁ e₂ e₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h13 h01.symm h23 h02.symm h03.symm hzcl
    · exact h1 rfl
    · exact h2 rfl
    · exact h3 rfl
    · exact hnot_in_cl e₁ e₂ e₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h13 h01.symm h23 h02.symm h03.symm
        (hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₂ e₃ e₁₂ he₀E he₁E he₂E h01 h02 h12 hcl012
          e₁ e₂ e₁₂ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h12_1.symm h12_2.symm
          (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl)
    · exact hnot_in_cl e₁ e₂ e₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h13 h01.symm h23 h02.symm h03.symm
        (hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₂ e₃ e₁₃ he₀E he₁E he₃E h01 h03 h13 hcl013
          e₁ e₃ e₁₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13 h13_1.symm h13_3.symm
          (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hzcl)
    · exact hnot_in_cl e₁ e₂ e₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h13 h01.symm h23 h02.symm h03.symm
        (hcl_mem_contra e₀ e₂ e₃ e₂₃ e₁ e₂ e₃ e₂₃ he₀E he₂E he₃E h02 h03 h23 hcl023
          e₂ e₃ e₂₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h23 h23_2.symm h23_3.symm
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hzcl)
    · exact h123 rfl
  -- Helper: `{e₀, e₁, e₂, e₃}` cannot be contained in any 3-element closure `M.closure {a, b, c}`!
  have hnot_B_sub : ∀ a b c : α, a ∈ M.E → b ∈ M.E → c ∈ M.E → a ≠ b → a ≠ c → b ≠ c →
      ¬ ({e₀, e₁, e₂, e₃} : Set α) ⊆ M.closure {a, b, c} := by
    intro a b c ha hb hc hab hac hbc hsub
    have hrk := rkN_mono M hsub
    rw [rkN_closure, (rkN_indep_iff M hBind.subset_ground).mp hBind] at hrk
    have hB4 : cardN ({e₀, e₁, e₂, e₃} : Set α) = 4 := by rw [← hBeq]; exact hBcard
    have h3 := rkN_le_cardN M (X := {a, b, c}) (fun z hz => by rcases hz with rfl | rfl | rfl <;> assumption)
    rw [cardN_triple ha hb hc hab hac hbc] at h3
    omega
  -- Hyperplane 5: `M.closure {e₀, e₁, e₂₃} = {e₀, e₁, e₂₃, e₁₂₃}`
  have hcl01_23 : M.closure {e₀, e₁, e₂₃} = {e₀, e₁, e₂₃, e₁₂₃} := by
    refine hcl_force e₀ e₁ e₂₃ e₁₂₃ he₀E he₁E he₂₃E he₁₂₃E h01 h23_0.symm h23_1.symm
      (by simp [h123_0, h123_1, h123_23]) fun z hzE h0 h1 h23' h123 hzcl => ?_
    have hBno := hnot_B_sub e₀ e₁ e₂₃ he₀E he₁E he₂₃E h01 h23_0.symm h23_1.symm
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · exact h0 rfl
    · exact h1 rfl
    · have h3in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₀ e₁ e₂₃ e₂ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₂ e₂₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h23_0.symm h23_2.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact hzcl; exact h3in
    · have h2in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₀ e₁ e₂₃ e₃ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₃ e₂₃ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h23_0.symm h23_3.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h2in; exact hzcl
    · have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₁ e₂₃ e₁₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h3in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₀ e₁ e₂₃ e₂ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₂ e₂₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h23_0.symm h23_2.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) h2in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h2in; exact h3in
    · have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₁ e₂₃ e₁₃ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h2in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₀ e₁ e₂₃ e₃ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₃ e₂₃ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h23_0.symm h23_3.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) h3in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h2in; exact h3in
    · exact h23' rfl
    · exact h123 rfl
  -- Hyperplane 6: `M.closure {e₀, e₂, e₁₃} = {e₀, e₂, e₁₃, e₁₂₃}`
  have hcl02_13 : M.closure {e₀, e₂, e₁₃} = {e₀, e₂, e₁₃, e₁₂₃} := by
    refine hcl_force e₀ e₂ e₁₃ e₁₂₃ he₀E he₂E he₁₃E he₁₂₃E h02 h13_0.symm h13_2.symm
      (by simp [h123_0, h123_2, h123_13]) fun z hzE h0 h2 h13' h123 hzcl => ?_
    have hBno := hnot_B_sub e₀ e₂ e₁₃ he₀E he₂E he₁₃E h02 h13_0.symm h13_2.symm
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · exact h0 rfl
    · have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₂ e₁₃ e₁ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact hzcl; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h3in
    · exact h2 rfl
    · have h1in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₂ e₁₃ e₃ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₃ e₁₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h13_0.symm h13_3.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact hzcl
    · have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₂ e₁₃ e₁₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₂ e₁₃ e₁ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) h1in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h3in
    · exact h13' rfl
    · have h3in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₀ e₂ e₁₃ e₂₃ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₂ e₂₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h23_0.symm h23_2.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h1in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₂ e₁₃ e₃ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₃ e₁₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h13_0.symm h13_3.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) h3in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h3in
    · exact h123 rfl
  -- Hyperplane 7: `M.closure {e₀, e₃, e₁₂} = {e₀, e₃, e₁₂, e₁₂₃}`
  have hcl03_12 : M.closure {e₀, e₃, e₁₂} = {e₀, e₃, e₁₂, e₁₂₃} := by
    refine hcl_force e₀ e₃ e₁₂ e₁₂₃ he₀E he₃E he₁₂E he₁₂₃E h03 h12_0.symm h12_3.symm
      (by simp [h123_0, h123_3, h123_12]) fun z hzE h0 h3 h12' h123 hzcl => ?_
    have hBno := hnot_B_sub e₀ e₃ e₁₂ he₀E he₃E he₁₂E h03 h12_0.symm h12_3.symm
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · exact h0 rfl
    · have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₃ e₁₂ e₁ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact hzcl; exact h2in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₃ e₁₂ e₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact hzcl; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · exact h3 rfl
    · exact h12' rfl
    · have h1in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₃ e₁₂ e₁₃ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₃ e₁₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h13_0.symm h13_3.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₃ e₁₂ e₁ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) h1in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact h2in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · have h2in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₀ e₃ e₁₂ e₂₃ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₃ e₂₃ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h23_0.symm h23_3.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₃ e₁₂ e₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) h2in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact h2in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · exact h123 rfl
  -- Hyperplane 8: `M.closure {e₁, e₂, e₁₃} = {e₁, e₂, e₁₃, e₂₃}`
  have hcl12_13 : M.closure {e₁, e₂, e₁₃} = {e₁, e₂, e₁₃, e₂₃} := by
    refine hcl_force e₁ e₂ e₁₃ e₂₃ he₁E he₂E he₁₃E he₂₃E h12 h13_1.symm h13_2.symm
      (by simp [h23_1, h23_2, h13_23.symm]) fun z hzE h1 h2 h13' h23' hzcl => ?_
    have hBno := hnot_B_sub e₁ e₂ e₁₃ he₁E he₂E he₁₃E h12 h13_1.symm h13_2.symm
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₂ e₁₃ e₀ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact hzcl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h3in
    · exact h1 rfl
    · exact h2 rfl
    · have h0in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₂ e₁₃ e₃ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₁ e₃ e₁₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13 h13_1.symm h13_3.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact hzcl
    · have h0in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₂ e₁₃ e₁₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₁ e₂ e₁₂ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h12_1.symm h12_2.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₂ e₁₃ e₀ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h3in
    · exact h13' rfl
    · exact h23' rfl
    · have h0in := hcl_mem_contra e₀ e₂ e₁₃ e₁₂₃ e₁ e₂ e₁₃ e₁₂₃ he₀E he₂E he₁₃E h02 h13_0.symm h13_2.symm hcl02_13
        e₂ e₁₃ e₁₂₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13_2.symm h123_2.symm h123_13.symm
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₂ e₁₃ e₀ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h3in
  -- Hyperplane 9: `M.closure {e₁, e₃, e₁₂} = {e₁, e₃, e₁₂, e₂₃}`
  have hcl13_12 : M.closure {e₁, e₃, e₁₂} = {e₁, e₃, e₁₂, e₂₃} := by
    refine hcl_force e₁ e₃ e₁₂ e₂₃ he₁E he₃E he₁₂E he₂₃E h13 h12_1.symm h12_3.symm
      (by simp [h23_1, h23_3, h12_23.symm]) fun z hzE h1 h3 h12' h23' hzcl => ?_
    have hBno := hnot_B_sub e₁ e₃ e₁₂ he₁E he₃E he₁₂E h13 h12_1.symm h12_3.symm
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₃ e₁₂ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact hzcl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h2in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · exact h1 rfl
    · have h0in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₃ e₁₂ e₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₁ e₂ e₁₂ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h12_1.symm h12_2.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact hzcl; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · exact h3 rfl
    · exact h12' rfl
    · have h0in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₃ e₁₂ e₁₃ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₁ e₃ e₁₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13 h13_1.symm h13_3.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₃ e₁₂ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h2in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · exact h23' rfl
    · have h0in := hcl_mem_contra e₀ e₃ e₁₂ e₁₂₃ e₁ e₃ e₁₂ e₁₂₃ he₀E he₃E he₁₂E h03 h12_0.symm h12_3.symm hcl03_12
        e₃ e₁₂ e₁₂₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12_3.symm h123_3.symm h123_12.symm
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₃ e₁₂ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h2in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
  -- Hyperplane 10: `M.closure {e₂, e₃, e₁₂} = {e₂, e₃, e₁₂, e₁₃}`
  have hcl23_12 : M.closure {e₂, e₃, e₁₂} = {e₂, e₃, e₁₂, e₁₃} := by
    refine hcl_force e₂ e₃ e₁₂ e₁₃ he₂E he₃E he₁₂E he₁₃E h23 h12_2.symm h12_3.symm
      (by simp [h13_2, h13_3, h12_13.symm]) fun z hzE h2 h3 h12' h13' hzcl => ?_
    have hBno := hnot_B_sub e₂ e₃ e₁₂ he₂E he₃E he₁₂E h23 h12_2.symm h12_3.symm
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₂ e₃ e₁₂ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact hzcl; exact h1in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · have h0in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₂ e₃ e₁₂ e₁ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₁ e₂ e₁₂ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h12_1.symm h12_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact hzcl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · exact h2 rfl
    · exact h3 rfl
    · exact h12' rfl
    · exact h13' rfl
    · have h0in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₂ e₃ e₁₂ e₂₃ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₂ e₃ e₂₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h23 h23_2.symm h23_3.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₂ e₃ e₁₂ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact h1in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · have h0in := hcl_mem_contra e₀ e₃ e₁₂ e₁₂₃ e₂ e₃ e₁₂ e₁₂₃ he₀E he₃E he₁₂E h03 h12_0.symm h12_3.symm hcl03_12
        e₃ e₁₂ e₁₂₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12_3.symm h123_3.symm h123_12.symm
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₂ e₃ e₁₂ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact h1in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
  -- Hyperplane 11: `M.closure {e₁, e₁₂, e₁₃} = {e₁, e₁₂, e₁₃, e₁₂₃}`
  have hcl1_12_13 : M.closure {e₁, e₁₂, e₁₃} = {e₁, e₁₂, e₁₃, e₁₂₃} := by
    refine hcl_force e₁ e₁₂ e₁₃ e₁₂₃ he₁E he₁₂E he₁₃E he₁₂₃E h12_1.symm h13_1.symm h12_13
      (by simp [h123_1, h123_12, h123_13]) fun z hzE h1 h12' h13' h123 hzcl => ?_
    have hBno := hnot_B_sub e₁ e₁₂ e₁₃ he₁E he₁₂E he₁₃E h12_1.symm h13_1.symm h12_13
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₁₂ e₁₃ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) hzcl
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₁₂ e₁₃ e₀ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact hzcl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h2in; exact h3in
    · exact h1 rfl
    · have h0in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₁₂ e₁₃ e₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₁ e₂ e₁₂ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h12_1.symm h12_2.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) hzcl
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₁₂ e₁₃ e₀ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact hzcl; exact h3in
    · have h0in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₁₂ e₁₃ e₃ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₁ e₃ e₁₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13 h13_1.symm h13_3.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₁₂ e₁₃ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h2in; exact hzcl
    · exact h12' rfl
    · exact h13' rfl
    · have h2in := hcl_mem_contra e₁ e₂ e₁₃ e₂₃ e₁ e₁₂ e₁₃ e₂₃ he₁E he₂E he₁₃E h12 h13_1.symm h13_2.symm hcl12_13
        e₁ e₁₃ e₂₃ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13_1.symm h23_1.symm h13_23
        (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h0in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₁₂ e₁₃ e₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₁ e₂ e₁₂ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h12_1.symm h12_2.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) h2in
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₁₂ e₁₃ e₀ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h2in; exact h3in
    · exact h123 rfl
  -- Hyperplane 12: `M.closure {e₂, e₁₂, e₂₃} = {e₂, e₁₂, e₂₃, e₁₂₃}`
  have hcl2_12_23 : M.closure {e₂, e₁₂, e₂₃} = {e₂, e₁₂, e₂₃, e₁₂₃} := by
    refine hcl_force e₂ e₁₂ e₂₃ e₁₂₃ he₂E he₁₂E he₂₃E he₁₂₃E h12_2.symm h23_2.symm h12_23
      (by simp [h123_2, h123_12, h123_23]) fun z hzE h2 h12' h23' h123 hzcl => ?_
    have hBno := hnot_B_sub e₂ e₁₂ e₂₃ he₂E he₁₂E he₂₃E h12_2.symm h23_2.symm h12_23
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₂ e₁₂ e₂₃ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) hzcl
      have h3in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₂ e₁₂ e₂₃ e₀ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₂ e₂₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h23_0.symm h23_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact hzcl; exact h1in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h3in
    · have h0in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₂ e₁₂ e₂₃ e₁ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₁ e₂ e₁₂ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h12_1.symm h12_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) hzcl
      have h3in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₂ e₁₂ e₂₃ e₀ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₂ e₂₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h23_0.symm h23_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact hzcl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h3in
    · exact h2 rfl
    · have h0in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₂ e₁₂ e₂₃ e₃ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₂ e₃ e₂₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h23 h23_2.symm h23_3.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₂ e₁₂ e₂₃ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact h1in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact hzcl
    · exact h12' rfl
    · have h1in := hcl_mem_contra e₁ e₂ e₁₃ e₂₃ e₂ e₁₂ e₂₃ e₁₃ he₁E he₂E he₁₃E h12 h13_1.symm h13_2.symm hcl12_13
        e₂ e₁₃ e₂₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13_2.symm h23_2.symm h13_23
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      have h0in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₂ e₁₂ e₂₃ e₁ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₁ e₂ e₁₂ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h12_1.symm h12_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) h1in
      have h3in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₂ e₁₂ e₂₃ e₀ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₂ e₂₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h23_0.symm h23_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact h1in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h3in
    · exact h23' rfl
    · exact h123 rfl
  -- Hyperplane 13: `M.closure {e₃, e₁₃, e₂₃} = {e₃, e₁₃, e₂₃, e₁₂₃}`
  have hcl3_13_23 : M.closure {e₃, e₁₃, e₂₃} = {e₃, e₁₃, e₂₃, e₁₂₃} := by
    refine hcl_force e₃ e₁₃ e₂₃ e₁₂₃ he₃E he₁₃E he₂₃E he₁₂₃E h13_3.symm h23_3.symm h13_23
      (by simp [h123_3, h123_13, h123_23]) fun z hzE h3 h13' h23' h123 hzcl => ?_
    have hBno := hnot_B_sub e₃ e₁₃ e₂₃ he₃E he₁₃E he₂₃E h13_3.symm h23_3.symm h13_23
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · have h1in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₃ e₁₃ e₂₃ e₀ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₃ e₁₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h13_0.symm h13_3.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) hzcl
      have h2in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₃ e₁₃ e₂₃ e₀ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₃ e₂₃ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h23_0.symm h23_3.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact hzcl; exact h1in; exact h2in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption)
    · have h0in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₃ e₁₃ e₂₃ e₁ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₁ e₃ e₁₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13 h13_1.symm h13_3.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) hzcl
      have h2in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₃ e₁₃ e₂₃ e₀ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₃ e₂₃ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h23_0.symm h23_3.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact hzcl; exact h2in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption)
    · have h0in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₃ e₁₃ e₂₃ e₂ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₂ e₃ e₂₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h23 h23_2.symm h23_3.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      have h1in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₃ e₁₃ e₂₃ e₀ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₃ e₁₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h13_0.symm h13_3.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact h1in; exact hzcl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption)
    · exact h3 rfl
    · have h1in := hcl_mem_contra e₁ e₃ e₁₂ e₂₃ e₃ e₁₃ e₂₃ e₁₂ he₁E he₃E he₁₂E h13 h12_1.symm h12_3.symm hcl13_12
        e₃ e₁₂ e₂₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12_3.symm h23_3.symm h12_23
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      have h0in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₃ e₁₃ e₂₃ e₁ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₁ e₃ e₁₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13 h13_1.symm h13_3.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) h1in
      have h2in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₃ e₁₃ e₂₃ e₀ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₃ e₂₃ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h23_0.symm h23_3.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact h1in; exact h2in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption)
    · exact h13' rfl
    · exact h23' rfl
    · exact h123 rfl
  -- Hyperplane 14: `M.closure {e₀, e₁₂, e₁₃} = {e₀, e₁₂, e₁₃, e₂₃}`
  have hcl0_12_13 : M.closure {e₀, e₁₂, e₁₃} = {e₀, e₁₂, e₁₃, e₂₃} := by
    refine hcl_force e₀ e₁₂ e₁₃ e₂₃ he₀E he₁₂E he₁₃E he₂₃E h12_0.symm h13_0.symm h12_13
      (by simp [h23_0, h12_23.symm, h13_23.symm]) fun z hzE h0 h12' h13' h23' hzcl => ?_
    have hBno := hnot_B_sub e₀ e₁₂ e₁₃ he₀E he₁₂E he₁₃E h12_0.symm h13_0.symm h12_13
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · exact h0 rfl
    · have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₁₂ e₁₃ e₁ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) hzcl
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₁₂ e₁₃ e₁ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact hzcl; exact h2in; exact h3in
    · have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₁₂ e₁₃ e₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) hzcl
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₁₂ e₁₃ e₁ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) h1in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact hzcl; exact h3in
    · have h1in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₁₂ e₁₃ e₃ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₃ e₁₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h13_0.symm h13_3.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₁₂ e₁₃ e₁ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) h1in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact h2in; exact hzcl
    · exact h12' rfl
    · exact h13' rfl
    · exact h23' rfl
    · have h1in := hcl_mem_contra e₁ e₁₂ e₁₃ e₁₂₃ e₀ e₁₂ e₁₃ e₁₂₃ he₁E he₁₂E he₁₃E h12_1.symm h13_1.symm h12_13 hcl1_12_13
        e₁₂ e₁₃ e₁₂₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12_13 h123_12.symm h123_13.symm
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₁₂ e₁₃ e₁ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) h1in
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₁₂ e₁₃ e₁ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) h1in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact h2in; exact h3in
  exact ⟨⟨e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃, he₀E, he₁E, he₂E, he₃E, he₁₂E, he₁₃E, he₂₃E, he₁₂₃E,
    h01, h02, h03, h12, h13, h23, h12_0, h12_1, h12_2, h12_3, h13_0, h13_1, h13_2, h13_3,
    h23_0, h23_1, h23_2, h23_3, h12_13, h12_23, h13_23, h123_0, h123_1, h123_2, h123_3,
    h123_12, h123_13, h123_23, hE_eq, hind3, hcl3_card4, hcl_eq_of_sub3,
    hcl012, hcl013, hcl023, hcl123, hcl01_23, hcl02_13, hcl03_12, hcl12_13,
    hcl13_12, hcl23_12, hcl1_12_13, hcl2_12_23, hcl3_13_23, hcl0_12_13⟩⟩

private lemma isoAG32_of_frame {α : Type} (M : Matroid α) [M.Finite]
    (hrk4 : rkN M M.E = 4) (F : AG32Frame M) :
    IsoAG32 M := by
  classical
  rcases F with ⟨e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃, he₀E, he₁E, he₂E, he₃E, he₁₂E, he₁₃E, he₂₃E, he₁₂₃E,
    h01, h02, h03, h12, h13, h23, h12_0, h12_1, h12_2, h12_3, h13_0, h13_1, h13_2, h13_3,
    h23_0, h23_1, h23_2, h23_3, h12_13, h12_23, h13_23, h123_0, h123_1, h123_2, h123_3,
    h123_12, h123_13, h123_23, hE_eq, hind3, hcl3_card4, hcl_eq_of_sub3,
    hcl012, hcl013, hcl023, hcl123, hcl01_23, hcl02_13, hcl03_12, hcl12_13,
    hcl13_12, hcl23_12, hcl1_12_13, hcl2_12_23, hcl3_13_23, hcl0_12_13⟩
  -- Define the explicit bijection `f : α → (Fin 3 → ZMod 2)`!
  let v₀ : Fin 3 → ZMod 2 := ![0, 0, 0]
  let v₁ : Fin 3 → ZMod 2 := ![1, 0, 0]
  let v₂ : Fin 3 → ZMod 2 := ![0, 1, 0]
  let v₃ : Fin 3 → ZMod 2 := ![0, 0, 1]
  let v₁₂ : Fin 3 → ZMod 2 := ![1, 1, 0]
  let v₁₃ : Fin 3 → ZMod 2 := ![1, 0, 1]
  let v₂₃ : Fin 3 → ZMod 2 := ![0, 1, 1]
  let v₁₂₃ : Fin 3 → ZMod 2 := ![1, 1, 1]
  let f : α → (Fin 3 → ZMod 2) := fun x =>
    if x = e₀ then v₀
    else if x = e₁ then v₁
    else if x = e₂ then v₂
    else if x = e₃ then v₃
    else if x = e₁₂ then v₁₂
    else if x = e₁₃ then v₁₃
    else if x = e₂₃ then v₂₃
    else v₁₂₃
  have hf0 : f e₀ = v₀ := by simp [f]
  have hf1 : f e₁ = v₁ := by simp [f, h01.symm]
  have hf2 : f e₂ = v₂ := by simp [f, h02.symm, h12.symm]
  have hf3 : f e₃ = v₃ := by simp [f, h03.symm, h13.symm, h23.symm]
  have hf12 : f e₁₂ = v₁₂ := by simp [f, h12_0, h12_1, h12_2, h12_3]
  have hf13 : f e₁₃ = v₁₃ := by simp [f, h13_0, h13_1, h13_2, h13_3, h12_13.symm]
  have hf23 : f e₂₃ = v₂₃ := by simp [f, h23_0, h23_1, h23_2, h23_3, h12_23.symm, h13_23.symm]
  have hf123 : f e₁₂₃ = v₁₂₃ := by simp [f, h123_0, h123_1, h123_2, h123_3, h123_12, h123_13, h123_23]
  -- Inverse map `g : (Fin 3 → ZMod 2) → α`
  let g : (Fin 3 → ZMod 2) → α := fun v =>
    if v = v₀ then e₀
    else if v = v₁ then e₁
    else if v = v₂ then e₂
    else if v = v₃ then e₃
    else if v = v₁₂ then e₁₂
    else if v = v₁₃ then e₁₃
    else if v = v₂₃ then e₂₃
    else e₁₂₃
  have hg_left : ∀ x ∈ M.E, g (f x) = x := by
    intro x hx
    rw [hE_eq] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hf0]; simp [g, v₀]
    · rw [hf1]; simp [g, v₀, v₁]
    · rw [hf2]; simp [g, v₀, v₁, v₂]
    · rw [hf3]; simp [g, v₀, v₁, v₂, v₃]
    · rw [hf12]; simp [g, v₀, v₁, v₂, v₃, v₁₂]
    · rw [hf13]; simp [g, v₀, v₁, v₂, v₃, v₁₂, v₁₃]
    · rw [hf23]; simp [g, v₀, v₁, v₂, v₃, v₁₂, v₁₃, v₂₃]
    · rw [hf123]; simp [g, v₀, v₁, v₂, v₃, v₁₂, v₁₃, v₂₃, v₁₂₃]
  have hg_mem : ∀ v : Fin 3 → ZMod 2, g v ∈ M.E := fun v => by
    dsimp only [g]
    split_ifs <;> assumption
  have hg_right : ∀ v : Fin 3 → ZMod 2, f (g v) = v := by
    intro v
    rcases zmod2_vec_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [g, v₀, hf0]
    · simp [g, v₀, v₁, hf1]
    · simp [g, v₀, v₁, v₂, hf2]
    · simp [g, v₀, v₁, v₂, v₃, hf3]
    · simp [g, v₀, v₁, v₂, v₃, v₁₂, hf12]
    · simp [g, v₀, v₁, v₂, v₃, v₁₂, v₁₃, hf13]
    · simp [g, v₀, v₁, v₂, v₃, v₁₂, v₁₃, v₂₃, hf23]
    · simp [g, v₀, v₁, v₂, v₃, v₁₂, v₁₃, v₂₃, v₁₂₃, hf123]
  have hbij : Set.BijOn f M.E Set.univ := by
    refine ⟨fun _ _ => trivial, fun x hx y hy hxy => ?_, fun v _ => ⟨g v, hg_mem v, hg_right v⟩⟩
    rw [← hg_left x hx, ← hg_left y hy, hxy]
  -- Now prove the closure-sum law: for EVERY 4-subset `I ⊆ M.E`, `M.Indep I ↔ ∑ x ∈ f(I), x ≠ 0`!
  -- First prove: for EVERY 3 distinct elements `a, b, c ∈ M.E`, `M.closure {a, b, c} = {a, b, c, g (f a + f b + f c)}`!
  have hcl_sum_eq : ∀ a b c : α, a ∈ M.E → b ∈ M.E → c ∈ M.E → a ≠ b → a ≠ c → b ≠ c →
      g (f a + f b + f c) ∈ M.closure {a, b, c} := by
    -- Every unordered 3-subset of `(ZMod 2)^3` belongs to one of the 14 affine planes whose 4th point matches!
    have h14 : ∀ u v w : Fin 3 → ZMod 2, u ≠ v → u ≠ w → v ≠ w →
        ∃ (p q r s : α), p ∈ M.E ∧ q ∈ M.E ∧ r ∈ M.E ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
          M.closure {p, q, r} = {p, q, r, s} ∧
          ({g u, g v, g w, g (u + v + w)} : Set α) = {p, q, r, s} := by
      -- List the 14 planes as subsets of `(Fin 3 → ZMod 2)`!
      have hall := zmod2_three_in_14_planes
      have himg : ∀ {A B : Finset (Fin 3 → ZMod 2)}, A = B →
          (g '' (A : Set (Fin 3 → ZMod 2))) = (g '' (B : Set (Fin 3 → ZMod 2))) := fun h => by rw [h]
      have hg0 : g ![0, 0, 0] = e₀ := by change g v₀ = e₀; rw [← hf0, hg_left e₀ he₀E]
      have hg1 : g ![1, 0, 0] = e₁ := by change g v₁ = e₁; rw [← hf1, hg_left e₁ he₁E]
      have hg2 : g ![0, 1, 0] = e₂ := by change g v₂ = e₂; rw [← hf2, hg_left e₂ he₂E]
      have hg3 : g ![0, 0, 1] = e₃ := by change g v₃ = e₃; rw [← hf3, hg_left e₃ he₃E]
      have hg12 : g ![1, 1, 0] = e₁₂ := by change g v₁₂ = e₁₂; rw [← hf12, hg_left e₁₂ he₁₂E]
      have hg13 : g ![1, 0, 1] = e₁₃ := by change g v₁₃ = e₁₃; rw [← hf13, hg_left e₁₃ he₁₃E]
      have hg23 : g ![0, 1, 1] = e₂₃ := by change g v₂₃ = e₂₃; rw [← hf23, hg_left e₂₃ he₂₃E]
      have hg123 : g ![1, 1, 1] = e₁₂₃ := by change g v₁₂₃ = e₁₂₃; rw [← hf123, hg_left e₁₂₃ he₁₂₃E]
      intro u v w huv huw hvw
      have hset_eq : ∀ (x₁ x₂ x₃ x₄ : Fin 3 → ZMod 2),
          ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {x₁, x₂, x₃, x₄} →
          ({g u, g v, g w, g (u + v + w)} : Set α) = {g x₁, g x₂, g x₃, g x₄} := fun x₁ x₂ x₃ x₄ h => by
        have := himg h
        simpa [𝓬                , 𝓫                   , Set.image_insert_eq, Set.image_singleton] using this
      rcases hall u v w huv huw hvw with h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact ⟨e₀, e₁, e₂, e₁₂, he₀E, he₁E, he₂E, h01, h02, h12, hcl012, by simpa [hg0, hg1, hg2, hg12] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₀, e₁, e₃, e₁₃, he₀E, he₁E, he₃E, h01, h03, h13, hcl013, by simpa [hg0, hg1, hg3, hg13] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₀, e₂, e₃, e₂₃, he₀E, he₂E, he₃E, h02, h03, h23, hcl023, by simpa [hg0, hg2, hg3, hg23] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₁, e₂, e₃, e₁₂₃, he₁E, he₂E, he₃E, h12, h13, h23, hcl123, by simpa [hg1, hg2, hg3, hg123] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₀, e₁, e₂₃, e₁₂₃, he₀E, he₁E, he₂₃E, h01, h23_0.symm, h23_1.symm, hcl01_23, by simpa [hg0, hg1, hg23, hg123] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₀, e₂, e₁₃, e₁₂₃, he₀E, he₂E, he₁₃E, h02, h13_0.symm, h13_2.symm, hcl02_13, by simpa [hg0, hg2, hg13, hg123] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₀, e₃, e₁₂, e₁₂₃, he₀E, he₃E, he₁₂E, h03, h12_0.symm, h12_3.symm, hcl03_12, by simpa [hg0, hg3, hg12, hg123] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₁, e₂, e₁₃, e₂₃, he₁E, he₂E, he₁₃E, h12, h13_1.symm, h13_2.symm, hcl12_13, by simpa [hg1, hg2, hg13, hg23] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₁, e₃, e₁₂, e₂₃, he₁E, he₃E, he₁₂E, h13, h12_1.symm, h12_3.symm, hcl13_12, by simpa [hg1, hg3, hg12, hg23] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₂, e₃, e₁₂, e₁₃, he₂E, he₃E, he₁₂E, h23, h12_2.symm, h12_3.symm, hcl23_12, by simpa [hg2, hg3, hg12, hg13] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₁, e₁₂, e₁₃, e₁₂₃, he₁E, he₁₂E, he₁₃E, h12_1.symm, h13_1.symm, h12_13, hcl1_12_13, by simpa [hg1, hg12, hg13, hg123] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₂, e₁₂, e₂₃, e₁₂₃, he₂E, he₁₂E, he₂₃E, h12_2.symm, h23_2.symm, h12_23, hcl2_12_23, by simpa [hg2, hg12, hg23, hg123] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₃, e₁₃, e₂₃, e₁₂₃, he₃E, he₁₃E, he₂₃E, h13_3.symm, h23_3.symm, h13_23, hcl3_13_23, by simpa [hg3, hg13, hg23, hg123] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₀, e₁₂, e₁₃, e₂₃, he₀E, he₁₂E, he₁₃E, h12_0.symm, h13_0.symm, h12_13, hcl0_12_13, by simpa [hg0, hg12, hg13, hg23] using hset_eq _ _ _ _ h⟩
    intro a b c ha hb hc hab hac hbc
    have hfab : f a ≠ f b := fun h => hab (hbij.injOn ha hb h)
    have hfac : f a ≠ f c := fun h => hac (hbij.injOn ha hc h)
    have hfbc : f b ≠ f c := fun h => hbc (hbij.injOn hb hc h)
    obtain ⟨p, q, r, s, hp, hq, hr, hpq, hpr, hqr, hcl, hset⟩ := h14 (f a) (f b) (f c) hfab hfac hfbc
    rw [hg_left a ha, hg_left b hb, hg_left c hc] at hset
    have hsub3 : ({a, b, c} : Set α) ⊆ M.closure {p, q, r} := by
      rw [hcl, ← hset]; intro x hx; rcases hx with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))
    have heq_cl := hcl_eq_of_sub3 {p, q, r} {a, b, c}
      (fun x hx => by rcases hx with rfl | rfl | rfl <;> assumption) hsub3
      (cardN_triple hp hq hr hpq hpr hqr) (cardN_triple ha hb hc hab hac hbc)
    rw [heq_cl, hcl, ← hset]
    exact Or.inr (Or.inr (Or.inr rfl))
  -- Assemble `IsoAG32 M`!
  refine ⟨f, hbij, ?_⟩
  intro I hI
  have hIfin : I.Finite := M.ground_finite.subset hI
  let Ifin : Finset α := hIfin.toFinset
  let S : Finset (Fin 3 → ZMod 2) := Ifin.image f
  have hI_eq_fin : (Ifin : Set α) = I := hIfin.coe_toFinset
  have hScard : S.card = cardN I := by
    have hinj : Set.InjOn f (Ifin : Set α) := hbij.injOn.mono (by rw [hI_eq_fin]; exact hI)
    rw [𝓰                          hinj]
    have h1 : (Ifin.card : ℕ∞) = (cardN I : ℕ∞) := by
      rw [coe_cardN hI, ← hI_eq_fin, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast h1
  -- Bridge `AffineIndependent (ZMod 2) (fun x : I => f x)` to `AffineIndependent (ZMod 2) (fun x : S => x.1)`!
  have haff_equiv : AffineIndependent (ZMod 2) (fun x : I => f x) ↔
      AffineIndependent (ZMod 2) (fun x : S => (x : Fin 3 → ZMod 2)) := by
    let e : I ≃ S :=
      { toFun := fun x => ⟨f x.1, 𝒵.mpr                ⟨x.1, hIfin.mem_toFinset.mpr x.2, rfl⟩⟩
        invFun := fun y => ⟨g y.1, by
          obtain ⟨x, hx, hfx⟩ := 𝒵.mp                y.2
          have hxI : x ∈ I := hIfin.mem_toFinset.mp hx
          rw [← hfx, hg_left x (hI hxI)]; exact hxI⟩
        left_inv := fun x => Subtype.ext (hg_left x.1 (hI x.2))
        right_inv := fun y => Subtype.ext (hg_right y.1) }
    have hcomp : (fun x : I => f x) = (fun x : S => (x : Fin 3 → ZMod 2)) ∘ e := rfl
    rw [hcomp]
    exact affineIndependent_equiv e
  rw [haff_equiv, affineIndependent_zmod2_iff, hScard]
  by_cases hle3 : cardN I ≤ 3
  · exact ⟨fun _ => Or.inl hle3, fun _ => hind3 I hI hle3⟩
  · by_cases h4eq : cardN I = 4
    · -- Extract the 4 distinct elements `a, b, c, d` of `I`!
      obtain ⟨a, b, haI, hbI, hab⟩ := exists_two_mem_sdiff hI (by omega : 2 ≤ cardN I)
      have hrem2 : cardN (I \ {a, b}) = 2 := by
        have hsub : ({a, b} : Set α) ⊆ I := fun z hz => by rcases hz with rfl | rfl; exact haI; exact hbI
        have h1 := cardN_sdiff_add hsub hI
        rw [cardN_pair (hI haI) (hI hbI) hab, h4eq] at h1; omega
      obtain ⟨c, d, ⟨hcI, hcnot⟩, ⟨hdI, hdnot⟩, hcd⟩ :=
        exists_two_mem_sdiff (X := I \ {a, b}) (𝒦.trans               hI) (by omega)
      have hac : a ≠ c := fun h => hcnot (Or.inl h.symm)
      have hbc : b ≠ c := fun h => hcnot (Or.inr h.symm)
      have had : a ≠ d := fun h => hdnot (Or.inl h.symm)
      have hbd : b ≠ d := fun h => hdnot (Or.inr h.symm)
      have hIeq4 : I = {a, b, c, d} := by
        have hsub : ({a, b, c, d} : Set α) ⊆ I := fun z hz => by rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hcard4 : cardN ({a, b, c, d} : Set α) = 4 := by
          rw [cardN_insert_of_notMem (hI haI) (by simp [hab, hac, had])
            (𝒢                 (hI hbI) (𝒢                 (hI hcI) (𝒥.mpr                        (hI hdI)))),
            cardN_triple (hI hbI) (hI hcI) (hI hdI) hbc hbd hcd]
        by_contra hne
        have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩) hI
        omega
      have hSeq4 : S = {f a, f b, f c, f d} := by
        ext v
        simp only [S, 𝒵               , 𝓏                , 𝓌                   ]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hxI : x ∈ I := hIfin.mem_toFinset.mp hx
          rw [hIeq4] at hxI
          rcases hxI with rfl | rfl | rfl | rfl <;> simp
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨a, hIfin.mem_toFinset.mpr haI, rfl⟩
          · exact ⟨b, hIfin.mem_toFinset.mpr hbI, rfl⟩
          · exact ⟨c, hIfin.mem_toFinset.mpr hcI, rfl⟩
          · exact ⟨d, hIfin.mem_toFinset.mpr hdI, rfl⟩
      have hfab : f a ≠ f b := fun h => hab (hbij.injOn (hI haI) (hI hbI) h)
      have hfac : f a ≠ f c := fun h => hac (hbij.injOn (hI haI) (hI hcI) h)
      have hfad : f a ≠ f d := fun h => had (hbij.injOn (hI haI) (hI hdI) h)
      have hfbc : f b ≠ f c := fun h => hbc (hbij.injOn (hI hbI) (hI hcI) h)
      have hfbd : f b ≠ f d := fun h => hbd (hbij.injOn (hI hbI) (hI hdI) h)
      have hfcd : f c ≠ f d := fun h => hcd (hbij.injOn (hI hcI) (hI hdI) h)
      have hSsum : ∑ x ∈ S, x = f a + f b + f c + f d := by
        rw [hSeq4, 𝒽                 (by simp [hfab, hfac, hfad]),
          𝒽                 (by simp [hfbc, hfbd]),
          𝒽                 (by simp [hfcd]), 𝓠                   ]
        abel
      have hchar2 : ∀ v : Fin 3 → ZMod 2, v + v = 0 := fun v => by
        ext i; simp only [Pi.add_apply, Pi.zero_apply]
        have h01 : v i = 0 ∨ v i = 1 := by generalize v i = c; fin_cases c; exact Or.inl rfl; exact Or.inr rfl
        rcases h01 with h | h <;> rw [h] <;> rfl
      have hcancel : ∀ u v : Fin 3 → ZMod 2, u + v = 0 → u = v := fun u v h => by
        calc u = u + (u + v) := by rw [h, add_zero]
          _ = (u + u) + v := (add_assoc _ _ _).symm
          _ = v := by rw [hchar2 u, zero_add]
      have hsum_zero_iff : f a + f b + f c + f d = 0 ↔ d = g (f a + f b + f c) := by
        constructor
        · intro h0
          have hfd : f d = f a + f b + f c := (hcancel (f a + f b + f c) (f d) h0).symm
          rw [← hfd, hg_left d (hI hdI)]
        · intro hd_eq
          rw [hd_eq, hg_right, hchar2]
      have hcl_abc : M.closure {a, b, c} = {a, b, c, g (f a + f b + f c)} := by
        have hmem := hcl_sum_eq a b c (hI haI) (hI hbI) (hI hcI) hab hac hbc
        have hgnot : g (f a + f b + f c) ∉ ({a, b, c} : Set α) := by
          rintro (h | h | h)
          · have h1 := congrArg f h; rw [hg_right] at h1
            have hbc0 : f b + f c = 0 := by
              calc f b + f c = (f a + f a) + (f b + f c) := by rw [hchar2, zero_add]
                _ = f a + (f a + f b + f c) := by abel
                _ = f a + f a := by rw [h1]
                _ = 0 := hchar2 (f a)
            exact hfbc (hcancel (f b) (f c) hbc0)
          · have h1 := congrArg f h; rw [hg_right] at h1
            have hac0 : f a + f c = 0 := by
              calc f a + f c = (f b + f b) + (f a + f c) := by rw [hchar2, zero_add]
                _ = f b + (f a + f b + f c) := by abel
                _ = f b + f b := by rw [h1]
                _ = 0 := hchar2 (f b)
            exact hfac (hcancel (f a) (f c) hac0)
          · have h1 := congrArg f h; rw [hg_right] at h1
            have hab0 : f a + f b = 0 := by
              calc f a + f b = (f c + f c) + (f a + f b) := by rw [hchar2, zero_add]
                _ = f c + (f a + f b + f c) := by abel
                _ = f c + f c := by rw [h1]
                _ = 0 := hchar2 (f c)
            exact hfab (hcancel (f a) (f b) hab0)
        have h4sub : ({a, b, c, g (f a + f b + f c)} : Set α) ⊆ M.closure {a, b, c} := fun z hz => by
          rcases hz with rfl | rfl | rfl | rfl
          · exact mem_closure_of_mem M (Or.inl rfl) (hI haI)
          · exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (hI hbI)
          · exact mem_closure_of_mem M (Or.inr (Or.inr rfl)) (hI hcI)
          · exact hmem
        have h4c : cardN ({a, b, c, g (f a + f b + f c)} : Set α) = 4 := by
          have heq : ({a, b, c, g (f a + f b + f c)} : Set α) = insert (g (f a + f b + f c)) {a, b, c} := by
            ext z; simp only [𝒞                 , 𝒜                    ]
            constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])
          rw [heq, cardN_insert_of_notMem (hg_mem _) hgnot
            (fun z hz => by rcases hz with rfl | rfl | rfl; exact hI haI; exact hI hbI; exact hI hcI),
            cardN_triple (hI haI) (hI hbI) (hI hcI) hab hac hbc]
        have hcl4 := hcl3_card4 {a, b, c}
          (fun z hz => by rcases hz with rfl | rfl | rfl; exact hI haI; exact hI hbI; exact hI hcI)
          (cardN_triple (hI haI) (hI hbI) (hI hcI) hab hac hbc)
        by_contra hne
        have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨h4sub, Ne.symm hne⟩) (M.closure_subset_ground _)
        omega
      have hind_iff_notcl : M.Indep I ↔ d ∉ M.closure {a, b, c} := by
        have hIins : I = insert d {a, b, c} := by
          rw [hIeq4]; ext z; simp only [𝒞                 , 𝒜                    ]
          constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])
        have habc_sub : ({a, b, c} : Set α) ⊆ M.E := fun z hz => by
          rcases hz with rfl | rfl | rfl; exact hI haI; exact hI hbI; exact hI hcI
        have habc_rk : rkN M ({a, b, c} : Set α) = 3 := by
          rw [(rkN_indep_iff M habc_sub).mp (hind3 _ habc_sub (by rw [cardN_triple (hI haI) (hI hbI) (hI hcI) hab hac hbc])),
            cardN_triple (hI haI) (hI hbI) (hI hcI) hab hac hbc]
        rw [rkN_indep_iff M hI, h4eq, hIins]
        constructor
        · intro hrk hdcl
          have := (mem_closure_iff_rkN_insert M (hI hdI)).mp hdcl
          omega
        · intro hdnot
          rw [rkN_insert_of_notMem_closure M (hI hdI) hdnot, habc_rk]
      rw [hind_iff_notcl, hcl_abc, hSsum]
      simp only [h4eq, show ¬ (4 ≤ 3) by omega, false_or, true_and, ne_eq, hsum_zero_iff]
      simp [had.symm, hbd.symm, hcd.symm]
    · -- `cardN I ≥ 5`: neither side holds (`rkN M M.E = 4` so `I` is dependent, and `cardN I > 4`)!
      have hge5 : 5 ≤ cardN I := by omega
      constructor
      · intro hind
        have h1 := (rkN_indep_iff M hI).mp hind
        have h2 := rkN_le_rankN M I
        omega
      · rintro (h | ⟨h, _⟩) <;> omega

private lemma isoAG32_of_eight_no_three_circuits {α : Type} (M : Matroid α) [M.Finite]
    (h8 : cardN M.E = 8) (hrk4 : rkN M M.E = 4)
    (h3c : ThreeConnected M) (h3cd : ThreeConnected M✶)
    (hc4 : circumference M = 4) (hcd4 : circumference M✶ = 4)
    (hno3 : ∀ T : Set α, M.IsCircuit T → cardN T ≠ 3)
    (hno3d : ∀ T : Set α, M✶.IsCircuit T → cardN T ≠ 3) :
    IsoAG32 M := by
  obtain ⟨F⟩ := exists_ag32_frame M h8 hrk4 h3c h3cd hc4 hcd4 hno3 hno3d
  exact isoAG32_of_frame M hrk4 F

end MatroidCircEq

open OMA.S_opg_equality_in_a_matroidal_circumference_bound in
theorem OMA.solution : OMA.R_opg_equality_in_a_matroidal_circumference_bound_R1.H1 := by
  intro α M hfin h6 hle9 hne7 h3c h3cd hc_ge3 hcd_ge3 heq
  haveI : M.Finite := hfin
  have hfinE : M.E.encard ≠ ⊤ := M.ground_finite.encard_lt_top.ne
  have hc_le : circumference M ≤ M.E.encard :=
    iSup₂_le (fun _ hC => 𝓀                    hC.subset_ground)
  have hcd_le : circumference M✶ ≤ M.E.encard := by
    rw [← Matroid.dual_ground (M := M)]
    exact iSup₂_le (fun _ hC => 𝓀                    hC.subset_ground)
  have hfinC : circumference M ≠ ⊤ := (hc_le.trans_lt M.ground_finite.encard_lt_top).ne
  have hfinCd : circumference M✶ ≠ ⊤ := (hcd_le.trans_lt M.ground_finite.encard_lt_top).ne
  lift M.E.encard to ℕ using hfinE with nE hnE
  lift circumference M to ℕ using hfinC with c₁ hc₁
  lift circumference M✶ to ℕ using hfinCd with c₂ hc₂
  norm_cast at h6 hle9 hne7 hc_ge3 hcd_ge3 hc_le hcd_le heq
  have hcardE : MatroidCircEq.cardN M.E = nE := by
    simp [MatroidCircEq.cardN, ← hnE]
  have h4 : 4 ≤ MatroidCircEq.cardN M.E := by omega
  have h4d : 4 ≤ MatroidCircEq.cardN M✶.E := by simpa [Matroid.dual_ground] using h4
  -- Case split on `nE ∈ {6, 8, 9}`
  have hn_cases : nE = 6 ∨ nE = 8 ∨ nE = 9 := by omega
  rcases hn_cases with rfl | rfl | rfl
  · -- `nE = 6`: `c₁ * c₂ = 12` forces `(c₁, c₂) = (3, 4)` or `(4, 3)`, both killed by `dual_circ_ge_pred_of_circ_three`!
    have hcases : (c₁ = 3 ∧ c₂ = 4) ∨ (c₁ = 4 ∧ c₂ = 3) := by
      interval_cases c₁ <;> interval_cases c₂ <;> omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hge := MatroidCircEq.dual_circ_ge_pred_of_circ_three M h4 h3c hc₁.symm (cd := 4) hc₂.symm
      omega
    · have hge := MatroidCircEq.dual_circ_ge_pred_of_circ_three M✶ h4d h3cd hc₂.symm (cd := 4)
        (by rw [Matroid.dual_dual]; exact hc₁.symm)
      rw [Matroid.dual_ground] at hge
      omega
  · -- `nE = 8`: `c₁ * c₂ = 16` with `3 ≤ c₁, c₂ ≤ 8` forces `c₁ = 4 ∧ c₂ = 4`!
    have hc44 : c₁ = 4 ∧ c₂ = 4 := by
      interval_cases c₁ <;> interval_cases c₂ <;> omega
    rcases hc44 with ⟨rfl, rfl⟩
    have ⟨hrk4, hrkd4⟩ := MatroidCircEq.rank_eq_four_of_eight M hcardE h3c h3cd hc₁.symm hc₂.symm
    have hno3 := MatroidCircEq.no_three_circuit_of_eight M hcardE hrk4 h3c h3cd hc₁.symm hc₂.symm
    have hno3d := MatroidCircEq.no_three_circuit_of_eight M✶
      (by simpa [Matroid.dual_ground] using hcardE)
      (by simpa [Matroid.dual_ground] using hrkd4) h3cd (by simpa [Matroid.dual_dual] using h3c)
      hc₂.symm (by rw [Matroid.dual_dual]; exact hc₁.symm)
    exact MatroidCircEq.isoAG32_of_eight_no_three_circuits M hcardE hrk4 h3c h3cd hc₁.symm hc₂.symm
      hno3 hno3d
  · -- `nE = 9`: `c₁ * c₂ = 18` with `3 ≤ c₁, c₂ ≤ 9` forces `(3, 6)` or `(6, 3)`, both killed by `dual_circ_ge_pred_of_circ_three`!
    have hcases : (c₁ = 3 ∧ c₂ = 6) ∨ (c₁ = 6 ∧ c₂ = 3) := by
      interval_cases c₁ <;> interval_cases c₂ <;> omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hge := MatroidCircEq.dual_circ_ge_pred_of_circ_three M h4 h3c hc₁.symm (cd := 6) hc₂.symm
      omega
    · have hge := MatroidCircEq.dual_circ_ge_pred_of_circ_three M✶ h4d h3cd hc₂.symm (cd := 6)
        (by rw [Matroid.dual_dual]; exact hc₁.symm)
      rw [Matroid.dual_ground] at hge
      omega
