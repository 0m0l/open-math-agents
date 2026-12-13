/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @mushfique-dgist (upstream commit cd4c809fe9c66a6cbba4001237dd1f87302d926e).
Proof from @bufoproover (PR #226799, commit 4c9b1b201496237c8ae07e54b1cfd899a20ffa60).
Source: https://github.com/bufoproover/open-math-agents/blob/4c9b1b201496237c8ae07e54b1cfd899a20ffa60/proofs/arxiv-2104.08257.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2104_08257

open Matroid OMA.S_arxiv_2104_08257

namespace WalshRefute

abbrev G := Fin 18
def p (x : G) : Fin 6 := if x.val < 1 then 0 else if x.val < 2 then 1 else if x.val < 5 then 2 else if x.val < 8 then 3 else if x.val < 13 then 4 else 5
def b (i : Fin 6) : Fin 3 := ⟨i.val / 2, by omega⟩
def q (x : G) : Fin 3 := b (p x)
def s (i : Fin 6) : G := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else if i = 3 then 5 else if i = 4 then 8 else 13

lemma ps (i : Fin 6) : p (s i) = i := by fin_cases i <;> decide

def bad₁ : Finset (Fin 6) := {0,1,2,3}
def bad₂ : Finset (Fin 6) := {2,3,4,5}
def ki (I : Finset (Fin 6)) : Prop := I.card ≤ 4 ∧ I ≠ bad₁ ∧ I ≠ bad₂
instance (I : Finset (Fin 6)) : Decidable (ki I) := by unfold ki; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma kiSub : ∀ I J : Finset (Fin 6), ki J → I ⊆ J → ki I := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma kiAug : ∀ I J : Finset (Fin 6), ki I → ki J → I.card < J.card → ∃ e ∈ J, e ∉ I ∧ ki (insert e I) := by decide

noncomputable def K0 : Matroid (Fin 6) := (IndepMatroid.ofFinset Set.univ ki (by decide) (fun {I J} => kiSub I J) (fun {I J} => kiAug I J) (by simp)).matroid

def mi (I : Finset (Fin 3)) : Prop := I.card ≤ 2
instance (I : Finset (Fin 3)) : Decidable (mi I) := by unfold mi; infer_instance

lemma miSub : ∀ I J : Finset (Fin 3), mi J → I ⊆ J → mi I := by decide
lemma miAug : ∀ I J : Finset (Fin 3), mi I → mi J → I.card < J.card → ∃ e ∈ J, e ∉ I ∧ mi (insert e I) := by decide

noncomputable def M0 : Matroid (Fin 3) := (IndepMatroid.ofFinset Set.univ mi (by decide) (fun {I J} => miSub I J) (fun {I J} => miAug I J) (by simp)).matroid

noncomputable def K : Matroid G := K0.comap p
noncomputable def M : Matroid G := M0.comap q

lemma K0ind (X : Finset (Fin 6)) : K0.Indep (X : Set (Fin 6)) ↔ ki X := by simp [K0, IndepMatroid.ofFinset_indep]
lemma M0ind (X : Finset (Fin 3)) : M0.Indep (X : Set (Fin 3)) ↔ mi X := by
  unfold M0
  rw [IndepMatroid.matroid_indep_iff]
  exact IndepMatroid.ofFinset_indep Set.univ mi _ _ _ _

lemma Mground : M.E = Set.univ := by
  have h : M0.E = Set.univ := by
    unfold M0
    exact IndepMatroid.ofFinset_E Set.univ mi (by decide) (fun {I J} => miSub I J) (fun {I J} => miAug I J) (by simp)
  simp [M, h]
lemma Kground : K.E = Set.univ := by simp [K, K0]

lemma eRkSpec {α : Type} [Finite α] (L : Matroid α) (I : Finset α → Prop)
    (h : ∀ Y : Finset α, L.Indep (Y : Set α) ↔ I Y) (X : Finset α) (n : ℕ)
    (hu : ∀ Y ⊆ X, I Y → Y.card ≤ n) (hl : ∃ Y ⊆ X, I Y ∧ Y.card = n) :
    L.eRk (X : Set α) = n := by
  apply le_antisymm
  · refine eRk_le_iff.mpr ?_
    intro Y hY hYi
    have hf : Y.Finite := Set.toFinite _
    have h' := hu hf.toFinset (by simpa using hY) ((h _).mp (by simpa using hYi))
    rw [← hf.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast h'
  · obtain ⟨Y,hY,hYi,hn⟩ := hl
    apply le_eRk_iff.mpr
    exact ⟨Y, by simpa using hY, (h _).mpr hYi, by simp [hn]⟩

def kr (X : Finset (Fin 6)) : ℕ := if X = bad₁ ∨ X = bad₂ then 3 else min 4 X.card

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma krSpec : ∀ X : Finset (Fin 6), (∀ Y ⊆ X, ki Y → Y.card ≤ kr X) ∧ (∃ Y ⊆ X, ki Y ∧ Y.card = kr X) := by decide

lemma mrSpec : ∀ X : Finset (Fin 3), (∀ Y ⊆ X, mi Y → Y.card ≤ min 2 X.card) ∧ (∃ Y ⊆ X, mi Y ∧ Y.card = min 2 X.card) := by decide

lemma K0rk (X : Finset (Fin 6)) : K0.eRk (X : Set (Fin 6)) = ↑(kr X) := eRkSpec K0 ki K0ind X _ (krSpec X).1 (krSpec X).2
lemma M0rk (X : Finset (Fin 3)) : M0.eRk (X : Set (Fin 3)) = ↑(min 2 X.card) := eRkSpec M0 mi M0ind X _ (mrSpec X).1 (mrSpec X).2

lemma Krke (X : Finset G) : K.eRk (X : Set G) = ↑(kr (X.image p)) := by simpa [K, Finset.coe_image] using K0rk (X.image p)
lemma Mrke (X : Finset G) : M.eRk (X : Set G) = ↑(min 2 (X.image q).card) := by simpa [M, Finset.coe_image] using M0rk (X.image q)

lemma Krk (X : Finset G) : rank K (X : Set G) = kr (X.image p) := by simp [rank, Krke]
lemma Mrk (X : Finset G) : rank M (X : Set G) = min 2 (X.image q).card := by simp [rank, Mrke]

lemma rkCompare : ∀ (X : Finset (Fin 6)) (i : Fin 6), kr (insert i X) = kr X → min 2 ((insert i X).image b).card = min 2 (X.image b).card := by decide

lemma lift : IsLift K M := by
  refine ⟨Kground.trans Mground.symm, ?_⟩
  intro X hX
  have hxfin : X.Finite := Set.toFinite _
  obtain ⟨Y, rfl⟩ : ∃ Y : Finset G, (Y : Set G) = X := ⟨hxfin.toFinset, hxfin.coe_toFinset⟩
  apply isFlat_iff_closure_eq.mpr
  apply Set.Subset.antisymm _ (K.subset_closure _ (by simp [Kground]))
  intro x hx
  by_contra hx'
  have hm := eRk_insert_eq_add_one (M := M) (X := (Y : Set G)) (e := x) (by simpa [Mground, hX.closure] using hx')
  have hk : K.eRk (insert x (Y : Set G)) = K.eRk (Y : Set G) := by
    rw [← eRk_insert_closure_eq, Set.insert_eq_of_mem hx, eRk_closure_eq]
  rw [← Finset.coe_insert, Krke, Krke, Finset.image_insert] at hk
  rw [← Finset.coe_insert, Mrke, Mrke] at hm
  have hq (Z : Finset G) : Z.image q = (Z.image p).image b := by rw [Finset.image_image]; rfl
  rw [hq, hq, Finset.image_insert, rkCompare _ _ (by exact_mod_cast hk)] at hm
  have hbad : min 2 ((Y.image p).image b).card = min 2 ((Y.image p).image b).card + 1 := by exact_mod_cast hm
  omega

abbrev RankEq (N : Matroid (Finset G)) (σ : G ≃ G) := ∀ X : Finset G, rank K (X.map σ.toEmbedding : Finset G) = rank M X + rank N (circuitsIn M X)

def fiber (f : G → Fin 3) (j : Fin 3) := Finset.univ.filter (fun x => f x = j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
lemma weightCheck : ∀ f : Fin 6 → Fin 3, (∀ j, (fiber (f ∘ p) j).card = (fiber q j).card) → ∀ i, f i = b i := by decide

abbrev pull (σ : G ≃ G) (X : Finset G) := X.map σ.symm.toEmbedding

lemma mapBack (σ : G ≃ G) (X : Finset G) : (pull σ X).map σ.toEmbedding = X := by
  change σ.finsetCongr (σ.finsetCongr.symm X) = X
  exact σ.finsetCongr.apply_symm_apply X

lemma align (N : Matroid (Finset G)) (σ : G ≃ G) (hR : RankEq N σ) : ∀ x, q (σ.symm x) = q x := by
  have hp (x y : G) (hxy : p x = p y) : q (σ.symm x) = q (σ.symm y) := by
    have h := hR (pull σ ({x,y} : Finset G))
    rw [mapBack, Krk, Mrk] at h
    simp only [Finset.image_insert, Finset.image_singleton, hxy, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at h
    have hk : kr ({p y} : Finset (Fin 6)) = 1 := by generalize p y = i; fin_cases i <;> decide
    rw [hk] at h
    by_contra hne
    have him : ((pull σ ({x,y} : Finset G)).image q).card = 2 := by
      simp [Finset.map_insert, hne]
    omega
  let f : Fin 6 → Fin 3 := fun i => q (σ.symm (s i))
  have hf (x : G) : q (σ.symm x) = f (p x) := hp _ _ (ps _).symm
  have hc (j : Fin 3) : (fiber (f ∘ p) j).card = (fiber q j).card := by
    apply Finset.card_equiv σ.symm
    simp [fiber, ← hf]
  exact fun x => (hf x).trans (weightCheck f hc (p x))

def miG (I : Finset G) : Prop := mi (I.image q) ∧ (I.image q).card = I.card
instance (I : Finset G) : Decidable (miG I) := by unfold miG; infer_instance

lemma MInd (X : Finset G) : M.Indep (X : Set G) ↔ miG X := by
  rw [M, comap_indep_iff, ← Finset.coe_image, M0ind, ← Finset.card_image_iff]
  rfl

def mcG (C : Finset G) : Prop := ¬ miG C ∧ ∀ Y ∈ C.powerset, Y ≠ C → miG Y
instance (C : Finset G) : Decidable (mcG C) := by
  letI : Decidable (∀ Y ∈ C.powerset, Y ≠ C → miG Y) := Finset.decidableDforallFinset
  unfold mcG
  infer_instance

lemma MCirc (C : Finset G) : M.IsCircuit (C : Set G) ↔ mcG C := by
  have hG : (C : Set G) ⊆ M.E := by simp [Mground]
  rw [isCircuit_iff_forall_ssubset]
  unfold mcG
  constructor
  · rintro ⟨hD, hsub⟩
    refine ⟨fun hi => hD.not_indep ((MInd _).mpr hi), ?_⟩
    intro Y hY hn
    apply (MInd _).mp
    apply hsub
    exact lt_of_le_of_ne (by simpa using Finset.mem_powerset.mp hY) (fun h => hn (Finset.coe_injective h))
  · rintro ⟨hn, hs⟩
    refine ⟨⟨fun hi => hn ((MInd _).mp hi), hG⟩, ?_⟩
    intro J hJ
    have hfin : J.Finite := Set.toFinite _
    obtain ⟨Y, rfl⟩ : ∃ Y : Finset G, (Y : Set G) = J := ⟨hfin.toFinset,hfin.coe_toFinset⟩
    exact (MInd _).mpr (hs Y (Finset.mem_powerset.mpr (by simpa using hJ.le)) (fun he => hJ.ne (congrArg (fun t : Finset G => (t : Set G)) he)))

lemma imageAlign (σ : G ≃ G) (hq : ∀ x, q (σ.symm x) = q x) (X : Finset G) : (pull σ X).image q = X.image q := by
  have he : q ∘ (σ.symm.toEmbedding : G → G) = q := funext hq
  change (X.map σ.symm.toEmbedding).image q = X.image q
  rw [Finset.map_eq_image, Finset.image_image, he]

lemma miTransport (σ : G ≃ G) (hq : ∀ x, q (σ.symm x) = q x) (X : Finset G) : miG (pull σ X) ↔ miG X := by
  simp only [miG, imageAlign σ hq, Finset.card_map]

lemma mcTransport (σ : G ≃ G) (hq : ∀ x, q (σ.symm x) = q x) (X : Finset G) : mcG (pull σ X) ↔ mcG X := by
  simp only [mcG, miTransport σ hq, Finset.mem_powerset]
  constructor
  · rintro ⟨hni,H⟩
    refine ⟨hni, ?_⟩
    intro Y hYX hn
    exact (miTransport σ hq Y).mp (H (pull σ Y) (Finset.map_subset_map.mpr hYX) (fun h => hn (σ.symm.finsetCongr.injective h)))
  · rintro ⟨hni,H⟩
    refine ⟨hni, ?_⟩
    intro Y hYX hn
    obtain ⟨Z, rfl⟩ := σ.symm.finsetCongr.surjective Y
    exact (miTransport σ hq Z).mpr (H Z (Finset.map_subset_map.mp hYX) (fun h => hn (congrArg (pull σ) h)))

lemma circuitTransport (σ : G ≃ G) (hq : ∀ x, q (σ.symm x) = q x) (X : Finset G) :
    circuitsIn M (pull σ X) = σ.symm.finsetCongr '' circuitsIn M X := by
  ext Y
  obtain ⟨Z,rfl⟩ := σ.symm.finsetCongr.surjective Y
  have hmem : σ.symm.finsetCongr Z ∈ σ.symm.finsetCongr '' circuitsIn M X ↔ Z ∈ circuitsIn M X := by
    constructor
    · rintro ⟨W,hW,he⟩
      rwa [σ.symm.finsetCongr.injective he] at hW
    · exact fun h => ⟨Z,h,rfl⟩
  rw [hmem]
  change (M.IsCircuit ((pull σ Z : Finset G) : Set G) ∧ Z.map σ.symm.toEmbedding ⊆ X.map σ.symm.toEmbedding) ↔ (M.IsCircuit (Z : Set G) ∧ Z ⊆ X)
  rw [MCirc, MCirc, mcTransport σ hq, Finset.map_subset_map]

lemma circuitList (X : Finset G) (F : Finset (Finset G))
    (h : ∀ Y ∈ X.powerset, mcG Y ↔ Y ∈ F) (hsub : ∀ Y ∈ F, Y ⊆ X) : circuitsIn M X = (F : Set (Finset G)) := by
  ext Y
  change (M.IsCircuit (Y : Set G) ∧ Y ⊆ X) ↔ Y ∈ F
  rw [MCirc]
  exact ⟨fun ⟨hy,hs⟩ => (h Y (Finset.mem_powerset.mpr hs)).mp hy, fun hy => ⟨(h Y (Finset.mem_powerset.mpr (hsub Y hy))).mpr hy, hsub Y hy⟩⟩

def A : Finset G := {0,1}
def B : Finset G := {2,5}
def C : Finset G := {8,13}

set_option maxRecDepth 4096 in
lemma circB : circuitsIn M B = {B} := by
  simpa using circuitList B {B} (@of_decide_eq_true _ Finset.decidableDforallFinset rfl) (@of_decide_eq_true _ Finset.decidableDforallFinset rfl)
set_option maxRecDepth 4096 in
lemma circAB : circuitsIn M (A ∪ B) = {A,B} := by
  simpa only [Finset.coe_pair] using circuitList (A ∪ B) {A,B} (@of_decide_eq_true _ Finset.decidableDforallFinset rfl) (@of_decide_eq_true _ Finset.decidableDforallFinset rfl)
set_option maxRecDepth 4096 in
lemma circBC : circuitsIn M (B ∪ C) = {B,C} := by
  simpa only [Finset.coe_pair] using circuitList (B ∪ C) {B,C} (@of_decide_eq_true _ Finset.decidableDforallFinset rfl) (@of_decide_eq_true _ Finset.decidableDforallFinset rfl)
set_option maxRecDepth 4096 in
lemma circAC : circuitsIn M (A ∪ C) = {A,C} := by
  simpa only [Finset.coe_pair] using circuitList (A ∪ C) {A,C} (@of_decide_eq_true _ Finset.decidableDforallFinset rfl) (@of_decide_eq_true _ Finset.decidableDforallFinset rfl)

lemma gap (N : Matroid (Finset G)) (σ : G ≃ G) (hR : RankEq N σ)
    (hq : ∀ x, q (σ.symm x) = q x) (X : Finset G) (m k : ℕ)
    (hm : min 2 (X.image q).card = m) (hk : kr (X.image p) = k) :
    k = m + rank N (σ.symm.finsetCongr '' circuitsIn M X) := by
  have H := hR (pull σ X)
  rwa [mapBack, Krk, Mrk, imageAlign σ hq, hm, hk, circuitTransport σ hq] at H

lemma enatPos (N : Matroid (Finset G)) (S : Set (Finset G)) (n : ℕ) [NeZero n]
    (h : rank N S = n) : N.eRk S = n := (ENat.toNat_eq_iff_eq_natCast _ _).mp h

lemma imgPair {α β : Type} (f : α → β) (u v : α) : f '' ({u,v} : Set α) = {f u,f v} := by
  ext x
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, (rfl | rfl), h⟩ <;> tauto
  · rintro (rfl | rfl)
    · exact ⟨u, Or.inl rfl, rfl⟩
    · exact ⟨v, Or.inr rfl, rfl⟩

end WalshRefute

open WalshRefute

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2104_08257.main) := by
  intro h
  obtain ⟨N, σ, hN, hP, hR⟩ := h G M K Mground lift
  have hq := align N σ hR
  have hB := gap N σ hR hq B 1 2 (by decide) (by decide)
  have hAB := gap N σ hR hq (A ∪ B) 2 3 (by decide) (by decide)
  have hBC := gap N σ hR hq (B ∪ C) 2 3 (by decide) (by decide)
  have hAC := gap N σ hR hq (A ∪ C) 2 4 (by decide) (by decide)
  rw [circB, Set.image_singleton] at hB
  rw [circAB, imgPair] at hAB
  rw [circBC, imgPair] at hBC
  rw [circAC, imgPair] at hAC
  let a := σ.symm.finsetCongr A
  let v := σ.symm.finsetCongr B
  let c := σ.symm.finsetCongr C
  have rB : N.eRk {v} = 1 := enatPos _ _ 1 (by change 2 = 1 + rank N {v} at hB; omega)
  have rAB : N.eRk {a,v} = 1 := enatPos _ _ 1 (by change 3 = 2 + rank N {a,v} at hAB; omega)
  have rBC : N.eRk {v,c} = 1 := enatPos _ _ 1 (by change 3 = 2 + rank N {v,c} at hBC; omega)
  have rAC : N.eRk {a,c} = 2 := enatPos _ _ 2 (by change 4 = 2 + rank N {a,c} at hAC; omega)
  have hI : (1 : ℕ∞) ≤ N.eRk ({a,v} ∩ {v,c}) := by
    rw [← rB]
    apply N.eRk_mono
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at *
    tauto
  have hU : (2 : ℕ∞) ≤ N.eRk ({a,v} ∪ {v,c}) := by
    rw [← rAC]
    apply N.eRk_mono
    intro x hx
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at *
    tauto
  have hle := (add_le_add hI hU).trans (N.eRk_submod {a,v} {v,c})
  rw [rAB, rBC] at hle
  exact (by decide : ¬ ((1 : ℕ∞) + 2 ≤ 1 + 1)) hle