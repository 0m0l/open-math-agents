import OMAStatements.S_pure_price_of_stability_capacitated_directed_public_goods
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Fin

-- Problem: pure-price-of-stability-capacitated-directed-public-goods
-- Upstream: https://arxiv.org/abs/2511.11475
-- Credit: @EugeneDraitsev

open OMA.S_pure_price_of_stability_capacitated_directed_public_goods
open Finset

namespace PublicGoods

variable {n k : ℕ} {D : Fin n → Finset (Fin n)} {B S : Finset (Fin n)}

/- A buyer set B provides stars with centers i ∈ B and leaves M i \ B.
   For a collection F of centers keep the old equilibrium on the union of
   their stars. Charge only the vertices there that are not nominated by
   a retained buyer. At most k such vertices per center, in aggregate, is
   the budget. Outside a maximal affordable F, every star costs k+1 to add,
   even after accounting for all newly retained nominations. -/
private def star (B : Finset (Fin n)) (M : Fin n → Finset (Fin n)) (i : Fin n) :=
  insert i (M i \ B)

private def keep (S W : Finset (Fin n)) := S ∩ W

private def costSet (S : Finset (Fin n)) (L : Fin n → Finset (Fin n))
    (W : Finset (Fin n)) := W \ (keep S W).biUnion L

variable {M L : Fin n → Finset (Fin n)}

private lemma old_mono {W W' : Finset (Fin n)} (h : W ⊆ W') :
    (keep S W).biUnion L ⊆ (keep S W').biUnion L := by
  intro v hv
  obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
  obtain ⟨hs,hw⟩ := mem_inter.mp hi
  exact mem_biUnion.mpr ⟨i, mem_inter.mpr ⟨hs, h hw⟩, hv⟩

private lemma star_size (leg : Legal k D B M) {i : Fin n} (hi : i ∈ B) :
    (star B M i).card ≤ k+1 := by
  have ha : i ∉ M i \ B := fun h => (mem_sdiff.mp h).2 hi
  rw [star, card_insert_of_notMem ha]
  have hb : (M i \ B).card ≤ (M i).card := card_le_card sdiff_subset
  have he := (leg i hi).2
  omega

private lemma max_budget (k : ℕ) (B S : Finset (Fin n)) (M L : Fin n → Finset (Fin n)) :
    ∃ F ⊆ B, (costSet S L (F.biUnion (star B M))).card ≤ k * F.card ∧
      ∀ i ∈ B \ F, k * (F.card + 1) <
        (costSet S L ((F.biUnion (star B M)) ∪ star B M i)).card := by
  let fam := B.powerset.filter fun F =>
    (costSet S L (F.biUnion (star B M))).card ≤ k * F.card
  have hne : (∅ : Finset (Fin n)) ∈ fam := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [costSet]⟩
  obtain ⟨F, hf, hmax⟩ := exists_max_image fam Finset.card ⟨_,hne⟩
  have hsub := mem_powerset.mp (mem_filter.mp hf).1
  refine ⟨F,hsub,(mem_filter.mp hf).2,?_⟩
  intro i hi
  obtain ⟨hb,ho⟩ := mem_sdiff.mp hi
  apply lt_of_not_ge
  intro h
  have hnew : insert i F ∈ fam := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hb,hsub⟩),?_⟩
    rwa [card_insert_of_notMem ho, biUnion_insert, union_comm]
  have := hmax _ hnew
  rw [card_insert_of_notMem ho] at this
  omega

/- Equality throughout the insertion bound leaves no room for overlap, or
   for any new nomination to hit an unpaid vertex or any vertex of the star. -/
private lemma saturated {W A : Finset (Fin n)}
    (ha : A.card ≤ k+1)
    (hlt : (costSet S L W).card + k < (costSet S L (W ∪ A)).card) :
    A.card = k + 1 ∧ Disjoint A W ∧
    costSet S L W ∪ A ⊆ costSet S L (W ∪ A) := by
  have sub : costSet S L (W ∪ A) ⊆ costSet S L W ∪ A := by
    intro x hx
    obtain ⟨hxa, hxn⟩ := mem_sdiff.mp hx
    rcases mem_union.mp hxa with hw | ha'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hw,fun h => hxn
        (old_mono (subset_union_left (s₁ := W) (s₂ := A)) h)⟩)
    · exact mem_union_right _ ha'
  have hu := card_union_le (costSet S L W) A
  have hc := card_le_card sub
  have he := eq_of_subset_of_card_le sub (by omega)
  refine ⟨by omega,?_,he.symm.subset⟩
  rw [disjoint_left]
  intro x hx hw
  have hm : x ∈ costSet S L W := by
    have hu' := he.symm.subset (mem_union_right _ hx)
    exact mem_sdiff.mpr ⟨hw,fun h => (mem_sdiff.mp hu').2 (old_mono subset_union_left h)⟩
  have hd := card_union_add_card_inter (costSet S L W) A
  have hi := card_pos.mpr (show (costSet S L W ∩ A).Nonempty from ⟨x,mem_inter.mpr ⟨hm,hx⟩⟩)
  omega

private lemma maximal_region (leg : Legal k D B M)
    (covers : ∀ v, v ∉ B → ∃ i ∈ B, v ∈ M i)
    (F : Finset (Fin n)) (hc : (costSet S L (F.biUnion (star B M))).card ≤ k * F.card)
    (hg : ∀ i ∈ B \ F, k * (F.card + 1) <
      (costSet S L (F.biUnion (star B M) ∪ star B M i)).card) :
    let W := F.biUnion (star B M)
    (∀ i ∈ B \ F, M i ⊆ star B M i ∧ Disjoint (star B M i) W ∧
      i ∉ (keep S W).biUnion L) ∧
    (∀ x ∈ W, (∃ i ∈ S, x ∈ L i) → x ∈ (keep S W).biUnion L) := by
  let W := F.biUnion (star B M)
  have sat (i : Fin n) (hi : i ∈ B \ F) :
      (star B M i).card = k+1 ∧ Disjoint (star B M i) W ∧
      costSet S L W ∪ star B M i ⊆ costSet S L (W ∪ star B M i) := by
    refine saturated (star_size leg (mem_sdiff.mp hi).1) ?_
    have h := hg i hi
    rw [Nat.mul_add, Nat.mul_one] at h
    exact lt_of_le_of_lt (Nat.add_le_add_right hc _) h
  constructor
  · intro i hi
    have hib := (mem_sdiff.mp hi).1
    obtain ⟨hs,hd,hsu⟩ := sat i hi
    have hia : i ∉ M i \ B := fun h => (mem_sdiff.mp h).2 hib
    rw [star, card_insert_of_notMem hia] at hs
    have he : M i \ B = M i := by
      have h := (leg i hib).2
      exact eq_of_subset_of_card_le sdiff_subset (by omega)
    have hmi : M i ⊆ star B M i := by rw [star,he]; exact subset_insert _ _
    have hii : i ∈ star B M i := mem_insert_self _ _
    have unpaid := hsu (mem_union_right _ hii)
    exact ⟨hmi,hd,fun h => (mem_sdiff.mp unpaid).2 (old_mono subset_union_left h)⟩
  · intro x hx hxL
    obtain ⟨i,hi,hxi⟩ := hxL
    by_cases hw : i ∈ W
    · exact mem_biUnion.mpr ⟨i,mem_inter.mpr ⟨hi,hw⟩,hxi⟩
    have cov : ∃ j ∈ B, i ∈ star B M j := by
      by_cases hb : i ∈ B
      · exact ⟨i, hb, mem_insert_self _ _⟩
      · obtain ⟨j,hj,hij⟩ := covers i hb
        exact ⟨j,hj,mem_insert_of_mem (mem_sdiff.mpr ⟨hij,hb⟩)⟩
    obtain ⟨j,hj,hij⟩ := cov
    have ho : j ∈ B \ F :=
      mem_sdiff.mpr ⟨hj,fun h => hw (mem_biUnion.mpr ⟨j,h,hij⟩)⟩
    by_contra hn
    have hcost : x ∈ costSet S L W := mem_sdiff.mpr ⟨hx,hn⟩
    have hs := (sat j ho).2.2 (mem_union_left _ hcost)
    exact (mem_sdiff.mp hs).2 (mem_biUnion.mpr
      ⟨i,mem_inter.mpr ⟨hi,mem_union_right _ hij⟩,hxi⟩)

private lemma combine (hD : ∀ i, i ∉ D i)
    (leg : Legal k D B M) (cov : ∀ v, v ∉ B → ∃ i ∈ B, v ∈ M i)
    (legalS : Legal k D S L) (pureS : ∀ v, v ∉ S ↔ ∃ i ∈ S, v ∈ L i)
    (F : Finset (Fin n)) (W : Finset (Fin n)) (defW : W = F.biUnion (star B M))
    (out : ∀ i ∈ B \ F, M i ⊆ star B M i ∧ Disjoint (star B M i) W ∧
      i ∉ (keep S W).biUnion L)
    (inside : ∀ x ∈ W, (∃ i ∈ S, x ∈ L i) → x ∈ (keep S W).biUnion L) :
    PureNash k D (keep S W ∪ (B \ F)) := by
  let R := keep S W
  let E := B \ F
  let N := fun i => if i ∈ R then L i else M i
  have far (i) (hi : i ∈ E) : i ∉ W :=
    fun hw => disjoint_left.mp (out i hi).2.1 (mem_insert_self _ _) hw
  have new (i) (hi : i ∈ E) : N i = M i :=
    if_neg (fun h => far i hi (mem_inter.mp h).2)
  have old (i) (hi : i ∈ R) : N i = L i := if_pos hi
  refine ⟨N,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hr | he
    · rw [old i hr]
      exact legalS i (mem_inter.mp hr).1
    · rw [new i he]
      exact leg i (mem_sdiff.mp he).1
  intro v
  constructor
  · intro hv
    have ne : v ∉ E := fun he => hv (mem_union_right _ he)
    by_cases hw : v ∈ W
    · have ns : v ∉ S := fun hs => hv (mem_union_left _ (mem_inter.mpr ⟨hs,hw⟩))
      obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp (inside v hw ((pureS v).mp ns))
      exact ⟨i,mem_union_left _ hi,by rw [old i hi]; exact hvi⟩
    · have nb : v ∉ B := by
        intro hb
        by_cases hf : v ∈ F
        · apply hw
          rw [defW]
          exact mem_biUnion.mpr ⟨v,hf,mem_insert_self _ _⟩
        · exact ne (mem_sdiff.mpr ⟨hb,hf⟩)
      obtain ⟨i,hi,hvi⟩ := cov v nb
      have he : i ∈ E := by
        refine mem_sdiff.mpr ⟨hi,fun hf => hw ?_⟩
        rw [defW]
        exact mem_biUnion.mpr ⟨i,hf,mem_insert_of_mem (mem_sdiff.mpr ⟨hvi,nb⟩)⟩
      exact ⟨i,mem_union_right _ he,by rw [new i he]; exact hvi⟩
  · rintro ⟨i,hi,hvi⟩ hv
    rcases mem_union.mp hi with hr | he
    · rw [old i hr] at hvi
      rcases mem_union.mp hv with hvr | hve
      · exact (pureS v).mpr ⟨i,(mem_inter.mp hr).1,hvi⟩ (mem_inter.mp hvr).1
      · exact (out v hve).2.2 (mem_biUnion.mpr ⟨i,hr,hvi⟩)
    · rw [new i he] at hvi
      have hstar := (out i he).1 hvi
      rcases mem_union.mp hv with hvr | hve
      · exact disjoint_left.mp (out i he).2.1 hstar (mem_inter.mp hvr).2
      · rcases mem_insert.mp hstar with rfl | hdiff
        · exact hD _ ((leg _ (mem_sdiff.mp he).1).1 hvi)
        · exact (mem_sdiff.mp hdiff).2 (mem_sdiff.mp hve).1

private theorem price (hk : 2 ≤ k) (hD : ∀ i, i ∉ D i)
    (hS : PureNash k D S) (hB : Buyer k D B) :
    ∃ T, PureNash k D T ∧ T.card ≤ k * B.card := by
  obtain ⟨L,legalS,pureS⟩ := hS
  obtain ⟨M,leg,cov⟩ := hB
  obtain ⟨F,hF,hc,hg⟩ := max_budget k B S M L
  let W := F.biUnion (star B M)
  obtain ⟨out,inside⟩ := maximal_region leg cov F hc hg
  refine ⟨_,combine hD leg cov legalS pureS F W rfl out inside,?_⟩
  have sub : keep S W ⊆ costSet S L W := by
    intro v hv
    obtain ⟨hs,hw⟩ := mem_inter.mp hv
    refine mem_sdiff.mpr ⟨hw,fun hn => ?_⟩
    obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp hn
    exact (pureS v).mpr ⟨i,(mem_inter.mp hi).1,hvi⟩ hs
  have cr : (keep S W).card ≤ k * F.card := (card_le_card sub).trans hc
  have ce : (B \ F).card ≤ k * (B \ F).card := by
    simpa only [one_mul] using Nat.mul_le_mul_right (B \ F).card (show 1 ≤ k by omega)
  calc
    _ ≤ (keep S W).card + (B \ F).card := card_union_le _ _
    _ ≤ k * F.card + k * (B \ F).card := Nat.add_le_add cr ce
    _ = k * B.card := by rw [← Nat.mul_add, Nat.add_comm, card_sdiff_add_card_eq_card hF]

end PublicGoods

theorem OMA.solution :
    type_of% @OMA.S_pure_price_of_stability_capacitated_directed_public_goods.main := by
  rintro n k _ hk D hD ⟨S,hS⟩ B hB
  exact PublicGoods.price hk hD hS hB
