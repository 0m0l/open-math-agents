import OMAReductions.R_VizingConjecture_vizing_conjecture_R3_H2_R1
import Mathlib

-- Credit: @Falcury
-- Keep only boundedly many witnesses outside a projection of the product placement.
-- Unused vertices can be made independent since no move from the placement
-- uses an edge joining two such vertices.
open SimpleGraph Finset
namespace OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R2

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- For every possible active part T of a small dominating set, retain up to
b - |T| unused vertices missed by T. If there are that many, a small set
cannot include all of them. Otherwise we retained every missed vertex. -/
lemma retain (H : SimpleGraph β) (A : Finset β) (b : ℕ)
    (hb : 0 < b) (hγ : b ≤ H.dominationNumber) (z : β) (hz : z ∉ A) :
    ∃ W : Finset β, A ⊆ W ∧ (∃ x ∈ W, x ∉ A) ∧
      W.card ≤ A.card + ∑ T ∈ A.powerset, (b - T.card) ∧
      ∀ S : Finset β, S ⊆ W → S.card < b →
        ∃ x ∈ W, x ∉ S ∧ ∀ y ∈ S, H.Adj x y → x ∉ A ∧ y ∉ A := by
  classical
  let U (T : Finset β) := univ.filter (fun x => x ∉ A ∧ ∀ y ∈ T, ¬ H.Adj x y)
  have ex (T : Finset β) : ∃ F ⊆ U T, F.card = min (U T).card (b - T.card) :=
    exists_subset_card_eq (min_le_left _ _)
  choose F hsub hsize using ex
  let W := A ∪ A.powerset.biUnion F
  have inside {T : Finset β} (ht : T ⊆ A) : F T ⊆ W :=
    fun _ hx => mem_union.mpr (.inr (mem_biUnion.mpr ⟨T, mem_powerset.mpr ht, hx⟩))
  have aw : A ⊆ W := subset_union_left
  refine ⟨W, aw, ?_, ?_, ?_⟩
  · have uz : z ∈ U ∅ := by simp [U, hz]
    have fp : 0 < (F ∅).card := by
      rw [hsize, card_empty, Nat.sub_zero]
      exact lt_min (card_pos.mpr ⟨z, uz⟩) hb
    obtain ⟨x, hx⟩ := card_pos.mp fp
    exact ⟨x, inside (empty_subset _) hx, (mem_filter.mp (hsub _ hx)).2.1⟩
  · refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact card_biUnion_le.trans (sum_le_sum fun T _ => (hsize T).le.trans (min_le_right _ _))
  · intro S _ hs
    by_contra! h
    let T := S ∩ A
    have ts : T ⊆ S := inter_subset_left
    have ta : T ⊆ A := inter_subset_right
    have fs : F T ⊆ S := by
      intro x hx
      by_contra hn
      obtain ⟨y, hy, hxy, hbad⟩ := h x (inside ta hx) hn
      obtain ⟨xa, hxT⟩ := (mem_filter.mp (hsub T hx)).2
      exact hxT y (mem_inter.mpr ⟨hy, hbad xa⟩) hxy
    have dis : Disjoint T (F T) := disjoint_left.mpr fun _ ht hf =>
      (mem_filter.mp (hsub T hf)).2.1 (ta ht)
    have bound := card_le_card (union_subset ts fs)
    rw [card_union_of_disjoint dis] at bound
    have allU : F T = U T := by
      apply eq_of_subset_of_card_le (hsub T)
      have := hsize T
      omega
    apply (Nat.not_le_of_lt hs)
    refine hγ.trans (dominationNumber_le_of_isDominating H S ?_)
    intro x
    by_cases xs : x ∈ S
    · exact .inl xs
    right
    by_cases xa : x ∈ A
    · obtain ⟨y, hy, hxy, _⟩ := h x (aw xa) xs
      exact ⟨y, hy, hxy⟩
    by_contra hn
    have xu : x ∈ U T := mem_filter.mpr ⟨mem_univ _, xa,
      fun y hy hxy => hn ⟨y, ts hy, hxy⟩⟩
    rw [← allU] at xu
    exact xs (fs xu)

lemma full_side (G : SimpleGraph α) (H : SimpleGraph β) (D : Finset (α × β))
    (hD : (G □ H).IsDominating D) :
    D.image Prod.fst = univ ∨ D.image Prod.snd = univ := by
  by_cases hf : ∀ x : α, x ∈ D.image Prod.fst
  · exact .inl (eq_univ_of_forall hf)
  push Not at hf
  obtain ⟨x, hx⟩ := hf
  right
  apply eq_univ_of_forall
  intro y
  rcases hD (x,y) with h | ⟨p,hp,h⟩
  · exact mem_image.mpr ⟨(x,y), h, rfl⟩
  rcases boxProd_adj.mp h with ⟨_, e⟩ | ⟨_, e⟩
  · exact mem_image.mpr ⟨p, hp, e.symm⟩
  · exact (hx (mem_image.mpr ⟨p, hp, e.symm⟩)).elim

lemma swapped (G : SimpleGraph α) (H : SimpleGraph β) (D : Finset (α × β))
    (hD : (G □ H).IsDominating D) :
    (H □ G).IsDominating (D.image Prod.swap) := by
  rintro ⟨y,x⟩
  rcases hD (x,y) with h | ⟨p,hp,h⟩
  · exact .inl (mem_image.mpr ⟨(x,y), h, rfl⟩)
  · refine .inr ⟨p.swap, mem_image_of_mem Prod.swap (mem_coe.mp hp), ?_⟩
    exact boxProd_adj.mpr (boxProd_adj.mp h).symm

/-- Both orders are at most the placement size. -/
def H1 : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (G : SimpleGraph X) (H : SimpleGraph Y) (D : Finset (X × Y)),
    D.image Prod.fst = univ → D.image Prod.snd = univ →
    (G □ H).IsDominating D → G.dominationNumber * H.dominationNumber ≤ D.card

/-- Only vertices in W and edges touching A matter in the second factor.
The inactive vertices of W form an independent set under this edge rule. -/
def H2 : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (G : SimpleGraph X) (H : SimpleGraph Y) (D : Finset (X × Y)) (b : ℕ)
    (A W : Finset Y), D.image Prod.fst = univ → D.image Prod.snd = A →
    A ⊆ W → (∃ x ∈ W, x ∉ A) →
    W.card ≤ A.card + ∑ T ∈ A.powerset, (b - T.card) →
    (∀ S : Finset Y, S ⊆ W → S.card < b →
      ∃ x ∈ W, x ∉ S ∧ ∀ y ∈ S, H.Adj x y → x ∉ A ∧ y ∉ A) →
    (∀ x : X, ∀ y ∈ W, (x,y) ∈ D ∨ ∃ p ∈ D, (G □ H).Adj (x,y) p) →
    G.dominationNumber * b ≤ D.card

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1.H2 := by
  intro h1 h2
  have oriented {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (G : SimpleGraph X) (H : SimpleGraph Y) (D : Finset (X × Y))
      (hb : 0 < H.dominationNumber) (hD : (G □ H).IsDominating D)
      (hf : D.image Prod.fst = univ) :
      G.dominationNumber * H.dominationNumber ≤ D.card := by
    by_cases h : ∀ y : Y, y ∈ D.image Prod.snd
    · exact h1 G H D hf (eq_univ_of_forall h) hD
    push Not at h
    obtain ⟨z,hz⟩ := h
    obtain ⟨W, ha, he, hw, hc⟩ := retain H _ _ hb le_rfl z hz
    exact h2 G H D _ _ W hf rfl ha he hw hc fun x y _ => hD (x,y)
  intro m n G H hG hGH _ _ _ _
  obtain ⟨D,hD,hd⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  rw [← hd]
  rcases full_side G H D hD with h | h
  · exact oriented G H D (by omega) hD h
  rw [Nat.mul_comm]
  have hf : (D.image Prod.swap).image Prod.fst = univ := by
    rw [image_image]
    exact h
  exact (oriented H G _ (by omega) (swapped G H D hD) hf).trans card_image_le

end OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R2
