import OMAReductions.R_opg_three_4_flows_conjecture_R2_H1_R1

-- Step opg-three-4-flows-conjecture.R2.H1.R1.H1: Jaeger's 4-flow theorem
-- Credit: @ordinarybob

/-!
# Jaeger's 4-flow theorem via Tutte-Nash-Williams tree packing (k = 2)

Every finite loopless 4-edge-connected graph admits two edge-disjoint spanning trees
(Tutte 1961, Nash-Williams 1961), and any graph with two edge-disjoint spanning trees
admits a nowhere-zero `ZMod 2 × ZMod 2`-flow (Jaeger 1979) by summing fundamental-cycle
`ZMod 2`-flows in the two trees.
-/

namespace OMA.Proof_opg_three_4_flows_conjecture_R2_H1_R1_H1

open Finset OMA.S_opg_three_4_flows_conjecture
open scoped Classical

section GraphForest

variable {V E : Type} (d : E → V × V)

private def AdjE (F : Finset E) (u v : V) : Prop :=
  ∃ e ∈ F, ((d e).1 = u ∧ (d e).2 = v) ∨ ((d e).1 = v ∧ (d e).2 = u)

private lemma adjE_symm {F : Finset E} {u v : V} (h : AdjE d F u v) : AdjE d F v u := by
  rcases h with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨e, he, Or.inr ⟨h1, h2⟩⟩
  · exact ⟨e, he, Or.inl ⟨h1, h2⟩⟩

private def Reach (F : Finset E) : V → V → Prop :=
  Relation.ReflTransGen (AdjE d F)

private lemma reach_refl (F : Finset E) (u : V) : Reach d F u u :=
  Relation.ReflTransGen.refl

private lemma reach_symm {F : Finset E} {u v : V} (h : Reach d F u v) : Reach d F v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (adjE_symm d hab) ih

private lemma reach_trans {F : Finset E} {u v w : V}
    (h1 : Reach d F u v) (h2 : Reach d F v w) : Reach d F u w :=
  Relation.ReflTransGen.trans h1 h2

private lemma reach_equiv (F : Finset E) : Equivalence (Reach d F) where
  refl := reach_refl d F
  symm := fun h => reach_symm d h
  trans := fun h1 h2 => reach_trans d h1 h2

private lemma reach_single {F : Finset E} {e : E} (he : e ∈ F) :
    Reach d F (d e).1 (d e).2 :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

private lemma reach_of_forall_edge_reach {F G : Finset E}
    (hFG : ∀ e ∈ F, Reach d G (d e).1 (d e).2) {u v : V} (h : Reach d F u v) :
    Reach d G u v := by
  induction h with
  | refl => exact reach_refl d G u
  | tail _ hab ih =>
    rcases hab with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact reach_trans d ih (hFG e he)
    · exact reach_trans d ih (reach_symm d (hFG e he))

private lemma reach_mono {F G : Finset E} (hFG : F ⊆ G) {u v : V}
    (h : Reach d F u v) : Reach d G u v :=
  reach_of_forall_edge_reach d (fun _ he => reach_single d (hFG he)) h

private def compSetoid (F : Finset E) : Setoid V :=
  ⟨Reach d F, reach_equiv d F⟩

variable [Fintype V] [DecidableEq V] [Fintype E]

private noncomputable def numComp (F : Finset E) : ℕ :=
  Fintype.card (Quotient (compSetoid d F))

omit [Fintype V] [DecidableEq V] [Fintype E] in
private lemma reach_empty_iff (u v : V) : Reach d ∅ u v ↔ u = v := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hab _ =>
      rcases hab with ⟨e, he, _⟩
      exact absurd he (notMem_empty e)
  · rintro rfl
    exact reach_refl d ∅ u

omit [DecidableEq V] [Fintype E] in
private lemma numComp_empty : numComp d ∅ = Fintype.card V := by
  unfold numComp
  let e : Quotient (compSetoid d ∅) ≃ V :=
    { toFun := Quotient.lift id (fun _ _ h => (reach_empty_iff d _ _).mp h)
      invFun := fun v => Quotient.mk (compSetoid d ∅) v
      left_inv := Quotient.ind (fun _ => rfl)
      right_inv := fun _ => rfl }
  exact Fintype.card_congr e

omit [DecidableEq V] [Fintype E] in
private lemma numComp_le_of_reach_le {F G : Finset E}
    (hle : ∀ u v, Reach d F u v → Reach d G u v) :
    numComp d G ≤ numComp d F := by
  let q : Quotient (compSetoid d F) → Quotient (compSetoid d G) :=
    Quotient.lift (fun v => Quotient.mk (compSetoid d G) v)
      (fun _ _ h => Quotient.sound (hle _ _ h))
  have hsurj : Function.Surjective q :=
    Quotient.ind (fun v => ⟨Quotient.mk (compSetoid d F) v, rfl⟩)
  exact Fintype.card_le_of_surjective q hsurj

omit [DecidableEq V] [Fintype E] in
private lemma reach_eq_of_reach_le_of_numComp_eq {F G : Finset E}
    (hle : ∀ u v, Reach d F u v → Reach d G u v)
    (hcard : numComp d G = numComp d F) :
    ∀ u v, Reach d G u v ↔ Reach d F u v := by
  let q : Quotient (compSetoid d F) → Quotient (compSetoid d G) :=
    Quotient.lift (fun v => Quotient.mk (compSetoid d G) v)
      (fun _ _ h => Quotient.sound (hle _ _ h))
  have hsurj : Function.Surjective q :=
    Quotient.ind (fun v => ⟨Quotient.mk (compSetoid d F) v, rfl⟩)
  have hbij : Function.Bijective q :=
    (Fintype.bijective_iff_surjective_and_card q).mpr ⟨hsurj, hcard.symm⟩
  intro u v
  refine ⟨fun h => ?_, hle u v⟩
  have hq : q (Quotient.mk (compSetoid d F) u) = q (Quotient.mk (compSetoid d F) v) :=
    Quotient.sound h
  exact Quotient.exact (hbij.1 hq)

omit [Fintype V] [DecidableEq V] [Fintype E] in
private lemma reach_insert_iff (F : Finset E) (e : E) (u v : V) :
    Reach d (insert e F) u v ↔
      Reach d F u v ∨
      (Reach d F u (d e).1 ∧ Reach d F (d e).2 v) ∨
      (Reach d F u (d e).2 ∧ Reach d F (d e).1 v) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (reach_refl d F u)
    | @tail x y _ hxy ih =>
      rcases hxy with ⟨f, hf, hpair⟩
      rcases mem_insert.mp hf with rfl | hfF
      · rcases hpair with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · subst hx hy
          rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h1, reach_refl d F _⟩)
          · exact Or.inr (Or.inl ⟨h1, reach_refl d F _⟩)
          · exact Or.inl h1
        · subst hx hy
          rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h1, reach_refl d F _⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, reach_refl d F _⟩)
      · have hxyF : Reach d F x y := Relation.ReflTransGen.single ⟨f, hfF, hpair⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (reach_trans d h1 hxyF)
        · exact Or.inr (Or.inl ⟨h1, reach_trans d h2 hxyF⟩)
        · exact Or.inr (Or.inr ⟨h1, reach_trans d h2 hxyF⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reach_mono d (subset_insert e F) h
    · exact reach_trans d (reach_mono d (subset_insert e F) h1)
        (reach_trans d (reach_single d (mem_insert_self e F)) (reach_mono d (subset_insert e F) h2))
    · exact reach_trans d (reach_mono d (subset_insert e F) h1)
        (reach_trans d (reach_symm d (reach_single d (mem_insert_self e F)))
          (reach_mono d (subset_insert e F) h2))

omit [DecidableEq V] [Fintype E] in
private lemma numComp_insert_of_reach (F : Finset E) (e : E)
    (h : Reach d F (d e).1 (d e).2) :
    numComp d (insert e F) = numComp d F := by
  have hiff : ∀ u v, Reach d (insert e F) u v ↔ Reach d F u v := by
    intro u v
    rw [reach_insert_iff]
    constructor
    · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h1
      · exact reach_trans d h1 (reach_trans d h h2)
      · exact reach_trans d h1 (reach_trans d (reach_symm d h) h2)
    · exact Or.inl
  let eqv : Quotient (compSetoid d (insert e F)) ≃ Quotient (compSetoid d F) :=
    { toFun := Quotient.lift (fun v => Quotient.mk (compSetoid d F) v)
        (fun _ _ hxy => Quotient.sound ((hiff _ _).mp hxy))
      invFun := Quotient.lift (fun v => Quotient.mk (compSetoid d (insert e F)) v)
        (fun _ _ hxy => Quotient.sound ((hiff _ _).mpr hxy))
      left_inv := Quotient.ind (fun _ => rfl)
      right_inv := Quotient.ind (fun _ => rfl) }
  exact Fintype.card_congr eqv

omit [DecidableEq V] [Fintype E] in
private lemma numComp_insert_of_not_reach (F : Finset E) (e : E)
    (h : ¬ Reach d F (d e).1 (d e).2) :
    numComp d (insert e F) + 1 = numComp d F := by
  let Q := Quotient (compSetoid d F)
  let Q' := Quotient (compSetoid d (insert e F))
  let c1 : Q := Quotient.mk (compSetoid d F) (d e).1
  let c2 : Q := Quotient.mk (compSetoid d F) (d e).2
  have hc12 : c1 ≠ c2 := fun heq => h (Quotient.exact heq)
  let q : Q → Q' :=
    Quotient.lift (fun v => Quotient.mk (compSetoid d (insert e F)) v)
      (fun _ _ hxy => Quotient.sound (reach_mono d (subset_insert e F) hxy))
  have hqc12 : q c1 = q c2 := Quotient.sound (reach_single d (mem_insert_self e F))
  let f : {x : Q // x ≠ c2} → Q' := fun x => q x.1
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      apply Subtype.ext
      induction x using Quotient.ind with
      | _ u =>
        induction y using Quotient.ind with
        | _ v =>
          have hrel : Reach d (insert e F) u v := Quotient.exact hxy
          rw [reach_insert_iff] at hrel
          rcases hrel with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Quotient.sound h1
          · exact absurd (Quotient.sound (reach_symm d h2)) hy
          · exact absurd (Quotient.sound h1) hx
    · intro z
      induction z using Quotient.ind with
      | _ v =>
        by_cases hv : (Quotient.mk (compSetoid d F) v : Q) = c2
        · refine ⟨⟨c1, hc12⟩, ?_⟩
          show q c1 = Quotient.mk (compSetoid d (insert e F)) v
          rw [hqc12, ← hv]
          rfl
        · exact ⟨⟨Quotient.mk (compSetoid d F) v, hv⟩, rfl⟩
  have hcard1 : Fintype.card Q' = Fintype.card {x : Q // x ≠ c2} :=
    (Fintype.card_of_bijective hbij).symm
  have hcard2 : Fintype.card {x : Q // x ≠ c2} + 1 = Fintype.card Q := by
    rw [Fintype.card_subtype,
      show Finset.univ.filter (fun x : Q => x ≠ c2) = Finset.univ.erase c2 by ext x; simp]
    have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨c1⟩
    rw [Finset.card_erase_of_mem (mem_univ c2), Finset.card_univ]
    omega
  change Fintype.card Q' + 1 = Fintype.card Q
  rw [hcard1, hcard2]

private lemma card_add_numComp_insert_ge (F : Finset E) (e : E) (he : e ∉ F) :
    F.card + numComp d F ≤ (insert e F).card + numComp d (insert e F) := by
  rw [card_insert_of_notMem he]
  by_cases h : Reach d F (d e).1 (d e).2
  · rw [numComp_insert_of_reach d F e h]; omega
  · have := numComp_insert_of_not_reach d F e h; omega

private lemma card_add_numComp_le_of_subset {H F : Finset E} (hHF : H ⊆ F) :
    H.card + numComp d H ≤ F.card + numComp d F := by
  have hsub : H ∪ (F \ H) = F := Finset.union_sdiff_of_subset hHF
  rw [← hsub]
  have hdisj : Disjoint H (F \ H) := disjoint_sdiff
  generalize F \ H = K at hdisj ⊢
  induction K using Finset.induction_on with
  | empty => simp
  | @insert e K heK ih =>
    have hdisj' : Disjoint H K := Disjoint.mono_right (subset_insert e K) hdisj
    have heH : e ∉ H := Finset.disjoint_right.mp hdisj (mem_insert_self e K)
    have heHK : e ∉ H ∪ K := by simp [heH, heK]
    rw [Finset.union_insert]
    exact (ih hdisj').trans (card_add_numComp_insert_ge d (H ∪ K) e heHK)

private lemma card_add_numComp_ge (F : Finset E) :
    Fintype.card V ≤ F.card + numComp d F := by
  have h0 := card_add_numComp_le_of_subset d (Finset.empty_subset F)
  simpa [numComp_empty d] using h0

private def IsForest (F : Finset E) : Prop :=
  F.card + numComp d F = Fintype.card V

private lemma isForest_empty : IsForest d ∅ := by
  simp [IsForest, numComp_empty]

private lemma isForest_subset {H F : Finset E} (hF : IsForest d F) (hHF : H ⊆ F) :
    IsForest d H := by
  have h1 := card_add_numComp_ge d H
  have h2 := card_add_numComp_le_of_subset d hHF
  unfold IsForest at hF ⊢
  omega

private lemma isForest_insert_iff {F : Finset E} (hF : IsForest d F) {e : E} (he : e ∉ F) :
    IsForest d (insert e F) ↔ ¬ Reach d F (d e).1 (d e).2 := by
  unfold IsForest at hF ⊢
  rw [card_insert_of_notMem he]
  by_cases h : Reach d F (d e).1 (d e).2
  · rw [numComp_insert_of_reach d F e h]
    constructor
    · intro heq; omega
    · intro hn; exact absurd h hn
  · have hdrop := numComp_insert_of_not_reach d F e h
    constructor
    · intro _; exact h
    · intro _; omega

private lemma not_reach_erase_of_isForest {F : Finset E} (hF : IsForest d F) {e : E} (he : e ∈ F) :
    ¬ Reach d (F.erase e) (d e).1 (d e).2 := by
  have hFe : IsForest d (F.erase e) := isForest_subset d hF (erase_subset e F)
  have hins : insert e (F.erase e) = F := insert_erase he
  have hnot : e ∉ F.erase e := notMem_erase e F
  exact (isForest_insert_iff d hFe hnot).mp (hins.symm ▸ hF)

private lemma reach_erase_erase {F : Finset E} (hF : IsForest d F) {f g : E}
    (hf : f ∈ F) (hg : g ∈ F) {u v : V}
    (h1 : Reach d (F.erase f) u v) (h2 : Reach d (F.erase g) u v) :
    Reach d ((F.erase f).erase g) u v := by
  by_cases hfg : f = g
  · subst hfg
    simpa [erase_idem] using h1
  by_contra hnot
  let F' := (F.erase f).erase g
  have hFg : F.erase f = insert g F' := by
    rw [insert_erase (mem_erase.mpr ⟨Ne.symm hfg, hg⟩)]
  have hFf : F.erase g = insert f F' := by
    have hcomm : (F.erase f).erase g = (F.erase g).erase f := erase_right_comm
    rw [show F' = (F.erase g).erase f from hcomm,
      insert_erase (mem_erase.mpr ⟨hfg, hf⟩)]
  rw [hFg, reach_insert_iff] at h1
  rw [hFf, reach_insert_iff] at h2
  have h1' : (Reach d F' u (d g).1 ∧ Reach d F' (d g).2 v) ∨
      (Reach d F' u (d g).2 ∧ Reach d F' (d g).1 v) := h1.resolve_left hnot
  have h2' : (Reach d F' u (d f).1 ∧ Reach d F' (d f).2 v) ∨
      (Reach d F' u (d f).2 ∧ Reach d F' (d f).1 v) := h2.resolve_left hnot
  have hf_mem : f ∈ F.erase g := mem_erase.mpr ⟨hfg, hf⟩
  have hsub : F' ⊆ F.erase g := by
    intro x hx
    have hx' := mem_erase.mp hx
    exact mem_erase.mpr ⟨hx'.1, mem_of_mem_erase hx'.2⟩
  have hreach_g : Reach d (F.erase g) (d g).1 (d g).2 := by
    rcases h1' with ⟨hug1, hg2v⟩ | ⟨hug2, hg1v⟩ <;> rcases h2' with ⟨huf1, hf2v⟩ | ⟨huf2, hf1v⟩
    · exact reach_trans d (reach_mono d hsub (reach_trans d (reach_symm d hug1) huf1))
        (reach_trans d (reach_single d hf_mem)
          (reach_mono d hsub (reach_trans d hf2v (reach_symm d hg2v))))
    · exact reach_trans d (reach_mono d hsub (reach_trans d (reach_symm d hug1) huf2))
        (reach_trans d (reach_symm d (reach_single d hf_mem))
          (reach_mono d hsub (reach_trans d hf1v (reach_symm d hg2v))))
    · exact reach_symm d (reach_trans d (reach_mono d hsub (reach_trans d (reach_symm d hug2) huf1))
        (reach_trans d (reach_single d hf_mem)
          (reach_mono d hsub (reach_trans d hf2v (reach_symm d hg1v)))))
    · exact reach_symm d (reach_trans d (reach_mono d hsub (reach_trans d (reach_symm d hug2) huf2))
        (reach_trans d (reach_symm d (reach_single d hf_mem))
          (reach_mono d hsub (reach_trans d hf1v (reach_symm d hg1v)))))
  exact not_reach_erase_of_isForest d hF hg hreach_g

private lemma reach_sdiff_of_forall_erase (K : Finset E) :
    ∀ {F : Finset E}, IsForest d F → ∀ {u v : V}, Reach d F u v →
      (∀ f ∈ K, f ∈ F → Reach d (F.erase f) u v) →
      Reach d (F \ K) u v := by
  induction K using Finset.induction_on with
  | empty =>
    intro F _ u v huv _
    simpa using huv
  | @insert g K hgK ih =>
    intro F hF u v huv hall
    by_cases hgF : g ∈ F
    · have hFg : IsForest d (F.erase g) := isForest_subset d hF (erase_subset g F)
      have huvg : Reach d (F.erase g) u v := hall g (mem_insert_self g K) hgF
      have hall' : ∀ f ∈ K, f ∈ F.erase g → Reach d ((F.erase g).erase f) u v := by
        intro f hfK hfFg
        exact reach_erase_erase d hF hgF (mem_of_mem_erase hfFg) huvg
          (hall f (mem_insert_of_mem hfK) (mem_of_mem_erase hfFg))
      have hres := ih hFg huvg hall'
      have hsdiff : F.erase g \ K = F \ insert g K := by
        ext x
        simp only [mem_sdiff, mem_erase, mem_insert]
        tauto
      rwa [hsdiff] at hres
    · have hsdiff : F \ insert g K = F \ K := by
        ext x
        simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨hxF, hxn⟩; exact ⟨hxF, fun hxK => hxn (Or.inr hxK)⟩
        · rintro ⟨hxF, hxK⟩; exact ⟨hxF, fun h => h.elim (fun heq => hgF (heq ▸ hxF)) hxK⟩
      rw [hsdiff]
      exact ih hF huv (fun f hfK hfF => hall f (mem_insert_of_mem hfK) hfF)

end GraphForest

section TreePacking

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (d : E → V × V)

private def InFunPath (F : Finset E) (e f : E) : Prop :=
  f ∈ F ∧ Reach d F (d e).1 (d e).2 ∧ ¬ Reach d (F.erase f) (d e).1 (d e).2

private lemma balanced_swaps_forest {F : Finset E} (hF : IsForest d F)
    (t : ℕ) (a b : Fin t → E)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha_not : ∀ j, a j ∉ F) (hb_mem : ∀ j, b j ∈ F)
    (hdiag : ∀ j, InFunPath d F (a j) (b j))
    (hno_fwd : ∀ j l : Fin t, j < l → ¬ InFunPath d F (a j) (b l)) :
    let A := Finset.univ.image a
    let B := Finset.univ.image b
    let F' := (F \ B) ∪ A
    IsForest d F' ∧ (∀ u v, Reach d F' u v ↔ Reach d F u v) := by
  intro A B F'
  have hBsub : B ⊆ F := by
    intro x hx
    rcases mem_image.mp hx with ⟨j, _, rfl⟩
    exact hb_mem j
  have hAdisj : Disjoint F A := by
    rw [disjoint_left]
    intro x hxF hxA
    rcases mem_image.mp hxA with ⟨j, _, rfl⟩
    exact ha_not j hxF
  have hcard : F'.card = F.card := by
    have hdisj : Disjoint (F \ B) A := Disjoint.mono_left sdiff_subset hAdisj
    rw [card_union_of_disjoint hdisj, card_sdiff, Finset.inter_eq_left.mpr hBsub]
    have hAc : A.card = t := by
      rw [card_image_of_injective _ ha_inj, card_univ, Fintype.card_fin]
    have hBc : B.card = t := by
      rw [card_image_of_injective _ hb_inj, card_univ, Fintype.card_fin]
    have hBle : B.card ≤ F.card := card_le_card hBsub
    omega
  have hb_reach : ∀ k : ℕ, ∀ (hk : k < t), Reach d F' (d (b ⟨k, hk⟩)).1 (d (b ⟨k, hk⟩)).2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let j : Fin t := ⟨k, hk⟩
      let K : Finset E := (Finset.univ.filter (fun l : Fin t => j < l)).image b
      have hallK : ∀ f ∈ K, f ∈ F → Reach d (F.erase f) (d (a j)).1 (d (a j)).2 := by
        intro f hfK _
        rcases mem_image.mp hfK with ⟨l, hl, rfl⟩
        have hjl : j < l := (mem_filter.mp hl).2
        have hnot := hno_fwd j l hjl
        unfold InFunPath at hnot
        have hreach := (hdiag j).2.1
        by_contra hnr
        exact hnot ⟨hb_mem l, hreach, hnr⟩
      have hreach_sdiff : Reach d (F \ K) (d (a j)).1 (d (a j)).2 :=
        reach_sdiff_of_forall_erase d K hF (hdiag j).2.1 hallK
      have hbj_notK : b j ∉ K := by
        intro hmem
        rcases mem_image.mp hmem with ⟨l, hl, heq⟩
        have hjl : j < l := (mem_filter.mp hl).2
        have : l = j := hb_inj heq
        omega
      have hbj_mem : b j ∈ F \ K := mem_sdiff.mpr ⟨hb_mem j, hbj_notK⟩
      have hnr_erase : ¬ Reach d ((F \ K).erase (b j)) (d (a j)).1 (d (a j)).2 := by
        intro hr
        apply (hdiag j).2.2
        exact reach_mono d (erase_subset_erase (b j) sdiff_subset) hr
      have hins : insert (b j) ((F \ K).erase (b j)) = F \ K := insert_erase hbj_mem
      rw [← hins, reach_insert_iff] at hreach_sdiff
      have hsplit := hreach_sdiff.resolve_left hnr_erase
      have hedge_to_F' : ∀ e ∈ (F \ K).erase (b j), Reach d F' (d e).1 (d e).2 := by
        intro e he
        have hene : e ≠ b j := (mem_erase.mp he).1
        have heFK := mem_sdiff.mp (mem_of_mem_erase he)
        by_cases heB : e ∈ B
        · rcases mem_image.mp heB with ⟨l, _, rfl⟩
          have hlj : l < j := by
            by_contra hnot
            have hle : j ≤ l := not_lt.mp hnot
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact hene rfl
            · exact heFK.2 (mem_image.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩)
          exact ih l.val hlj l.isLt
        · exact reach_single d (mem_union_left A (mem_sdiff.mpr ⟨heFK.1, heB⟩))
      have haj_reach : Reach d F' (d (a j)).1 (d (a j)).2 :=
        reach_single d (mem_union_right (F \ B) (mem_image.mpr ⟨j, mem_univ _, rfl⟩))
      rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact reach_trans d
          (reach_symm d (reach_of_forall_edge_reach d hedge_to_F' h1))
          (reach_trans d haj_reach (reach_symm d (reach_of_forall_edge_reach d hedge_to_F' h2)))
      · exact reach_trans d
          (reach_of_forall_edge_reach d hedge_to_F' h2)
          (reach_trans d (reach_symm d haj_reach) (reach_of_forall_edge_reach d hedge_to_F' h1))
  have hF_to_F' : ∀ u v, Reach d F u v → Reach d F' u v := by
    apply reach_of_forall_edge_reach d
    intro e he
    by_cases heB : e ∈ B
    · rcases mem_image.mp heB with ⟨j, _, rfl⟩
      exact hb_reach j.val j.isLt
    · exact reach_single d (mem_union_left A (mem_sdiff.mpr ⟨he, heB⟩))
  have hle_nc : numComp d F' ≤ numComp d F := numComp_le_of_reach_le d hF_to_F'
  have hge_tot : Fintype.card V ≤ F'.card + numComp d F' := card_add_numComp_ge d F'
  have hF_eq : F.card + numComp d F = Fintype.card V := hF
  have hnc_eq : numComp d F' = numComp d F := by omega
  have hF'_forest : IsForest d F' := by unfold IsForest; omega
  exact ⟨hF'_forest, reach_eq_of_reach_le_of_numComp_eq d hF_to_F' hnc_eq⟩

private def AuxArc (F0 F1 : Finset E) (e f : E) : Prop :=
  (e ∉ F0 ∧ InFunPath d F0 e f) ∨ (e ∉ F1 ∧ InFunPath d F1 e f)

private def IsStart (F0 F1 : Finset E) (e : E) : Prop :=
  e ∉ F0 ∧ e ∉ F1

private def IsTarget (F0 F1 : Finset E) (e : E) : Prop :=
  (e ∉ F0 ∧ ¬ Reach d F0 (d e).1 (d e).2) ∨ (e ∉ F1 ∧ ¬ Reach d F1 (d e).1 (d e).2)

private lemma augment_of_path {F0 F1 : Finset E}
    (hF0 : IsForest d F0) (hF1 : IsForest d F1) (hdisj : Disjoint F0 F1)
    (hex : ∃ s t : E, IsStart F0 F1 s ∧ IsTarget d F0 F1 t ∧
      Relation.ReflTransGen (AuxArc d F0 F1) s t) :
    ∃ F0' F1' : Finset E, IsForest d F0' ∧ IsForest d F1' ∧ Disjoint F0' F1' ∧
      F0.card + F1.card < F0'.card + F1'.card := by
  -- Express existence of a path as a finite list `L` with `L.IsChain (AuxArc d F0 F1)`
  have hexL : ∃ n : ℕ, ∃ L : List E, ∃ hlen : L.length = n + 1,
      IsStart F0 F1 (L[0]'(by omega)) ∧
      IsTarget d F0 F1 (L[n]'(by omega)) ∧
      L.IsChain (AuxArc d F0 F1) := by
    obtain ⟨s, t, hs, ht, hrt⟩ := hex
    have hbuild : ∀ {x y : E}, Relation.ReflTransGen (AuxArc d F0 F1) x y →
        ∃ L : List E, ∃ hne : L ≠ [], L.head hne = x ∧ L.getLast hne = y ∧
          L.IsChain (AuxArc d F0 F1) := by
      intro x y hxy
      induction hxy using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact ⟨[y], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton y⟩
      | head hab _ ih =>
        obtain ⟨L, hne, hhead, hlast, hch⟩ := ih
        cases L with
        | nil => exact absurd rfl hne
        | cons z zs =>
          simp only [List.head_cons] at hhead
          subst hhead
          refine ⟨_ :: z :: zs, List.cons_ne_nil _ _, rfl, ?_, List.isChain_cons_cons.mpr ⟨hab, hch⟩⟩
          simpa using hlast
    obtain ⟨L, hne, hhead, hlast, hch⟩ := hbuild hrt
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
    refine ⟨L.length - 1, L, by omega, ?_, ?_, hch⟩
    · have : L[0]'(by omega) = L.head hne := (List.head_eq_getElem hne).symm
      rw [this, hhead]; exact hs
    · have : L[L.length - 1]'(by omega) = L.getLast hne := (List.getLast_eq_getElem hne).symm
      rw [this, hlast]; exact ht
  obtain ⟨L, hLlen, hhead, hlast, hchain⟩ := Nat.find_spec hexL
  have hmin : ∀ k < Nat.find hexL, ¬ ∃ L' : List E, ∃ hlen : L'.length = k + 1,
      IsStart F0 F1 (L'[0]'(by omega)) ∧
      IsTarget d F0 F1 (L'[k]'(by omega)) ∧
      L'.IsChain (AuxArc d F0 F1) :=
    fun k hk => Nat.find_min hexL hk
  generalize Nat.find hexL = m at hLlen hhead hlast hchain hmin
  let g : Fin (m + 1) → E := fun i => L[i.val]'(by omega)
  have hg0 : IsStart F0 F1 (g ⟨0, by omega⟩) := hhead
  have hgm : IsTarget d F0 F1 (g ⟨m, by omega⟩) := hlast
  have hstep : ∀ i : ℕ, (hi : i + 1 < m + 1) →
      AuxArc d F0 F1 (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩) := by
    intro i hi
    exact List.isChain_iff_getElem.mp hchain i (by omega)
  -- Base case m = 0: single edge in Start ∩ Target
  by_cases hm0 : m = 0
  · subst hm0
    rcases hgm with ⟨hn0, hnr0⟩ | ⟨hn1, hnr1⟩
    · refine ⟨insert (g ⟨0, by omega⟩) F0, F1, (isForest_insert_iff d hF0 hn0).mpr hnr0, hF1,
        Finset.disjoint_insert_left.mpr ⟨hg0.2, hdisj⟩, ?_⟩
      rw [card_insert_of_notMem hn0]; omega
    · refine ⟨F0, insert (g ⟨0, by omega⟩) F1, hF0, (isForest_insert_iff d hF1 hn1).mpr hnr1,
        Finset.disjoint_insert_right.mpr ⟨hg0.1, hdisj⟩, ?_⟩
      rw [card_insert_of_notMem hn1]; omega
  -- Helper: no shortcut arc from i to j with i + 1 < j
  have hno_chord : ∀ (i j : Fin (m + 1)), i.val + 1 < j.val → ¬ AuxArc d F0 F1 (g i) (g j) := by
    intro i j hij harc
    let L' : List E := L.take (i.val + 1) ++ L.drop j.val
    have htake_len : (L.take (i.val + 1)).length = i.val + 1 := by simp [hLlen]; omega
    have hL'len : L'.length = (i.val + 1 + (m + 1 - j.val) - 1) + 1 := by
      simp only [L', List.length_append, List.length_take, List.length_drop, hLlen]
      omega
    have hklt : i.val + 1 + (m + 1 - j.val) - 1 < m := by omega
    apply hmin _ hklt
    refine ⟨L', hL'len, ?_, ?_, ?_⟩
    · have h0 : L'[0]'(by omega) = L[0]'(by omega) := by
        simp [L', List.getElem_append_left (by omega : 0 < (L.take (i.val + 1)).length)]
      rw [h0]; exact hhead
    · have hlast' : L'[i.val + 1 + (m + 1 - j.val) - 1]'(by omega) = L[m]'(by omega) := by
        have hge : (L.take (i.val + 1)).length ≤ i.val + 1 + (m + 1 - j.val) - 1 := by omega
        simp only [L', List.getElem_append_right hge, htake_len, List.getElem_drop]
        congr 1; omega
      rw [hlast']; exact hlast
    · rw [List.isChain_iff_getElem]
      intro idx hidx
      by_cases h1 : idx + 1 < i.val + 1
      · have hL1 : L'[idx] = L[idx]'(by omega) := by
          simp [L', List.getElem_append_left (by omega : idx < (L.take (i.val + 1)).length)]
        have hL2 : L'[idx + 1] = L[idx + 1]'(by omega) := by
          simp [L', List.getElem_append_left (by omega : idx + 1 < (L.take (i.val + 1)).length)]
        rw [hL1, hL2]
        exact List.isChain_iff_getElem.mp hchain idx (by omega)
      · by_cases h2 : idx = i.val
        · have hL1 : L'[idx] = L[i.val]'(by omega) := by
            simp [L', h2, List.getElem_append_left (by omega : i.val < (L.take (i.val + 1)).length)]
          have hL2 : L'[idx + 1] = L[j.val]'(by omega) := by
            have hge : (L.take (i.val + 1)).length ≤ idx + 1 := by omega
            dsimp only [L']
            rw [List.getElem_append_right hge]
            simp [htake_len, h2]
          rw [hL1, hL2]
          exact harc
        · have hge1 : (L.take (i.val + 1)).length ≤ idx := by omega
          have hge2 : (L.take (i.val + 1)).length ≤ idx + 1 := by omega
          have hL1 : L'[idx] = L[j.val + (idx - (i.val + 1))]'(by omega) := by
            simp [L', List.getElem_append_right hge1, htake_len]
          have hL2 : L'[idx + 1] = L[j.val + (idx - (i.val + 1)) + 1]'(by omega) := by
            simp only [L', List.getElem_append_right hge2, htake_len, List.getElem_drop]
            congr 1
            omega
          rw [hL1, hL2]
          exact List.isChain_iff_getElem.mp hchain (j.val + (idx - (i.val + 1))) (by omega)
  -- Helper: g is injective (minimality implies Nodup)
  have hg_inj : Function.Injective g := by
    have hlt_false : ∀ i j : Fin (m + 1), i < j → g i = g j → False := by
      intro i j hlt heq
      let L' : List E := L.take i.val ++ L.drop j.val
      have htake_len : (L.take i.val).length = i.val := by simp [hLlen]
      have hL'len : L'.length = (i.val + (m + 1 - j.val) - 1) + 1 := by
        simp only [L', List.length_append, List.length_take, List.length_drop, hLlen]
        omega
      have hklt : i.val + (m + 1 - j.val) - 1 < m := by omega
      apply hmin _ hklt
      refine ⟨L', hL'len, ?_, ?_, ?_⟩
      · by_cases hi0 : i.val = 0
        · have h0 : L'[0]'(by omega) = g j := by
            simp [L', hi0, g]
          rw [h0, ← heq]
          have : g i = g ⟨0, by omega⟩ := congrArg g (Fin.ext hi0)
          rw [this]
          exact hg0
        · have h0 : L'[0]'(by omega) = L[0]'(by omega) := by
            simp [L', List.getElem_append_left (by omega : 0 < (L.take i.val).length)]
          rw [h0]; exact hhead
      · have hlast' : L'[i.val + (m + 1 - j.val) - 1]'(by omega) = L[m]'(by omega) := by
          have hge : (L.take i.val).length ≤ i.val + (m + 1 - j.val) - 1 := by omega
          simp only [L', List.getElem_append_right hge, htake_len, List.getElem_drop]
          congr 1; omega
        rw [hlast']; exact hlast
      · rw [List.isChain_iff_getElem]
        intro idx hidx
        by_cases h1 : idx + 1 < i.val
        · have hL1 : L'[idx] = L[idx]'(by omega) := by
            simp [L', List.getElem_append_left (by omega : idx < (L.take i.val).length)]
          have hL2 : L'[idx + 1] = L[idx + 1]'(by omega) := by
            simp [L', List.getElem_append_left (by omega : idx + 1 < (L.take i.val).length)]
          rw [hL1, hL2]
          exact List.isChain_iff_getElem.mp hchain idx (by omega)
        · by_cases h2 : idx + 1 = i.val
          · have hL1 : L'[idx] = L[idx]'(by omega) := by
              simp [L', List.getElem_append_left (by omega : idx < (L.take i.val).length)]
            have hL2 : L'[idx + 1] = g j := by
              have hge : (L.take i.val).length ≤ idx + 1 := by omega
              dsimp only [L', g]
              rw [List.getElem_append_right hge]
              simp [htake_len, h2]
            rw [hL1, hL2, ← heq]
            have hstep' := List.isChain_iff_getElem.mp hchain idx (by omega)
            simpa [g, h2] using hstep'
          · have hge1 : (L.take i.val).length ≤ idx := by omega
            have hge2 : (L.take i.val).length ≤ idx + 1 := by omega
            have hL1 : L'[idx] = L[j.val + (idx - i.val)]'(by omega) := by
              simp [L', List.getElem_append_right hge1, htake_len]
            have hL2 : L'[idx + 1] = L[j.val + (idx - i.val) + 1]'(by omega) := by
              simp only [L', List.getElem_append_right hge2, htake_len, List.getElem_drop]
              congr 1; omega
            rw [hL1, hL2]
            exact List.isChain_iff_getElem.mp hchain (j.val + (idx - i.val)) (by omega)
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_false i j hlt heq
    · exact hlt_false j i hgt heq.symm
  -- Core augmentation assuming the first step enters F0 (symmetric otherwise)
  have hmain_oriented :
      ∀ (G0 G1 : Finset E), IsForest d G0 → IsForest d G1 → Disjoint G0 G1 →
        IsStart G0 G1 (g ⟨0, by omega⟩) →
        IsTarget d G0 G1 (g ⟨m, by omega⟩) →
        (∀ i : ℕ, (hi : i + 1 < m + 1) → AuxArc d G0 G1 (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩)) →
        (∀ (i j : Fin (m + 1)), i.val + 1 < j.val → ¬ AuxArc d G0 G1 (g i) (g j)) →
        InFunPath d G0 (g ⟨0, by omega⟩) (g ⟨1, by omega⟩) →
        ∃ G0' G1' : Finset E, IsForest d G0' ∧ IsForest d G1' ∧ Disjoint G0' G1' ∧
          G0.card + G1.card < G0'.card + G1'.card := by
    intro G0 G1 hG0 hG1 hGdisj hGs hGt hGstep hGnochord hfirst0
    -- Prove strict alternation along g
    have halt : ∀ k : ℕ, (hk : k < m + 1) →
        (k = 0 → g ⟨k, hk⟩ ∉ G0 ∧ g ⟨k, hk⟩ ∉ G1) ∧
        (k % 2 = 1 → g ⟨k, hk⟩ ∈ G0 ∧ g ⟨k, hk⟩ ∉ G1 ∧
          InFunPath d G0 (g ⟨k - 1, by omega⟩) (g ⟨k, hk⟩)) ∧
        (0 < k → k % 2 = 0 → g ⟨k, hk⟩ ∈ G1 ∧ g ⟨k, hk⟩ ∉ G0 ∧
          InFunPath d G1 (g ⟨k - 1, by omega⟩) (g ⟨k, hk⟩)) := by
      intro k
      induction k with
      | zero =>
        intro hk
        exact ⟨fun _ => hGs, fun h => by omega, fun h => by omega⟩
      | succ k ih =>
        intro hk
        refine ⟨fun h => by omega, ?_, ?_⟩
        · intro hodd
          by_cases hk0 : k = 0
          · subst hk0
            have hmem0 : g ⟨1, hk⟩ ∈ G0 := hfirst0.1
            exact ⟨hmem0, Finset.disjoint_left.mp hGdisj hmem0, hfirst0⟩
          · have hprev := (ih (by omega)).2.2 (by omega) (by omega)
            have harc := hGstep k hk
            rcases harc with ⟨_, hfp0⟩ | ⟨hn1, _⟩
            · exact ⟨hfp0.1, Finset.disjoint_left.mp hGdisj hfp0.1, by simpa using hfp0⟩
            · exact absurd hprev.1 hn1
        · intro _ heven
          have hprev := (ih (by omega)).2.1 (by omega)
          have harc := hGstep k hk
          rcases harc with ⟨hn0, _⟩ | ⟨_, hfp1⟩
          · exact absurd hprev.1 hn0
          · exact ⟨hfp1.1, Finset.disjoint_right.mp hGdisj hfp1.1, by simpa using hfp1⟩
    -- Define swapped edge sets uniformly:
    -- Even indices: A0 = {g (2j) | 2j ≤ m}, B1 = {g (2j+2) | 2j+2 ≤ m}
    -- Odd indices:  B0 = A1 = {g (2j+1) | 2j+1 ≤ m}
    let idxEven : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => i.val % 2 = 0)
    let idxOdd : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => i.val % 2 = 1)
    let idxEvenPos : Finset (Fin (m + 1)) := Finset.univ.filter (fun i => 0 < i.val ∧ i.val % 2 = 0)
    let A0 : Finset E := idxEven.image g
    let B0 : Finset E := idxOdd.image g
    let A1 : Finset E := B0
    let B1 : Finset E := idxEvenPos.image g
    let G0' : Finset E := (G0 \ B0) ∪ A0
    let G1' : Finset E := (G1 \ B1) ∪ A1
    have hB0_sub : B0 ⊆ G0 := by
      intro x hx
      rcases mem_image.mp hx with ⟨i, hi, rfl⟩
      exact ((halt i.val i.isLt).2.1 (mem_filter.mp hi).2).1
    have hB1_sub : B1 ⊆ G1 := by
      intro x hx
      rcases mem_image.mp hx with ⟨i, hi, rfl⟩
      have hfi := (mem_filter.mp hi).2
      exact ((halt i.val i.isLt).2.2 hfi.1 hfi.2).1
    have hA0_notG0 : ∀ x ∈ A0, x ∉ G0 := by
      intro x hx
      rcases mem_image.mp hx with ⟨i, hi, rfl⟩
      have hev := (mem_filter.mp hi).2
      by_cases hi0 : i.val = 0
      · exact ((halt i.val i.isLt).1 hi0).1
      · exact ((halt i.val i.isLt).2.2 (by omega) hev).2.1
    have hA1_notG1 : ∀ x ∈ A1, x ∉ G1 := by
      intro x hx
      rcases mem_image.mp hx with ⟨i, hi, rfl⟩
      exact ((halt i.val i.isLt).2.1 (mem_filter.mp hi).2).2.1
    have hA0_eq_ins : A0 = insert (g ⟨0, by omega⟩) B1 := by
      ext x
      simp only [A0, B1, idxEven, idxEvenPos, mem_insert, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hev, rfl⟩
        by_cases hi0 : i.val = 0
        · left; exact congrArg g (Fin.ext hi0)
        · right; exact ⟨i, ⟨by omega, hev⟩, rfl⟩
      · rintro (rfl | ⟨i, ⟨_, hev⟩, rfl⟩)
        · exact ⟨⟨0, by omega⟩, by simp, rfl⟩
        · exact ⟨i, hev, rfl⟩
    have hg0_notB1 : g ⟨0, by omega⟩ ∉ B1 := by
      intro hmem
      rcases mem_image.mp hmem with ⟨i, hi, heq⟩
      have : i = ⟨0, by omega⟩ := hg_inj heq
      have hpos := (mem_filter.mp hi).2.1
      rw [this] at hpos
      dsimp at hpos
      omega
    have hdisj' : Disjoint G0' G1' := by
      rw [disjoint_left]
      intro x hx0 hx1
      rcases mem_union.mp hx0 with hx0' | hxA0 <;> rcases mem_union.mp hx1 with hx1' | hxA1
      · exact Finset.disjoint_left.mp hGdisj (mem_sdiff.mp hx0').1 (mem_sdiff.mp hx1').1
      · exact (mem_sdiff.mp hx0').2 hxA1
      · rw [hA0_eq_ins, mem_insert] at hxA0
        rcases hxA0 with rfl | hxB1
        · exact hGs.2 (mem_sdiff.mp hx1').1
        · exact (mem_sdiff.mp hx1').2 hxB1
      · rcases mem_image.mp hxA0 with ⟨i, hi, rfl⟩
        rcases mem_image.mp hxA1 with ⟨j, hj, heq⟩
        have hij := hg_inj heq
        have h1 := (mem_filter.mp hi).2
        have h2 := (mem_filter.mp hj).2
        rw [hij] at h2
        omega
    have hcard_gt : G0.card + G1.card < G0'.card + G1'.card := by
      have hd0 : Disjoint (G0 \ B0) A0 :=
        disjoint_left.mpr (fun x hx hxA => hA0_notG0 x hxA (mem_sdiff.mp hx).1)
      have hd1 : Disjoint (G1 \ B1) A1 :=
        disjoint_left.mpr (fun x hx hxA => hA1_notG1 x hxA (mem_sdiff.mp hx).1)
      rw [card_union_of_disjoint hd0, card_union_of_disjoint hd1,
        card_sdiff, Finset.inter_eq_left.mpr hB0_sub,
        card_sdiff, Finset.inter_eq_left.mpr hB1_sub,
        hA0_eq_ins, card_insert_of_notMem hg0_notB1]
      have hle0 : B0.card ≤ G0.card := card_le_card hB0_sub
      have hle1 : B1.card ≤ G1.card := card_le_card hB1_sub
      change G0.card + G1.card < (G0.card - B0.card) + (B1.card + 1) + ((G1.card - B1.card) + B0.card)
      omega
    -- Now verify both G0' and G1' are forests by splitting on parity of m
    by_cases hm_even : m % 2 = 0
    · -- m = 2t (t ≥ 1): G0' gets t balanced swaps + g m; G1' gets t balanced swaps
      let t := m / 2
      have hmt : m = 2 * t := by omega
      -- G0'': balanced swaps (g (2j), g (2j+1)) for j : Fin t
      let a0 : Fin t → E := fun j => g ⟨2 * j.val, by omega⟩
      let b0 : Fin t → E := fun j => g ⟨2 * j.val + 1, by omega⟩
      have hbal0 := balanced_swaps_forest d hG0 t a0 b0
        (fun i j h => Fin.ext (by have := congrArg Fin.val (hg_inj h); dsimp at this; omega))
        (fun i j h => Fin.ext (by have := congrArg Fin.val (hg_inj h); dsimp at this; omega))
        (fun j => by
          by_cases hj0 : j.val = 0
          · exact ((halt (2 * j.val) (by omega)).1 (by omega)).1
          · exact ((halt (2 * j.val) (by omega)).2.2 (by omega) (by omega)).2.1)
        (fun j => ((halt (2 * j.val + 1) (by omega)).2.1 (by omega)).1)
        (fun j => by
          have := ((halt (2 * j.val + 1) (by omega)).2.1 (by omega)).2.2
          simpa [a0, b0] using this)
        (fun j l hjl hfp => by
          apply hGnochord ⟨2 * j.val, by omega⟩ ⟨2 * l.val + 1, by omega⟩ (by dsimp; omega)
          left
          refine ⟨?_, hfp⟩
          by_cases hj0 : j.val = 0
          · exact ((halt (2 * j.val) (by omega)).1 (by omega)).1
          · exact ((halt (2 * j.val) (by omega)).2.2 (by omega) (by omega)).2.1)
      have hG0'_eq : G0' = insert (g ⟨m, by omega⟩) ((G0 \ Finset.univ.image b0) ∪ Finset.univ.image a0) := by
        have hB0_eq : B0 = Finset.univ.image b0 := by
          ext x
          simp only [B0, idxOdd, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨⟨i.val / 2, by omega⟩, congrArg g (Fin.ext (by dsimp; omega))⟩
          · rintro ⟨j, rfl⟩
            exact ⟨⟨2 * j.val + 1, by omega⟩, by dsimp; omega, rfl⟩
        have hA0_eq : A0 = insert (g ⟨m, by omega⟩) (Finset.univ.image a0) := by
          ext x
          simp only [A0, idxEven, mem_insert, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            by_cases him : i.val = m
            · left; exact congrArg g (Fin.ext him)
            · right; exact ⟨⟨i.val / 2, by omega⟩, congrArg g (Fin.ext (by dsimp; omega))⟩
          · rintro (rfl | ⟨j, rfl⟩)
            · exact ⟨⟨m, by omega⟩, hm_even, rfl⟩
            · exact ⟨⟨2 * j.val, by omega⟩, by dsimp; omega, rfl⟩
        simp only [G0', hB0_eq, hA0_eq, Finset.union_insert]
      have hgm_not : g ⟨m, by omega⟩ ∉ (G0 \ Finset.univ.image b0) ∪ Finset.univ.image a0 := by
        intro hmem
        rcases mem_union.mp hmem with h1 | h2
        · have hnot0 := ((halt m (by omega)).2.2 (by omega) hm_even).2.1
          exact hnot0 (mem_sdiff.mp h1).1
        · rcases mem_image.mp h2 with ⟨j, _, heq⟩
          have := congrArg Fin.val (hg_inj heq)
          dsimp at this
          omega
      have hgm_nr0 : ¬ Reach d G0 (d (g ⟨m, by omega⟩)).1 (d (g ⟨m, by omega⟩)).2 := by
        have hgm1 := ((halt m (by omega)).2.2 (by omega) hm_even).1
        rcases hGt with ⟨_, hnr⟩ | ⟨hn1, _⟩
        · exact hnr
        · exact absurd hgm1 hn1
      have hG0'_forest : IsForest d G0' := by
        rw [hG0'_eq]
        refine (isForest_insert_iff d hbal0.1 hgm_not).mpr ?_
        rw [hbal0.2]
        exact hgm_nr0
      -- G1': balanced swaps (g (2j+1), g (2j+2)) for j : Fin t
      let a1 : Fin t → E := fun j => g ⟨2 * j.val + 1, by omega⟩
      let b1 : Fin t → E := fun j => g ⟨2 * j.val + 2, by omega⟩
      have hbal1 := balanced_swaps_forest d hG1 t a1 b1
        (fun i j h => Fin.ext (by have := congrArg Fin.val (hg_inj h); dsimp at this; omega))
        (fun i j h => Fin.ext (by have := congrArg Fin.val (hg_inj h); dsimp at this; omega))
        (fun j => ((halt (2 * j.val + 1) (by omega)).2.1 (by omega)).2.1)
        (fun j => ((halt (2 * j.val + 2) (by omega)).2.2 (by omega) (by omega)).1)
        (fun j => by
          have := ((halt (2 * j.val + 2) (by omega)).2.2 (by omega) (by omega)).2.2
          simpa [a1, b1] using this)
        (fun j l hjl hfp => by
          apply hGnochord ⟨2 * j.val + 1, by omega⟩ ⟨2 * l.val + 2, by omega⟩ (by dsimp; omega)
          right
          exact ⟨((halt (2 * j.val + 1) (by omega)).2.1 (by omega)).2.1, hfp⟩)
      have hG1'_eq : G1' = (G1 \ Finset.univ.image b1) ∪ Finset.univ.image a1 := by
        have hB1_eq : B1 = Finset.univ.image b1 := by
          ext x
          simp only [B1, idxEvenPos, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨i, ⟨hpos, hev⟩, rfl⟩
            exact ⟨⟨(i.val - 2) / 2, by omega⟩, congrArg g (Fin.ext (by dsimp; omega))⟩
          · rintro ⟨j, rfl⟩
            exact ⟨⟨2 * j.val + 2, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩
        have hA1_eq : A1 = Finset.univ.image a1 := by
          ext x
          simp only [A1, B0, idxOdd, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨⟨i.val / 2, by omega⟩, congrArg g (Fin.ext (by dsimp; omega))⟩
          · rintro ⟨j, rfl⟩
            exact ⟨⟨2 * j.val + 1, by omega⟩, by dsimp; omega, rfl⟩
        simp only [G1', hB1_eq, hA1_eq]
      have hG1'_forest : IsForest d G1' := hG1'_eq ▸ hbal1.1
      exact ⟨G0', G1', hG0'_forest, hG1'_forest, hdisj', hcard_gt⟩
    · -- m = 2t + 1: G0' gets (t+1) balanced swaps; G1' gets t balanced swaps + g m
      let t := m / 2
      have hmt : m = 2 * t + 1 := by omega
      let a0 : Fin (t + 1) → E := fun j => g ⟨2 * j.val, by omega⟩
      let b0 : Fin (t + 1) → E := fun j => g ⟨2 * j.val + 1, by omega⟩
      have hbal0 := balanced_swaps_forest d hG0 (t + 1) a0 b0
        (fun i j h => Fin.ext (by have := congrArg Fin.val (hg_inj h); dsimp at this; omega))
        (fun i j h => Fin.ext (by have := congrArg Fin.val (hg_inj h); dsimp at this; omega))
        (fun j => by
          by_cases hj0 : j.val = 0
          · exact ((halt (2 * j.val) (by omega)).1 (by omega)).1
          · exact ((halt (2 * j.val) (by omega)).2.2 (by omega) (by omega)).2.1)
        (fun j => ((halt (2 * j.val + 1) (by omega)).2.1 (by omega)).1)
        (fun j => by
          have := ((halt (2 * j.val + 1) (by omega)).2.1 (by omega)).2.2
          simpa [a0, b0] using this)
        (fun j l hjl hfp => by
          apply hGnochord ⟨2 * j.val, by omega⟩ ⟨2 * l.val + 1, by omega⟩ (by dsimp; omega)
          left
          refine ⟨?_, hfp⟩
          by_cases hj0 : j.val = 0
          · exact ((halt (2 * j.val) (by omega)).1 (by omega)).1
          · exact ((halt (2 * j.val) (by omega)).2.2 (by omega) (by omega)).2.1)
      have hG0'_eq : G0' = (G0 \ Finset.univ.image b0) ∪ Finset.univ.image a0 := by
        have hB0_eq : B0 = Finset.univ.image b0 := by
          ext x
          simp only [B0, idxOdd, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨⟨i.val / 2, by omega⟩, congrArg g (Fin.ext (by dsimp; omega))⟩
          · rintro ⟨j, rfl⟩
            exact ⟨⟨2 * j.val + 1, by omega⟩, by dsimp; omega, rfl⟩
        have hA0_eq : A0 = Finset.univ.image a0 := by
          ext x
          simp only [A0, idxEven, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨⟨i.val / 2, by omega⟩, congrArg g (Fin.ext (by dsimp; omega))⟩
          · rintro ⟨j, rfl⟩
            exact ⟨⟨2 * j.val, by omega⟩, by dsimp; omega, rfl⟩
        simp only [G0', hB0_eq, hA0_eq]
      have hG0'_forest : IsForest d G0' := hG0'_eq ▸ hbal0.1
      let a1 : Fin t → E := fun j => g ⟨2 * j.val + 1, by omega⟩
      let b1 : Fin t → E := fun j => g ⟨2 * j.val + 2, by omega⟩
      have hbal1 := balanced_swaps_forest d hG1 t a1 b1
        (fun i j h => Fin.ext (by have := congrArg Fin.val (hg_inj h); dsimp at this; omega))
        (fun i j h => Fin.ext (by have := congrArg Fin.val (hg_inj h); dsimp at this; omega))
        (fun j => ((halt (2 * j.val + 1) (by omega)).2.1 (by omega)).2.1)
        (fun j => ((halt (2 * j.val + 2) (by omega)).2.2 (by omega) (by omega)).1)
        (fun j => by
          have := ((halt (2 * j.val + 2) (by omega)).2.2 (by omega) (by omega)).2.2
          simpa [a1, b1] using this)
        (fun j l hjl hfp => by
          apply hGnochord ⟨2 * j.val + 1, by omega⟩ ⟨2 * l.val + 2, by omega⟩ (by dsimp; omega)
          right
          exact ⟨((halt (2 * j.val + 1) (by omega)).2.1 (by omega)).2.1, hfp⟩)
      have hG1'_eq : G1' = insert (g ⟨m, by omega⟩) ((G1 \ Finset.univ.image b1) ∪ Finset.univ.image a1) := by
        have hB1_eq : B1 = Finset.univ.image b1 := by
          ext x
          simp only [B1, idxEvenPos, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨i, ⟨hpos, hev⟩, rfl⟩
            exact ⟨⟨(i.val - 2) / 2, by omega⟩, congrArg g (Fin.ext (by dsimp; omega))⟩
          · rintro ⟨j, rfl⟩
            exact ⟨⟨2 * j.val + 2, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩
        have hA1_eq : A1 = insert (g ⟨m, by omega⟩) (Finset.univ.image a1) := by
          ext x
          simp only [A1, B0, idxOdd, mem_insert, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            by_cases him : i.val = m
            · left; exact congrArg g (Fin.ext him)
            · right; exact ⟨⟨i.val / 2, by omega⟩, congrArg g (Fin.ext (by dsimp; omega))⟩
          · rintro (rfl | ⟨j, rfl⟩)
            · exact ⟨⟨m, by omega⟩, by dsimp; omega, rfl⟩
            · exact ⟨⟨2 * j.val + 1, by omega⟩, by dsimp; omega, rfl⟩
        simp only [G1', hB1_eq, hA1_eq, Finset.union_insert]
      have hgm_not : g ⟨m, by omega⟩ ∉ (G1 \ Finset.univ.image b1) ∪ Finset.univ.image a1 := by
        intro hmem
        rcases mem_union.mp hmem with h1 | h2
        · have hnot1 := ((halt m (by omega)).2.1 (by omega)).2.1
          exact hnot1 (mem_sdiff.mp h1).1
        · rcases mem_image.mp h2 with ⟨j, _, heq⟩
          have := congrArg Fin.val (hg_inj heq)
          dsimp at this
          omega
      have hgm_nr1 : ¬ Reach d G1 (d (g ⟨m, by omega⟩)).1 (d (g ⟨m, by omega⟩)).2 := by
        have hgm0 := ((halt m (by omega)).2.1 (by omega)).1
        rcases hGt with ⟨hn0, _⟩ | ⟨_, hnr⟩
        · exact absurd hgm0 hn0
        · exact hnr
      have hG1'_forest : IsForest d G1' := by
        rw [hG1'_eq]
        refine (isForest_insert_iff d hbal1.1 hgm_not).mpr ?_
        rw [hbal1.2]
        exact hgm_nr1
      exact ⟨G0', G1', hG0'_forest, hG1'_forest, hdisj', hcard_gt⟩
  -- Dispatch on whether the first arc uses F0 or F1
  have h01 := hstep 0 (by omega)
  rcases h01 with ⟨_, hfp0⟩ | ⟨_, hfp1⟩
  · exact hmain_oriented F0 F1 hF0 hF1 hdisj hg0 hgm hstep hno_chord hfp0
  · have hswap_arc : ∀ x y, AuxArc d F0 F1 x y ↔ AuxArc d F1 F0 x y := by
      intro x y; unfold AuxArc; tauto
    have hswap_st : IsStart F1 F0 (g ⟨0, by omega⟩) := ⟨hg0.2, hg0.1⟩
    have hswap_tg : IsTarget d F1 F0 (g ⟨m, by omega⟩) := by unfold IsTarget at hgm ⊢; tauto
    obtain ⟨G1', G0', h1', h0', hd', hlt'⟩ :=
      hmain_oriented F1 F0 hF1 hF0 hdisj.symm hswap_st hswap_tg
        (fun i hi => (hswap_arc _ _).mp (hstep i hi))
        (fun i j hij h => hno_chord i j hij ((hswap_arc _ _).mpr h))
        hfp1
    exact ⟨G0', G1', h0', h1', hd'.symm, by omega⟩

omit [DecidableEq V] in
private lemma cross_edges_ge_two_mul_numComp
    (h4 : ∀ s : V → Bool, (∃ u, s u = true) → (∃ w, s w = false) →
      4 ≤ (Finset.univ.filter (fun e => s (d e).1 ≠ s (d e).2)).card)
    (H : Finset E) (hr : 2 ≤ numComp d H) :
    2 * numComp d H ≤
      (Finset.univ.filter (fun e : E => ¬ Reach d H (d e).1 (d e).2)).card := by
  let Q := Quotient (compSetoid d H)
  let q : V → Q := Quotient.mk (compSetoid d H)
  have hcut_ge : ∀ c : Q, 4 ≤ (Finset.univ.filter (fun e : E =>
      decide (q (d e).1 = c) ≠ decide (q (d e).2 = c))).card := by
    intro c
    obtain ⟨u, rfl⟩ := Quotient.exists_rep c
    have hne : ∃ c' : Q, c' ≠ q u := by
      by_contra hall
      push Not at hall
      have hsub : Subsingleton Q := ⟨fun a b => (hall a).trans (hall b).symm⟩
      have hle1 : Fintype.card Q ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      change 2 ≤ Fintype.card Q at hr
      omega
    obtain ⟨c', hc'⟩ := hne
    obtain ⟨w, rfl⟩ := Quotient.exists_rep c'
    exact h4 (fun v => decide (q v = q u)) ⟨u, decide_eq_true rfl⟩ ⟨w, decide_eq_false hc'⟩
  have hsum_ge : 4 * numComp d H ≤
      ∑ c : Q, (Finset.univ.filter (fun e : E =>
        decide (q (d e).1 = c) ≠ decide (q (d e).2 = c))).card := by
    have := Finset.sum_le_sum (s := (Finset.univ : Finset Q)) (fun c _ => hcut_ge c)
    simpa [numComp, Finset.sum_const, smul_eq_mul, mul_comm] using this
  have hdouble :
      (∑ c : Q, (Finset.univ.filter (fun e : E =>
        decide (q (d e).1 = c) ≠ decide (q (d e).2 = c))).card) =
      2 * (Finset.univ.filter (fun e : E => ¬ Reach d H (d e).1 (d e).2)).card := by
    have hswap :
        (∑ c : Q, (Finset.univ.filter (fun e : E =>
          decide (q (d e).1 = c) ≠ decide (q (d e).2 = c))).card) =
        ∑ e : E, (Finset.univ.filter (fun c : Q =>
          decide (q (d e).1 = c) ≠ decide (q (d e).2 = c))).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hre : Reach d H (d e).1 (d e).2
    · have hqeq : q (d e).1 = q (d e).2 := Quotient.sound hre
      simp [hre, hqeq]
    · have hqne : q (d e).1 ≠ q (d e).2 := fun h => hre (Quotient.exact h)
      have hfilt : Finset.univ.filter (fun c : Q =>
          decide (q (d e).1 = c) ≠ decide (q (d e).2 = c)) = {q (d e).1, q (d e).2} := by
        ext c
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        by_cases h1 : q (d e).1 = c <;> by_cases h2 : q (d e).2 = c
        · exact absurd (h1.trans h2.symm) hqne
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      rw [hfilt, card_pair hqne, if_pos hre, mul_one]
  omega

private lemma exists_two_disjoint_spanning_trees
    [Nonempty V]
    (h4 : ∀ s : V → Bool, (∃ u, s u = true) → (∃ w, s w = false) →
      4 ≤ (Finset.univ.filter (fun e => s (d e).1 ≠ s (d e).2)).card) :
    ∃ T0 T1 : Finset E, IsForest d T0 ∧ IsForest d T1 ∧ Disjoint T0 T1 ∧
      (∀ u v : V, Reach d T0 u v) ∧ (∀ u v : V, Reach d T1 u v) := by
  let valid : Finset (Finset E × Finset E) :=
    Finset.univ.filter (fun p => IsForest d p.1 ∧ IsForest d p.2 ∧ Disjoint p.1 p.2)
  have hne : valid.Nonempty :=
    ⟨(∅, ∅), mem_filter.mpr ⟨mem_univ _, isForest_empty d, isForest_empty d, disjoint_empty_left _⟩⟩
  obtain ⟨⟨F0, F1⟩, hmem, hmax⟩ := Finset.exists_max_image valid (fun p => p.1.card + p.2.card) hne
  obtain ⟨hF0, hF1, hdisj⟩ := (mem_filter.mp hmem).2
  dsimp only at hF0 hF1 hdisj hmax
  have hnc_pos : ∀ F : Finset E, 1 ≤ numComp d F := fun F =>
    Fintype.card_pos_iff.mpr ⟨Quotient.mk (compSetoid d F) (Classical.arbitrary V)⟩
  have hnc0 : numComp d F0 = 1 := by
    by_contra hne1
    have hc0 : 2 ≤ numComp d F0 := by have := hnc_pos F0; omega
    have hc1 : 1 ≤ numComp d F1 := hnc_pos F1
    -- No augmenting path exists from Start to Target
    have hno_path : ¬ ∃ s t : E, IsStart F0 F1 s ∧ IsTarget d F0 F1 t ∧
        Relation.ReflTransGen (AuxArc d F0 F1) s t := by
      intro hex
      obtain ⟨F0', F1', h0', h1', hd', hlt⟩ := augment_of_path d hF0 hF1 hdisj hex
      have hmem' : (F0', F1') ∈ valid := mem_filter.mpr ⟨mem_univ _, h0', h1', hd'⟩
      have hle_max : F0'.card + F1'.card ≤ F0.card + F1.card := hmax (F0', F1') hmem'
      omega
    -- Backward-reachable set A from Target in AuxArc
    let A : Finset E := Finset.univ.filter (fun e =>
      ∃ t : E, IsTarget d F0 F1 t ∧ Relation.ReflTransGen (AuxArc d F0 F1) e t)
    have hA_sub : A ⊆ F0 ∪ F1 := by
      intro e he
      obtain ⟨t, ht, hrt⟩ := (mem_filter.mp he).2
      by_contra hn
      rw [mem_union, not_or] at hn
      exact hno_path ⟨e, t, hn, ht, hrt⟩
    let H0 : Finset E := F0 \ A
    let H1 : Finset E := F1 \ A
    have hH0_forest : IsForest d H0 := isForest_subset d hF0 sdiff_subset
    have hH1_forest : IsForest d H1 := isForest_subset d hF1 sdiff_subset
    -- Every edge e ∉ A has both endpoints reachable in H0 and in H1
    have houtside_reach0 : ∀ e : E, e ∉ A → Reach d H0 (d e).1 (d e).2 := by
      intro e heA
      by_cases he0 : e ∈ F0
      · exact reach_single d (mem_sdiff.mpr ⟨he0, heA⟩)
      · have hre : Reach d F0 (d e).1 (d e).2 := by
          by_contra hnr
          exact heA (mem_filter.mpr ⟨mem_univ _, e, Or.inl ⟨he0, hnr⟩, Relation.ReflTransGen.refl⟩)
        apply reach_sdiff_of_forall_erase d A hF0 hre
        intro f hfA hf0
        by_contra hnr
        obtain ⟨t, ht, hrt⟩ := (mem_filter.mp hfA).2
        have harc : AuxArc d F0 F1 e f := Or.inl ⟨he0, hf0, hre, hnr⟩
        exact heA (mem_filter.mpr ⟨mem_univ _, t, ht, Relation.ReflTransGen.head harc hrt⟩)
    have houtside_reach1 : ∀ e : E, e ∉ A → Reach d H1 (d e).1 (d e).2 := by
      intro e heA
      by_cases he1 : e ∈ F1
      · exact reach_single d (mem_sdiff.mpr ⟨he1, heA⟩)
      · have hre : Reach d F1 (d e).1 (d e).2 := by
          by_contra hnr
          exact heA (mem_filter.mpr ⟨mem_univ _, e, Or.inr ⟨he1, hnr⟩, Relation.ReflTransGen.refl⟩)
        apply reach_sdiff_of_forall_erase d A hF1 hre
        intro f hfA hf1
        by_contra hnr
        obtain ⟨t, ht, hrt⟩ := (mem_filter.mp hfA).2
        have harc : AuxArc d F0 F1 e f := Or.inr ⟨he1, hf1, hre, hnr⟩
        exact heA (mem_filter.mpr ⟨mem_univ _, t, ht, Relation.ReflTransGen.head harc hrt⟩)
    -- H0 and H1 have the exact same connected components
    have hH0_le_H1 : ∀ u v, Reach d H0 u v → Reach d H1 u v :=
      fun _ _ h => reach_of_forall_edge_reach d (fun e he => houtside_reach1 e (mem_sdiff.mp he).2) h
    have hH1_le_H0 : ∀ u v, Reach d H1 u v → Reach d H0 u v :=
      fun _ _ h => reach_of_forall_edge_reach d (fun e he => houtside_reach0 e (mem_sdiff.mp he).2) h
    have hnc_eq : numComp d H0 = numComp d H1 :=
      le_antisymm (numComp_le_of_reach_le d hH1_le_H0) (numComp_le_of_reach_le d hH0_le_H1)
    -- Every cross-edge of H0 must belong to A
    have hcross_sub : Finset.univ.filter (fun e : E => ¬ Reach d H0 (d e).1 (d e).2) ⊆ A := by
      intro e he
      by_contra hnA
      exact (mem_filter.mp he).2 (houtside_reach0 e hnA)
    have hr_ge : 2 ≤ numComp d H0 := by
      have hle : numComp d F0 ≤ numComp d H0 :=
        numComp_le_of_reach_le d (fun _ _ h => reach_mono d sdiff_subset h)
      omega
    have hcut_lb := cross_edges_ge_two_mul_numComp d h4 H0 hr_ge
    have hA_ge : 2 * numComp d H0 ≤ A.card := hcut_lb.trans (card_le_card hcross_sub)
    -- Count |A| ≤ |F0 \ H0| + |F1 \ H1| = (r - c0) + (r - c1) ≤ 2r - 3
    have hA_ub : A.card ≤ (F0.card - H0.card) + (F1.card - H1.card) := by
      have hpart : A ⊆ (F0 \ H0) ∪ (F1 \ H1) := by
        intro e he
        rcases mem_union.mp (hA_sub he) with he0 | he1
        · exact mem_union_left _ (mem_sdiff.mpr ⟨he0, fun h => (mem_sdiff.mp h).2 he⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨he1, fun h => (mem_sdiff.mp h).2 he⟩)
      have h1 := card_le_card hpart
      have h2 := card_union_le (F0 \ H0) (F1 \ H1)
      have hc0' : (F0 \ H0).card + H0.card = F0.card := by
        rw [← card_union_of_disjoint sdiff_disjoint, sdiff_union_of_subset (sdiff_subset : H0 ⊆ F0)]
      have hc1' : (F1 \ H1).card + H1.card = F1.card := by
        rw [← card_union_of_disjoint sdiff_disjoint, sdiff_union_of_subset (sdiff_subset : H1 ⊆ F1)]
      omega
    have hle0 : H0.card ≤ F0.card := card_le_card sdiff_subset
    have hle1 : H1.card ≤ F1.card := card_le_card sdiff_subset
    unfold IsForest at hF0 hF1 hH0_forest hH1_forest
    omega
  have hnc1 : numComp d F1 = 1 := by
    by_contra hne1
    have hc1 : 2 ≤ numComp d F1 := by have := hnc_pos F1; omega
    have hc0 : 1 ≤ numComp d F0 := hnc_pos F0
    -- Identical contradiction by symmetry (or directly)
    have hno_path : ¬ ∃ s t : E, IsStart F1 F0 s ∧ IsTarget d F1 F0 t ∧
        Relation.ReflTransGen (AuxArc d F1 F0) s t := by
      intro hex
      obtain ⟨F1', F0', h1', h0', hd', hlt⟩ := augment_of_path d hF1 hF0 hdisj.symm hex
      have hmem' : (F0', F1') ∈ valid := mem_filter.mpr ⟨mem_univ _, h0', h1', hd'.symm⟩
      have hle_max : F0'.card + F1'.card ≤ F0.card + F1.card := hmax (F0', F1') hmem'
      omega
    let A : Finset E := Finset.univ.filter (fun e =>
      ∃ t : E, IsTarget d F1 F0 t ∧ Relation.ReflTransGen (AuxArc d F1 F0) e t)
    have hA_sub : A ⊆ F1 ∪ F0 := by
      intro e he
      obtain ⟨t, ht, hrt⟩ := (mem_filter.mp he).2
      by_contra hn
      rw [mem_union, not_or] at hn
      exact hno_path ⟨e, t, hn, ht, hrt⟩
    let H1 : Finset E := F1 \ A
    let H0 : Finset E := F0 \ A
    have hH1_forest : IsForest d H1 := isForest_subset d hF1 sdiff_subset
    have hH0_forest : IsForest d H0 := isForest_subset d hF0 sdiff_subset
    have houtside_reach1 : ∀ e : E, e ∉ A → Reach d H1 (d e).1 (d e).2 := by
      intro e heA
      by_cases he1 : e ∈ F1
      · exact reach_single d (mem_sdiff.mpr ⟨he1, heA⟩)
      · have hre : Reach d F1 (d e).1 (d e).2 := by
          by_contra hnr
          exact heA (mem_filter.mpr ⟨mem_univ _, e, Or.inl ⟨he1, hnr⟩, Relation.ReflTransGen.refl⟩)
        apply reach_sdiff_of_forall_erase d A hF1 hre
        intro f hfA hf1
        by_contra hnr
        obtain ⟨t, ht, hrt⟩ := (mem_filter.mp hfA).2
        have harc : AuxArc d F1 F0 e f := Or.inl ⟨he1, hf1, hre, hnr⟩
        exact heA (mem_filter.mpr ⟨mem_univ _, t, ht, Relation.ReflTransGen.head harc hrt⟩)
    have houtside_reach0 : ∀ e : E, e ∉ A → Reach d H0 (d e).1 (d e).2 := by
      intro e heA
      by_cases he0 : e ∈ F0
      · exact reach_single d (mem_sdiff.mpr ⟨he0, heA⟩)
      · have hre : Reach d F0 (d e).1 (d e).2 := by
          by_contra hnr
          exact heA (mem_filter.mpr ⟨mem_univ _, e, Or.inr ⟨he0, hnr⟩, Relation.ReflTransGen.refl⟩)
        apply reach_sdiff_of_forall_erase d A hF0 hre
        intro f hfA hf0
        by_contra hnr
        obtain ⟨t, ht, hrt⟩ := (mem_filter.mp hfA).2
        have harc : AuxArc d F1 F0 e f := Or.inr ⟨he0, hf0, hre, hnr⟩
        exact heA (mem_filter.mpr ⟨mem_univ _, t, ht, Relation.ReflTransGen.head harc hrt⟩)
    have hH1_le_H0 : ∀ u v, Reach d H1 u v → Reach d H0 u v :=
      fun _ _ h => reach_of_forall_edge_reach d (fun e he => houtside_reach0 e (mem_sdiff.mp he).2) h
    have hH0_le_H1 : ∀ u v, Reach d H0 u v → Reach d H1 u v :=
      fun _ _ h => reach_of_forall_edge_reach d (fun e he => houtside_reach1 e (mem_sdiff.mp he).2) h
    have hnc_eq : numComp d H1 = numComp d H0 :=
      le_antisymm (numComp_le_of_reach_le d hH0_le_H1) (numComp_le_of_reach_le d hH1_le_H0)
    have hcross_sub : Finset.univ.filter (fun e : E => ¬ Reach d H1 (d e).1 (d e).2) ⊆ A := by
      intro e he
      by_contra hnA
      exact (mem_filter.mp he).2 (houtside_reach1 e hnA)
    have hr_ge : 2 ≤ numComp d H1 := by
      have hle : numComp d F1 ≤ numComp d H1 :=
        numComp_le_of_reach_le d (fun _ _ h => reach_mono d sdiff_subset h)
      omega
    have hcut_lb := cross_edges_ge_two_mul_numComp d h4 H1 hr_ge
    have hA_ge : 2 * numComp d H1 ≤ A.card := hcut_lb.trans (card_le_card hcross_sub)
    have hA_ub : A.card ≤ (F1.card - H1.card) + (F0.card - H0.card) := by
      have hpart : A ⊆ (F1 \ H1) ∪ (F0 \ H0) := by
        intro e he
        rcases mem_union.mp (hA_sub he) with he1 | he0
        · exact mem_union_left _ (mem_sdiff.mpr ⟨he1, fun h => (mem_sdiff.mp h).2 he⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨he0, fun h => (mem_sdiff.mp h).2 he⟩)
      have h1 := card_le_card hpart
      have h2 := card_union_le (F1 \ H1) (F0 \ H0)
      have hc1' : (F1 \ H1).card + H1.card = F1.card := by
        rw [← card_union_of_disjoint sdiff_disjoint, sdiff_union_of_subset (sdiff_subset : H1 ⊆ F1)]
      have hc0' : (F0 \ H0).card + H0.card = F0.card := by
        rw [← card_union_of_disjoint sdiff_disjoint, sdiff_union_of_subset (sdiff_subset : H0 ⊆ F0)]
      omega
    have hle1 : H1.card ≤ F1.card := card_le_card sdiff_subset
    have hle0 : H0.card ≤ F0.card := card_le_card sdiff_subset
    unfold IsForest at hF0 hF1 hH0_forest hH1_forest
    omega
  have hall_reach : ∀ F : Finset E, numComp d F = 1 → ∀ u v : V, Reach d F u v := by
    intro F h1 u v
    have hsub : Subsingleton (Quotient (compSetoid d F)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by change numComp d F ≤ 1; omega)
    exact Quotient.exact (Subsingleton.elim (Quotient.mk (compSetoid d F) u)
      (Quotient.mk (compSetoid d F) v))
  exact ⟨F0, F1, hF0, hF1, hdisj, hall_reach F0 hnc0, hall_reach F1 hnc1⟩

end TreePacking

section JaegerFlow

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (d : E → V × V)

private noncomputable def fundCyc (T : Finset E) (e x : E) : ZMod 2 :=
  if x = e ∨ InFunPath d T e x then 1 else 0

private lemma fundCyc_is_flow (hd : ∀ e, (d e).1 ≠ (d e).2)
    {T : Finset E} (hT : IsForest d T) (hconn : ∀ u v : V, Reach d T u v)
    {e : E} (heT : e ∉ T) (v : V) :
    ∑ x ∈ Finset.univ.filter (fun x => v ∈ s((d x).1, (d x).2)), fundCyc d T e x = 0 := by
  let inc : Finset E := Finset.univ.filter (fun x => v ∈ s((d x).1, (d x).2))
  let incT : Finset E := T.filter (fun x => v ∈ s((d x).1, (d x).2))
  -- For each x ∈ incT, let other(x) be the endpoint of x ≠ v, and Cx = {w | ¬ Reach (T.erase x) v w}
  have hCx_iff : ∀ x ∈ incT, ∀ u w : V,
      (¬ Reach d (T.erase x) u w) ↔
        ((¬ Reach d (T.erase x) v u) ↔ Reach d (T.erase x) v w) := by
    intro x hx u w
    have hxT : x ∈ T := (mem_filter.mp hx).1
    have hxv : v = (d x).1 ∨ v = (d x).2 := by
      simpa [Sym2.mem_iff] using (mem_filter.mp hx).2
    have hnr_x : ¬ Reach d (T.erase x) (d x).1 (d x).2 := not_reach_erase_of_isForest d hT hxT
    -- Every vertex is reachable in T.erase x from either (d x).1 or (d x).2
    have htwo : ∀ y : V, Reach d (T.erase x) (d x).1 y ∨ Reach d (T.erase x) (d x).2 y := by
      intro y
      have hy : Reach d (insert x (T.erase x)) (d x).1 y := by
        rw [insert_erase hxT]; exact hconn _ _
      rw [reach_insert_iff] at hy
      rcases hy with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd h1 hnr_x
    have hv_case : ∀ y : V,
        (Reach d (T.erase x) v y ∨
          (∀ z, ¬ Reach d (T.erase x) v z → Reach d (T.erase x) y z)) := by
      intro y
      rcases hxv with rfl | rfl
      · rcases htwo y with h1 | h2
        · exact Or.inl h1
        · right; intro z hz
          rcases htwo z with h1' | h2'
          · exact absurd h1' hz
          · exact reach_trans d (reach_symm d h2) h2'
      · rcases htwo y with h1 | h2
        · right; intro z hz
          rcases htwo z with h1' | h2'
          · exact reach_trans d (reach_symm d h1) h1'
          · exact absurd h2' hz
        · exact Or.inl h2
    constructor
    · intro hnuw
      constructor
      · intro hnu
        by_contra hnw
        rcases hv_case u with hu | hu
        · exact hnu hu
        · exact hnuw (hu w hnw)
      · intro hvw hvu
        exact hnuw (reach_trans d (reach_symm d hvu) hvw)
    · intro hiff huw
      by_cases hvu : Reach d (T.erase x) v u
      · exact (hiff.mpr (reach_trans d hvu huw)) hvu
      · exact hvu (reach_trans d (hiff.mp hvu) (reach_symm d huw))
  -- Partition of V \ {v} by {Cx | x ∈ incT}
  have hpart : ∀ w : V, w ≠ v →
      ∃! x : E, x ∈ incT ∧ ¬ Reach d (T.erase x) v w := by
    intro w hwv
    -- Existence via reach_sdiff_of_forall_erase
    have hex : ∃ x ∈ incT, ¬ Reach d (T.erase x) v w := by
      by_contra hall
      push Not at hall
      have hr : Reach d (T \ incT) v w :=
        reach_sdiff_of_forall_erase d incT hT (hconn v w) (fun x hx _ => hall x hx)
      have hno_inc : ∀ y, ¬ AdjE d (T \ incT) v y := by
        rintro y ⟨x, hx, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · have hxT := (mem_sdiff.mp hx).1
          apply (mem_sdiff.mp hx).2
          exact mem_filter.mpr ⟨hxT, by simp [Sym2.mem_iff, h1]⟩
        · have hxT := (mem_sdiff.mp hx).1
          apply (mem_sdiff.mp hx).2
          exact mem_filter.mpr ⟨hxT, by simp [Sym2.mem_iff, h2]⟩
      cases hr using Relation.ReflTransGen.head_induction_on with
      | refl => exact hwv rfl
      | head hab _ => exact hno_inc _ hab
    obtain ⟨x, hx, hnx⟩ := hex
    refine ⟨x, ⟨hx, hnx⟩, ?_⟩
    rintro y ⟨hy, hny⟩
    by_contra hne
    -- Show Reach (T.erase y) v w, contradicting hny
    have hxT : x ∈ T := (mem_filter.mp hx).1
    have hyT : y ∈ T := (mem_filter.mp hy).1
    have hxv : v = (d x).1 ∨ v = (d x).2 := by simpa [Sym2.mem_iff] using (mem_filter.mp hx).2
    have hyv : v = (d y).1 ∨ v = (d y).2 := by simpa [Sym2.mem_iff] using (mem_filter.mp hy).2
    -- In T.erase x, y is still present and touches v, so both endpoints of y are reachable from v in T.erase x
    have hy_in_ex : y ∈ T.erase x := mem_erase.mpr ⟨hne, hyT⟩
    have hy_ends_reach : Reach d (T.erase x) v (d y).1 ∧ Reach d (T.erase x) v (d y).2 := by
      rcases hyv with h1 | h2
      · rw [h1]; exact ⟨reach_refl d _ _, reach_single d hy_in_ex⟩
      · rw [h2]; exact ⟨reach_symm d (reach_single d hy_in_ex), reach_refl d _ _⟩
    -- Let ux be the other endpoint of x; w is reachable from ux in T.erase x
    have hux_reach : ∃ ux : V, ((d x).1 = v ∧ (d x).2 = ux ∨ (d x).1 = ux ∧ (d x).2 = v) ∧
        Reach d (T.erase x) ux w := by
      have hvw : Reach d (insert x (T.erase x)) v w := by rw [insert_erase hxT]; exact hconn v w
      rw [reach_insert_iff] at hvw
      have hsp := hvw.resolve_left hnx
      rcases hxv with h1 | h2
      · refine ⟨(d x).2, Or.inl ⟨h1.symm, rfl⟩, ?_⟩
        rcases hsp with ⟨_, h2'⟩ | ⟨h1', _⟩
        · exact h2'
        · exact absurd (h1 ▸ h1') (not_reach_erase_of_isForest d hT hxT)
      · refine ⟨(d x).1, Or.inr ⟨rfl, h2.symm⟩, ?_⟩
        rcases hsp with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact absurd (reach_symm d (h2 ▸ h1')) (not_reach_erase_of_isForest d hT hxT)
        · exact h2'
    obtain ⟨ux, hux_pair, hux_w⟩ := hux_reach
    -- No vertex reachable from ux in T.erase x can equal (d y).1 or (d y).2 (otherwise v reaches ux in T.erase x)
    have hux_not_v : ¬ Reach d (T.erase x) v ux := by
      rcases hux_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact not_reach_erase_of_isForest d hT hxT
      · rw [← h1, ← h2]; exact fun h => not_reach_erase_of_isForest d hT hxT (reach_symm d h)
    have hux_w_no_y : Reach d ((T.erase x).erase y) ux w := by
      -- Prove any step along Reach (T.erase x) ux w cannot use edge y
      have hgen : ∀ z, Reach d (T.erase x) ux z → Reach d ((T.erase x).erase y) ux z := by
        intro z hrz
        induction hrz with
        | refl => exact reach_refl d _ _
        | @tail a b h_ua hab ih =>
          rcases hab with ⟨f, hf, hfp⟩
          by_cases hfy : f = y
          · subst hfy
            exfalso
            rcases hfp with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hux_not_v (reach_trans d (h1 ▸ hy_ends_reach.1) (reach_symm d h_ua))
            · exact hux_not_v (reach_trans d (h2 ▸ hy_ends_reach.2) (reach_symm d h_ua))
          · exact reach_trans d ih (Relation.ReflTransGen.single ⟨f, mem_erase.mpr ⟨hfy, hf⟩, hfp⟩)
      exact hgen w hux_w
    -- Now in T.erase y, edge x is present (connecting v to ux) and (T.erase x).erase y ⊆ T.erase y
    have hsub_y : (T.erase x).erase y ⊆ T.erase y := by
      intro z hz
      exact mem_erase.mpr ⟨(mem_erase.mp hz).1, mem_of_mem_erase (mem_of_mem_erase hz)⟩
    have hv_ux_y : Reach d (T.erase y) v ux :=
      Relation.ReflTransGen.single ⟨x, mem_erase.mpr ⟨Ne.symm hne, hxT⟩, hux_pair⟩
    exact hny (reach_trans d hv_ux_y (reach_mono d hsub_y hux_w_no_y))
  -- Sum over incT of (if w ∈ Cx then 1 else 0) = if w = v then 0 else 1
  have hsum_vert : ∀ w : V,
      (∑ x ∈ incT, (if ¬ Reach d (T.erase x) v w then (1 : ZMod 2) else 0)) =
        if w = v then 0 else 1 := by
    intro w
    by_cases hwv : w = v
    · subst hwv
      simp [reach_refl]
    · rw [if_neg hwv]
      obtain ⟨x0, ⟨hx0, hnx0⟩, huniq⟩ := hpart w hwv
      rw [Finset.sum_eq_single x0]
      · simp [hnx0]
      · intro x hx hne
        have hrx : Reach d (T.erase x) v w := by
          by_contra hnr
          exact hne (huniq x ⟨hx, hnr⟩)
        simp [hrx]
      · intro hnot; exact absurd hx0 hnot
  -- Compute the sum over incT of fundCyc d T e
  have hsum_incT :
      (∑ x ∈ incT, fundCyc d T e x) = if v ∈ s((d e).1, (d e).2) then (1 : ZMod 2) else 0 := by
    have hterm : ∀ x ∈ incT,
        fundCyc d T e x =
          (if ¬ Reach d (T.erase x) v (d e).1 then (1 : ZMod 2) else 0) +
          (if ¬ Reach d (T.erase x) v (d e).2 then (1 : ZMod 2) else 0) := by
      intro x hx
      have hxT : x ∈ T := (mem_filter.mp hx).1
      have hxne : x ≠ e := fun h => heT (h ▸ hxT)
      have hfp_iff : InFunPath d T e x ↔ ¬ Reach d (T.erase x) (d e).1 (d e).2 := by
        simp [InFunPath, hxT, hconn]
      have hcond : (x = e ∨ InFunPath d T e x) ↔
          ((¬ Reach d (T.erase x) v (d e).1) ↔ Reach d (T.erase x) v (d e).2) := by
        simp [hxne, hfp_iff, hCx_iff x hx (d e).1 (d e).2]
      unfold fundCyc
      rw [if_congr hcond rfl rfl]
      by_cases h1 : Reach d (T.erase x) v (d e).1 <;> by_cases h2 : Reach d (T.erase x) v (d e).2
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]; decide
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hsum_vert (d e).1, hsum_vert (d e).2]
    have hne_e : (d e).1 ≠ (d e).2 := hd e
    by_cases h1 : (d e).1 = v <;> by_cases h2 : (d e).2 = v
    · exact absurd (h1.trans h2.symm) hne_e
    · simp [Sym2.mem_iff, h1, h2]
    · simp [Sym2.mem_iff, h1, h2]
    · rw [if_neg h1, if_neg h2, if_neg (by simp [Sym2.mem_iff, Ne.symm h1, Ne.symm h2])]
      decide
  -- Compare sum over inc vs sum over incT (+ e if e ∈ inc)
  have hinc_split : ∀ x ∈ inc, x ∉ incT → x ≠ e → fundCyc d T e x = 0 := by
    intro x hx hxT hxe
    have hxnotT : x ∉ T := fun h => hxT (mem_filter.mpr ⟨h, (mem_filter.mp hx).2⟩)
    simp [fundCyc, hxe, InFunPath, hxnotT]
  have hincT_sub : incT ⊆ inc := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have he_not_incT : e ∉ incT := fun h => heT (mem_filter.mp h).1
  by_cases he_inc : e ∈ inc
  · have hsub2 : insert e incT ⊆ inc := insert_subset he_inc hincT_sub
    have hsum_eq : ∑ x ∈ inc, fundCyc d T e x = ∑ x ∈ insert e incT, fundCyc d T e x := by
      symm
      refine Finset.sum_subset hsub2 ?_
      intro x hx hnot
      rw [mem_insert, not_or] at hnot
      exact hinc_split x hx hnot.2 hnot.1
    rw [hsum_eq, Finset.sum_insert he_not_incT, hsum_incT]
    have hv_e : v ∈ s((d e).1, (d e).2) := (mem_filter.mp he_inc).2
    have hfe : fundCyc d T e e = 1 := by simp [fundCyc]
    rw [if_pos hv_e, hfe]
    decide
  · have hsum_eq : ∑ x ∈ inc, fundCyc d T e x = ∑ x ∈ incT, fundCyc d T e x := by
      symm
      refine Finset.sum_subset hincT_sub ?_
      intro x hx hnot
      have hxe : x ≠ e := fun h => he_inc (h ▸ hx)
      exact hinc_split x hx hnot hxe
    rw [hsum_eq, hsum_incT]
    have hv_ne : v ∉ s((d e).1, (d e).2) := fun h => he_inc (mem_filter.mpr ⟨mem_univ _, h⟩)
    rw [if_neg hv_ne]

private noncomputable def flowOf (T B : Finset E) (x : E) : ZMod 2 :=
  ∑ e ∈ B, fundCyc d T e x

private lemma flowOf_is_flow (hd : ∀ e, (d e).1 ≠ (d e).2)
    {T B : Finset E} (hT : IsForest d T) (hconn : ∀ u v : V, Reach d T u v)
    (hdisj : Disjoint T B) (v : V) :
    ∑ x ∈ Finset.univ.filter (fun x => v ∈ s((d x).1, (d x).2)), flowOf d T B x = 0 := by
  unfold flowOf
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e heB
  exact fundCyc_is_flow d hd hT hconn (Finset.disjoint_right.mp hdisj heB) v

omit [Fintype V] [DecidableEq V] [Fintype E] in
private lemma flowOf_eq_one_of_mem {T B : Finset E} (hdisj : Disjoint T B)
    {x : E} (hxB : x ∈ B) : flowOf d T B x = 1 := by
  unfold flowOf
  have hxT : x ∉ T := Finset.disjoint_right.mp hdisj hxB
  rw [Finset.sum_eq_single x]
  · simp [fundCyc]
  · intro e _ hex
    simp [fundCyc, Ne.symm hex, InFunPath, hxT]
  · intro h; exact absurd hxB h

end JaegerFlow

end OMA.Proof_opg_three_4_flows_conjecture_R2_H1_R1_H1

theorem OMA.solution : OMA.R_opg_three_4_flows_conjecture_R2_H1_R1.H1 := by
  classical
  intro V E _ _ _ d hd _ h4
  by_cases hV : Nonempty V
  · obtain ⟨T0, T1, hT0, hT1, hdisj, hconn0, hconn1⟩ :=
      OMA.Proof_opg_three_4_flows_conjecture_R2_H1_R1_H1.exists_two_disjoint_spanning_trees d h4
    let B0 : Finset E := Finset.univ \ T0
    have hdisj0 : Disjoint T0 B0 := Finset.disjoint_sdiff
    have hdisj1 : Disjoint T1 T0 := hdisj.symm
    let f0 := OMA.Proof_opg_three_4_flows_conjecture_R2_H1_R1_H1.flowOf d T0 B0
    let f1 := OMA.Proof_opg_three_4_flows_conjecture_R2_H1_R1_H1.flowOf d T1 T0
    refine ⟨fun e => (f0 e, f1 e), ?_, ?_⟩
    · intro e _
      by_cases he0 : e ∈ T0
      · have h1 : f1 e = 1 :=
          OMA.Proof_opg_three_4_flows_conjecture_R2_H1_R1_H1.flowOf_eq_one_of_mem d hdisj1 he0
        intro h0
        exact one_ne_zero (h1.symm.trans (congrArg Prod.snd h0))
      · have heB0 : e ∈ B0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he0⟩
        have h0' : f0 e = 1 :=
          OMA.Proof_opg_three_4_flows_conjecture_R2_H1_R1_H1.flowOf_eq_one_of_mem d hdisj0 heB0
        intro h0
        exact one_ne_zero (h0'.symm.trans (congrArg Prod.fst h0))
    · intro v
      simp only [Set.mem_univ, if_true]
      apply Prod.ext
      · rw [Prod.fst_sum, Prod.fst_zero]
        exact OMA.Proof_opg_three_4_flows_conjecture_R2_H1_R1_H1.flowOf_is_flow d hd hT0 hconn0 hdisj0 v
      · rw [Prod.snd_sum, Prod.snd_zero]
        exact OMA.Proof_opg_three_4_flows_conjecture_R2_H1_R1_H1.flowOf_is_flow d hd hT1 hconn1 hdisj1 v
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro e _
      exact absurd ⟨(d e).1⟩ hV
    · intro v
      exact absurd ⟨v⟩ hV
