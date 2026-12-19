import OMAReductions.R_opg_5_flow_conjecture_R2_H1_R1
import Mathlib

/-!
# Nash-Williams (1961) / Tutte (1961) Two-Tree Packing Theorem

Proves `OMA.R_opg_5_flow_conjecture_R2_H1_R1.H2`: every 4-edge-connected finite multigraph
contains two edge-disjoint spanning connected subgraphs.

Method:
1. Define edge-set reachability `Reach`, forests `IsForest`, component sets `compSet`,
   component counts `compCount`, and fundamental cycles `inFundCycle`.
2. Prove the forest component-count identity `compCount F + F.card = Fintype.card V`,
   the single-edge exchange lemma `exchange_forest`, and the shortcut-free multi-exchange
   lemma `multi_exchange_forest`.
3. From 4-edge-connectivity, prove the partition cut bound
   `2 * (compCount F - 1) ≤ |{e | ¬ Reach F (tail e) (head e)}|`.
4. Take a disjoint pair of forests `(F₁, F₂)` maximizing `F₁.card + F₂.card`.
   If `F₁.card + F₂.card < 2 * (|V| - 1)`, consider the directed exchange graph `DArc`
   starting from `E \ (F₁ ∪ F₂)`. A shortest path to a target edge yields a strictly larger
   disjoint pair of forests via `multi_exchange_forest`; if no path exists, the reachable
   set `R` satisfies `Reach (F₁ ∩ R) ↔ Reach (F₂ ∩ R)`, violating the partition cut bound.
-/

namespace OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2

section GraphHelpers

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (tail head : E → V)

private def AdjSet (F : Finset E) (x y : V) : Prop :=
  ∃ e ∈ F, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)

private def Reach (F : Finset E) : V → V → Prop :=
  Relation.ReflTransGen (AdjSet tail head F)

private lemma adjSet_symm {F : Finset E} {x y : V} (h : AdjSet tail head F x y) :
    AdjSet tail head F y x := by
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

private lemma reach_refl (F : Finset E) (x : V) : Reach tail head F x x :=
  Relation.ReflTransGen.refl

private lemma reach_symm {F : Finset E} {x y : V} (h : Reach tail head F x y) :
    Reach tail head F y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adjSet_symm tail head hbc) ih

private lemma reach_trans {F : Finset E} {x y z : V}
    (h1 : Reach tail head F x y) (h2 : Reach tail head F y z) :
    Reach tail head F x z :=
  Relation.ReflTransGen.trans h1 h2

private lemma reach_mono {F₁ F₂ : Finset E} (hsub : F₁ ⊆ F₂) {x y : V}
    (h : Reach tail head F₁ x y) : Reach tail head F₂ x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with ⟨e, he, hxy⟩
    exact Relation.ReflTransGen.tail ih ⟨e, hsub he, hxy⟩

private lemma reach_of_mem {F : Finset E} {e : E} (he : e ∈ F) :
    Reach tail head F (tail e) (head e) :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

private lemma reach_insert_split {F : Finset E} {e : E} {u v : V}
    (h : Reach tail head (insert e F) u v) (hn : ¬ Reach tail head F u v) :
    (Reach tail head F u (tail e) ∧ Reach tail head F (head e) v) ∨
    (Reach tail head F u (head e) ∧ Reach tail head F (tail e) v) := by
  induction h with
  | refl => exact absurd (reach_refl tail head F u) hn
  | @tail b c _ hbc ih =>
    by_cases hub : Reach tail head F u b
    · rcases hbc with ⟨e', he', hend⟩
      rcases Finset.mem_insert.mp he' with rfl | he'F
      · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hub, reach_refl tail head F _⟩
        · exact Or.inr ⟨hub, reach_refl tail head F _⟩
      · exact absurd (reach_trans tail head hub (Relation.ReflTransGen.single ⟨e', he'F, hend⟩)) hn
    · rcases ih hub with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hbc with ⟨e', he', hend⟩
        rcases Finset.mem_insert.mp he' with rfl | he'F
        · rcases hend with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · subst ht; subst hh
            exact absurd (reach_trans tail head h1 (reach_symm tail head h2)) hn
          · subst ht; subst hh
            exact absurd h1 hn
        · exact Or.inl ⟨h1, reach_trans tail head h2 (Relation.ReflTransGen.single ⟨e', he'F, hend⟩)⟩
      · rcases hbc with ⟨e', he', hend⟩
        rcases Finset.mem_insert.mp he' with rfl | he'F
        · rcases hend with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · subst ht; subst hh
            exact absurd h1 hn
          · subst ht; subst hh
            exact absurd (reach_trans tail head h1 (reach_symm tail head h2)) hn
        · exact Or.inr ⟨h1, reach_trans tail head h2 (Relation.ReflTransGen.single ⟨e', he'F, hend⟩)⟩

private def IsForest (F : Finset E) : Prop :=
  ∀ e ∈ F, ¬ Reach tail head (F.erase e) (tail e) (head e)

private lemma isForest_empty : IsForest tail head ∅ := by
  intro e he
  exact absurd he (Finset.notMem_empty e)

private lemma isForest_subset {F₁ F₂ : Finset E} (hsub : F₁ ⊆ F₂) (hF : IsForest tail head F₂) :
    IsForest tail head F₁ := by
  intro e he hreach
  exact hF e (hsub he) (reach_mono tail head (Finset.erase_subset_erase e hsub) hreach)

private lemma isForest_insert {F : Finset E} {e : E}
    (hF : IsForest tail head F) (he : e ∉ F) (hnr : ¬ Reach tail head F (tail e) (head e)) :
    IsForest tail head (insert e F) := by
  intro g hg hreach
  rcases Finset.mem_insert.mp hg with rfl | hgF
  · rw [Finset.erase_insert he] at hreach
    exact hnr hreach
  · have hge : g ≠ e := fun h => he (h ▸ hgF)
    have her : (insert e F).erase g = insert e (F.erase g) := Finset.erase_insert_of_ne hge.symm
    rw [her] at hreach
    have hng : ¬ Reach tail head (F.erase g) (tail g) (head g) := hF g hgF
    rcases reach_insert_split tail head hreach hng with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' := reach_mono tail head (Finset.erase_subset g F) h1
      have h2' := reach_mono tail head (Finset.erase_subset g F) h2
      exact hnr (reach_trans tail head (reach_symm tail head h1')
        (reach_trans tail head (reach_of_mem tail head hgF) (reach_symm tail head h2')))
    · have h1' := reach_mono tail head (Finset.erase_subset g F) h1
      have h2' := reach_mono tail head (Finset.erase_subset g F) h2
      exact hnr (reach_trans tail head h2'
        (reach_trans tail head (reach_symm tail head (reach_of_mem tail head hgF)) h1'))

private lemma reach_erase_two {F : Finset E} {f g : E} {u v : V}
    (hF : IsForest tail head F)
    (hf : Reach tail head (F.erase f) u v)
    (hg : Reach tail head (F.erase g) u v) :
    Reach tail head ((F.erase f).erase g) u v := by
  by_cases hfg : f = g
  · subst hfg; simpa using hf
  by_cases hfF : f ∈ F
  · by_cases hgF : g ∈ F
    · by_contra hno
      set F₀ := (F.erase f).erase g
      have hFf : F.erase f = insert g F₀ := by
        ext x
        simp only [F₀, Finset.mem_insert, Finset.mem_erase]
        by_cases hxg : x = g
        · subst hxg; simp [Ne.symm hfg, hgF]
        · simp [hxg]
      have hFg : F.erase g = insert f F₀ := by
        ext x
        simp only [F₀, Finset.mem_insert, Finset.mem_erase]
        by_cases hxf : x = f
        · subst hxf; simp [hfg, hfF]
        · by_cases hxg : x = g
          · subst hxg; simp [Ne.symm hfg]
          · simp [hxf, hxg]
      rw [hFf] at hf
      rw [hFg] at hg
      have hsub : F₀ ⊆ F.erase f := Finset.erase_subset g (F.erase f)
      have hg_in : g ∈ F.erase f := Finset.mem_erase.mpr ⟨Ne.symm hfg, hgF⟩
      have hrg : Reach tail head (F.erase f) (tail g) (head g) := reach_of_mem tail head hg_in
      rcases reach_insert_split tail head hf hno with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
      rcases reach_insert_split tail head hg hno with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
      · have h1 := reach_mono tail head hsub (reach_trans tail head (reach_symm tail head hu2) hu1)
        have h2 := reach_mono tail head hsub (reach_trans tail head hv1 (reach_symm tail head hv2))
        exact hF f hfF (reach_trans tail head h1 (reach_trans tail head hrg h2))
      · have h1 := reach_mono tail head hsub (reach_trans tail head (reach_symm tail head hu2) hu1)
        have h2 := reach_mono tail head hsub (reach_trans tail head hv1 (reach_symm tail head hv2))
        exact hF f hfF (reach_symm tail head (reach_trans tail head h1 (reach_trans tail head hrg h2)))
      · have h1 := reach_mono tail head hsub (reach_trans tail head (reach_symm tail head hu2) hu1)
        have h2 := reach_mono tail head hsub (reach_trans tail head hv1 (reach_symm tail head hv2))
        exact hF f hfF (reach_trans tail head h1 (reach_trans tail head (reach_symm tail head hrg) h2))
      · have h1 := reach_mono tail head hsub (reach_trans tail head (reach_symm tail head hu2) hu1)
        have h2 := reach_mono tail head hsub (reach_trans tail head hv1 (reach_symm tail head hv2))
        exact hF f hfF (reach_symm tail head
          (reach_trans tail head h1 (reach_trans tail head (reach_symm tail head hrg) h2)))
    · have : g ∉ F.erase f := fun h => hgF (Finset.mem_of_mem_erase h)
      rwa [Finset.erase_eq_of_notMem this]
  · rw [Finset.erase_eq_of_notMem hfF]
    exact hg

private noncomputable def compSet (F : Finset E) (v : V) : Finset V := by
  classical exact Finset.univ.filter (Reach tail head F v)

private noncomputable def compCount (F : Finset E) : ℕ := by
  classical exact (Finset.univ.image (compSet tail head F)).card

private lemma mem_compSet {F : Finset E} {u v : V} :
    v ∈ compSet tail head F u ↔ Reach tail head F u v := by
  classical
  simp [compSet]

private lemma compSet_eq_iff {F : Finset E} {u v : V} :
    compSet tail head F u = compSet tail head F v ↔ Reach tail head F u v := by
  constructor
  · intro h
    have hv : v ∈ compSet tail head F v := (mem_compSet tail head).mpr (reach_refl tail head F v)
    rw [← h] at hv
    exact (mem_compSet tail head).mp hv
  · intro h
    ext w
    simp only [mem_compSet]
    exact ⟨fun huw => reach_trans tail head (reach_symm tail head h) huw,
      fun hvw => reach_trans tail head h hvw⟩

private lemma compCount_empty : compCount tail head ∅ = Fintype.card V := by
  classical
  have hinj : Function.Injective (compSet tail head (∅ : Finset E)) := by
    intro u v h
    have hr := (compSet_eq_iff tail head).mp h
    cases hr with
    | refl => rfl
    | tail _ hbc => rcases hbc with ⟨e, he, _⟩; exact absurd he (Finset.notMem_empty e)
  simp [compCount, Finset.card_image_of_injective _ hinj]

private lemma compSet_insert_of_reach {F : Finset E} {e : E} {v : V}
    (h : Reach tail head F v (tail e) ∨ Reach tail head F v (head e)) :
    compSet tail head (insert e F) v =
      compSet tail head F (tail e) ∪ compSet tail head F (head e) := by
  classical
  ext w
  simp only [mem_compSet, Finset.mem_union]
  constructor
  · intro hvw
    by_cases hvw' : Reach tail head F v w
    · rcases h with h1 | h2
      · exact Or.inl (reach_trans tail head (reach_symm tail head h1) hvw')
      · exact Or.inr (reach_trans tail head (reach_symm tail head h2) hvw')
    · rcases reach_insert_split tail head hvw hvw' with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2
  · intro hw
    have he_r : Reach tail head (insert e F) (tail e) (head e) :=
      reach_of_mem tail head (Finset.mem_insert_self e F)
    have hsub : F ⊆ insert e F := Finset.subset_insert e F
    rcases h with h1 | h2 <;> rcases hw with hw1 | hw2
    · exact reach_trans tail head (reach_mono tail head hsub h1) (reach_mono tail head hsub hw1)
    · exact reach_trans tail head (reach_mono tail head hsub h1)
        (reach_trans tail head he_r (reach_mono tail head hsub hw2))
    · exact reach_trans tail head (reach_mono tail head hsub h2)
        (reach_trans tail head (reach_symm tail head he_r) (reach_mono tail head hsub hw1))
    · exact reach_trans tail head (reach_mono tail head hsub h2) (reach_mono tail head hsub hw2)

private lemma compSet_insert_of_not_reach {F : Finset E} {e : E} {v : V}
    (h1 : ¬ Reach tail head F v (tail e)) (h2 : ¬ Reach tail head F v (head e)) :
    compSet tail head (insert e F) v = compSet tail head F v := by
  classical
  ext w
  simp only [mem_compSet]
  constructor
  · intro hvw
    by_contra hvw'
    rcases reach_insert_split tail head hvw hvw' with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact h1 ha
    · exact h2 ha
  · exact reach_mono tail head (Finset.subset_insert e F)

private lemma compCount_insert_of_not_reach {F : Finset E} {e : E}
    (hnr : ¬ Reach tail head F (tail e) (head e)) :
    compCount tail head (insert e F) + 1 = compCount tail head F := by
  classical
  set S := Finset.univ.image (compSet tail head F)
  set S' := Finset.univ.image (compSet tail head (insert e F))
  set C₁ := compSet tail head F (tail e)
  set C₂ := compSet tail head F (head e)
  set C₁₂ := C₁ ∪ C₂
  have hC₁ : C₁ ∈ S := Finset.mem_image.mpr ⟨tail e, Finset.mem_univ _, rfl⟩
  have hC₂ : C₂ ∈ S := Finset.mem_image.mpr ⟨head e, Finset.mem_univ _, rfl⟩
  have hC₁₂_ne : C₁ ≠ C₂ := fun h => hnr ((compSet_eq_iff tail head).mp h)
  have hC₁₂_notS : C₁₂ ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
    have ht : tail e ∈ compSet tail head F v := by
      rw [hv]; exact Finset.mem_union_left _ ((mem_compSet tail head).mpr (reach_refl tail head F _))
    have hh : head e ∈ compSet tail head F v := by
      rw [hv]; exact Finset.mem_union_right _ ((mem_compSet tail head).mpr (reach_refl tail head F _))
    exact hnr (reach_trans tail head (reach_symm tail head ((mem_compSet tail head).mp ht))
      ((mem_compSet tail head).mp hh))
  have hS'_eq : S' = insert C₁₂ ((S.erase C₁).erase C₂) := by
    ext A
    simp only [S', S, Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : Reach tail head F v (tail e) ∨ Reach tail head F v (head e)
      · exact Or.inl (compSet_insert_of_reach tail head hv)
      · push Not at hv
        rw [compSet_insert_of_not_reach tail head hv.1 hv.2]
        right
        refine ⟨fun h => hv.2 ((compSet_eq_iff tail head).mp h),
          fun h => hv.1 ((compSet_eq_iff tail head).mp h), v, rfl⟩
    · rintro (rfl | ⟨hA2, hA1, v, rfl⟩)
      · exact ⟨tail e, compSet_insert_of_reach tail head (Or.inl (reach_refl tail head F _))⟩
      · refine ⟨v, compSet_insert_of_not_reach tail head ?_ ?_⟩
        · intro h1; exact hA1 ((compSet_eq_iff tail head).mpr h1)
        · intro h2; exact hA2 ((compSet_eq_iff tail head).mpr h2)
  have hnot_mem : C₁₂ ∉ (S.erase C₁).erase C₂ := fun h =>
    hC₁₂_notS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hC₂_in : C₂ ∈ S.erase C₁ := Finset.mem_erase.mpr ⟨hC₁₂_ne.symm, hC₂⟩
  change S'.card + 1 = S.card
  rw [hS'_eq, Finset.card_insert_of_notMem hnot_mem]
  have h1 := Finset.card_erase_add_one hC₂_in
  have h2 := Finset.card_erase_add_one hC₁
  omega

private lemma compCount_forest {F : Finset E} (hF : IsForest tail head F) :
    compCount tail head F + F.card = Fintype.card V := by
  induction F using Finset.induction_on with
  | empty => simp [compCount_empty]
  | @insert e F' he ih =>
    have hF' : IsForest tail head F' := isForest_subset tail head (Finset.subset_insert e F') hF
    have hnr : ¬ Reach tail head F' (tail e) (head e) := by
      have h := hF e (Finset.mem_insert_self e F')
      rwa [Finset.erase_insert he] at h
    have hstep := compCount_insert_of_not_reach tail head hnr
    have hih := ih hF'
    rw [Finset.card_insert_of_notMem he]
    omega

private lemma compCount_pos [Nonempty V] (F : Finset E) : 1 ≤ compCount tail head F := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  exact Finset.card_pos.mpr ⟨compSet tail head F v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩

private lemma compCount_eq_of_reach_iff {F₁ F₂ : Finset E}
    (h : ∀ u v, Reach tail head F₁ u v ↔ Reach tail head F₂ u v) :
    compCount tail head F₁ = compCount tail head F₂ := by
  classical
  have hcs : compSet tail head F₁ = compSet tail head F₂ := by
    funext u; ext v; simp only [mem_compSet]; exact h u v
  simp [compCount, hcs]

private lemma reach_of_forest_card {F : Finset E} (hF : IsForest tail head F)
    (hV : 1 ≤ Fintype.card V) (hcard : Fintype.card V - 1 ≤ F.card) :
    ∀ u w : V, Reach tail head F u w := by
  classical
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcc := compCount_forest tail head hF
  have hpos := compCount_pos tail head F
  have h1 : (Finset.univ.image (compSet tail head F)).card = 1 := by
    change compCount tail head F = 1; omega
  obtain ⟨C, hC⟩ := Finset.card_eq_one.mp h1
  intro u w
  have hu : compSet tail head F u = C := by
    have : compSet tail head F u ∈ Finset.univ.image (compSet tail head F) :=
      Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    rw [hC, Finset.mem_singleton] at this; exact this
  have hw : compSet tail head F w = C := by
    have : compSet tail head F w ∈ Finset.univ.image (compSet tail head F) :=
      Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
    rw [hC, Finset.mem_singleton] at this; exact this
  exact (compSet_eq_iff tail head).mp (hu.trans hw.symm)

/-! ### Fundamental cycles and forest exchanges -/

private def inFundCycle (F : Finset E) (e f : E) : Prop :=
  f ∈ F ∧ ¬ Reach tail head (F.erase f) (tail e) (head e)

private lemma exchange_forest {F : Finset E} {e f : E}
    (hF : IsForest tail head F) (he : e ∉ F)
    (hr : Reach tail head F (tail e) (head e)) (hfc : inFundCycle tail head F e f) :
    IsForest tail head (insert e (F.erase f)) ∧
    (∀ u v, Reach tail head (insert e (F.erase f)) u v ↔ Reach tail head F u v) ∧
    (insert e (F.erase f)).card = F.card := by
  have hfF : f ∈ F := hfc.1
  have hnr : ¬ Reach tail head (F.erase f) (tail e) (head e) := hfc.2
  have he' : e ∉ F.erase f := fun h => he (Finset.mem_of_mem_erase h)
  have hFf : IsForest tail head (F.erase f) := isForest_subset tail head (Finset.erase_subset f F) hF
  have hF' : IsForest tail head (insert e (F.erase f)) := isForest_insert tail head hFf he' hnr
  have hF_eq : F = insert f (F.erase f) := (Finset.insert_erase hfF).symm
  have hr_ins : Reach tail head (insert f (F.erase f)) (tail e) (head e) := hF_eq ▸ hr
  have hsplit := reach_insert_split tail head hr_ins hnr
  have hf_in_F' : Reach tail head (insert e (F.erase f)) (tail f) (head f) := by
    have hsub : F.erase f ⊆ insert e (F.erase f) := Finset.subset_insert e _
    have he_r := reach_of_mem tail head (Finset.mem_insert_self e (F.erase f))
    rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact reach_trans tail head (reach_mono tail head hsub (reach_symm tail head h1))
        (reach_trans tail head he_r (reach_mono tail head hsub (reach_symm tail head h2)))
    · exact reach_trans tail head (reach_mono tail head hsub h2)
        (reach_trans tail head (reach_symm tail head he_r) (reach_mono tail head hsub h1))
  have hreach_iff : ∀ u v, Reach tail head (insert e (F.erase f)) u v ↔ Reach tail head F u v := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact reach_refl tail head F u
      | tail _ hbc ih =>
        rcases hbc with ⟨g, hg, hxy⟩
        rcases Finset.mem_insert.mp hg with rfl | hg'
        · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact reach_trans tail head ih hr
          · exact reach_trans tail head ih (reach_symm tail head hr)
        · exact reach_trans tail head ih
            (Relation.ReflTransGen.single ⟨g, Finset.mem_of_mem_erase hg', hxy⟩)
    · intro h
      induction h with
      | refl => exact reach_refl tail head _ u
      | tail _ hbc ih =>
        rcases hbc with ⟨g, hg, hxy⟩
        by_cases hgf : g = f
        · subst hgf
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact reach_trans tail head ih hf_in_F'
          · exact reach_trans tail head ih (reach_symm tail head hf_in_F')
        · exact reach_trans tail head ih
            (Relation.ReflTransGen.single ⟨g, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hgf, hg⟩), hxy⟩)
  have hcard : (insert e (F.erase f)).card = F.card := by
    rw [Finset.card_insert_of_notMem he', Finset.card_erase_of_mem hfF]
    have hpos : 0 < F.card := Finset.card_pos.mpr ⟨f, hfF⟩
    omega
  exact ⟨hF', hreach_iff, hcard⟩

private lemma inFundCycle_exchange_iff {F : Finset E} {e f a g : E}
    (hF : IsForest tail head F) (he : e ∉ F)
    (hre : Reach tail head F (tail e) (head e)) (hfc : inFundCycle tail head F e f)
    (hra : Reach tail head F (tail a) (head a))
    (hno : ¬ inFundCycle tail head F a f) (hg : g ∈ F.erase f) :
    inFundCycle tail head (insert e (F.erase f)) a g ↔ inFundCycle tail head F a g := by
  have hgF : g ∈ F := Finset.mem_of_mem_erase hg
  have hgf : g ≠ f := (Finset.mem_erase.mp hg).1
  have hge : g ≠ e := fun h => he (h ▸ hgF)
  have hg_in' : g ∈ insert e (F.erase f) := Finset.mem_insert_of_mem hg
  have her_eq : (insert e (F.erase f)).erase g = insert e ((F.erase f).erase g) :=
    Finset.erase_insert_of_ne hge.symm
  have hra_ef : Reach tail head (F.erase f) (tail a) (head a) := by
    by_contra h
    exact hno ⟨hfc.1, h⟩
  simp only [inFundCycle, hg_in', hgF, true_and, her_eq]
  constructor
  · intro h1 h2
    have hboth := reach_erase_two tail head hF hra_ef h2
    exact h1 (reach_mono tail head (Finset.subset_insert e _) hboth)
  · intro h1 h2
    have hno0 : ¬ Reach tail head ((F.erase f).erase g) (tail a) (head a) := fun h =>
      h1 (reach_mono tail head (by
        intro x hx
        have h1' := Finset.mem_erase.mp hx
        exact Finset.mem_erase.mpr ⟨h1'.1, Finset.mem_of_mem_erase h1'.2⟩) h)
    have hsub : (F.erase f).erase g ⊆ F.erase f := Finset.erase_subset g (F.erase f)
    rcases reach_insert_split tail head h2 hno0 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have h1' := reach_mono tail head hsub hu
      have h2' := reach_mono tail head hsub hv
      exact hfc.2 (reach_trans tail head (reach_symm tail head h1')
        (reach_trans tail head hra_ef (reach_symm tail head h2')))
    · have h1' := reach_mono tail head hsub hu
      have h2' := reach_mono tail head hsub hv
      exact hfc.2 (reach_trans tail head h2'
        (reach_trans tail head (reach_symm tail head hra_ef) h1'))

private lemma multi_exchange_forest :
    ∀ (ps : List (E × E)) (F : Finset E),
      IsForest tail head F →
      (∀ p ∈ ps, p.1 ∉ F) →
      (∀ p ∈ ps, p.2 ∈ F) →
      (ps.map Prod.fst).Nodup →
      (ps.map Prod.snd).Nodup →
      (∀ p ∈ ps, Reach tail head F (tail p.1) (head p.1)) →
      (∀ p ∈ ps, inFundCycle tail head F p.1 p.2) →
      (∀ i j (hi : i < ps.length) (hj : j < ps.length), i < j →
        ¬ inFundCycle tail head F (ps[i]'hi).1 (ps[j]'hj).2) →
      let F' := (F \ (ps.map Prod.snd).toFinset) ∪ (ps.map Prod.fst).toFinset
      IsForest tail head F' ∧
      (∀ u v, Reach tail head F' u v ↔ Reach tail head F u v) ∧
      F'.card = F.card := by
  intro ps
  induction ps using List.reverseRecOn with
  | nil =>
    intro F hF _ _ _ _ _ _ _
    simp [hF]
  | append_singleton ps ab ih =>
    rcases ab with ⟨a, b⟩
    intro F hF ha_not hb_in hnd1 hnd2 hreach hfc hno
    have ha_not_F : a ∉ F := ha_not (a, b) (by simp)
    have hb_in_F : b ∈ F := hb_in (a, b) (by simp)
    have hra : Reach tail head F (tail a) (head a) := hreach (a, b) (by simp)
    have hfca : inFundCycle tail head F a b := hfc (a, b) (by simp)
    obtain ⟨hF1, hreach1, hcard1⟩ := exchange_forest tail head hF ha_not_F hra hfca
    set F₁ := insert a (F.erase b)
    have hnd1' : (ps.map Prod.fst).Nodup ∧ a ∉ ps.map Prod.fst := by
      rw [List.map_append, List.map_singleton, List.nodup_append] at hnd1
      exact ⟨hnd1.1, fun h => hnd1.2.2 a h a (List.mem_singleton_self a) rfl⟩
    have hnd2' : (ps.map Prod.snd).Nodup ∧ b ∉ ps.map Prod.snd := by
      rw [List.map_append, List.map_singleton, List.nodup_append] at hnd2
      exact ⟨hnd2.1, fun h => hnd2.2.2 b h b (List.mem_singleton_self b) rfl⟩
    have hps_not_b : ∀ p ∈ ps, p.2 ≠ b := fun p hp heq =>
      hnd2'.2 (List.mem_map.mpr ⟨p, hp, heq⟩)
    have hps_not_a : ∀ p ∈ ps, p.1 ≠ a := fun p hp heq =>
      hnd1'.2 (List.mem_map.mpr ⟨p, hp, heq⟩)
    have hps_no_b : ∀ p ∈ ps, ¬ inFundCycle tail head F p.1 b := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hlen : (ps ++ [(a, b)]).length = ps.length + 1 := by simp
      have hi' : i < (ps ++ [(a, b)]).length := by omega
      have hj' : ps.length < (ps ++ [(a, b)]).length := by omega
      have h := hno i ps.length hi' hj' hi
      simpa [List.getElem_append_left hi] using h
    have hih := ih F₁ hF1
      (fun p hp => by
        intro hm
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact hps_not_a p hp h1
        · exact ha_not p (by simp [hp]) (Finset.mem_of_mem_erase h2))
      (fun p hp => Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hps_not_b p hp, hb_in p (by simp [hp])⟩))
      hnd1'.1 hnd2'.1
      (fun p hp => (hreach1 _ _).mpr (hreach p (by simp [hp])))
      (fun p hp => by
        have hg : p.2 ∈ F.erase b := Finset.mem_erase.mpr ⟨hps_not_b p hp, hb_in p (by simp [hp])⟩
        exact (inFundCycle_exchange_iff tail head hF ha_not_F hra hfca
          (hreach p (by simp [hp])) (hps_no_b p hp) hg).mpr (hfc p (by simp [hp])))
      (fun i j hi hj hij => by
        have hlen : (ps ++ [(a, b)]).length = ps.length + 1 := by simp
        have hi' : i < (ps ++ [(a, b)]).length := by omega
        have hj' : j < (ps ++ [(a, b)]).length := by omega
        have hp_i : ps[i]'hi ∈ ps := List.getElem_mem hi
        have hp_j : ps[j]'hj ∈ ps := List.getElem_mem hj
        have hg : (ps[j]'hj).2 ∈ F.erase b :=
          Finset.mem_erase.mpr ⟨hps_not_b _ hp_j, hb_in _ (by simp [hp_j])⟩
        rw [inFundCycle_exchange_iff tail head hF ha_not_F hra hfca
          (hreach _ (by simp [hp_i])) (hps_no_b _ hp_i) hg]
        have h := hno i j hi' hj' hij
        simpa [List.getElem_append_left hi, List.getElem_append_left hj] using h)
    have hset_eq : (F \ ((ps ++ [(a, b)]).map Prod.snd).toFinset) ∪
        ((ps ++ [(a, b)]).map Prod.fst).toFinset =
        (F₁ \ (ps.map Prod.snd).toFinset) ∪ (ps.map Prod.fst).toFinset := by
      ext x
      simp only [F₁, List.map_append, List.map_singleton, List.toFinset_append,
        Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_erase, List.mem_toFinset, List.mem_singleton]
      constructor
      · rintro (⟨hxF, hxn⟩ | (hxm | rfl))
        · push Not at hxn
          exact Or.inl ⟨Or.inr ⟨hxn.2, hxF⟩, hxn.1⟩
        · exact Or.inr hxm
        · refine Or.inl ⟨Or.inl rfl, fun hm => ?_⟩
          rcases List.mem_map.mp hm with ⟨p, hp, hpa⟩
          exact ha_not_F (hpa ▸ hb_in p (by simp [hp]))
      · rintro (⟨(rfl | ⟨hxb, hxF⟩), hxn⟩ | hxm)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨hxF, by push Not; exact ⟨hxn, hxb⟩⟩
        · exact Or.inr (Or.inl hxm)
    dsimp only at hih ⊢
    rw [hset_eq]
    exact ⟨hih.1, fun u v => (hih.2.1 u v).trans (hreach1 u v), hih.2.2.trans hcard1⟩

private lemma reach_inter_of_closed {F R : Finset E} {u v : V}
    (hF : IsForest tail head F) (hr : Reach tail head F u v)
    (hcl : ∀ f ∈ F, ¬ Reach tail head (F.erase f) u v → f ∈ R) :
    Reach tail head (F ∩ R) u v := by
  suffices ∀ n (F : Finset E), (F \ R).card = n → IsForest tail head F →
      Reach tail head F u v →
      (∀ f ∈ F, ¬ Reach tail head (F.erase f) u v → f ∈ R) →
      Reach tail head (F ∩ R) u v from this (F \ R).card F rfl hF hr hcl
  intro n
  induction n with
  | zero =>
    intro F hcard _ hr' _
    have hemp : F \ R = ∅ := Finset.card_eq_zero.mp hcard
    have hsub : F ⊆ R := Finset.sdiff_eq_empty_iff_subset.mp hemp
    rwa [Finset.inter_eq_left.mpr hsub]
  | succ k ih =>
    intro F hcard hF' hr' hcl'
    have hne : (F \ R).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨g, hg⟩ := hne
    have hgF : g ∈ F := (Finset.mem_sdiff.mp hg).1
    have hgR : g ∉ R := (Finset.mem_sdiff.mp hg).2
    have hrg : Reach tail head (F.erase g) u v := by
      by_contra hno
      exact hgR (hcl' g hgF hno)
    have hF'' : IsForest tail head (F.erase g) :=
      isForest_subset tail head (Finset.erase_subset g F) hF'
    have hcard'' : ((F.erase g) \ R).card = k := by
      have heq : (F.erase g) \ R = (F \ R).erase g := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem hg, hcard]
      omega
    have hcl'' : ∀ f ∈ F.erase g, ¬ Reach tail head ((F.erase g).erase f) u v → f ∈ R := by
      intro f hf hno
      apply hcl' f (Finset.mem_of_mem_erase hf)
      intro hrf
      exact hno (reach_erase_two tail head hF' hrg hrf)
    exact reach_mono tail head (Finset.inter_subset_inter_right (Finset.erase_subset g F))
      (ih (F.erase g) hcard'' hF'' hrg hcl'')

/-! ### 4-edge-connectivity partition cut bound -/

private lemma cut_ge_four {C : Finset V}
    (h4 : ∀ S : Finset E, S.card < 4 → ∀ u w : V,
      Relation.ReflTransGen
        (fun x y => ∃ e : E, e ∉ S ∧ ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)))
        u w)
    (hne : C.Nonempty) (hprop : ∃ w : V, w ∉ C) :
    4 ≤ (Finset.univ.filter (fun e : E =>
      (tail e ∈ C ∧ head e ∉ C) ∨ (head e ∈ C ∧ tail e ∉ C))).card := by
  by_contra hlt
  push Not at hlt
  set S := Finset.univ.filter (fun e : E =>
    (tail e ∈ C ∧ head e ∉ C) ∨ (head e ∈ C ∧ tail e ∉ C))
  obtain ⟨u, hu⟩ := hne
  obtain ⟨w, hw⟩ := hprop
  have hreach := h4 S hlt u w
  have hstay : ∀ x y, Relation.ReflTransGen
      (fun a b => ∃ e : E, e ∉ S ∧ ((tail e = a ∧ head e = b) ∨ (tail e = b ∧ head e = a))) x y →
      x ∈ C → y ∈ C := by
    intro x y h hx
    induction h with
    | refl => exact hx
    | tail _ hbc ih =>
      rcases hbc with ⟨e, heS, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
      · by_contra hc
        exact heS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht ▸ ih, hh ▸ hc⟩⟩)
      · by_contra hc
        exact heS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hh ▸ ih, ht ▸ hc⟩⟩)
  exact hw (hstay u w hreach hu)

private lemma cross_edges_ge_of_four_edge_conn
    (h4 : ∀ S : Finset E, S.card < 4 → ∀ u w : V,
      Relation.ReflTransGen
        (fun x y => ∃ e : E, e ∉ S ∧ ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)))
        u w)
    (F B : Finset E) (hB : ∀ e : E, ¬ Reach tail head F (tail e) (head e) → e ∈ B) :
    2 * (compCount tail head F - 1) ≤ B.card := by
  classical
  set I := Finset.univ.image (compSet tail head F)
  change 2 * (I.card - 1) ≤ B.card
  by_cases hI : I.card ≤ 1
  · omega
  push Not at hI
  set Ecross := Finset.univ.filter (fun e : E => ¬ Reach tail head F (tail e) (head e))
  have hEcross_le : Ecross.card ≤ B.card := by
    apply Finset.card_le_card
    intro e he
    exact hB e (Finset.mem_filter.mp he).2
  have hcut : ∀ C ∈ I, 4 ≤ (Finset.univ.filter (fun e : E =>
      (tail e ∈ C ∧ head e ∉ C) ∨ (head e ∈ C ∧ tail e ∉ C))).card := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
    have hne : (compSet tail head F u).Nonempty :=
      ⟨u, (mem_compSet tail head).mpr (reach_refl tail head F u)⟩
    have hother : ∃ C' ∈ I, C' ≠ compSet tail head F u := by
      by_contra hall
      push Not at hall
      have hsub : I ⊆ {compSet tail head F u} := fun x hx =>
        Finset.mem_singleton.mpr (hall x hx)
      have := Finset.card_le_card hsub
      simp at this
      omega
    obtain ⟨C', hC', hne'⟩ := hother
    rcases Finset.mem_image.mp hC' with ⟨w, _, rfl⟩
    have hw : w ∉ compSet tail head F u := fun hm =>
      hne' ((compSet_eq_iff tail head).mpr ((mem_compSet tail head).mp hm)).symm
    exact cut_ge_four tail head h4 hne ⟨w, hw⟩
  have hsum_ge : 4 * I.card ≤ ∑ C ∈ I, (Finset.univ.filter (fun e : E =>
      (tail e ∈ C ∧ head e ∉ C) ∨ (head e ∈ C ∧ tail e ∉ C))).card := by
    calc 4 * I.card = ∑ _C ∈ I, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hcut
  have hdouble : (∑ C ∈ I, (Finset.univ.filter (fun e : E =>
      (tail e ∈ C ∧ head e ∉ C) ∨ (head e ∈ C ∧ tail e ∉ C))).card) = 2 * Ecross.card := by
    have hlhs : (∑ C ∈ I, (Finset.univ.filter (fun e : E =>
        (tail e ∈ C ∧ head e ∉ C) ∨ (head e ∈ C ∧ tail e ∉ C))).card) =
        ∑ e : E, (I.filter (fun C =>
          (tail e ∈ C ∧ head e ∉ C) ∨ (head e ∈ C ∧ tail e ∉ C))).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hlhs]
    have hterm : ∀ e : E, (I.filter (fun C =>
        (tail e ∈ C ∧ head e ∉ C) ∨ (head e ∈ C ∧ tail e ∉ C))).card =
        if e ∈ Ecross then 2 else 0 := by
      intro e
      by_cases he : e ∈ Ecross
      · rw [if_pos he]
        have hnr : ¬ Reach tail head F (tail e) (head e) := (Finset.mem_filter.mp he).2
        set Ct := compSet tail head F (tail e)
        set Ch := compSet tail head F (head e)
        have hCtCh : Ct ≠ Ch := fun h => hnr ((compSet_eq_iff tail head).mp h)
        have hfilt : I.filter (fun C =>
            (tail e ∈ C ∧ head e ∉ C) ∨ (head e ∈ C ∧ tail e ∉ C)) = {Ct, Ch} := by
          ext C
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hCI, (⟨ht, _⟩ | ⟨hh, _⟩)⟩
            · rcases Finset.mem_image.mp hCI with ⟨v, _, rfl⟩
              exact Or.inl ((compSet_eq_iff tail head).mpr ((mem_compSet tail head).mp ht))
            · rcases Finset.mem_image.mp hCI with ⟨v, _, rfl⟩
              exact Or.inr ((compSet_eq_iff tail head).mpr ((mem_compSet tail head).mp hh))
          · rintro (rfl | rfl)
            · refine ⟨Finset.mem_image.mpr ⟨tail e, Finset.mem_univ _, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
              · exact (mem_compSet tail head).mpr (reach_refl tail head F _)
              · exact fun h => hnr ((mem_compSet tail head).mp h)
            · refine ⟨Finset.mem_image.mpr ⟨head e, Finset.mem_univ _, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
              · exact (mem_compSet tail head).mpr (reach_refl tail head F _)
              · exact fun h => hnr (reach_symm tail head ((mem_compSet tail head).mp h))
        rw [hfilt, Finset.card_pair hCtCh]
      · rw [if_neg he]
        have hr : Reach tail head F (tail e) (head e) := by
          simp only [Ecross, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at he
          exact he
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro C hCI
        rcases Finset.mem_image.mp hCI with ⟨v, _, rfl⟩
        rintro (⟨ht, hh⟩ | ⟨hh, ht⟩)
        · exact hh ((mem_compSet tail head).mpr (reach_trans tail head ((mem_compSet tail head).mp ht) hr))
        · exact ht ((mem_compSet tail head).mpr
            (reach_trans tail head ((mem_compSet tail head).mp hh) (reach_symm tail head hr)))
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 2
    ext e; simp
  omega

/-! ### Shortest augmenting path extraction and augmentation -/

private def PairList (F : Finset E) : List E → List (E × E)
  | [] => []
  | [_] => []
  | x :: y :: rest =>
    if y ∈ F then (x, y) :: PairList F (y :: rest) else PairList F (y :: rest)

private lemma mem_pairList_iff (F : Finset E) :
    ∀ (L : List E) (p : E × E),
      p ∈ PairList F L ↔
      ∃ (i : ℕ) (hi : i + 1 < L.length), L[i] = p.1 ∧ L[i + 1] = p.2 ∧ L[i + 1] ∈ F := by
  intro L
  induction L with
  | nil => intro p; simp [PairList]
  | cons x xs ih =>
    cases xs with
    | nil => intro p; simp [PairList]
    | cons y rest =>
      intro p
      simp only [PairList]
      split_ifs with hy
      · simp only [List.mem_cons, ih p]
        constructor
        · rintro (rfl | ⟨i, hi, h1, h2, h3⟩)
          · exact ⟨0, by simp, rfl, rfl, hy⟩
          · exact ⟨i + 1, by simpa using hi, h1, h2, h3⟩
        · rintro ⟨i, hi, h1, h2, h3⟩
          cases i with
          | zero => exact Or.inl (Prod.ext h1.symm h2.symm)
          | succ k => exact Or.inr ⟨k, by simpa using hi, h1, h2, h3⟩
      · rw [ih p]
        constructor
        · rintro ⟨i, hi, h1, h2, h3⟩
          exact ⟨i + 1, by simpa using hi, h1, h2, h3⟩
        · rintro ⟨i, hi, h1, h2, h3⟩
          cases i with
          | zero => exact absurd h3 hy
          | succ k => exact ⟨k, by simpa using hi, h1, h2, h3⟩

private lemma pairList_index_order (F : Finset E) :
    ∀ (L : List E),
      ∃ idx : ℕ → ℕ,
        (∀ i j, i < (PairList F L).length → j < (PairList F L).length → i < j → idx i < idx j) ∧
        ∀ k (hk : k < (PairList F L).length),
          ∃ hlt : idx k + 1 < L.length,
            ((PairList F L)[k]'hk).1 = L[idx k]'(by omega) ∧
            ((PairList F L)[k]'hk).2 = L[idx k + 1]'hlt ∧
            L[idx k + 1]'hlt ∈ F := by
  intro L
  induction L with
  | nil => exact ⟨fun _ => 0, fun _ _ hi => by simp [PairList] at hi, fun _ hk => by simp [PairList] at hk⟩
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨fun _ => 0, fun _ _ hi => by simp [PairList] at hi, fun _ hk => by simp [PairList] at hk⟩
    | cons y rest =>
      obtain ⟨idx, hmono, hspec⟩ := ih
      by_cases hy : y ∈ F
      · have hpl : PairList F (x :: y :: rest) = (x, y) :: PairList F (y :: rest) := by
          simp [PairList, hy]
        rw [hpl]
        refine ⟨fun k => match k with | 0 => 0 | k' + 1 => idx k' + 1, ?_, ?_⟩
        · intro i j hi hj hij
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' => dsimp; omega
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              dsimp
              have := hmono i' j' (by simpa using hi) (by simpa using hj) (by omega)
              omega
        · intro k hk
          cases k with
          | zero => exact ⟨by simp, rfl, rfl, hy⟩
          | succ k' =>
            obtain ⟨hlt, h1, h2, h3⟩ := hspec k' (by simpa using hk)
            exact ⟨by simpa using hlt, h1, h2, h3⟩
      · have hpl : PairList F (x :: y :: rest) = PairList F (y :: rest) := by
          simp [PairList, hy]
        rw [hpl]
        refine ⟨fun k => idx k + 1, ?_, ?_⟩
        · intro i j hi hj hij
          dsimp only
          have := hmono i j hi hj hij; omega
        · intro k hk
          obtain ⟨hlt, h1, h2, h3⟩ := hspec k hk
          exact ⟨by simpa using hlt, h1, h2, h3⟩

private lemma exists_augment_of_path {F₁ F₂ : Finset E}
    (hdisj : Disjoint F₁ F₂) (hF₁ : IsForest tail head F₁) (hF₂ : IsForest tail head F₂)
    (L : List E) (hne : L ≠ [])
    (hstart1 : L.head hne ∉ F₁) (hstart2 : L.head hne ∉ F₂)
    (htarg : (L.getLast hne ∉ F₁ ∧ ¬ Reach tail head F₁ (tail (L.getLast hne)) (head (L.getLast hne))) ∨
      (L.getLast hne ∉ F₂ ∧ ¬ Reach tail head F₂ (tail (L.getLast hne)) (head (L.getLast hne))))
    (hchain : L.IsChain (fun x y =>
      (x ∉ F₁ ∧ inFundCycle tail head F₁ x y) ∨ (x ∉ F₂ ∧ inFundCycle tail head F₂ x y)))
    (hmin : ∀ L' : List E, (hne' : L' ≠ []) →
      L'.head hne' ∉ F₁ → L'.head hne' ∉ F₂ →
      ((L'.getLast hne' ∉ F₁ ∧ ¬ Reach tail head F₁ (tail (L'.getLast hne')) (head (L'.getLast hne'))) ∨
       (L'.getLast hne' ∉ F₂ ∧ ¬ Reach tail head F₂ (tail (L'.getLast hne')) (head (L'.getLast hne')))) →
      L'.IsChain (fun x y =>
        (x ∉ F₁ ∧ inFundCycle tail head F₁ x y) ∨ (x ∉ F₂ ∧ inFundCycle tail head F₂ x y)) →
      L.length ≤ L'.length) :
    ∃ F₁' F₂' : Finset E, Disjoint F₁' F₂' ∧
      IsForest tail head F₁' ∧ IsForest tail head F₂' ∧
      F₁'.card + F₂'.card = F₁.card + F₂.card + 1 := by
  let DArc : E → E → Prop := fun x y =>
    (x ∉ F₁ ∧ inFundCycle tail head F₁ x y) ∨ (x ∉ F₂ ∧ inFundCycle tail head F₂ x y)
  have hchain_idx : ∀ i (hi : i + 1 < L.length), DArc (L[i]'(by omega)) (L[i + 1]'hi) :=
    List.isChain_iff_getElem.mp hchain
  -- No shortcut: for i + 1 < j < L.length, ¬ DArc L[i] L[j]
  have hno_short : ∀ i j (hi : i < L.length) (hj : j < L.length), i + 1 < j →
      ¬ DArc (L[i]'hi) (L[j]'hj) := by
    intro i j hi hj hij harc
    let L' := L.take (i + 1) ++ L.drop j
    have hlen_lt : L'.length < L.length := by
      simp only [L', List.length_append, List.length_take, List.length_drop]
      omega
    have hne' : L' ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [L', List.length_append, List.length_take, List.length_drop, List.length_nil] at this
      omega
    have hhead' : L'.head hne' = L.head hne := by
      rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
      have hpos : 0 < (L.take (i + 1)).length := by simp; omega
      simp [L', List.getElem_append_left hpos]
    have hlast' : L'.getLast hne' = L.getLast hne := by
      have h2 : L.drop j ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      rw [List.getLast_append_of_ne_nil _ h2, List.getLast_drop h2]
    have hchain' : L'.IsChain DArc := by
      rw [List.isChain_iff_getElem]
      intro k hk
      have htake_len : (L.take (i + 1)).length = i + 1 := by simp; omega
      by_cases hk1 : k + 1 < i + 1
      · have hk0 : k < (L.take (i + 1)).length := by omega
        have hk1' : k + 1 < (L.take (i + 1)).length := by omega
        simp only [L', List.getElem_append_left hk0, List.getElem_append_left hk1',
          List.getElem_take]
        exact hchain_idx k (by omega)
      · by_cases hk2 : k = i
        · subst k
          have hk0 : i < (L.take (i + 1)).length := by omega
          have hk1' : (L.take (i + 1)).length ≤ i + 1 := by omega
          have hL1 : L'[i]'(by omega) = L[i]'hi := by
            simp only [L', List.getElem_append_left hk0, List.getElem_take]
          have hL2 : L'[i + 1]'hk = L[j]'hj := by
            simp only [L', List.getElem_append_right hk1', List.getElem_drop, htake_len,
              Nat.sub_self, Nat.add_zero]
          rw [hL1, hL2]
          exact harc
        · have hk0 : (L.take (i + 1)).length ≤ k := by omega
          have hk1' : (L.take (i + 1)).length ≤ k + 1 := by omega
          simp only [L', List.getElem_append_right hk0, List.getElem_append_right hk1',
            List.getElem_drop, htake_len]
          have heq1 : j + (k + 1 - (i + 1)) = j + (k - (i + 1)) + 1 := by omega
          simp only [heq1]
          exact hchain_idx (j + (k - (i + 1))) (by simp only [L', List.length_append, List.length_take, List.length_drop] at hk; omega)
    have hge := hmin L' hne' (hhead' ▸ hstart1) (hhead' ▸ hstart2) (hlast' ▸ htarg) hchain'
    omega
  -- L is Nodup
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    dsimp only at hab
    by_contra hne_ab
    wlog hlt : a.val < b.val generalizing a b
    · have hne_val : a.val ≠ b.val := fun h => hne_ab (Fin.ext h)
      exact this hab.symm (Ne.symm hne_ab) (by omega)
    let L' := L.take a.val ++ L.drop b.val
    have hlen_lt : L'.length < L.length := by
      simp only [L', List.length_append, List.length_take, List.length_drop]
      have ha := a.isLt; have hb := b.isLt; omega
    have hne' : L' ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [L', List.length_append, List.length_take, List.length_drop, List.length_nil] at this
      have hb := b.isLt; omega
    have hhead' : L'.head hne' = L.head hne := by
      rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
      by_cases ha0 : a.val = 0
      · simp [L', ha0, ← hab]
      · simp [L', List.getElem_append_left (by simp; omega : 0 < (L.take a.val).length)]
    have hlast' : L'.getLast hne' = L.getLast hne := by
      have h2 : L.drop b.val ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; have := b.isLt; omega
      rw [List.getLast_append_of_ne_nil _ h2, List.getLast_drop h2]
    have hchain' : L'.IsChain DArc := by
      rw [List.isChain_iff_getElem]
      intro k hk
      have htake_len : (L.take a.val).length = a.val := by simp [a.isLt.le]
      by_cases hk1 : k + 1 < a.val
      · simp only [L', List.getElem_append_left (by omega : k < (L.take a.val).length),
          List.getElem_append_left (by omega : k + 1 < (L.take a.val).length), List.getElem_take]
        exact hchain_idx k (by have := a.isLt; omega)
      · by_cases hk2 : k + 1 = a.val
        · have hL1 : L'[k]'(by omega) = L[k]'(by have := a.isLt; omega) := by
            simp only [L', List.getElem_append_left (by omega : k < (L.take a.val).length),
              List.getElem_take]
          have hL2 : L'[k + 1]'hk = L[b.val]'b.isLt := by
            have hge : (L.take a.val).length ≤ k + 1 := by omega
            have hsub : k + 1 - (L.take a.val).length = 0 := by omega
            simp only [L', List.getElem_append_right hge, List.getElem_drop, hsub, Nat.add_zero]
          rw [hL1, hL2, ← hab]
          have hidx_eq : L[k + 1]'(by have := a.isLt; omega) = L[a.val]'a.isLt := by congr 1
          rw [← hidx_eq]
          exact hchain_idx k (by have := a.isLt; omega)
        · simp only [L', List.getElem_append_right (by omega : (L.take a.val).length ≤ k),
            List.getElem_append_right (by omega : (L.take a.val).length ≤ k + 1),
            List.getElem_drop, htake_len]
          have heq1 : b.val + (k + 1 - a.val) = b.val + (k - a.val) + 1 := by omega
          simp only [heq1]
          exact hchain_idx (b.val + (k - a.val)) (by
            simp only [L', List.length_append, List.length_take, List.length_drop] at hk
            have := a.isLt; have := b.isLt; omega)
    have hge := hmin L' hne' (hhead' ▸ hstart1) (hhead' ▸ hstart2) (hlast' ▸ htarg) hchain'
    omega
  -- No internal target: for i + 1 < L.length, ¬ Target L[i]
  have hno_targ : ∀ i (hi : i + 1 < L.length),
      Reach tail head F₁ (tail (L[i]'(by omega))) (head (L[i]'(by omega))) ∧
      Reach tail head F₂ (tail (L[i]'(by omega))) (head (L[i]'(by omega))) := by
    intro i hi
    have hnot : ¬ ((L[i]'(by omega) ∉ F₁ ∧ ¬ Reach tail head F₁ (tail (L[i]'(by omega))) (head (L[i]'(by omega)))) ∨
        (L[i]'(by omega) ∉ F₂ ∧ ¬ Reach tail head F₂ (tail (L[i]'(by omega))) (head (L[i]'(by omega))))) := by
      intro hti
      let L' := L.take (i + 1)
      have hlen_lt : L'.length < L.length := by simp [L']; omega
      have hne' : L' ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [L', List.length_take, List.length_nil] at this; omega
      have hhead' : L'.head hne' = L.head hne := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [L']
      have hlast' : L'.getLast hne' = L[i]'(by omega) := by
        rw [List.getLast_eq_getElem]
        have hlen' : L'.length = i + 1 := by simp [L']; omega
        simp [L', hlen']
      have hchain' : L'.IsChain DArc := by
        rw [List.isChain_iff_getElem]
        intro k hk
        simp only [L', List.getElem_take]
        exact hchain_idx k (by simp [L'] at hk; omega)
      have hge := hmin L' hne' (hhead' ▸ hstart1) (hhead' ▸ hstart2) (hlast' ▸ hti) hchain'
      omega
    constructor
    · by_cases hm : L[i]'(by omega) ∈ F₁
      · exact reach_of_mem tail head hm
      · by_contra hnr; exact hnot (Or.inl ⟨hm, hnr⟩)
    · by_cases hm : L[i]'(by omega) ∈ F₂
      · exact reach_of_mem tail head hm
      · by_contra hnr; exact hnot (Or.inr ⟨hm, hnr⟩)
  -- Helper: check multi_exchange_forest conditions for F = F₁ or F₂
  have hexch : ∀ (F G : Finset E), Disjoint F G → IsForest tail head F →
      (∀ i (hi : i + 1 < L.length), L[i + 1]'hi ∈ F →
        L[i]'(by omega) ∉ F ∧ inFundCycle tail head F (L[i]'(by omega)) (L[i + 1]'hi)) →
      (∀ i j (hi : i < L.length) (hj : j < L.length), i + 1 < j →
        L[i]'(by omega) ∉ F → ¬ inFundCycle tail head F (L[i]'hi) (L[j]'hj)) →
      (∀ i (hi : i + 1 < L.length), Reach tail head F (tail (L[i]'(by omega))) (head (L[i]'(by omega)))) →
      let ps := PairList F L
      let F' := (F \ (ps.map Prod.snd).toFinset) ∪ (ps.map Prod.fst).toFinset
      IsForest tail head F' ∧ (∀ u v, Reach tail head F' u v ↔ Reach tail head F u v) ∧ F'.card = F.card := by
    intro F G _ hF harc_F hno_F hr_F
    obtain ⟨idx, hmono, hspec⟩ := pairList_index_order F L
    apply multi_exchange_forest tail head (PairList F L) F hF
    · intro p hp
      obtain ⟨i, hi, h1, _, hmem⟩ := (mem_pairList_iff F L p).mp hp
      rw [← h1]
      exact (harc_F i hi hmem).1
    · intro p hp
      obtain ⟨i, hi, _, h2, hmem⟩ := (mem_pairList_iff F L p).mp hp
      rw [← h2]
      exact hmem
    · rw [List.nodup_iff_injective_getElem]
      intro a b hab
      simp only [List.getElem_map] at hab
      have ha_lt0 : a.val < (PairList F L).length := by simpa using a.isLt
      have hb_lt0 : b.val < (PairList F L).length := by simpa using b.isLt
      obtain ⟨ha_lt, ha1, _, _⟩ := hspec a.val ha_lt0
      obtain ⟨hb_lt, hb1, _, _⟩ := hspec b.val hb_lt0
      rw [ha1, hb1] at hab
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have heq := hinj (a₁ := ⟨idx a.val, by omega⟩) (a₂ := ⟨idx b.val, by omega⟩) hab
      have hidx_eq : idx a.val = idx b.val := congrArg Fin.val heq
      by_contra hne_ab
      have hne_val : a.val ≠ b.val := fun h => hne_ab (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact absurd hidx_eq (ne_of_lt (hmono a.val b.val ha_lt0 hb_lt0 hlt))
      · exact absurd hidx_eq.symm (ne_of_lt (hmono b.val a.val hb_lt0 ha_lt0 hgt))
    · rw [List.nodup_iff_injective_getElem]
      intro a b hab
      simp only [List.getElem_map] at hab
      have ha_lt0 : a.val < (PairList F L).length := by simpa using a.isLt
      have hb_lt0 : b.val < (PairList F L).length := by simpa using b.isLt
      obtain ⟨ha_lt, _, ha2, _⟩ := hspec a.val ha_lt0
      obtain ⟨hb_lt, _, hb2, _⟩ := hspec b.val hb_lt0
      rw [ha2, hb2] at hab
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have heq := hinj (a₁ := ⟨idx a.val + 1, ha_lt⟩) (a₂ := ⟨idx b.val + 1, hb_lt⟩) hab
      have hidx_eq : idx a.val = idx b.val := by
        have := congrArg Fin.val heq; dsimp only at this; omega
      by_contra hne_ab
      have hne_val : a.val ≠ b.val := fun h => hne_ab (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact absurd hidx_eq (ne_of_lt (hmono a.val b.val ha_lt0 hb_lt0 hlt))
      · exact absurd hidx_eq.symm (ne_of_lt (hmono b.val a.val hb_lt0 ha_lt0 hgt))
    · intro p hp
      obtain ⟨i, hi, h1, _, _⟩ := (mem_pairList_iff F L p).mp hp
      rw [← h1]
      exact hr_F i hi
    · intro p hp
      obtain ⟨i, hi, h1, h2, hmem⟩ := (mem_pairList_iff F L p).mp hp
      rw [← h1, ← h2]
      exact (harc_F i hi hmem).2
    · intro i j hi hj hij
      obtain ⟨hi_lt, hi1, _, hi3⟩ := hspec i hi
      obtain ⟨hj_lt, _, hj2, _⟩ := hspec j hj
      rw [hi1, hj2]
      have hidx_lt : idx i < idx j := hmono i j hi hj hij
      exact hno_F (idx i) (idx j + 1) (by omega) hj_lt (by omega)
        (harc_F (idx i) hi_lt hi3).1
  have harc1 : ∀ i (hi : i + 1 < L.length), L[i + 1]'hi ∈ F₁ →
      L[i]'(by omega) ∉ F₁ ∧ inFundCycle tail head F₁ (L[i]'(by omega)) (L[i + 1]'hi) := by
    intro i hi hmem
    rcases hchain_idx i hi with h1 | h2
    · exact h1
    · exact absurd hmem (Finset.disjoint_right.mp hdisj h2.2.1)
  have harc2 : ∀ i (hi : i + 1 < L.length), L[i + 1]'hi ∈ F₂ →
      L[i]'(by omega) ∉ F₂ ∧ inFundCycle tail head F₂ (L[i]'(by omega)) (L[i + 1]'hi) := by
    intro i hi hmem
    rcases hchain_idx i hi with h1 | h2
    · exact absurd hmem (Finset.disjoint_left.mp hdisj h1.2.1)
    · exact h2
  have hno1 : ∀ i j (hi : i < L.length) (hj : j < L.length), i + 1 < j →
      L[i]'hi ∉ F₁ → ¬ inFundCycle tail head F₁ (L[i]'hi) (L[j]'hj) :=
    fun i j hi hj hij hnot hfc => hno_short i j hi hj hij (Or.inl ⟨hnot, hfc⟩)
  have hno2 : ∀ i j (hi : i < L.length) (hj : j < L.length), i + 1 < j →
      L[i]'hi ∉ F₂ → ¬ inFundCycle tail head F₂ (L[i]'hi) (L[j]'hj) :=
    fun i j hi hj hij hnot hfc => hno_short i j hi hj hij (Or.inr ⟨hnot, hfc⟩)
  obtain ⟨hF1', hreach1', hcard1'⟩ :=
    hexch F₁ F₂ hdisj hF₁ harc1 hno1 (fun i hi => (hno_targ i hi).1)
  obtain ⟨hF2', hreach2', hcard2'⟩ :=
    hexch F₂ F₁ hdisj.symm hF₂ harc2 hno2 (fun i hi => (hno_targ i hi).2)
  set ps₁ := PairList F₁ L
  set ps₂ := PairList F₂ L
  set M₁ := (F₁ \ (ps₁.map Prod.snd).toFinset) ∪ (ps₁.map Prod.fst).toFinset
  set M₂ := (F₂ \ (ps₂.map Prod.snd).toFinset) ∪ (ps₂.map Prod.fst).toFinset
  -- Show M₁ and M₂ are disjoint
  have hdisjM : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [M₁, M₂, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, List.mem_map] at hx1 hx2
    rcases hx1 with ⟨hxF1, hxnot1⟩ | ⟨p1, hp1, hp1eq⟩ <;> rcases hx2 with ⟨hxF2, hxnot2⟩ | ⟨p2, hp2, hp2eq⟩
    · exact Finset.disjoint_left.mp hdisj hxF1 hxF2
    · obtain ⟨i, hi, h1, _, _⟩ := (mem_pairList_iff F₂ L p2).mp hp2
      have hxi : L[i]'(by omega) = x := h1.trans hp2eq
      cases i with
      | zero => exact hstart1 (by rw [List.head_eq_getElem_zero, hxi]; exact hxF1)
      | succ k =>
        exact hxnot1 ⟨(L[k]'(by omega), x),
          (mem_pairList_iff F₁ L _).mpr ⟨k, by omega, rfl, hxi, hxi.symm ▸ hxF1⟩, rfl⟩
    · obtain ⟨i, hi, h1, _, _⟩ := (mem_pairList_iff F₁ L p1).mp hp1
      have hxi : L[i]'(by omega) = x := h1.trans hp1eq
      cases i with
      | zero => exact hstart2 (by rw [List.head_eq_getElem_zero, hxi]; exact hxF2)
      | succ k =>
        exact hxnot2 ⟨(L[k]'(by omega), x),
          (mem_pairList_iff F₂ L _).mpr ⟨k, by omega, rfl, hxi, hxi.symm ▸ hxF2⟩, rfl⟩
    · obtain ⟨i, hi, h1, _, hm1⟩ := (mem_pairList_iff F₁ L p1).mp hp1
      obtain ⟨j, hj, h2, _, hm2⟩ := (mem_pairList_iff F₂ L p2).mp hp2
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have hij : i = j := by
        have := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) (h1.trans (hp1eq.trans (hp2eq.symm.trans h2.symm)))
        exact congrArg Fin.val this
      subst hij
      exact Finset.disjoint_left.mp hdisj hm1 hm2
  -- Show z = L.getLast hne is not in M₁ and not in M₂
  set z := L.getLast hne
  have hz_not_fst : ∀ (F : Finset E), z ∉ (PairList F L).map Prod.fst := by
    intro F hm
    rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
    obtain ⟨i, hi, h1, _, _⟩ := (mem_pairList_iff F L p).mp hp
    have hlen_pos := List.length_pos_of_ne_nil hne
    have hz_eq : z = L[L.length - 1]'(by omega) := List.getLast_eq_getElem hne
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨L.length - 1, by omega⟩)
      (h1.trans (hpeq.trans hz_eq))
    have : i = L.length - 1 := congrArg Fin.val this
    omega
  have hz_not_M1 : z ∉ M₁ := by
    intro hm
    simp only [M₁, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset] at hm
    rcases hm with ⟨hzF1, hznot⟩ | hfst
    · have hlen_pos := List.length_pos_of_ne_nil hne
      by_cases hlen1 : L.length = 1
      · have : z = L.head hne := by
          dsimp only [z]
          rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
          congr 1; omega
        exact hstart1 (this ▸ hzF1)
      · have hidx : L.length - 2 + 1 < L.length := by omega
        have hz_eq : L[L.length - 2 + 1]'hidx = z := by
          dsimp only [z]
          rw [List.getLast_eq_getElem]; congr 1; omega
        exact hznot (List.mem_map.mpr ⟨(L[L.length - 2]'(by omega), z),
          (mem_pairList_iff F₁ L _).mpr ⟨L.length - 2, hidx, rfl, hz_eq, hz_eq.symm ▸ hzF1⟩, rfl⟩)
    · exact hz_not_fst F₁ hfst
  have hz_not_M2 : z ∉ M₂ := by
    intro hm
    simp only [M₂, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset] at hm
    rcases hm with ⟨hzF2, hznot⟩ | hfst
    · have hlen_pos := List.length_pos_of_ne_nil hne
      by_cases hlen1 : L.length = 1
      · have : z = L.head hne := by
          dsimp only [z]
          rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
          congr 1; omega
        exact hstart2 (this ▸ hzF2)
      · have hidx : L.length - 2 + 1 < L.length := by omega
        have hz_eq : L[L.length - 2 + 1]'hidx = z := by
          dsimp only [z]
          rw [List.getLast_eq_getElem]; congr 1; omega
        exact hznot (List.mem_map.mpr ⟨(L[L.length - 2]'(by omega), z),
          (mem_pairList_iff F₂ L _).mpr ⟨L.length - 2, hidx, rfl, hz_eq, hz_eq.symm ▸ hzF2⟩, rfl⟩)
    · exact hz_not_fst F₂ hfst
  rcases htarg with ⟨_, hnr1⟩ | ⟨_, hnr2⟩
  · have hnr1' : ¬ Reach tail head M₁ (tail z) (head z) := fun h => hnr1 ((hreach1' _ _).mp h)
    refine ⟨insert z M₁, M₂, Finset.disjoint_insert_left.mpr ⟨hz_not_M2, hdisjM⟩,
      isForest_insert tail head hF1' hz_not_M1 hnr1', hF2', ?_⟩
    rw [Finset.card_insert_of_notMem hz_not_M1, hcard1', hcard2']; omega
  · have hnr2' : ¬ Reach tail head M₂ (tail z) (head z) := fun h => hnr2 ((hreach2' _ _).mp h)
    refine ⟨M₁, insert z M₂, Finset.disjoint_insert_right.mpr ⟨hz_not_M1, hdisjM⟩,
      hF1', isForest_insert tail head hF2' hz_not_M2 hnr2', ?_⟩
    rw [Finset.card_insert_of_notMem hz_not_M2, hcard1', hcard2']; omega

private lemma exists_list_of_reflTransGen {R : E → E → Prop} {x y : E}
    (h : Relation.ReflTransGen R x y) :
    ∃ L : List E, ∃ hne : L ≠ [], L.head hne = x ∧ L.getLast hne = y ∧ L.IsChain R := by
  induction h with
  | refl => exact ⟨[x], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton x⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨L, hne, hhead, hlast, hchain⟩
    refine ⟨L ++ [c], List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil c []), ?_, ?_, ?_⟩
    · rw [List.head_append_of_ne_nil hne]; exact hhead
    · exact List.getLast_concat
    · rw [List.isChain_append]
      refine ⟨hchain, List.isChain_singleton c, ?_⟩
      intro a ha b' hb'
      simp only [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
      rw [← ha, hlast, ← hb']
      exact hbc

end GraphHelpers

end OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2

theorem OMA.solution : OMA.R_opg_5_flow_conjecture_R2_H1_R1.H2 := by
  classical
  intro V E _ _ _ tail head h4
  by_cases hV1 : Fintype.card V ≤ 1
  · refine ⟨∅, ∅, Finset.disjoint_empty_left _, ?_, ?_⟩
    · intro u w
      have : u = w := Fintype.card_le_one_iff.mp hV1 u w
      subst this; exact Relation.ReflTransGen.refl
    · intro u w
      have : u = w := Fintype.card_le_one_iff.mp hV1 u w
      subst this; exact Relation.ReflTransGen.refl
  have hV2 : 2 ≤ Fintype.card V := by omega
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let Valid : Finset E × Finset E → Prop := fun p =>
    Disjoint p.1 p.2 ∧
    OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.IsForest tail head p.1 ∧
    OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.IsForest tail head p.2
  let S := Finset.univ.filter Valid
  have hSne : S.Nonempty := ⟨(∅, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.disjoint_empty_left _,
    OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.isForest_empty tail head,
    OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.isForest_empty tail head⟩⟩
  obtain ⟨⟨F₁, F₂⟩, hFmem, hFmax⟩ := Finset.exists_max_image S (fun p => p.1.card + p.2.card) hSne
  have hFvalid : Valid (F₁, F₂) := (Finset.mem_filter.mp hFmem).2
  rcases hFvalid with ⟨hdisj, hF₁, hF₂⟩
  dsimp only at hdisj hF₁ hF₂ hFmax
  by_cases hfull : 2 * (Fintype.card V - 1) ≤ F₁.card + F₂.card
  · have hle1 : F₁.card ≤ Fintype.card V - 1 := by
      have := OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.compCount_forest tail head hF₁
      have := OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.compCount_pos tail head F₁
      omega
    have hle2 : F₂.card ≤ Fintype.card V - 1 := by
      have := OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.compCount_forest tail head hF₂
      have := OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.compCount_pos tail head F₂
      omega
    exact ⟨F₁, F₂, hdisj,
      OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.reach_of_forest_card tail head hF₁ (by omega) (by omega),
      OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.reach_of_forest_card tail head hF₂ (by omega) (by omega)⟩
  exfalso
  push Not at hfull
  let DArc : E → E → Prop := fun x y =>
    (x ∉ F₁ ∧ OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.inFundCycle tail head F₁ x y) ∨
    (x ∉ F₂ ∧ OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.inFundCycle tail head F₂ x y)
  let Target : E → Prop := fun y =>
    (y ∉ F₁ ∧ ¬ OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.Reach tail head F₁ (tail y) (head y)) ∨
    (y ∉ F₂ ∧ ¬ OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.Reach tail head F₂ (tail y) (head y))
  let R : Finset E := Finset.univ.filter (fun y =>
    ∃ x, x ∉ F₁ ∧ x ∉ F₂ ∧ Relation.ReflTransGen DArc x y)
  by_cases hpath : ∃ y ∈ R, Target y
  · obtain ⟨y, hyR, hyT⟩ := hpath
    obtain ⟨x, hx1, hx2, hrt⟩ := (Finset.mem_filter.mp hyR).2
    obtain ⟨L₀, hne₀, hhd₀, hlt₀, hch₀⟩ :=
      OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.exists_list_of_reflTransGen hrt
    let HasPathLen : ℕ → Prop := fun n =>
      ∃ L : List E, L.length = n ∧ ∃ hne : L ≠ [],
        L.head hne ∉ F₁ ∧ L.head hne ∉ F₂ ∧ Target (L.getLast hne) ∧ L.IsChain DArc
    have hex : ∃ n, HasPathLen n :=
      ⟨L₀.length, L₀, rfl, hne₀, hhd₀ ▸ hx1, hhd₀ ▸ hx2, hlt₀ ▸ hyT, hch₀⟩
    obtain ⟨L, hLlen, hne, hst1, hst2, hlt, hch⟩ := Nat.find_spec hex
    have hmin : ∀ L' : List E, (hne' : L' ≠ []) →
        L'.head hne' ∉ F₁ → L'.head hne' ∉ F₂ → Target (L'.getLast hne') →
        L'.IsChain DArc → L.length ≤ L'.length := by
      intro L' hne' h1 h2 ht hc
      rw [hLlen]
      exact Nat.find_min' hex ⟨L', rfl, hne', h1, h2, ht, hc⟩
    obtain ⟨F₁', F₂', hdisj', hF₁', hF₂', hcard'⟩ :=
      OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.exists_augment_of_path tail head
        hdisj hF₁ hF₂ L hne hst1 hst2 hlt hch hmin
    have hmem' : (F₁', F₂') ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj', hF₁', hF₂'⟩
    have hle := hFmax (F₁', F₂') hmem'
    dsimp only at hle
    omega
  · push Not at hpath
    have hR_closed : ∀ x ∈ R, ∀ y, DArc x y → y ∈ R := by
      intro x hx y harc
      obtain ⟨x₀, hx1, hx2, hrt⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀, hx1, hx2,
        Relation.ReflTransGen.tail hrt harc⟩
    have hR_reach1 : ∀ e ∈ R,
        OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.Reach tail head (F₁ ∩ R) (tail e) (head e) := by
      intro e heR
      by_cases he1 : e ∈ F₁
      · exact OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.reach_of_mem tail head
          (Finset.mem_inter.mpr ⟨he1, heR⟩)
      · have hr1 : OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.Reach tail head F₁ (tail e) (head e) := by
          by_contra hnr; exact hpath e heR (Or.inl ⟨he1, hnr⟩)
        exact OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.reach_inter_of_closed tail head hF₁ hr1
          (fun f hf hno => hR_closed e heR f (Or.inl ⟨he1, hf, hno⟩))
    have hR_reach2 : ∀ e ∈ R,
        OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.Reach tail head (F₂ ∩ R) (tail e) (head e) := by
      intro e heR
      by_cases he2 : e ∈ F₂
      · exact OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.reach_of_mem tail head
          (Finset.mem_inter.mpr ⟨he2, heR⟩)
      · have hr2 : OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.Reach tail head F₂ (tail e) (head e) := by
          by_contra hnr; exact hpath e heR (Or.inr ⟨he2, hnr⟩)
        exact OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.reach_inter_of_closed tail head hF₂ hr2
          (fun f hf hno => hR_closed e heR f (Or.inr ⟨he2, hf, hno⟩))
    have hreach_eq : ∀ u v,
        OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.Reach tail head (F₁ ∩ R) u v ↔
        OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.Reach tail head (F₂ ∩ R) u v := by
      intro u v
      constructor
      · intro h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hbc ih =>
          rcases hbc with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.reach_trans tail head ih
              (hR_reach2 e (Finset.mem_inter.mp he).2)
          · exact OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.reach_trans tail head ih
              (OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.reach_symm tail head
                (hR_reach2 e (Finset.mem_inter.mp he).2))
      · intro h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hbc ih =>
          rcases hbc with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.reach_trans tail head ih
              (hR_reach1 e (Finset.mem_inter.mp he).2)
          · exact OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.reach_trans tail head ih
              (OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.reach_symm tail head
                (hR_reach1 e (Finset.mem_inter.mp he).2))
    have hcc_eq : OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.compCount tail head (F₁ ∩ R) =
        OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.compCount tail head (F₂ ∩ R) :=
      OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.compCount_eq_of_reach_iff tail head hreach_eq
    have hcc1 := OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.compCount_forest tail head
      (OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.isForest_subset tail head
        (Finset.inter_subset_left (s₁ := F₁) (s₂ := R)) hF₁)
    have hcc2 := OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.compCount_forest tail head
      (OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.isForest_subset tail head
        (Finset.inter_subset_left (s₁ := F₂) (s₂ := R)) hF₂)
    have hcross_sub : ∀ e : E,
        ¬ OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.Reach tail head (F₁ ∩ R) (tail e) (head e) →
        e ∈ (F₁ \ R) ∪ (F₂ \ R) := by
      intro e hnr
      have henotR : e ∉ R := fun h => hnr (hR_reach1 e h)
      by_cases he1 : e ∈ F₁
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he1, henotR⟩)
      · by_cases he2 : e ∈ F₂
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he2, henotR⟩)
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he1, he2,
            Relation.ReflTransGen.refl⟩) henotR
    have hcut := OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.cross_edges_ge_of_four_edge_conn
      tail head h4 (F₁ ∩ R) ((F₁ \ R) ∪ (F₂ \ R)) hcross_sub
    have hcard_cross : ((F₁ \ R) ∪ (F₂ \ R)).card ≤ (F₁ \ R).card + (F₂ \ R).card :=
      Finset.card_union_le _ _
    have hs1 := Finset.card_sdiff_add_card_inter F₁ R
    have hs2 := Finset.card_sdiff_add_card_inter F₂ R
    have hpos := OMA.P_opg_5_flow_conjecture_R2_H1_R1_H2.compCount_pos tail head (F₁ ∩ R)
    omega
