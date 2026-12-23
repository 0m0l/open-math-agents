import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3

-- Step BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud.R3.H1
-- Author tag: maha1
-- Proof via:
--   1. Tutte-Nash-Williams tree-packing theorem (shortest augmenting path in exchange digraph)
--   2. Jaeger's 8-flow theorem for 2-edge-connected multigraphs (2-cut gluing + 3-edge-connected 2H tree packing)
--   3. Cluster decomposition (K4 / diamond / triangle) of claw-free bridgeless cubic graphs and lifting

namespace OMA.FanRaspaudR3H1

open Classical
open Finset

/-! ### Section 1: Finite Multigraphs, Reachability, and Forests -/

private structure MGraph (V E : Type*) where
  src : E → V
  dst : E → V

section MGraphBasics

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private def MAdj (H : MGraph V E) (F : Finset E) (x y : V) : Prop :=
  ∃ e ∈ F, (H.src e = x ∧ H.dst e = y) ∨ (H.src e = y ∧ H.dst e = x)

private def MReach (H : MGraph V E) (F : Finset E) : V → V → Prop :=
  Relation.ReflTransGen (MAdj H F)

private lemma madj_symm {H : MGraph V E} {F : Finset E} {x y : V}
    (h : MAdj H F x y) : MAdj H F y x := by
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

private lemma mreach_refl (H : MGraph V E) (F : Finset E) (x : V) : MReach H F x x :=
  Relation.ReflTransGen.refl

private lemma mreach_symm {H : MGraph V E} {F : Finset E} {x y : V}
    (h : MReach H F x y) : MReach H F y x := by
  induction h with
  | refl => exact mreach_refl H F _
  | tail _ hstep ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (madj_symm hstep)) ih

private lemma mreach_trans {H : MGraph V E} {F : Finset E} {x y z : V}
    (h1 : MReach H F x y) (h2 : MReach H F y z) : MReach H F x z :=
  Relation.ReflTransGen.trans h1 h2

private lemma mreach_mono {H : MGraph V E} {F₁ F₂ : Finset E} (hsub : F₁ ⊆ F₂)
    {x y : V} (h : MReach H F₁ x y) : MReach H F₂ x y := by
  induction h with
  | refl => exact mreach_refl H F₂ _
  | tail _ hstep ih =>
    rcases hstep with ⟨e, he, hxy⟩
    exact mreach_trans ih (Relation.ReflTransGen.single ⟨e, hsub he, hxy⟩)

private lemma mreach_edge {H : MGraph V E} {F : Finset E} {e : E} (he : e ∈ F) :
    MReach H F (H.src e) (H.dst e) :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

private def mreachSetoid (H : MGraph V E) (F : Finset E) : Setoid V where
  r := MReach H F
  iseqv := ⟨mreach_refl H F, fun h => mreach_symm h, fun h1 h2 => mreach_trans h1 h2⟩

private noncomputable def numComp (H : MGraph V E) (F : Finset E) : ℕ :=
  Fintype.card (Quotient (mreachSetoid H F))

private lemma numComp_pos (H : MGraph V E) (F : Finset E) [Nonempty V] :
    1 ≤ numComp H F := by
  haveI : Nonempty (Quotient (mreachSetoid H F)) :=
    ⟨Quotient.mk (mreachSetoid H F) (Classical.arbitrary V)⟩
  exact Fintype.card_pos

private lemma mreach_insert_iff (H : MGraph V E) (F : Finset E) (e : E) (x y : V) :
    MReach H (insert e F) x y ↔
      MReach H F x y ∨
      (MReach H F x (H.src e) ∧ MReach H F (H.dst e) y) ∨
      (MReach H F x (H.dst e) ∧ MReach H F (H.src e) y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (mreach_refl H F x)
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨e', he', hstep⟩
      rcases Finset.mem_insert.mp he' with rfl | heF
      · rcases hstep with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [← hs] at ih
          rw [← hd]
          rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h1, mreach_refl H F _⟩)
          · exact Or.inr (Or.inl ⟨h1, mreach_refl H F _⟩)
          · exact Or.inl h1
        · rw [← hd] at ih
          rw [← hs]
          rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h1, mreach_refl H F _⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, mreach_refl H F _⟩)
      · have hbcF : MReach H F b c := Relation.ReflTransGen.single ⟨e', heF, hstep⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (mreach_trans h1 hbcF)
        · exact Or.inr (Or.inl ⟨h1, mreach_trans h2 hbcF⟩)
        · exact Or.inr (Or.inr ⟨h1, mreach_trans h2 hbcF⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact mreach_mono (Finset.subset_insert e F) h
    · exact mreach_trans (mreach_mono (Finset.subset_insert e F) h1)
        (mreach_trans (mreach_edge (Finset.mem_insert_self e F))
          (mreach_mono (Finset.subset_insert e F) h2))
    · exact mreach_trans (mreach_mono (Finset.subset_insert e F) h1)
        (mreach_trans (mreach_symm (mreach_edge (Finset.mem_insert_self e F)))
          (mreach_mono (Finset.subset_insert e F) h2))

private lemma numComp_eq_of_mreach_iff {H : MGraph V E} {F₁ F₂ : Finset E}
    (h : ∀ x y, MReach H F₁ x y ↔ MReach H F₂ x y) :
    numComp H F₁ = numComp H F₂ := by
  have heq : mreachSetoid H F₁ = mreachSetoid H F₂ := by
    ext x y
    exact h x y
  unfold numComp
  rw [heq]

private lemma numComp_empty (H : MGraph V E) : numComp H ∅ = Fintype.card V := by
  unfold numComp
  have hiff : ∀ x y : V, MReach H ∅ x y ↔ x = y := by
    intro x y
    constructor
    · intro h
      induction h with
      | refl => rfl
      | tail _ hstep _ =>
        rcases hstep with ⟨e, he, _⟩
        exact absurd he (Finset.notMem_empty e)
    · rintro rfl
      exact mreach_refl H ∅ x
  refine Fintype.card_congr ?_
  exact
    { toFun := Quotient.lift id (fun a b hab => (hiff a b).mp hab)
      invFun := Quotient.mk (mreachSetoid H ∅)
      left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
      right_inv := fun _ => rfl }

private lemma numComp_insert_of_not_mreach (H : MGraph V E) (F : Finset E) (e : E)
    (hnot : ¬ MReach H F (H.src e) (H.dst e)) :
    numComp H (insert e F) + 1 = numComp H F := by
  let S1 := mreachSetoid H F
  let S2 := mreachSetoid H (insert e F)
  let q_src : Quotient S1 := Quotient.mk S1 (H.src e)
  let q_dst : Quotient S1 := Quotient.mk S1 (H.dst e)
  have hne : q_src ≠ q_dst := fun h => hnot (Quotient.exact h)
  let φ : {q : Quotient S1 // q ≠ q_dst} → Quotient S2 :=
    fun q => Quotient.lift (Quotient.mk S2)
      (fun a b hab => by
        change MReach H F a b at hab
        exact Quotient.sound (mreach_mono (Finset.subset_insert e F) hab)) q.1
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨q1, hq1⟩ ⟨q2, hq2⟩ heq
      induction q1 using Quotient.inductionOn with | _ x =>
      induction q2 using Quotient.inductionOn with | _ y =>
      have hrel : MReach H (insert e F) x y := Quotient.exact heq
      rcases (mreach_insert_iff H F e x y).mp hrel with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Quotient.sound h1)
      · exact absurd (Quotient.sound (mreach_symm h2)) hq2
      · exact absurd (Quotient.sound h1) hq1
    · intro q
      induction q using Quotient.inductionOn with | _ x =>
      by_cases hx : Quotient.mk S1 x = q_dst
      · refine ⟨⟨q_src, hne⟩, ?_⟩
        change Quotient.mk S2 (H.src e) = Quotient.mk S2 x
        apply Quotient.sound
        have hxd : MReach H F x (H.dst e) := Quotient.exact hx
        exact mreach_trans (mreach_edge (Finset.mem_insert_self e F))
          (mreach_mono (Finset.subset_insert e F) (mreach_symm hxd))
      · exact ⟨⟨Quotient.mk S1 x, hx⟩, rfl⟩
  have hcard1 : Fintype.card {q : Quotient S1 // q ≠ q_dst} = Fintype.card (Quotient S2) :=
    Fintype.card_of_bijective hbij
  have hcard2 : Fintype.card {q : Quotient S1 // q ≠ q_dst} + 1 = Fintype.card (Quotient S1) := by
    have hcomp := Fintype.card_subtype_compl (fun q : Quotient S1 => q = q_dst)
    have huniq : Fintype.card {q : Quotient S1 // q = q_dst} = 1 := Fintype.card_unique
    have hpos : 1 ≤ Fintype.card (Quotient S1) := Fintype.card_pos_iff.mpr ⟨q_dst⟩
    change Fintype.card {q : Quotient S1 // ¬ (q = q_dst)} + 1 = Fintype.card (Quotient S1)
    omega
  unfold numComp
  change Fintype.card (Quotient S2) + 1 = Fintype.card (Quotient S1)
  rw [← hcard1]
  exact hcard2

private def IsForest (H : MGraph V E) (F : Finset E) : Prop :=
  ∀ e ∈ F, ¬ MReach H (F.erase e) (H.src e) (H.dst e)

private lemma isForest_empty (H : MGraph V E) : IsForest H ∅ := by
  intro e he
  exact absurd he (Finset.notMem_empty e)

private lemma isForest_subset {H : MGraph V E} {F₁ F₂ : Finset E}
    (hsub : F₁ ⊆ F₂) (hF : IsForest H F₂) : IsForest H F₁ := by
  intro e he hreach
  exact hF e (hsub he) (mreach_mono (Finset.erase_subset_erase e hsub) hreach)

private lemma isForest_insert_iff {H : MGraph V E} {F : Finset E} {e : E} (he : e ∉ F) :
    IsForest H (insert e F) ↔ IsForest H F ∧ ¬ MReach H F (H.src e) (H.dst e) := by
  constructor
  · intro h
    refine ⟨isForest_subset (Finset.subset_insert e F) h, ?_⟩
    have h1 := h e (Finset.mem_insert_self e F)
    rwa [Finset.erase_insert he] at h1
  · rintro ⟨hF, hnot⟩ e' he'
    rcases Finset.mem_insert.mp he' with rfl | he'F
    · rwa [Finset.erase_insert he]
    · have hne : e ≠ e' := fun h => he (h ▸ he'F)
      rw [Finset.erase_insert_of_ne hne]
      intro hreach
      rcases (mreach_insert_iff H (F.erase e') e (H.src e') (H.dst e')).mp hreach with
        h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hF e' he'F h1
      · apply hnot
        exact mreach_trans (mreach_mono (Finset.erase_subset e' F) (mreach_symm h1))
          (mreach_trans (mreach_edge he'F) (mreach_mono (Finset.erase_subset e' F) (mreach_symm h2)))
      · apply hnot
        exact mreach_trans (mreach_mono (Finset.erase_subset e' F) h2)
          (mreach_trans (mreach_symm (mreach_edge he'F)) (mreach_mono (Finset.erase_subset e' F) h1))

private lemma isForest_card_add_numComp {H : MGraph V E} {F : Finset E} (hF : IsForest H F) :
    F.card + numComp H F = Fintype.card V := by
  induction F using Finset.induction_on with
  | empty => simp [numComp_empty]
  | @insert e s he ih =>
    rcases (isForest_insert_iff he).mp hF with ⟨hs, hnot⟩
    have h1 := ih hs
    have h2 := numComp_insert_of_not_mreach H s e hnot
    rw [Finset.card_insert_of_notMem he]
    omega

private lemma mreach_swap_iff {H : MGraph V E} {F : Finset E} {f e : E}
    (he : e ∈ F) (hreach : MReach H F (H.src f) (H.dst f))
    (hsep : ¬ MReach H (F.erase e) (H.src f) (H.dst f)) (x y : V) :
    MReach H (insert f (F.erase e)) x y ↔ MReach H F x y := by
  have hF_eq : insert e (F.erase e) = F := Finset.insert_erase he
  have hfg : (MReach H (F.erase e) (H.src f) (H.src e) ∧ MReach H (F.erase e) (H.dst e) (H.dst f)) ∨
             (MReach H (F.erase e) (H.src f) (H.dst e) ∧ MReach H (F.erase e) (H.src e) (H.dst f)) := by
    rw [← hF_eq] at hreach
    rcases (mreach_insert_iff H (F.erase e) e (H.src f) (H.dst f)).mp hreach with h1 | h2 | h3
    · exact absurd h1 hsep
    · exact Or.inl h2
    · exact Or.inr h3
  have hF_iff : MReach H F x y ↔ MReach H (insert e (F.erase e)) x y := by rw [hF_eq]
  rw [mreach_insert_iff, hF_iff, mreach_insert_iff]
  rcases hfg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · rintro (h | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨mreach_trans hx h1, mreach_trans h2 hy⟩)
      · exact Or.inr (Or.inr ⟨mreach_trans hx (mreach_symm h2), mreach_trans (mreach_symm h1) hy⟩)
    · rintro (h | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨mreach_trans hx (mreach_symm h1), mreach_trans (mreach_symm h2) hy⟩)
      · exact Or.inr (Or.inr ⟨mreach_trans hx h2, mreach_trans h1 hy⟩)
  · constructor
    · rintro (h | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨mreach_trans hx h1, mreach_trans h2 hy⟩)
      · exact Or.inr (Or.inl ⟨mreach_trans hx (mreach_symm h2), mreach_trans (mreach_symm h1) hy⟩)
    · rintro (h | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨mreach_trans hx h2, mreach_trans h1 hy⟩)
      · exact Or.inr (Or.inl ⟨mreach_trans hx (mreach_symm h1), mreach_trans (mreach_symm h2) hy⟩)

/-! Two core 2-edge forest lemmas (intersection and non-interference). -/

private lemma mreach_erase_two_of_forest {H : MGraph V E} {F : Finset E}
    (hF : IsForest H F) {e₁ e₂ : E} (he₁ : e₁ ∈ F) (he₂ : e₂ ∈ F) (hne : e₁ ≠ e₂)
    {x y : V} (h1 : MReach H (F.erase e₁) x y) (h2 : MReach H (F.erase e₂) x y) :
    MReach H ((F.erase e₁).erase e₂) x y := by
  by_contra h0
  let F₀ := (F.erase e₁).erase e₂
  have hF1 : F.erase e₁ = insert e₂ F₀ := by
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, he₂⟩)]
  have hF2 : F.erase e₂ = insert e₁ F₀ := by
    have hcomm : (F.erase e₂).erase e₁ = F₀ := Finset.erase_right_comm
    rw [← hcomm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hne, he₁⟩)]
  rw [hF1] at h1
  rw [hF2] at h2
  rcases (mreach_insert_iff H F₀ e₂ x y).mp h1 with h | ⟨a1, a2⟩ | ⟨a1, a2⟩
  · exact h0 h
  · rcases (mreach_insert_iff H F₀ e₁ x y).mp h2 with h | ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact h0 h
    · apply hF e₁ he₁
      rw [hF1, mreach_insert_iff]
      exact Or.inr (Or.inl ⟨mreach_trans (mreach_symm b1) a1, mreach_trans a2 (mreach_symm b2)⟩)
    · apply hF e₁ he₁
      rw [hF1, mreach_insert_iff]
      exact Or.inr (Or.inr ⟨mreach_trans b2 (mreach_symm a2), mreach_trans (mreach_symm a1) b1⟩)
  · rcases (mreach_insert_iff H F₀ e₁ x y).mp h2 with h | ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact h0 h
    · apply hF e₁ he₁
      rw [hF1, mreach_insert_iff]
      exact Or.inr (Or.inr ⟨mreach_trans (mreach_symm b1) a1, mreach_trans a2 (mreach_symm b2)⟩)
    · apply hF e₁ he₁
      rw [hF1, mreach_insert_iff]
      exact Or.inr (Or.inl ⟨mreach_trans b2 (mreach_symm a2), mreach_trans (mreach_symm a1) b1⟩)

private lemma mreach_swap_noninterference {H : MGraph V E} {F : Finset E} {e₁ e₂ f : E}
    (he₂ : e₂ ∈ F) (hne : e₁ ≠ e₂) (hf2 : f ≠ e₂) {x y : V}
    (h1 : MReach H (F.erase e₁) x y)
    (h2 : ¬ MReach H (F.erase e₂) x y)
    (h3 : ¬ MReach H (F.erase e₁) (H.src f) (H.dst f)) :
    ¬ MReach H ((insert f (F.erase e₁)).erase e₂) x y := by
  let F₀ := (F.erase e₁).erase e₂
  have hF1 : F.erase e₁ = insert e₂ F₀ := by
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, he₂⟩)]
  have h0 : ¬ MReach H F₀ x y := fun h => h2 (mreach_mono (by
    intro z hz
    simp only [F₀, Finset.mem_erase] at hz ⊢
    exact ⟨hz.1, hz.2.2⟩) h)
  rw [Finset.erase_insert_of_ne hf2]
  intro hreach
  rw [hF1] at h1 h3
  rcases (mreach_insert_iff H F₀ e₂ x y).mp h1 with h | ⟨a1, a2⟩ | ⟨a1, a2⟩
  · exact h0 h
  · rcases (mreach_insert_iff H F₀ f x y).mp hreach with h | ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact h0 h
    · apply h3
      rw [mreach_insert_iff]
      exact Or.inr (Or.inl ⟨mreach_trans (mreach_symm b1) a1, mreach_trans a2 (mreach_symm b2)⟩)
    · apply h3
      rw [mreach_insert_iff]
      exact Or.inr (Or.inr ⟨mreach_trans b2 (mreach_symm a2), mreach_trans (mreach_symm a1) b1⟩)
  · rcases (mreach_insert_iff H F₀ f x y).mp hreach with h | ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact h0 h
    · apply h3
      rw [mreach_insert_iff]
      exact Or.inr (Or.inr ⟨mreach_trans (mreach_symm b1) a1, mreach_trans a2 (mreach_symm b2)⟩)
    · apply h3
      rw [mreach_insert_iff]
      exact Or.inr (Or.inl ⟨mreach_trans b2 (mreach_symm a2), mreach_trans (mreach_symm a1) b1⟩)

private lemma mreach_sdiff_of_forest {H : MGraph V E} {F D : Finset E}
    (hF : IsForest H F) (hD : D ⊆ F) {x y : V}
    (hreach : MReach H F x y)
    (havoid : ∀ e ∈ D, MReach H (F.erase e) x y) :
    MReach H (F \ D) x y := by
  induction D using Finset.induction_on generalizing F with
  | empty => simpa using hreach
  | @insert e₁ D' he₁ ih =>
    have he₁F : e₁ ∈ F := hD (Finset.mem_insert_self e₁ D')
    have hD'sub : D' ⊆ F.erase e₁ := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun h => he₁ (h ▸ hz), hD (Finset.mem_insert_of_mem hz)⟩
    have hF1 : IsForest H (F.erase e₁) := isForest_subset (Finset.erase_subset e₁ F) hF
    have hr1 : MReach H (F.erase e₁) x y := havoid e₁ (Finset.mem_insert_self e₁ D')
    have hav1 : ∀ e₂ ∈ D', MReach H ((F.erase e₁).erase e₂) x y := by
      intro e₂ he₂
      have hne : e₁ ≠ e₂ := fun h => he₁ (h ▸ he₂)
      have he₂F : e₂ ∈ F := hD (Finset.mem_insert_of_mem he₂)
      exact mreach_erase_two_of_forest hF he₁F he₂F hne hr1
        (havoid e₂ (Finset.mem_insert_of_mem he₂))
    have hres := ih hF1 hD'sub hr1 hav1
    have heq : F.erase e₁ \ D' = F \ insert e₁ D' := by
      ext z
      simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      tauto
    rwa [heq] at hres

/-! ### Section 2: Tutte–Nash-Williams Tree-Packing Theorem -/

private lemma sequential_forest_swap {H : MGraph V E}
    (L : List (E × E)) :
    ∀ (T : Finset E),
      IsForest H T →
      (L.map Prod.fst).Nodup →
      (L.map Prod.snd).Nodup →
      (∀ p ∈ L, p.1 ∉ T) →
      (∀ p ∈ L, p.2 ∈ T) →
      (∀ p ∈ L, MReach H T (H.src p.1) (H.dst p.1)) →
      (∀ p ∈ L, ¬ MReach H (T.erase p.2) (H.src p.1) (H.dst p.1)) →
      (∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
        MReach H (T.erase (L[j]'hj).2) (H.src (L[i]'hi).1) (H.dst (L[i]'hi).1)) →
      let T' := (T \ (L.map Prod.snd).toFinset) ∪ (L.map Prod.fst).toFinset
      IsForest H T' ∧ ∀ x y, MReach H T' x y ↔ MReach H T x y := by
  induction L using List.reverseRecOn with
  | nil =>
    intro T hT _ _ _ _ _ _ _
    dsimp only
    rw [List.map_nil, List.toFinset_nil, Finset.sdiff_empty, List.map_nil, List.toFinset_nil,
      Finset.union_empty]
    exact ⟨hT, fun _ _ => Iff.rfl⟩
  | @append_singleton L p ih =>
    intro T hT hnod1 hnod2 hnotT hinT hreach hsep hnoShort
    have hp_mem : p ∈ L ++ [p] := by simp
    have hpf : p.1 ∉ T := hnotT p hp_mem
    have hpd : p.2 ∈ T := hinT p hp_mem
    have hpr : MReach H T (H.src p.1) (H.dst p.1) := hreach p hp_mem
    have hps : ¬ MReach H (T.erase p.2) (H.src p.1) (H.dst p.1) := hsep p hp_mem
    let T1 := insert p.1 (T.erase p.2)
    have hT1_not : p.1 ∉ T.erase p.2 := fun h => hpf (Finset.mem_of_mem_erase h)
    have hT1_forest : IsForest H T1 :=
      (isForest_insert_iff hT1_not).mpr ⟨isForest_subset (Finset.erase_subset p.2 T) hT, hps⟩
    have hT1_reach : ∀ x y, MReach H T1 x y ↔ MReach H T x y :=
      mreach_swap_iff hpd hpr hps
    have hnod1_split : (L.map Prod.fst).Nodup ∧ p.1 ∉ L.map Prod.fst := by
      rw [List.map_append, List.map_singleton, List.nodup_append] at hnod1
      refine ⟨hnod1.1, fun h => hnod1.2.2 p.1 h p.1 (by simp) rfl⟩
    have hnod2_split : (L.map Prod.snd).Nodup ∧ p.2 ∉ L.map Prod.snd := by
      rw [List.map_append, List.map_singleton, List.nodup_append] at hnod2
      refine ⟨hnod2.1, fun h => hnod2.2.2 p.2 h p.2 (by simp) rfl⟩
    have hL_notT1 : ∀ q ∈ L, q.1 ∉ T1 := by
      intro q hq hmem
      rcases Finset.mem_insert.mp hmem with heq | hmem'
      · exact hnod1_split.2 (heq ▸ List.mem_map_of_mem hq)
      · exact hnotT q (List.mem_append_left _ hq) (Finset.mem_of_mem_erase hmem')
    have hL_inT1 : ∀ q ∈ L, q.2 ∈ T1 := by
      intro q hq
      apply Finset.mem_insert_of_mem
      refine Finset.mem_erase.mpr ⟨?_, hinT q (List.mem_append_left _ hq)⟩
      intro heq
      exact hnod2_split.2 (heq ▸ List.mem_map_of_mem hq)
    have hL_reach1 : ∀ q ∈ L, MReach H T1 (H.src q.1) (H.dst q.1) := by
      intro q hq
      exact (hT1_reach _ _).mpr (hreach q (List.mem_append_left _ hq))
    have hL_avoid_p2 : ∀ q ∈ L, MReach H (T.erase p.2) (H.src q.1) (H.dst q.1) := by
      intro q hq
      rcases List.getElem_of_mem hq with ⟨i, hi, rfl⟩
      have hi' : i < (L ++ [p]).length := by simp; omega
      have hj' : L.length < (L ++ [p]).length := by simp
      have hns := hnoShort i L.length hi' hj' hi
      have h1 : (L ++ [p])[i]'hi' = L[i]'hi := List.getElem_append_left hi
      have h2 : (L ++ [p])[L.length]'hj' = p := by simp
      rw [h1, h2] at hns
      exact hns
    have hL_sep1 : ∀ q ∈ L, ¬ MReach H (T1.erase q.2) (H.src q.1) (H.dst q.1) := by
      intro q hq
      have hne_d : p.2 ≠ q.2 := fun h => hnod2_split.2 (h ▸ List.mem_map_of_mem hq)
      have hne_fd : p.1 ≠ q.2 := fun h => hpf (h ▸ hinT q (List.mem_append_left _ hq))
      exact mreach_swap_noninterference (hinT q (List.mem_append_left _ hq)) hne_d hne_fd
        (hL_avoid_p2 q hq) (hsep q (List.mem_append_left _ hq)) hps
    have hL_noShort1 : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
        MReach H (T1.erase (L[j]'hj).2) (H.src (L[i]'hi).1) (H.dst (L[i]'hi).1) := by
      intro i j hi hj hij
      have hi' : i < (L ++ [p]).length := by simp; omega
      have hj' : j < (L ++ [p]).length := by simp; omega
      have hns := hnoShort i j hi' hj' hij
      rw [List.getElem_append_left hi, List.getElem_append_left hj] at hns
      have hqi : L[i]'hi ∈ L := List.getElem_mem hi
      have hqj : L[j]'hj ∈ L := List.getElem_mem hj
      have hne_d : p.2 ≠ (L[j]'hj).2 := fun h => hnod2_split.2 (h ▸ List.mem_map_of_mem hqj)
      have hne_fd : p.1 ≠ (L[j]'hj).2 := fun h => hpf (h ▸ hinT _ (List.mem_append_left _ hqj))
      have hboth := mreach_erase_two_of_forest hT hpd (hinT _ (List.mem_append_left _ hqj)) hne_d
        (hL_avoid_p2 _ hqi) hns
      have hsub : (T.erase p.2).erase (L[j]'hj).2 ⊆ T1.erase (L[j]'hj).2 := by
        simp only [T1, Finset.erase_insert_of_ne hne_fd]
        exact Finset.subset_insert _ _
      exact mreach_mono hsub hboth
    have hih := ih T1 hT1_forest hnod1_split.1 hnod2_split.1 hL_notT1 hL_inT1
      hL_reach1 hL_sep1 hL_noShort1
    have hset_eq :
        (T1 \ (L.map Prod.snd).toFinset) ∪ (L.map Prod.fst).toFinset =
        (T \ ((L ++ [p]).map Prod.snd).toFinset) ∪ ((L ++ [p]).map Prod.fst).toFinset := by
      ext e
      simp only [T1, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
        List.map_append, List.map_singleton, List.mem_toFinset, List.mem_append, List.mem_singleton]
      constructor
      · rintro (⟨rfl | ⟨hne, heT⟩, heL2⟩ | heL1)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨heT, fun h => by rcases h with h | rfl; exact heL2 h; exact hne rfl⟩
        · exact Or.inr (Or.inl heL1)
      · rintro (⟨heT, he2⟩ | (heL1 | rfl))
        · exact Or.inl ⟨Or.inr ⟨fun h => he2 (Or.inr h), heT⟩, fun h => he2 (Or.inl h)⟩
        · exact Or.inr heL1
        · left
          refine ⟨Or.inl rfl, ?_⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨q, hqL, hqeq⟩
          exact hpf (hqeq ▸ hinT q (List.mem_append_left _ hqL))
    rw [hset_eq] at hih
    exact ⟨hih.1, fun x y => (hih.2 x y).trans (hT1_reach x y)⟩

private theorem tutte_nash_williams {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (H : MGraph V E) [Nonempty V] (k : ℕ)
    (hcut : ∀ (P : Setoid V),
      k * (Fintype.card (Quotient P) - 1) ≤
      (Finset.univ.filter fun e : E => ¬ P.r (H.src e) (H.dst e)).card) :
    ∃ F : Fin k → Finset E,
      (∀ i, IsForest H (F i)) ∧
      (∀ i, numComp H (F i) = 1) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) := by
  let Valid : (Fin k → Finset E) → Prop :=
    fun F => (∀ i, IsForest H (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))
  let score : (Fin k → Finset E) → ℕ := fun F => ∑ i : Fin k, (F i).card
  have hS_ne : (Finset.univ.filter Valid).Nonempty := by
    refine ⟨fun _ => ∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro _; exact isForest_empty H
    · intro _ _ _; exact Finset.disjoint_empty_left _
  obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image (Finset.univ.filter Valid) score hS_ne
  rcases (Finset.mem_filter.mp hF_mem).2 with ⟨hF_for, hF_disj⟩
  by_cases hAll : ∀ i, numComp H (F i) = 1
  · exact ⟨F, hF_for, hAll, hF_disj⟩
  · exfalso
    push_neg at hAll
    obtain ⟨j₀, hj₀⟩ := hAll
    have hcomp_sum : k + 1 ≤ ∑ i : Fin k, numComp H (F i) := by
      have h1 : ∀ i : Fin k, 1 ≤ numComp H (F i) := fun i => numComp_pos H (F i)
      have h2 : 2 ≤ numComp H (F j₀) := by have := h1 j₀; omega
      have hsum : ∑ i ∈ Finset.univ.erase j₀, 1 ≤ ∑ i ∈ Finset.univ.erase j₀, numComp H (F i) :=
        Finset.sum_le_sum (fun i _ => h1 i)
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_fin] at hsum
      have hsplit := Finset.add_sum_erase Finset.univ (fun i => numComp H (F i)) (Finset.mem_univ j₀)
      have hkpos : 1 ≤ k := Nat.pos_of_ne_zero (fun hk => Fin.elim0 (hk ▸ j₀))
      omega
    let E0 : Finset E := Finset.univ.filter fun e => ∀ i, e ∉ F i
    let Usable : E → Prop := fun e => ∃ i, ¬ MReach H (F i) (H.src e) (H.dst e)
    let Exch : E → E → Prop := fun f e =>
      ∃ i, f ∉ F i ∧ e ∈ F i ∧ MReach H (F i) (H.src f) (H.dst f) ∧
        ¬ MReach H ((F i).erase e) (H.src f) (H.dst f)
    have hno_aug : ∀ e₀ ∈ E0, ∀ e, Relation.ReflTransGen Exch e₀ e → ¬ Usable e := by
      intro e₀ he₀ e hpath huse
      have hex_list : ∃ n : ℕ, ∃ L : List E, L.length = n ∧
          ∃ (hne : L ≠ []), L.head hne ∈ E0 ∧ Usable (L.getLast hne) ∧ L.IsChain Exch := by
        have hlist : ∀ {a b : E}, Relation.ReflTransGen Exch a b →
            ∃ L : List E, ∃ (hne : L ≠ []), L.head hne = a ∧ L.getLast hne = b ∧ L.IsChain Exch := by
          intro a b hr
          induction hr with
          | refl => exact ⟨[a], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton a⟩
          | @tail b c _ hbc ih =>
            rcases ih with ⟨L, hne, hhd, hlast, hch⟩
            refine ⟨L ++ [c], by simp, ?_, by simp, ?_⟩
            · rw [List.head_append_of_ne_nil hne, hhd]
            · rw [List.isChain_append]
              refine ⟨hch, List.isChain_singleton c, ?_⟩
              intro x hx y hy
              have hx' : x = b := by
                have := List.getLast?_eq_some_getLast hne
                rw [hx] at this
                injection this with h1
                exact h1.trans hlast
              have hy' : y = c := (Option.some.inj (by simpa using hy)).symm
              rw [hx', hy']
              exact hbc
        rcases hlist hpath with ⟨L, hne, hhd, hlast, hch⟩
        exact ⟨L.length, L, rfl, hne, hhd ▸ he₀, hlast ▸ huse, hch⟩
      let n := Nat.find hex_list
      have hmin : ∀ m < n, ¬ ∃ L : List E, L.length = m ∧
          ∃ (hne : L ≠ []), L.head hne ∈ E0 ∧ Usable (L.getLast hne) ∧ L.IsChain Exch :=
        fun m hm => Nat.find_min hex_list hm
      obtain ⟨L, hLlen, hLne, hLhd, hLlast, hLch⟩ := Nat.find_spec hex_list
      have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
      let m := L.length - 1
      have hm_lt : m < L.length := by omega
      have hL_0 : L[0]'hLpos ∈ E0 := by rwa [← List.head_eq_getElem_zero hLne]
      have hL_m : Usable (L[m]'hm_lt) := by rwa [← List.getLast_eq_getElem hLne]
      have hL_step : ∀ r (hr : r < m), Exch (L[r]'(by omega)) (L[r + 1]'(by omega)) := by
        intro r hr
        exact List.isChain_iff_getElem.mp hLch r (by omega)
      -- Shortest path has no repeated vertices
      have hL_nodup : L.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        suffices hlt_contra : ∀ a b (ha : a < L.length) (hb : b < L.length),
            L[a]'ha = L[b]'hb → a < b → False by
          intro ⟨a, ha⟩ ⟨b, hb⟩ hab
          ext
          dsimp only at hab ⊢
          rcases lt_trichotomy a b with h | h | h
          · exact False.elim (hlt_contra a b ha hb hab h)
          · exact h
          · exact False.elim (hlt_contra b a hb ha hab.symm h)
        intro a b ha hb hab hlt
        let L' := L.take a ++ L.drop b
        have hL'len : L'.length < n := by
          have : L'.length = a + (L.length - b) := by
            simp [L', List.length_take, List.length_drop, Nat.min_eq_left (le_of_lt ha)]
          omega
        have hdrop_ne : L.drop b ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        have hL'ne : L' ≠ [] := by
          intro h; exact hdrop_ne (List.append_eq_nil_iff.mp h).2
        have hL'hd : L'.head hL'ne ∈ E0 := by
          by_cases ha0 : a = 0
          · subst ha0
            have hEq : L' = L.drop b := by simp [L']
            have h0 : L'.head hL'ne = L[b]'hb := by
              rw [List.head_eq_getElem_zero]
              simp [L']
            rw [h0, ← hab]
            exact hL_0
          · have htake_ne : L.take a ≠ [] := by
              intro h; have := congrArg List.length h
              simp [List.length_take, Nat.min_eq_left (le_of_lt ha)] at this; omega
            rw [List.head_append_of_ne_nil htake_ne, List.head_eq_getElem_zero,
              List.getElem_take]
            exact hL_0
        have hL'last : Usable (L'.getLast hL'ne) := by
          rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_drop hdrop_ne]
          exact hLlast
        have hL'ch : L'.IsChain Exch := by
          rw [List.isChain_append]
          refine ⟨hLch.take a, hLch.drop b, ?_⟩
          intro x hx y hy
          have ha_pos : 0 < a := by
            by_contra h0
            have : a = 0 := by omega
            subst this; simp at hx
          have htake_ne : L.take a ≠ [] := by
            intro h; have := congrArg List.length h
            simp [List.length_take, Nat.min_eq_left (le_of_lt ha)] at this; omega
          have hx' : x = L[a - 1]'(by omega) := by
            have := List.getLast?_eq_some_getLast htake_ne
            rw [hx] at this
            injection this with h1
            rw [h1, List.getLast_eq_getElem, List.getElem_take]
            congr 1; simp [List.length_take, Nat.min_eq_left (le_of_lt ha)]
          have hy' : y = L[b]'hb := by
            have := List.head?_eq_some_head hdrop_ne
            rw [hy] at this
            injection this with h1
            rw [h1, List.head_eq_getElem_zero, List.getElem_drop]
            simp
          rw [hx', hy', ← hab]
          have := hL_step (a - 1) (by omega)
          have hidx : a - 1 + 1 = a := by omega
          simpa [hidx] using this
        exact hmin L'.length hL'len ⟨L', rfl, hL'ne, hL'hd, hL'last, hL'ch⟩
      -- No earlier element is Usable
      have hL_notUse : ∀ r (hr : r < m), ¬ Usable (L[r]'(by omega)) := by
        intro r hr hru
        let L' := L.take (r + 1)
        have hL'len : L'.length < n := by
          simp [L', List.length_take]; omega
        have hL'ne : L' ≠ [] := by
          intro h; have := congrArg List.length h
          simp [L', List.length_take] at this
          exact absurd this hLne
        have hL'hd : L'.head hL'ne ∈ E0 := by
          rw [List.head_eq_getElem_zero, List.getElem_take]
          exact hL_0
        have hL'last : Usable (L'.getLast hL'ne) := by
          rw [List.getLast_eq_getElem, List.getElem_take]
          have hlen : L'.length - 1 = r := by
            have hrm : r + 1 ≤ L.length := by dsimp only [m] at hr; omega
            simp [L', List.length_take, Nat.min_eq_left hrm]
          simpa [hlen] using hru
        exact hmin L'.length hL'len ⟨L', rfl, hL'ne, hL'hd, hL'last, hLch.take (r + 1)⟩
      -- No forward shortcuts
      have hL_noShort : ∀ a b (ha : a < m) (hb : b < m), a < b →
          ¬ Exch (L[a]'(by omega)) (L[b + 1]'(by omega)) := by
        intro a b ha hb hab hex
        let L' := L.take (a + 1) ++ L.drop (b + 1)
        have hL'len : L'.length < n := by
          have : L'.length = (a + 1) + (L.length - (b + 1)) := by
            simp [L', List.length_take, List.length_drop, Nat.min_eq_left (by omega : a + 1 ≤ L.length)]
          omega
        have hdrop_ne : L.drop (b + 1) ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        have htake_ne : L.take (a + 1) ≠ [] := by
          intro h; have := congrArg List.length h
          have ham : a + 1 ≤ L.length := by dsimp only [m] at ha; omega
          simp [List.length_take, Nat.min_eq_left ham] at this
        have hL'ne : L' ≠ [] := by
          intro h; exact hdrop_ne (List.append_eq_nil_iff.mp h).2
        have hL'hd : L'.head hL'ne ∈ E0 := by
          rw [List.head_append_of_ne_nil htake_ne, List.head_eq_getElem_zero, List.getElem_take]
          exact hL_0
        have hL'last : Usable (L'.getLast hL'ne) := by
          rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_drop hdrop_ne]
          exact hLlast
        have hL'ch : L'.IsChain Exch := by
          rw [List.isChain_append]
          refine ⟨hLch.take (a + 1), hLch.drop (b + 1), ?_⟩
          intro x hx y hy
          have ham : a + 1 ≤ L.length := by dsimp only [m] at ha; omega
          have hx' : x = L[a]'(by omega) := by
            have := List.getLast?_eq_some_getLast htake_ne
            rw [hx] at this
            injection this with h1
            rw [h1, List.getLast_eq_getElem, List.getElem_take]
            congr 1; simp [List.length_take, Nat.min_eq_left ham]
          have hy' : y = L[b + 1]'(by omega) := by
            have := List.head?_eq_some_head hdrop_ne
            rw [hy] at this
            injection this with h1
            rw [h1, List.head_eq_getElem_zero, List.getElem_drop]
          rw [hx', hy']
          exact hex
        exact hmin L'.length hL'len ⟨L', rfl, hL'ne, hL'hd, hL'last, hL'ch⟩
      -- Assign unique forest index to each step r < m
      let idx : (r : ℕ) → r < m → Fin k := fun r hr => Classical.choose (hL_step r hr)
      have hidx_spec : ∀ r (hr : r < m),
          L[r]'(by omega) ∉ F (idx r hr) ∧
          L[r + 1]'(by omega) ∈ F (idx r hr) ∧
          MReach H (F (idx r hr)) (H.src (L[r]'(by omega))) (H.dst (L[r]'(by omega))) ∧
          ¬ MReach H ((F (idx r hr)).erase (L[r + 1]'(by omega)))
              (H.src (L[r]'(by omega))) (H.dst (L[r]'(by omega))) :=
        fun r hr => Classical.choose_spec (hL_step r hr)
      obtain ⟨iStar, hiStar⟩ := hL_m
      have hLm_not_iStar : L[m]'hm_lt ∉ F iStar := fun h => hiStar (mreach_edge h)
      -- For each forest i, build list of swap pairs
      let pairs : Fin k → List (E × E) := fun i =>
        (List.finRange m).filterMap fun r =>
          if idx r.1 r.2 = i then some (L[r.1]'(by omega), L[r.1 + 1]'(by omega)) else none
      let baseF : Fin k → Finset E := fun i =>
        (F i \ ((pairs i).map Prod.snd).toFinset) ∪ ((pairs i).map Prod.fst).toFinset
      let F' : Fin k → Finset E := fun i =>
        if i = iStar then insert (L[m]'hm_lt) (baseF i) else baseF i
      -- Membership characterization in pairs
      have hmem_pairs_fst : ∀ i e, e ∈ (pairs i).map Prod.fst ↔
          ∃ r : Fin m, idx r.1 r.2 = i ∧ L[r.1]'(by omega) = e := by
        intro i e
        simp only [pairs, List.mem_map, List.mem_filterMap, List.mem_finRange, true_and]
        constructor
        · rintro ⟨p, ⟨r, hr⟩, rfl⟩
          split_ifs at hr with h
          · injection hr with hp
            exact ⟨r, h, congrArg Prod.fst hp⟩
        · rintro ⟨r, h, rfl⟩
          refine ⟨(L[r.1]'(by omega), L[r.1 + 1]'(by omega)), ⟨r, ?_⟩, rfl⟩
          simp [h]
      have hmem_pairs_snd : ∀ i e, e ∈ (pairs i).map Prod.snd ↔
          ∃ r : Fin m, idx r.1 r.2 = i ∧ L[r.1 + 1]'(by omega) = e := by
        intro i e
        simp only [pairs, List.mem_map, List.mem_filterMap, List.mem_finRange, true_and]
        constructor
        · rintro ⟨p, ⟨r, hr⟩, rfl⟩
          split_ifs at hr with h
          · injection hr with hp
            exact ⟨r, h, congrArg Prod.snd hp⟩
        · rintro ⟨r, h, rfl⟩
          refine ⟨(L[r.1]'(by omega), L[r.1 + 1]'(by omega)), ⟨r, ?_⟩, rfl⟩
          simp [h]
      -- Verify each baseF i is a forest with same reachability as F i
      have hbase_ok : ∀ i, IsForest H (baseF i) ∧ ∀ x y, MReach H (baseF i) x y ↔ MReach H (F i) x y := by
        intro i
        have hnod_fin : (List.finRange m).Nodup := List.nodup_finRange m
        let sub : List (Fin m) := (List.finRange m).filter (fun r => decide (idx r.1 r.2 = i))
        have hpairs_eq : pairs i = sub.map (fun r => (L[r.1]'(by omega), L[r.1 + 1]'(by omega))) := by
          dsimp only [pairs, sub]
          induction (List.finRange m) with
          | nil => rfl
          | cons a t iht =>
            simp only [List.filterMap_cons, List.filter_cons]
            by_cases h : idx a.1 a.2 = i
            · simp [h, iht]
            · simp [h, iht]
        have hsub_nodup : sub.Nodup := hnod_fin.filter _
        have hsub_sorted : sub.Pairwise (fun a b : Fin m => a.1 < b.1) := by
          have h0 : (List.finRange m).Pairwise (fun a b : Fin m => a.1 < b.1) := by
            rw [List.pairwise_iff_getElem]
            intro a b ha hb hab
            simpa using hab
          exact h0.filter _
        have hnod1 : ((pairs i).map Prod.fst).Nodup := by
          rw [hpairs_eq, List.map_map]
          refine List.Nodup.map ?_ hsub_nodup
          intro a b hab
          have := (List.nodup_iff_injective_getElem.mp hL_nodup) (a₁ := ⟨a.1, by omega⟩)
            (a₂ := ⟨b.1, by omega⟩) hab
          have hval : a.1 = b.1 := congrArg (Fin.val : Fin L.length → ℕ) this
          exact Fin.ext hval
        have hnod2 : ((pairs i).map Prod.snd).Nodup := by
          rw [hpairs_eq, List.map_map]
          refine List.Nodup.map ?_ hsub_nodup
          intro a b hab
          have := (List.nodup_iff_injective_getElem.mp hL_nodup) (a₁ := ⟨a.1 + 1, by omega⟩)
            (a₂ := ⟨b.1 + 1, by omega⟩) hab
          have hval : a.1 + 1 = b.1 + 1 := congrArg Fin.val this
          ext; omega
        have hnotF : ∀ p ∈ pairs i, p.1 ∉ F i := by
          intro p hp
          rw [hpairs_eq, List.mem_map] at hp
          rcases hp with ⟨r, hr, rfl⟩
          have hri : idx r.1 r.2 = i := by simpa [sub] using hr
          simpa [hri] using (hidx_spec r.1 r.2).1
        have hinF : ∀ p ∈ pairs i, p.2 ∈ F i := by
          intro p hp
          rw [hpairs_eq, List.mem_map] at hp
          rcases hp with ⟨r, hr, rfl⟩
          have hri : idx r.1 r.2 = i := by simpa [sub] using hr
          simpa [hri] using (hidx_spec r.1 r.2).2.1
        have hreachF : ∀ p ∈ pairs i, MReach H (F i) (H.src p.1) (H.dst p.1) := by
          intro p hp
          rw [hpairs_eq, List.mem_map] at hp
          rcases hp with ⟨r, hr, rfl⟩
          have hri : idx r.1 r.2 = i := by simpa [sub] using hr
          simpa [hri] using (hidx_spec r.1 r.2).2.2.1
        have hsepF : ∀ p ∈ pairs i, ¬ MReach H ((F i).erase p.2) (H.src p.1) (H.dst p.1) := by
          intro p hp
          rw [hpairs_eq, List.mem_map] at hp
          rcases hp with ⟨r, hr, rfl⟩
          have hri : idx r.1 r.2 = i := by simpa [sub] using hr
          simpa [hri] using (hidx_spec r.1 r.2).2.2.2
        have hnoShF : ∀ a b (ha : a < (pairs i).length) (hb : b < (pairs i).length), a < b →
            MReach H ((F i).erase ((pairs i)[b]'hb).2)
              (H.src ((pairs i)[a]'ha).1) (H.dst ((pairs i)[a]'ha).1) := by
          intro a b ha hb hab
          have ha' : a < sub.length := by simpa [hpairs_eq] using ha
          have hb' : b < sub.length := by simpa [hpairs_eq] using hb
          let ra := sub[a]'ha'
          let rb := sub[b]'hb'
          have hpa : ((pairs i)[a]'ha).1 = L[ra.1]'(by omega) := by simp [hpairs_eq, ra]
          have hpb : ((pairs i)[b]'hb).2 = L[rb.1 + 1]'(by omega) := by simp [hpairs_eq, rb]
          rw [hpa, hpb]
          have hlt : ra.1 < rb.1 := (List.pairwise_iff_getElem.mp hsub_sorted) a b ha' hb' hab
          have hrb_i : idx rb.1 rb.2 = i :=
            of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hb')).2
          have hra_not : L[ra.1]'(by omega) ∉ F i := by
            have hrai : idx ra.1 ra.2 = i :=
              of_decide_eq_true (List.mem_filter.mp (List.getElem_mem ha')).2
            simpa [hrai] using (hidx_spec ra.1 ra.2).1
          by_contra hsep'
          apply hL_noShort ra.1 rb.1 ra.2 rb.2 hlt
          refine ⟨i, hra_not, hrb_i ▸ (hidx_spec rb.1 rb.2).2.1, ?_, hsep'⟩
          have hnu := hL_notUse ra.1 ra.2
          dsimp only [Usable] at hnu
          push_neg at hnu
          exact hnu i
        exact sequential_forest_swap (pairs i) (F i) (hF_for i) hnod1 hnod2 hnotF hinF
          hreachF hsepF hnoShF
      -- F' is Valid
      have hF'_for : ∀ i, IsForest H (F' i) := by
        intro i
        dsimp only [F']
        split_ifs with hi
        · rw [hi]
          have hnot_base : L[m]'hm_lt ∉ baseF iStar := by
            intro hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact hLm_not_iStar (Finset.mem_sdiff.mp h1).1
            · rw [List.mem_toFinset, hmem_pairs_fst] at h2
              rcases h2 with ⟨r, _, hreq⟩
              have := (List.nodup_iff_injective_getElem.mp hL_nodup)
                (a₁ := ⟨r.1, by omega⟩) (a₂ := ⟨m, hm_lt⟩) hreq
              have : r.1 = m := congrArg Fin.val this
              omega
          refine (isForest_insert_iff hnot_base).mpr ⟨(hbase_ok iStar).1, ?_⟩
          rw [(hbase_ok iStar).2]
          exact hiStar
        · exact (hbase_ok i).1
      have hF'_disj : ∀ i j, i ≠ j → Disjoint (F' i) (F' j) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro e hei hej
        have hmem_F' : ∀ u, e ∈ F' u →
            (e ∈ F u ∧ ¬ ∃ r : Fin m, idx r.1 r.2 = u ∧ L[r.1 + 1]'(by omega) = e) ∨
            (∃ r : Fin m, idx r.1 r.2 = u ∧ L[r.1]'(by omega) = e) ∨
            (u = iStar ∧ e = L[m]'hm_lt) := by
          intro u hu
          dsimp only [F'] at hu
          split_ifs at hu with hEq
          · rcases Finset.mem_insert.mp hu with rfl | hb
            · exact Or.inr (Or.inr ⟨hEq, rfl⟩)
            · rcases Finset.mem_union.mp hb with h1 | h2
              · left
                rcases Finset.mem_sdiff.mp h1 with ⟨hf, hns⟩
                exact ⟨hf, by simpa [List.mem_toFinset, hmem_pairs_snd] using hns⟩
              · exact Or.inr (Or.inl (by simpa [List.mem_toFinset, hmem_pairs_fst] using h2))
          · rcases Finset.mem_union.mp hu with h1 | h2
            · left
              rcases Finset.mem_sdiff.mp h1 with ⟨hf, hns⟩
              exact ⟨hf, by simpa [List.mem_toFinset, hmem_pairs_snd] using hns⟩
            · exact Or.inr (Or.inl (by simpa [List.mem_toFinset, hmem_pairs_fst] using h2))
        have hL_in_F : ∀ a (ha : a < L.length) u, L[a]'ha ∈ F u →
            ∃ r : Fin m, r.1 + 1 = a ∧ idx r.1 r.2 = u := by
          intro a ha u hFu
          by_cases ha0 : a = 0
          · subst ha0
            exact absurd hFu ((Finset.mem_filter.mp hL_0).2 u)
          · have ha1 : a - 1 < m := by dsimp only [m]; omega
            refine ⟨⟨a - 1, ha1⟩, Nat.sub_add_cancel (Nat.pos_of_ne_zero ha0), ?_⟩
            have h1 : L[a - 1 + 1]'(by omega) ∈ F (idx (a - 1) ha1) :=
              (hidx_spec (a - 1) ha1).2.1
            have h2 : L[a - 1 + 1]'(by omega) = L[a]'ha := by congr 1; omega
            rw [h2] at h1
            by_contra hne
            exact Finset.disjoint_left.mp (hF_disj _ _ hne) h1 hFu
        rcases hmem_F' i hei with ⟨hFi, hni⟩ | ⟨ri, hri, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hmem_F' j hej with ⟨hFj, _⟩ | ⟨rj, hrj, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.disjoint_left.mp (hF_disj i j hij) hFi hFj
          · rcases hL_in_F rj.1 (by omega) i hFi with ⟨r, hr, hru⟩
            exact hni ⟨r, hru, by congr 1⟩
          · rcases hL_in_F m hm_lt i hFi with ⟨r, hr, hru⟩
            exact hni ⟨r, hru, by congr 1⟩
        · rcases hmem_F' j hej with ⟨hFj, hnj⟩ | ⟨rj, hrj, hreq⟩ | ⟨rfl, hmeq⟩
          · rcases hL_in_F ri.1 (by omega) j hFj with ⟨r, hr, hru⟩
            exact hnj ⟨r, hru, by congr 1⟩
          · have := (List.nodup_iff_injective_getElem.mp hL_nodup)
              (a₁ := ⟨ri.1, by omega⟩) (a₂ := ⟨rj.1, by omega⟩) hreq.symm
            have hval : ri.1 = rj.1 := congrArg (Fin.val : Fin L.length → ℕ) this
            have hfin : ri = rj := Fin.ext hval
            exact hij (hri.symm.trans (hfin ▸ hrj))
          · have := (List.nodup_iff_injective_getElem.mp hL_nodup)
              (a₁ := ⟨ri.1, by omega⟩) (a₂ := ⟨m, hm_lt⟩) hmeq
            have : ri.1 = m := congrArg Fin.val this
            omega
        · rcases hmem_F' j hej with ⟨hFj, hnj⟩ | ⟨rj, hrj, hmeq⟩ | ⟨rfl, _⟩
          · rcases hL_in_F m hm_lt j hFj with ⟨r, hr, hru⟩
            exact hnj ⟨r, hru, by congr 1⟩
          · have := (List.nodup_iff_injective_getElem.mp hL_nodup)
              (a₁ := ⟨rj.1, by omega⟩) (a₂ := ⟨m, hm_lt⟩) hmeq
            have : rj.1 = m := congrArg Fin.val this
            omega
          · exact hij rfl
      -- Compute score F' = score F + 1
      have hcard_base : ∀ i, (baseF i).card = (F i).card := by
        intro i
        have h1 := isForest_card_add_numComp (hbase_ok i).1
        have h2 := isForest_card_add_numComp (hF_for i)
        have h3 := numComp_eq_of_mreach_iff (hbase_ok i).2
        omega
      have hcard_F' : ∀ i, (F' i).card = (F i).card + if i = iStar then 1 else 0 := by
        intro i
        dsimp only [F']
        split_ifs with hi
        · rw [hi]
          have hnot_base : L[m]'hm_lt ∉ baseF iStar := by
            intro hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact hLm_not_iStar (Finset.mem_sdiff.mp h1).1
            · rw [List.mem_toFinset, hmem_pairs_fst] at h2
              rcases h2 with ⟨r, _, hreq⟩
              have := (List.nodup_iff_injective_getElem.mp hL_nodup)
                (a₁ := ⟨r.1, by omega⟩) (a₂ := ⟨m, hm_lt⟩) hreq
              have : r.1 = m := congrArg Fin.val this
              omega
          rw [Finset.card_insert_of_notMem hnot_base, hcard_base iStar]
        · rw [hcard_base i, add_zero]
      have hscore : score F' = score F + 1 := by
        simp only [score, hcard_F', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
      have hle : score F' ≤ score F :=
        hF_max F' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF'_for, hF'_disj⟩)
      omega
    -- Now construct the violating partition P = mreachSetoid H R
    let R : Finset E := Finset.univ.filter fun e => ∃ e₀ ∈ E0, Relation.ReflTransGen Exch e₀ e
    have hE0_sub : E0 ⊆ R := fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, e, he, Relation.ReflTransGen.refl⟩
    have hR_reach_Fi : ∀ e ∈ R, ∀ i, MReach H (F i) (H.src e) (H.dst e) := by
      intro e he i
      rcases (Finset.mem_filter.mp he).2 with ⟨e₀, he₀, hr⟩
      by_contra hnot
      exact hno_aug e₀ he₀ e hr ⟨i, hnot⟩
    have hR_reach_inter : ∀ e ∈ R, ∀ i, MReach H (F i ∩ R) (H.src e) (H.dst e) := by
      intro e he i
      by_cases heF : e ∈ F i
      · exact mreach_edge (Finset.mem_inter.mpr ⟨heF, he⟩)
      · have hsub_eq : F i ∩ R = F i \ (F i \ R) := by
          ext z; simp [Finset.mem_inter, Finset.mem_sdiff]
        rw [hsub_eq]
        refine mreach_sdiff_of_forest (hF_for i) Finset.sdiff_subset (hR_reach_Fi e he i) ?_
        intro d hd
        rcases Finset.mem_sdiff.mp hd with ⟨hdF, hdR⟩
        by_contra hsep
        rcases (Finset.mem_filter.mp he).2 with ⟨e₀, he₀, hr⟩
        have hstep : Exch e d := ⟨i, heF, hdF, hR_reach_Fi e he i, hsep⟩
        exact hdR (Finset.mem_filter.mpr ⟨Finset.mem_univ d, e₀, he₀, hr.tail hstep⟩)
    have hcomp_eq : ∀ i, numComp H (F i ∩ R) = numComp H R := by
      intro i
      apply numComp_eq_of_mreach_iff
      intro x y
      constructor
      · exact mreach_mono Finset.inter_subset_right
      · intro h
        induction h with
        | refl => exact mreach_refl H (F i ∩ R) x
        | tail _ hstep ih =>
          rcases hstep with ⟨e, heR, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact mreach_trans ih (hR_reach_inter e heR i)
          · exact mreach_trans ih (mreach_symm (hR_reach_inter e heR i))
    have hcross_le : (Finset.univ.filter fun e : E => ¬ MReach H R (H.src e) (H.dst e)).card ≤
        ∑ i : Fin k, (F i \ R).card := by
      have hsub : (Finset.univ.filter fun e : E => ¬ MReach H R (H.src e) (H.dst e)) ⊆
          Finset.univ.biUnion (fun i : Fin k => F i \ R) := by
        intro e he
        have hnr : ¬ MReach H R (H.src e) (H.dst e) := (Finset.mem_filter.mp he).2
        have heR : e ∉ R := fun h => hnr (mreach_edge h)
        have he0 : e ∉ E0 := fun h => heR (hE0_sub h)
        have hex : ∃ i, e ∈ F i := by
          by_contra hall
          push_neg at hall
          exact he0 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hall⟩)
        rcases hex with ⟨i, hi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_sdiff.mpr ⟨hi, heR⟩⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hdiff_eq : ∀ i : Fin k, (F i \ R).card + numComp H (F i) = numComp H R := by
      intro i
      have h1 := isForest_card_add_numComp (hF_for i)
      have h2 := isForest_card_add_numComp (isForest_subset (Finset.inter_subset_left (s₂ := R)) (hF_for i))
      have h3 := Finset.card_sdiff_add_card_inter (F i) R
      rw [hcomp_eq i] at h2
      omega
    have hsum_diff : (∑ i : Fin k, (F i \ R).card) + (∑ i : Fin k, numComp H (F i)) =
        k * numComp H R := by
      rw [← Finset.sum_add_distrib]
      have : ∑ i : Fin k, ((F i \ R).card + numComp H (F i)) = ∑ _i : Fin k, numComp H R :=
        Finset.sum_congr rfl (fun i _ => hdiff_eq i)
      rw [this, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have hcut_R := hcut (mreachSetoid H R)
    have hRpos : 1 ≤ numComp H R := numComp_pos H R
    change k * (numComp H R - 1) ≤
      (Finset.univ.filter fun e : E => ¬ MReach H R (H.src e) (H.dst e)).card at hcut_R
    have hmul : k * (numComp H R - 1) + k = k * numComp H R := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hRpos]
    omega

/-! ### Section 3: Jaeger's 8-Flow Theorem for 2-Edge-Connected Multigraphs -/

private noncomputable def mdeg {V E : Type*} [Fintype E] [DecidableEq V]
    (H : MGraph V E) (C : Finset E) (x : V) : ℕ :=
  (C.filter fun e => H.src e = x).card + (C.filter fun e => H.dst e = x).card

private noncomputable def cutSize {V E : Type*} [Fintype E] [DecidableEq V]
    (H : MGraph V E) (S : Finset V) : ℕ :=
  (Finset.univ.filter fun e : E =>
    (H.src e ∈ S ∧ H.dst e ∉ S) ∨ (H.src e ∉ S ∧ H.dst e ∈ S)).card

private def IsTwoEdgeConn {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (H : MGraph V E) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ cutSize H S

private lemma mdeg_empty {V E : Type*} [Fintype E] [DecidableEq V] (H : MGraph V E) (x : V) :
    mdeg H ∅ x = 0 := by
  simp [mdeg]

private lemma mdeg_disjoint_union {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : MGraph V E) {A B : Finset E} (hd : Disjoint A B) (x : V) :
    mdeg H (A ∪ B) x = mdeg H A x + mdeg H B x := by
  simp only [mdeg, Finset.filter_union]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd),
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
  omega

private lemma mdeg_insert {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : MGraph V E) {A : Finset E} {e : E} (he : e ∉ A) (x : V) :
    mdeg H (insert e A) x =
      mdeg H A x + (if H.src e = x then 1 else 0) + (if H.dst e = x then 1 else 0) := by
  have h1 : insert e A = {e} ∪ A := by simp
  rw [h1, mdeg_disjoint_union H (Finset.disjoint_singleton_left.mpr he)]
  simp only [mdeg, Finset.filter_singleton]
  split_ifs <;> simp <;> omega

private lemma even_mdeg_symmDiff {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : MGraph V E) {A B : Finset E} {x : V}
    (hA : Even (mdeg H A x)) (hB : Even (mdeg H B x)) :
    Even (mdeg H (symmDiff A B) x) := by
  have h1 : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
  have h2 : B = (B \ A) ∪ (A ∩ B) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter B A).symm
  have h3 : symmDiff A B = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
  have hd1 : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
  have hd2 : Disjoint (B \ A) (A ∩ B) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A
  have hd3 : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [h1, mdeg_disjoint_union H hd1] at hA
  rw [h2, mdeg_disjoint_union H hd2] at hB
  rw [h3, mdeg_disjoint_union H hd3]
  rcases hA with ⟨a, ha⟩
  rcases hB with ⟨b, hb⟩
  refine ⟨a + b - mdeg H (A ∩ B) x, ?_⟩
  omega

private lemma sum_mdeg {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (H : MGraph V E) (C : Finset E) :
    ∑ x : V, mdeg H C x = 2 * C.card := by
  simp only [mdeg, Finset.sum_add_distrib]
  have h1 : ∑ x : V, (C.filter fun e => H.src e = x).card = C.card := by
    rw [← Finset.card_biUnion (by
      intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e hea heb
      exact hab ((Finset.mem_filter.mp hea).2.symm.trans (Finset.mem_filter.mp heb).2))]
    congr 1; ext e; simp
  have h2 : ∑ x : V, (C.filter fun e => H.dst e = x).card = C.card := by
    rw [← Finset.card_biUnion (by
      intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e hea heb
      exact hab ((Finset.mem_filter.mp hea).2.symm.trans (Finset.mem_filter.mp heb).2))]
    congr 1; ext e; simp
  rw [h1, h2]; omega

private lemma even_card_odd_mdeg {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (H : MGraph V E) (C : Finset E) :
    Even (Finset.univ.filter fun x : V => Odd (mdeg H C x)).card := by
  have hsum := sum_mdeg H C
  have hmod : (∑ x : V, mdeg H C x) % 2 = 0 := by rw [hsum]; omega
  have hpart : (∑ x : V, mdeg H C x) % 2 =
      (Finset.univ.filter fun x : V => Odd (mdeg H C x)).card % 2 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : V => Odd (mdeg H C x)) (fun x => mdeg H C x)
    have heven_sum : Even (∑ x ∈ Finset.univ.filter (fun x : V => ¬ Odd (mdeg H C x)), mdeg H C x) := by
      refine Finset.even_sum _ (fun x hx => ?_)
      exact Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hx).2
    have hodd_sum : (∑ x ∈ Finset.univ.filter (fun x : V => Odd (mdeg H C x)), mdeg H C x) % 2 =
        (Finset.univ.filter fun x : V => Odd (mdeg H C x)).card % 2 := by
      have : ∀ S : Finset V, (∀ x ∈ S, Odd (mdeg H C x)) → (∑ x ∈ S, mdeg H C x) % 2 = S.card % 2 := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
          have ha_odd := hS a (Finset.mem_insert_self a s)
          have hs_ih := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
          rcases ha_odd with ⟨k, hk⟩
          omega
      exact this _ (fun x hx => (Finset.mem_filter.mp hx).2)
    rcases heven_sum with ⟨k, hk⟩
    omega
  rw [Nat.even_iff]
  omega

/-- Tree Parity Repair: in any spanning tree `T` and any even-sized vertex set `W`,
    there is a subset `A ⊆ T` whose odd-degree vertices are exactly `W`. -/
private lemma tree_parity_repair {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (H : MGraph V E) (T : Finset E) :
    IsForest H T → numComp H T = 1 →
    ∀ W : Finset V, Even W.card →
      ∃ A ⊆ T, ∀ x : V, Odd (mdeg H A x) ↔ x ∈ W := by
  classical
  -- Induction on |V| via strong induction on `T.card`
  induction hcard : T.card using Nat.strong_induction_on generalizing V E with
  | _ n ih =>
    intro hT hconn W hW
    by_cases hTe : T = ∅
    · subst hTe
      have hV1 : Fintype.card V = 1 := by
        have := isForest_card_add_numComp hT
        rw [Finset.card_empty, hconn] at this
        omega
      have hW_empty : W = ∅ := by
        have hle : W.card ≤ 1 := hV1 ▸ Finset.card_le_univ W
        rcases hW with ⟨k, hk⟩
        have h0 : W.card = 0 := by omega
        exact Finset.card_eq_zero.mp h0
      refine ⟨∅, Finset.empty_subset _, fun x => ?_⟩
      simp [hW_empty, mdeg_empty]
    · obtain ⟨e, heT⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
      let T' := T.erase e
      have hT'_for : IsForest H T' := isForest_subset (Finset.erase_subset e T) hT
      have hnot : ¬ MReach H T' (H.src e) (H.dst e) := hT e heT
      -- Split V into V1 = reachable from src e in T', and V2 = complement
      let P1 : V → Prop := fun x => MReach H T' (H.src e) x
      let V1 := {x : V // P1 x}
      let V2 := {x : V // ¬ P1 x}
      have hsrc1 : P1 (H.src e) := mreach_refl H T' _
      have hdst2 : ¬ P1 (H.dst e) := hnot
      -- Every vertex is reachable in T' from either src e or dst e
      have hpart : ∀ x : V, P1 x ∨ MReach H T' (H.dst e) x := by
        intro x
        have hreachT : MReach H T (H.src e) x := by
          have : Quotient.mk (mreachSetoid H T) (H.src e) = Quotient.mk (mreachSetoid H T) x := by
            haveI : Subsingleton (Quotient (mreachSetoid H T)) :=
              Fintype.card_le_one_iff_subsingleton.mp (by rw [← numComp]; omega)
            exact Subsingleton.elim _ _
          exact Quotient.exact this
        have hTeq : insert e T' = T := Finset.insert_erase heT
        rw [← hTeq, mreach_insert_iff] at hreachT
        rcases hreachT with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd h1 hnot
      -- Every edge in T' stays inside V1 or inside V2
      have hedge_split : ∀ f ∈ T', (P1 (H.src f) ∧ P1 (H.dst f)) ∨ (¬ P1 (H.src f) ∧ ¬ P1 (H.dst f)) := by
        intro f hf
        by_cases hs : P1 (H.src f)
        · exact Or.inl ⟨hs, mreach_trans hs (mreach_edge hf)⟩
        · exact Or.inr ⟨hs, fun hd => hs (mreach_trans hd (mreach_symm (mreach_edge hf)))⟩
      -- Sub-multigraphs H1 on V1 and H2 on V2
      let E1 := {f : E // f ∈ T' ∧ P1 (H.src f)}
      let E2 := {f : E // f ∈ T' ∧ ¬ P1 (H.src f)}
      let H1 : MGraph V1 E1 :=
        ⟨fun f => ⟨H.src f.1, f.2.2⟩,
         fun f => ⟨H.dst f.1, mreach_trans f.2.2 (mreach_edge f.2.1)⟩⟩
      let H2 : MGraph V2 E2 :=
        ⟨fun f => ⟨H.src f.1, f.2.2⟩,
         fun f => ⟨H.dst f.1, fun hd => f.2.2 (mreach_trans hd (mreach_symm (mreach_edge f.2.1)))⟩⟩
      -- Lift reachability between H1/H2 and T'
      have hreach1 : ∀ (S : Finset E1) (a b : V1),
          MReach H1 S a b → MReach H (S.image Subtype.val) a.1 b.1 := by
        intro S a b h
        induction h with
        | refl => exact mreach_refl H _ _
        | tail _ hstep ih =>
          rcases hstep with ⟨f, hf, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact mreach_trans ih (Relation.ReflTransGen.single
              ⟨f.1, Finset.mem_image_of_mem _ hf, Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩)
          · exact mreach_trans ih (Relation.ReflTransGen.single
              ⟨f.1, Finset.mem_image_of_mem _ hf, Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩)
      have hreach2 : ∀ (S : Finset E2) (a b : V2),
          MReach H2 S a b → MReach H (S.image Subtype.val) a.1 b.1 := by
        intro S a b h
        induction h with
        | refl => exact mreach_refl H _ _
        | tail _ hstep ih =>
          rcases hstep with ⟨f, hf, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact mreach_trans ih (Relation.ReflTransGen.single
              ⟨f.1, Finset.mem_image_of_mem _ hf, Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩)
          · exact mreach_trans ih (Relation.ReflTransGen.single
              ⟨f.1, Finset.mem_image_of_mem _ hf, Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩)
      have hreach1_back : ∀ a b : V1, MReach H T' a.1 b.1 → MReach H1 Finset.univ a b := by
        have aux : ∀ x y : V, MReach H T' x y → ∀ (hx : P1 x) (hy : P1 y),
            MReach H1 Finset.univ ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro x y h
          induction h with
          | refl => intro hx hy; exact mreach_refl H1 _ _
          | @tail y z hay hyz ih =>
            intro hx hz
            have hy1 : P1 y := mreach_trans hx hay
            refine mreach_trans (ih hx hy1) ?_
            rcases hyz with ⟨f, hf, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · have hsf : P1 (H.src f) := h1 ▸ hy1
              exact Relation.ReflTransGen.single ⟨⟨f, hf, hsf⟩, Finset.mem_univ _,
                Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
            · have hsf : P1 (H.src f) := h1 ▸ hz
              exact Relation.ReflTransGen.single ⟨⟨f, hf, hsf⟩, Finset.mem_univ _,
                Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
        exact fun a b h => aux a.1 b.1 h a.2 b.2
      have hreach2_back : ∀ a b : V2, MReach H T' a.1 b.1 → MReach H2 Finset.univ a b := by
        have aux : ∀ x y : V, MReach H T' x y → ∀ (hx : ¬ P1 x) (hy : ¬ P1 y),
            MReach H2 Finset.univ ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro x y h
          induction h with
          | refl => intro hx hy; exact mreach_refl H2 _ _
          | @tail y z hay hyz ih =>
            intro hx hz
            have hy2 : ¬ P1 y := fun h => hx (mreach_trans h (mreach_symm hay))
            refine mreach_trans (ih hx hy2) ?_
            rcases hyz with ⟨f, hf, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · have hsf : ¬ P1 (H.src f) := h1 ▸ hy2
              exact Relation.ReflTransGen.single ⟨⟨f, hf, hsf⟩, Finset.mem_univ _,
                Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
            · have hsf : ¬ P1 (H.src f) := h1 ▸ hz
              exact Relation.ReflTransGen.single ⟨⟨f, hf, hsf⟩, Finset.mem_univ _,
                Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
        exact fun a b h => aux a.1 b.1 h a.2 b.2
      -- H1 and H2 have univ as spanning trees with strictly smaller card
      have hH1_for : IsForest H1 Finset.univ := by
        intro f _ hr
        apply hT'_for f.1 f.2.1
        refine mreach_mono ?_ (hreach1 _ _ _ hr)
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨g', hg', rfl⟩
        exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hg').1 (Subtype.ext h), g'.2.1⟩
      have hH2_for : IsForest H2 Finset.univ := by
        intro f _ hr
        apply hT'_for f.1 f.2.1
        refine mreach_mono ?_ (hreach2 _ _ _ hr)
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨g', hg', rfl⟩
        exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hg').1 (Subtype.ext h), g'.2.1⟩
      have hH1_conn : numComp H1 Finset.univ = 1 := by
        unfold numComp
        haveI : Unique (Quotient (mreachSetoid H1 Finset.univ)) :=
          ⟨⟨Quotient.mk _ ⟨H.src e, hsrc1⟩⟩, fun q => Quotient.inductionOn q fun x =>
            Quotient.sound (hreach1_back _ _ (mreach_symm x.2))⟩
        exact Fintype.card_unique
      have hH2_conn : numComp H2 Finset.univ = 1 := by
        unfold numComp
        haveI : Unique (Quotient (mreachSetoid H2 Finset.univ)) :=
          ⟨⟨Quotient.mk _ ⟨H.dst e, hdst2⟩⟩, fun q => Quotient.inductionOn q fun x =>
            Quotient.sound (hreach2_back _ _ (mreach_symm ((hpart x.1).resolve_left x.2)))⟩
        exact Fintype.card_unique
      have hE1_lt : (Finset.univ : Finset E1).card < n := by
        have hsub : (Finset.univ : Finset E1).image Subtype.val ⊆ T' := by
          intro g hg; rcases Finset.mem_image.mp hg with ⟨g', _, rfl⟩; exact g'.2.1
        have h1 : (Finset.univ : Finset E1).card ≤ T'.card := by
          rw [← Finset.card_image_of_injective _ Subtype.val_injective]
          exact Finset.card_le_card hsub
        have h2 : T'.card < T.card := Finset.card_erase_lt_of_mem heT
        omega
      have hE2_lt : (Finset.univ : Finset E2).card < n := by
        have hsub : (Finset.univ : Finset E2).image Subtype.val ⊆ T' := by
          intro g hg; rcases Finset.mem_image.mp hg with ⟨g', _, rfl⟩; exact g'.2.1
        have h1 : (Finset.univ : Finset E2).card ≤ T'.card := by
          rw [← Finset.card_image_of_injective _ Subtype.val_injective]
          exact Finset.card_le_card hsub
        have h2 : T'.card < T.card := Finset.card_erase_lt_of_mem heT
        omega
      -- Split W into W1 on V1 and W2 on V2
      let W1 : Finset V1 := Finset.univ.filter fun x => x.1 ∈ W
      let W2 : Finset V2 := Finset.univ.filter fun x => x.1 ∈ W
      have hW_sum : W1.card + W2.card = W.card := by
        have h1 : W1.card = (W.filter P1).card := by
          rw [← Finset.card_image_of_injective _ Subtype.val_injective]
          congr 1; ext x; simp [W1]
        have h2 : W2.card = (W.filter (fun x => ¬ P1 x)).card := by
          rw [← Finset.card_image_of_injective _ Subtype.val_injective]
          congr 1; ext x; simp [W2]
        have hsplitW : W = W.filter P1 ∪ W.filter (fun x => ¬ P1 x) := by
          ext z; simp [Finset.mem_union, Finset.mem_filter]; tauto
        have hdisjW : Disjoint (W.filter P1) (W.filter (fun x => ¬ P1 x)) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          exact (Finset.mem_filter.mp hz2).2 (Finset.mem_filter.mp hz1).2
        rw [h1, h2, ← Finset.card_union_of_disjoint hdisjW, ← hsplitW]
      -- Helper to relate mdeg of lifted edge subsets
      have hmdeg1 : ∀ (A1 : Finset E1) (x : V),
          mdeg H (A1.image Subtype.val) x =
            if hx : P1 x then mdeg H1 A1 ⟨x, hx⟩ else 0 := by
        intro A1 x
        split_ifs with hx
        · simp only [mdeg]
          congr 1
          · refine Finset.card_bij (fun f hf => ⟨f, ?_⟩) (fun f hf => ?_)
              (fun f _ g _ h => congrArg Subtype.val h) (fun f hf => ?_)
            · rcases Finset.mem_image.mp (Finset.mem_filter.mp hf).1 with ⟨f', _, rfl⟩
              exact f'.2
            · rcases Finset.mem_filter.mp hf with ⟨himg, hsrc⟩
              rcases Finset.mem_image.mp himg with ⟨f', hf', rfl⟩
              exact Finset.mem_filter.mpr ⟨hf', Subtype.ext hsrc⟩
            · rcases Finset.mem_filter.mp hf with ⟨hf', hsrc⟩
              exact ⟨f.1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hf', congrArg Subtype.val hsrc⟩, rfl⟩
          · refine Finset.card_bij (fun f hf => ⟨f, ?_⟩) (fun f hf => ?_)
              (fun f _ g _ h => congrArg Subtype.val h) (fun f hf => ?_)
            · rcases Finset.mem_image.mp (Finset.mem_filter.mp hf).1 with ⟨f', _, rfl⟩
              exact f'.2
            · rcases Finset.mem_filter.mp hf with ⟨himg, hdst⟩
              rcases Finset.mem_image.mp himg with ⟨f', hf', rfl⟩
              exact Finset.mem_filter.mpr ⟨hf', Subtype.ext hdst⟩
            · rcases Finset.mem_filter.mp hf with ⟨hf', hdst⟩
              exact ⟨f.1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hf', congrArg Subtype.val hdst⟩, rfl⟩
        · simp only [mdeg]
          have h1 : ((A1.image Subtype.val).filter fun f => H.src f = x) = ∅ := by
            ext f; simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
            rintro ⟨f', _, rfl⟩ heq; exact hx (heq ▸ f'.2.2)
          have h2 : ((A1.image Subtype.val).filter fun f => H.dst f = x) = ∅ := by
            ext f; simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
            rintro ⟨f', _, rfl⟩ heq; exact hx (heq ▸ mreach_trans f'.2.2 (mreach_edge f'.2.1))
          rw [h1, h2]; simp
      have hmdeg2 : ∀ (A2 : Finset E2) (x : V),
          mdeg H (A2.image Subtype.val) x =
            if hx : ¬ P1 x then mdeg H2 A2 ⟨x, hx⟩ else 0 := by
        intro A2 x
        by_cases hx : ¬ P1 x
        · rw [dif_pos hx]
          simp only [mdeg]
          congr 1
          · refine Finset.card_bij (fun f hf => (⟨f, ?_⟩ : E2)) (fun f hf => ?_)
              (fun f _ g _ h => congrArg Subtype.val h) (fun f hf => ?_)
            · rcases Finset.mem_image.mp (Finset.mem_filter.mp hf).1 with ⟨f', _, rfl⟩
              exact f'.2
            · rcases Finset.mem_filter.mp hf with ⟨himg, hsrc⟩
              rcases Finset.mem_image.mp himg with ⟨f', hf', rfl⟩
              exact Finset.mem_filter.mpr ⟨hf', Subtype.ext hsrc⟩
            · rcases Finset.mem_filter.mp hf with ⟨hf', hsrc⟩
              exact ⟨f.1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hf', congrArg Subtype.val hsrc⟩, rfl⟩
          · refine Finset.card_bij (fun f hf => (⟨f, ?_⟩ : E2)) (fun f hf => ?_)
              (fun f _ g _ h => congrArg Subtype.val h) (fun f hf => ?_)
            · rcases Finset.mem_image.mp (Finset.mem_filter.mp hf).1 with ⟨f', _, rfl⟩
              exact f'.2
            · rcases Finset.mem_filter.mp hf with ⟨himg, hdst⟩
              rcases Finset.mem_image.mp himg with ⟨f', hf', rfl⟩
              exact Finset.mem_filter.mpr ⟨hf', Subtype.ext hdst⟩
            · rcases Finset.mem_filter.mp hf with ⟨hf', hdst⟩
              exact ⟨f.1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hf', congrArg Subtype.val hdst⟩, rfl⟩
        · rw [dif_neg hx]
          have hx' : P1 x := not_not.mp hx
          simp only [mdeg]
          have h1 : ((A2.image Subtype.val).filter fun f => H.src f = x) = ∅ := by
            ext f; simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
            rintro ⟨f', _, rfl⟩ heq; exact f'.2.2 (heq.symm ▸ hx')
          have h2 : ((A2.image Subtype.val).filter fun f => H.dst f = x) = ∅ := by
            ext f; simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
            rintro ⟨f', _, rfl⟩ heq
            exact f'.2.2 (mreach_trans (heq.symm ▸ hx') (mreach_symm (mreach_edge f'.2.1)))
          rw [h1, h2]; simp
      have hdisj_img : ∀ (A1 : Finset E1) (A2 : Finset E2),
          Disjoint (A1.image Subtype.val) (A2.image Subtype.val) := by
        intro A1 A2
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        rcases Finset.mem_image.mp hf1 with ⟨f1, _, rfl⟩
        rcases Finset.mem_image.mp hf2 with ⟨f2, _, heq⟩
        exact f2.2.2 (heq ▸ f1.2.2)
      -- Case split on parity of W1.card
      by_cases hW1 : Even W1.card
      · have hW2 : Even W2.card := by
          rcases hW with ⟨k, hk⟩; rcases hW1 with ⟨k1, hk1⟩
          exact ⟨k - k1, by omega⟩
        obtain ⟨A1, _, hA1⟩ := ih _ hE1_lt H1 Finset.univ rfl hH1_for hH1_conn W1 hW1
        obtain ⟨A2, _, hA2⟩ := ih _ hE2_lt H2 Finset.univ rfl hH2_for hH2_conn W2 hW2
        refine ⟨A1.image Subtype.val ∪ A2.image Subtype.val, ?_, ?_⟩
        · apply Finset.union_subset
          · intro f hf; rcases Finset.mem_image.mp hf with ⟨f', _, rfl⟩
            exact Finset.mem_of_mem_erase f'.2.1
          · intro f hf; rcases Finset.mem_image.mp hf with ⟨f', _, rfl⟩
            exact Finset.mem_of_mem_erase f'.2.1
        · intro x
          rw [mdeg_disjoint_union H (hdisj_img A1 A2), hmdeg1, hmdeg2]
          by_cases hx : P1 x
          · simp only [hx, not_true_eq_false, dite_true, dite_false, add_zero]
            simpa [W1] using hA1 ⟨x, hx⟩
          · simp only [hx, not_false_eq_true, dite_false, dite_true, zero_add]
            simpa [W2] using hA2 ⟨x, hx⟩
      · -- Flip src e in W1 and dst e in W2, and include e in A
        let W1' : Finset V1 := symmDiff W1 {⟨H.src e, hsrc1⟩}
        let W2' : Finset V2 := symmDiff W2 {⟨H.dst e, hdst2⟩}
        have hW1' : Even W1'.card := by
          have hodd : Odd W1.card := Nat.not_even_iff_odd.mp hW1
          by_cases hm : (⟨H.src e, hsrc1⟩ : V1) ∈ W1
          · have : W1' = W1.erase ⟨H.src e, hsrc1⟩ := by
              ext z; by_cases hz : z = ⟨H.src e, hsrc1⟩
              · subst hz; simp [W1', Finset.mem_symmDiff, hm]
              · simp [W1', Finset.mem_symmDiff, Finset.mem_erase, hz]
            rw [this, Finset.card_erase_of_mem hm]
            rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
          · have : W1' = insert ⟨H.src e, hsrc1⟩ W1 := by
              ext z; by_cases hz : z = ⟨H.src e, hsrc1⟩
              · subst hz; simp [W1', Finset.mem_symmDiff, hm]
              · simp [W1', Finset.mem_symmDiff, hz]
            rw [this, Finset.card_insert_of_notMem hm]
            rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
        have hW2' : Even W2'.card := by
          have hodd2 : Odd W2.card := by
            have hodd1 : Odd W1.card := Nat.not_even_iff_odd.mp hW1
            rcases hW with ⟨k, hk⟩; rcases hodd1 with ⟨k1, hk1⟩
            exact ⟨k - k1 - 1, by omega⟩
          by_cases hm : (⟨H.dst e, hdst2⟩ : V2) ∈ W2
          · have : W2' = W2.erase ⟨H.dst e, hdst2⟩ := by
              ext z; by_cases hz : z = ⟨H.dst e, hdst2⟩
              · subst hz; simp [W2', Finset.mem_symmDiff, hm]
              · simp [W2', Finset.mem_symmDiff, Finset.mem_erase, hz]
            rw [this, Finset.card_erase_of_mem hm]
            rcases hodd2 with ⟨k, hk⟩; exact ⟨k, by omega⟩
          · have : W2' = insert ⟨H.dst e, hdst2⟩ W2 := by
              ext z; by_cases hz : z = ⟨H.dst e, hdst2⟩
              · subst hz; simp [W2', Finset.mem_symmDiff, hm]
              · simp [W2', Finset.mem_symmDiff, hz]
            rw [this, Finset.card_insert_of_notMem hm]
            rcases hodd2 with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
        obtain ⟨A1, _, hA1⟩ := ih _ hE1_lt H1 Finset.univ rfl hH1_for hH1_conn W1' hW1'
        obtain ⟨A2, _, hA2⟩ := ih _ hE2_lt H2 Finset.univ rfl hH2_for hH2_conn W2' hW2'
        let B := A1.image Subtype.val ∪ A2.image Subtype.val
        have heB : e ∉ B := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨f', _, heq⟩
            exact (Finset.mem_erase.mp f'.2.1).1 heq
          · rcases Finset.mem_image.mp h2 with ⟨f', _, heq⟩
            exact (Finset.mem_erase.mp f'.2.1).1 heq
        refine ⟨insert e B, ?_, ?_⟩
        · refine Finset.insert_subset heT (Finset.union_subset ?_ ?_)
          · intro f hf; rcases Finset.mem_image.mp hf with ⟨f', _, rfl⟩
            exact Finset.mem_of_mem_erase f'.2.1
          · intro f hf; rcases Finset.mem_image.mp hf with ⟨f', _, rfl⟩
            exact Finset.mem_of_mem_erase f'.2.1
        · intro x
          rw [mdeg_insert H heB, mdeg_disjoint_union H (hdisj_img A1 A2), hmdeg1, hmdeg2]
          by_cases hx : P1 x
          · have hxd : H.dst e ≠ x := fun h => hdst2 (h ▸ hx)
            simp only [hx, not_true_eq_false, dite_true, dite_false, add_zero, hxd, ite_false]
            have h1 := hA1 ⟨x, hx⟩
            by_cases hxs : H.src e = x
            · simp only [hxs, ite_true]
              have hmem_sym : (⟨x, hx⟩ : V1) ∈ W1' ↔ x ∉ W := by
                simp only [W1', W1, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.mem_singleton, Subtype.ext_iff, hxs, not_true_eq_false,
                  and_false, or_false]
                tauto
              rw [Nat.odd_add_one, h1, hmem_sym, not_not]
            · simp only [hxs, ite_false, add_zero]
              have hmem_sym : (⟨x, hx⟩ : V1) ∈ W1' ↔ x ∈ W := by
                simp only [W1', W1, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.mem_singleton, Subtype.ext_iff, Ne.symm hxs,
                  not_false_eq_true, and_true, false_and, or_false]
              rw [h1, hmem_sym]
          · have hxs : H.src e ≠ x := fun h => hx (h ▸ hsrc1)
            simp only [hx, not_false_eq_true, dite_false, dite_true, zero_add, hxs, ite_false, add_zero]
            have h2 := hA2 ⟨x, hx⟩
            by_cases hxd : H.dst e = x
            · simp only [hxd, ite_true]
              have hmem_sym : (⟨x, hx⟩ : V2) ∈ W2' ↔ x ∉ W := by
                simp only [W2', W2, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.mem_singleton, Subtype.ext_iff, hxd, not_true_eq_false,
                  and_false, or_false]
                tauto
              rw [Nat.odd_add_one, h2, hmem_sym, not_not]
            · simp only [hxd, ite_false, add_zero]
              have hmem_sym : (⟨x, hx⟩ : V2) ∈ W2' ↔ x ∈ W := by
                simp only [W2', W2, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.mem_singleton, Subtype.ext_iff, Ne.symm hxd,
                  not_false_eq_true, and_true, false_and, or_false]
              rw [h2, hmem_sym]

/-- Transforming a covering triple of even subgraphs to match a target nonzero bit-vector on one edge. -/
private lemma eight_flow_align {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : MGraph V E) (C : Fin 3 → Finset E)
    (heven : ∀ i x, Even (mdeg H (C i) x))
    (hcov : ∀ e : E, ∃ i, e ∈ C i)
    (e₀ : E) (target : Fin 3 → Prop) (htarget : ∃ i, target i) :
    ∃ C' : Fin 3 → Finset E,
      (∀ i x, Even (mdeg H (C' i) x)) ∧
      (∀ e : E, ∃ i, e ∈ C' i) ∧
      (∀ i, e₀ ∈ C' i ↔ target i) := by
  obtain ⟨k₀, hk₀⟩ := hcov e₀
  obtain ⟨j₀, hj₀⟩ := htarget
  -- Step 1: swap coordinates k₀ and j₀
  let σ : Equiv.Perm (Fin 3) := Equiv.swap k₀ j₀
  let C1 : Fin 3 → Finset E := fun i => C (σ i)
  have h1_even : ∀ i x, Even (mdeg H (C1 i) x) := fun i x => heven (σ i) x
  have h1_cov : ∀ e : E, ∃ i, e ∈ C1 i := fun e => by
    obtain ⟨i, hi⟩ := hcov e
    exact ⟨σ.symm i, by simpa [C1] using hi⟩
  have h1_j0 : e₀ ∈ C1 j₀ := by
    change e₀ ∈ C (Equiv.swap k₀ j₀ j₀)
    simpa [Equiv.swap_apply_right] using hk₀
  -- Step 2: XOR C1 j₀ into any coordinate i ≠ j₀ where membership on e₀ disagrees with target i
  let C' : Fin 3 → Finset E := fun i =>
    if i = j₀ then C1 j₀
    else if (e₀ ∈ C1 i ↔ target i) then C1 i
    else symmDiff (C1 i) (C1 j₀)
  refine ⟨C', ?_, ?_, ?_⟩
  · intro i x
    dsimp only [C']
    split_ifs
    · exact h1_even j₀ x
    · exact h1_even i x
    · exact even_mdeg_symmDiff H (h1_even i x) (h1_even j₀ x)
  · intro e
    by_cases he : e ∈ C1 j₀
    · exact ⟨j₀, by simp [C', he]⟩
    · obtain ⟨i, hi⟩ := h1_cov e
      have hij : i ≠ j₀ := fun h => he (h ▸ hi)
      refine ⟨i, ?_⟩
      dsimp only [C']
      rw [if_neg hij]
      split_ifs
      · exact hi
      · exact Finset.mem_symmDiff.mpr (Or.inl ⟨hi, he⟩)
  · intro i
    dsimp only [C']
    split_ifs with h1 h2
    · subst h1; exact ⟨fun _ => hj₀, fun _ => h1_j0⟩
    · exact h2
    · simp only [Finset.mem_symmDiff, h1_j0, not_true_eq_false, and_false, false_or, and_true]
      tauto

-- Jaeger's 8-Flow Theorem: every 2-edge-connected finite multigraph has 3 even subgraphs
-- covering every edge.
set_option maxHeartbeats 800000 in
private theorem jaeger_eight_flow {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (H : MGraph V E) (h2ec : IsTwoEdgeConn H) :
    ∃ C : Fin 3 → Finset E,
      (∀ i x, Even (mdeg H (C i) x)) ∧
      (∀ e : E, ∃ i, e ∈ C i) := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V E with
  | _ n ih =>
    by_cases hV1 : n ≤ 1
    · -- At most 1 vertex: every edge is a loop, so univ is even
      refine ⟨fun i => if i = 0 then Finset.univ else ∅, ?_, ?_⟩
      · intro i x
        dsimp only
        split_ifs
        · simp only [mdeg]
          have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (hn ▸ hV1)
          have heq : (Finset.univ.filter fun e : E => H.src e = x) =
                     (Finset.univ.filter fun e : E => H.dst e = x) := by
            ext e; simp [Subsingleton.elim (H.src e) x, Subsingleton.elim (H.dst e) x]
          rw [heq]; exact ⟨_, rfl⟩
        · simp [mdeg_empty]
      · intro e; exact ⟨0, by simp⟩
    · have hV2 : 2 ≤ Fintype.card V := by omega
      haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      by_cases h3ec : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 3 ≤ cutSize H S
      · -- 3-edge-connected case: apply Tutte-Nash-Williams (k = 3) to 2H
        let H2 : MGraph V (E × Fin 2) := ⟨fun p => H.src p.1, fun p => H.dst p.1⟩
        have hcut2 : ∀ P : Setoid V,
            3 * (Fintype.card (Quotient P) - 1) ≤
            (Finset.univ.filter fun p : E × Fin 2 => ¬ P.r (H2.src p) (H2.dst p)).card := by
          intro P
          by_cases hq1 : Fintype.card (Quotient P) ≤ 1
          · have : Fintype.card (Quotient P) - 1 = 0 := by omega
            rw [this, mul_zero]; exact Nat.zero_le _
          · -- Every equivalence class B has cutSize H B ≥ 3
            let block : Quotient P → Finset V := fun q => Finset.univ.filter fun v => Quotient.mk P v = q
            have hblock_cut : ∀ q : Quotient P, 3 ≤ cutSize H (block q) := by
              intro q
              apply h3ec (block q)
              · induction q using Quotient.inductionOn with | _ x =>
                exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
              · intro huniv
                have hsub : Subsingleton (Quotient P) := ⟨fun q1 q2 => by
                  induction q1 using Quotient.inductionOn with | _ x1 =>
                  induction q2 using Quotient.inductionOn with | _ x2 =>
                  have hx1 : Quotient.mk P x1 = q := by
                    have := Finset.mem_univ x1; rw [← huniv, Finset.mem_filter] at this; exact this.2
                  have hx2 : Quotient.mk P x2 = q := by
                    have := Finset.mem_univ x2; rw [← huniv, Finset.mem_filter] at this; exact this.2
                  exact hx1.trans hx2.symm⟩
                have := Fintype.card_le_one_iff_subsingleton.mpr hsub
                omega
            -- Double count cross edges across blocks in H
            let crossH := Finset.univ.filter fun e : E => ¬ P.r (H.src e) (H.dst e)
            have hdouble : ∑ q : Quotient P, cutSize H (block q) = 2 * crossH.card := by
              have hterm : ∀ q : Quotient P,
                  cutSize H (block q) =
                  (crossH.filter fun e => Quotient.mk P (H.src e) = q).card +
                  (crossH.filter fun e => Quotient.mk P (H.dst e) = q).card := by
                intro q
                unfold cutSize
                have hd : Disjoint
                    (crossH.filter fun e => Quotient.mk P (H.src e) = q)
                    (crossH.filter fun e => Quotient.mk P (H.dst e) = q) := by
                  rw [Finset.disjoint_left]
                  intro e h1 h2
                  have hnr := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
                  have hs := (Finset.mem_filter.mp h1).2
                  have hd' := (Finset.mem_filter.mp h2).2
                  exact hnr (Quotient.exact (hs.trans hd'.symm))
                rw [← Finset.card_union_of_disjoint hd]
                congr 1; ext e
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                  block, crossH]
                constructor
                · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                  · left; exact ⟨fun hr => h2 (h1 ▸ Quotient.sound (P.symm hr)), h1⟩
                  · right; exact ⟨fun hr => h1 (h2 ▸ Quotient.sound hr), h2⟩
                · rintro (⟨hnr, h1⟩ | ⟨hnr, h2⟩)
                  · left; exact ⟨h1, fun h2 => hnr (Quotient.exact (h1.trans h2.symm))⟩
                  · right; exact ⟨fun h1 => hnr (Quotient.exact (h1.trans h2.symm)), h2⟩
              simp_rw [hterm, Finset.sum_add_distrib]
              have h1 : ∑ q : Quotient P, (crossH.filter fun e => Quotient.mk P (H.src e) = q).card = crossH.card := by
                rw [← Finset.card_biUnion (by
                  intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
                  intro e ha hb; exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))]
                congr 1; ext e; simp
              have h2 : ∑ q : Quotient P, (crossH.filter fun e => Quotient.mk P (H.dst e) = q).card = crossH.card := by
                rw [← Finset.card_biUnion (by
                  intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
                  intro e ha hb; exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))]
                congr 1; ext e; simp
              rw [h1, h2]; omega
            have hcross2 : (Finset.univ.filter fun p : E × Fin 2 => ¬ P.r (H2.src p) (H2.dst p)).card =
                2 * crossH.card := by
              have heq : (Finset.univ.filter fun p : E × Fin 2 => ¬ P.r (H2.src p) (H2.dst p)) =
                  crossH ×ˢ (Finset.univ : Finset (Fin 2)) := by
                ext ⟨e, b⟩; simp [H2, crossH]
              rw [heq, Finset.card_product, Finset.card_fin]; omega
            have hsum_ge : 3 * Fintype.card (Quotient P) ≤ ∑ q : Quotient P, cutSize H (block q) := by
              calc 3 * Fintype.card (Quotient P)
                  = ∑ _q : Quotient P, 3 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
                _ ≤ ∑ q : Quotient P, cutSize H (block q) := Finset.sum_le_sum (fun q _ => hblock_cut q)
            omega
        obtain ⟨T, hT_for, hT_conn, hT_disj⟩ := tutte_nash_williams H2 3 hcut2
        -- Project each T i to E
        let Tp : Fin 3 → Finset E := fun i => (T i).image Prod.fst
        have hTp_inj : ∀ i, ∀ p ∈ T i, ∀ q ∈ T i, p.1 = q.1 → p = q := by
          intro i p hp q hq hfst
          by_contra hne
          apply hT_for i p hp
          refine Relation.ReflTransGen.single ⟨q, Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩, Or.inl ?_⟩
          simp [H2, hfst]
        have hTp_reach : ∀ (S : Finset (E × Fin 2)) x y,
            MReach H2 S x y ↔ MReach H (S.image Prod.fst) x y := by
          intro S x y
          constructor
          · intro h
            induction h with
            | refl => exact mreach_refl H _ _
            | tail _ hstep ih =>
              rcases hstep with ⟨p, hp, hxy⟩
              exact mreach_trans ih (Relation.ReflTransGen.single ⟨p.1, Finset.mem_image_of_mem _ hp, hxy⟩)
          · intro h
            induction h with
            | refl => exact mreach_refl H2 _ _
            | tail _ hstep ih =>
              rcases hstep with ⟨e, he, hxy⟩
              rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
              exact mreach_trans ih (Relation.ReflTransGen.single ⟨p, hp, hxy⟩)
        have hTp_for : ∀ i, IsForest H (Tp i) := by
          intro i e he hr
          rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
          apply hT_for i p hp
          have hsub : (Tp i).erase p.1 ⊆ ((T i).erase p).image Prod.fst := by
            intro g hg
            rcases Finset.mem_erase.mp hg with ⟨hne, hgin⟩
            rcases Finset.mem_image.mp hgin with ⟨q, hq, rfl⟩
            exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨fun h => hne (congrArg Prod.fst h), hq⟩)
          exact (hTp_reach ((T i).erase p) _ _).mpr (mreach_mono hsub hr)
        have hTp_conn : ∀ i, numComp H (Tp i) = 1 := by
          intro i
          rw [← hT_conn i]
          have heq : mreachSetoid H (Tp i) = mreachSetoid H2 (T i) := by
            ext x y; exact (hTp_reach (T i) x y).symm
          unfold numComp; rw [heq]
        have hTp_inter : ∀ e : E, ¬ (e ∈ Tp 0 ∧ e ∈ Tp 1 ∧ e ∈ Tp 2) := by
          intro e ⟨h0, h1, h2⟩
          rcases Finset.mem_image.mp h0 with ⟨⟨e0, b0⟩, hb0, he0⟩
          rcases Finset.mem_image.mp h1 with ⟨⟨e1, b1⟩, hb1, he1⟩
          rcases Finset.mem_image.mp h2 with ⟨⟨e2, b2⟩, hb2, he2⟩
          dsimp only at he0 he1 he2
          subst he0; subst he1; subst he2
          have h01 : b0 ≠ b1 := fun h => Finset.disjoint_left.mp (hT_disj 0 1 (by decide)) hb0 (h ▸ hb1)
          have h02 : b0 ≠ b2 := fun h => Finset.disjoint_left.mp (hT_disj 0 2 (by decide)) hb0 (h ▸ hb2)
          have h12 : b1 ≠ b2 := fun h => Finset.disjoint_left.mp (hT_disj 1 2 (by decide)) hb1 (h ▸ hb2)
          fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> contradiction
        -- Repair parity of D i = univ \ Tp i using A i ⊆ Tp i
        have hex_C : ∀ i : Fin 3, ∃ C_i : Finset E,
            (Finset.univ \ Tp i) ⊆ C_i ∧ ∀ x : V, Even (mdeg H C_i x) := by
          intro i
          let D := Finset.univ \ Tp i
          let W := Finset.univ.filter fun x : V => Odd (mdeg H D x)
          obtain ⟨A, hAT, hA⟩ := tree_parity_repair H (Tp i) (hTp_for i) (hTp_conn i) W
            (even_card_odd_mdeg H D)
          have hdisj : Disjoint D A := Finset.disjoint_of_subset_right hAT Finset.sdiff_disjoint
          refine ⟨D ∪ A, Finset.subset_union_left, fun x => ?_⟩
          rw [mdeg_disjoint_union H hdisj]
          have hx := hA x
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          by_cases ho : Odd (mdeg H D x)
          · exact Odd.add_odd ho (hx.mpr ho)
          · exact Even.add (Nat.not_odd_iff_even.mp ho)
              (Nat.not_odd_iff_even.mp (fun h => ho (hx.mp h)))
        refine ⟨fun i => Classical.choose (hex_C i),
          fun i => (Classical.choose_spec (hex_C i)).2, ?_⟩
        intro e
        by_contra hall
        push_neg at hall
        apply hTp_inter e
        refine ⟨?_, ?_, ?_⟩
        · by_contra h; exact hall 0 ((Classical.choose_spec (hex_C 0)).1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
        · by_contra h; exact hall 1 ((Classical.choose_spec (hex_C 1)).1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
        · by_contra h; exact hall 2 ((Classical.choose_spec (hex_C 2)).1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩))
      · -- Not 3-edge-connected: there is a 2-edge-cut S
        push_neg at h3ec
        obtain ⟨S, hSne, hSuniv, hlt3⟩ := h3ec
        have hge2 : 2 ≤ cutSize H S := h2ec S hSne hSuniv
        have hcut2 : cutSize H S = 2 := by omega
        let cutE := Finset.univ.filter fun e : E =>
          (H.src e ∈ S ∧ H.dst e ∉ S) ∨ (H.src e ∉ S ∧ H.dst e ∈ S)
        have hcut2' : cutE.card = 2 := hcut2
        obtain ⟨e₁, e₂, he12, hcutEq⟩ := Finset.card_eq_two.mp hcut2'
        have he1_cut : e₁ ∈ cutE := by rw [hcutEq]; simp
        have he2_cut : e₂ ∈ cutE := by rw [hcutEq]; simp
        -- Orient endpoints: a1, a2 ∈ S and b1, b2 ∉ S
        let a1 : {v : V // v ∈ S} :=
          if h : H.src e₁ ∈ S then ⟨H.src e₁, h⟩
          else ⟨H.dst e₁, ((Finset.mem_filter.mp he1_cut).2.resolve_left (fun hc => h hc.1)).2⟩
        let b1 : {v : V // v ∉ S} :=
          if h : H.src e₁ ∉ S then ⟨H.src e₁, h⟩
          else ⟨H.dst e₁, ((Finset.mem_filter.mp he1_cut).2.resolve_right (fun hc => h hc.1)).2⟩
        let a2 : {v : V // v ∈ S} :=
          if h : H.src e₂ ∈ S then ⟨H.src e₂, h⟩
          else ⟨H.dst e₂, ((Finset.mem_filter.mp he2_cut).2.resolve_left (fun hc => h hc.1)).2⟩
        let b2 : {v : V // v ∉ S} :=
          if h : H.src e₂ ∉ S then ⟨H.src e₂, h⟩
          else ⟨H.dst e₂, ((Finset.mem_filter.mp he2_cut).2.resolve_right (fun hc => h hc.1)).2⟩
        have he1_ends : (H.src e₁ = a1.1 ∧ H.dst e₁ = b1.1) ∨ (H.src e₁ = b1.1 ∧ H.dst e₁ = a1.1) := by
          rcases (Finset.mem_filter.mp he1_cut).2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · left; simp [a1, b1, hs]
          · right; simp [a1, b1, hs]
        have he2_ends : (H.src e₂ = a2.1 ∧ H.dst e₂ = b2.1) ∨ (H.src e₂ = b2.1 ∧ H.dst e₂ = a2.1) := by
          rcases (Finset.mem_filter.mp he2_cut).2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · left; simp [a2, b2, hs]
          · right; simp [a2, b2, hs]
        -- Build H1 on S and H2 on Sᶜ
        let V1 := {v : V // v ∈ S}
        let V2 := {v : V // v ∉ S}
        let E1 := {e : E // H.src e ∈ S ∧ H.dst e ∈ S} ⊕ Unit
        let E2 := {e : E // H.src e ∉ S ∧ H.dst e ∉ S} ⊕ Unit
        let H1 : MGraph V1 E1 :=
          ⟨fun e => Sum.elim (fun e' => ⟨H.src e'.1, e'.2.1⟩) (fun _ => a1) e,
           fun e => Sum.elim (fun e' => ⟨H.dst e'.1, e'.2.2⟩) (fun _ => a2) e⟩
        let H2 : MGraph V2 E2 :=
          ⟨fun e => Sum.elim (fun e' => ⟨H.src e'.1, e'.2.1⟩) (fun _ => b1) e,
           fun e => Sum.elim (fun e' => ⟨H.dst e'.1, e'.2.2⟩) (fun _ => b2) e⟩
        -- Both H1 and H2 have strictly fewer vertices
        have hS_lt : Fintype.card V1 < n := by
          rw [Fintype.card_coe, ← hn]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSuniv⟩)
        have hSc_lt : Fintype.card V2 < n := by
          have h1 : Fintype.card V2 = (Finset.univ \ S).card := by
            rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight (by simp))
          rw [h1, ← hn]
          have : (Finset.univ \ S).card + S.card = (Finset.univ : Finset V).card :=
            Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
          have hpos : 0 < S.card := Finset.card_pos.mpr hSne
          rw [Finset.card_univ] at this
          omega
        -- Verify H1 is 2-edge-connected
        have hH1_2ec : IsTwoEdgeConn H1 := by
          intro X hXne hXuniv
          let X' : Finset V := X.image Subtype.val
          have hX'sub : X' ⊆ S := by
            intro v hv; rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
          have hX'ne : X'.Nonempty := hXne.image Subtype.val
          have hX'univ : X' ≠ Finset.univ := fun h =>
            hSuniv (Finset.eq_univ_iff_forall.mpr fun z => hX'sub (h ▸ Finset.mem_univ z))
          have hcutX' : 2 ≤ cutSize H X' := h2ec X' hX'ne hX'univ
          -- Every edge in H crossing X' either stays in S (gives edge in H1) or is e1/e2
          let crossH := Finset.univ.filter fun e : E =>
            (H.src e ∈ X' ∧ H.dst e ∉ X') ∨ (H.src e ∉ X' ∧ H.dst e ∈ X')
          let crossH1 := Finset.univ.filter fun e : E1 =>
            (H1.src e ∈ X ∧ H1.dst e ∉ X) ∨ (H1.src e ∉ X ∧ H1.dst e ∈ X)
          have hmemX' : ∀ v : V1, v.1 ∈ X' ↔ v ∈ X := by
            intro v; simp [X', Subtype.val_injective.eq_iff]
          -- Internal crossing edges inject into crossH1
          let inner := crossH.filter fun e => H.src e ∈ S ∧ H.dst e ∈ S
          have hinner_le : inner.card ≤ (crossH1.filter fun e => e.isLeft).card := by
            refine Finset.card_le_card_of_injOn
              (fun e => if h : H.src e ∈ S ∧ H.dst e ∈ S then Sum.inl ⟨e, h⟩ else Sum.inr ())
              (fun e he => ?_) (fun e₁ he₁ e₂ he₂ h => ?_)
            · have he_in := (Finset.mem_filter.mp he).2
              have he_cr := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
              dsimp only
              rw [dif_pos he_in]
              refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
              simp only [H1, Sum.elim_inl, ← hmemX']
              exact he_cr
            · have h1 := (Finset.mem_filter.mp he₁).2
              have h2 := (Finset.mem_filter.mp he₂).2
              dsimp only at h
              rw [dif_pos h1, dif_pos h2] at h
              injection h with h'
              exact congrArg Subtype.val h'
          -- Check how many of {e1, e2} cross X'
          have houter_sub : crossH \ inner ⊆ {e₁, e₂} := by
            intro e he
            rcases Finset.mem_sdiff.mp he with ⟨hcr, hnin⟩
            have hnotS : ¬ (H.src e ∈ S ∧ H.dst e ∈ S) := fun h =>
              hnin (Finset.mem_filter.mpr ⟨hcr, h⟩)
            have hcr' := (Finset.mem_filter.mp hcr).2
            have hcut_mem : e ∈ cutE := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hcr' with ⟨hs, hd⟩ | ⟨hs, hd⟩
              · exact Or.inl ⟨hX'sub hs, fun hdS => hnotS ⟨hX'sub hs, hdS⟩⟩
              · exact Or.inr ⟨fun hsS => hnotS ⟨hsS, hX'sub hd⟩, hX'sub hd⟩
            rwa [hcutEq] at hcut_mem
          have hsum_cr : inner.card + (crossH \ inner).card = crossH.card := by
            rw [add_comm]
            exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
          by_cases hsplit : (a1 ∈ X ∧ a2 ∉ X) ∨ (a1 ∉ X ∧ a2 ∈ X)
          · -- Sum.inr () crosses X, and at most ONE of e1, e2 crosses X'
            have hright : Sum.inr () ∈ crossH1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsplit⟩
            have hout_le1 : (crossH \ inner).card ≤ 1 := by
              rcases hsplit with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
              · have he2_not : e₂ ∉ crossH \ inner := by
                  intro h; have hcr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
                  rcases he2_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                  · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact ha2 ((hmemX' a2).mp (hs ▸ h1))
                    · exact b2.2 (hX'sub (hd ▸ h2))
                  · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact b2.2 (hX'sub (hs ▸ h1))
                    · exact ha2 ((hmemX' a2).mp (hd ▸ h2))
                have hsub1 : crossH \ inner ⊆ {e₁} := by
                  intro e he
                  rcases Finset.mem_insert.mp (houter_sub he) with rfl | h2
                  · exact Finset.mem_singleton_self _
                  · exact absurd (Finset.mem_singleton.mp h2 ▸ he) he2_not
                exact (Finset.card_le_card hsub1).trans (by simp)
              · have he1_not : e₁ ∉ crossH \ inner := by
                  intro h; have hcr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
                  rcases he1_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                  · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact ha1 ((hmemX' a1).mp (hs ▸ h1))
                    · exact b1.2 (hX'sub (hd ▸ h2))
                  · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact b1.2 (hX'sub (hs ▸ h1))
                    · exact ha1 ((hmemX' a1).mp (hd ▸ h2))
                have hsub1 : crossH \ inner ⊆ {e₂} := by
                  intro e he
                  rcases Finset.mem_insert.mp (houter_sub he) with rfl | h2
                  · exact absurd he he1_not
                  · exact h2
                exact (Finset.card_le_card hsub1).trans (by simp)
            have hcr1_ge : (crossH1.filter fun e => e.isLeft).card + 1 ≤ crossH1.card := by
              have hnotL : Sum.inr () ∉ crossH1.filter fun e => e.isLeft := by simp
              have hsub : insert (Sum.inr ()) (crossH1.filter fun e => e.isLeft) ⊆ crossH1 :=
                Finset.insert_subset hright (Finset.filter_subset _ _)
              have := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem hnotL] at this
              exact this
            change 2 ≤ crossH1.card
            change 2 ≤ crossH.card at hcutX'
            omega
          · -- a1, a2 on the same side of X:
            by_cases ha1 : a1 ∈ X
            · -- Both a1, a2 ∈ X: use complement Y = S \ X' instead!
              have ha2 : a2 ∈ X := by tauto
              let Y' : Finset V := S \ X'
              have hY'ne : Y'.Nonempty := by
                have hne : (Finset.univ \ X).Nonempty := by
                  rw [Finset.nonempty_iff_ne_empty]
                  intro he; apply hXuniv; ext v
                  have : v ∉ Finset.univ \ X := by rw [he]; simp
                  simpa using this
                rcases hne with ⟨y, hy⟩
                refine ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, ?_⟩⟩
                rw [hmemX']; exact (Finset.mem_sdiff.mp hy).2
              have hY'univ : Y' ≠ Finset.univ := fun h =>
                hSuniv (Finset.eq_univ_iff_forall.mpr fun z => Finset.sdiff_subset (h ▸ Finset.mem_univ z))
              have hcutY' : 2 ≤ cutSize H Y' := h2ec Y' hY'ne hY'univ
              -- Every edge crossing Y' MUST be inside S (neither e1 nor e2 touches Y'!)
              have hY'sub : (Finset.univ.filter fun e : E =>
                  (H.src e ∈ Y' ∧ H.dst e ∉ Y') ∨ (H.src e ∉ Y' ∧ H.dst e ∈ Y')) ⊆ inner := by
                intro e he
                have hcr := (Finset.mem_filter.mp he).2
                have he_not_cut : e ∉ cutE := by
                  intro hce
                  rw [hcutEq] at hce
                  rcases Finset.mem_insert.mp hce with rfl | h2
                  · rcases he1_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                    · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                      · exact (Finset.mem_sdiff.mp h1).2 (hs ▸ (hmemX' a1).mpr ha1)
                      · exact b1.2 (hd ▸ (Finset.mem_sdiff.mp h2).1)
                    · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                      · exact b1.2 (hs ▸ (Finset.mem_sdiff.mp h1).1)
                      · exact (Finset.mem_sdiff.mp h2).2 (hd ▸ (hmemX' a1).mpr ha1)
                  · rcases Finset.mem_singleton.mp h2 with rfl
                    rcases he2_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                    · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                      · exact (Finset.mem_sdiff.mp h1).2 (hs ▸ (hmemX' a2).mpr ha2)
                      · exact b2.2 (hd ▸ (Finset.mem_sdiff.mp h2).1)
                    · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                      · exact b2.2 (hs ▸ (Finset.mem_sdiff.mp h1).1)
                      · exact (Finset.mem_sdiff.mp h2).2 (hd ▸ (hmemX' a2).mpr ha2)
                have hbothS : H.src e ∈ S ∧ H.dst e ∈ S := by
                  rcases hcr with ⟨hs, _⟩ | ⟨_, hd⟩
                  · have hsS := (Finset.mem_sdiff.mp hs).1
                    refine ⟨hsS, ?_⟩
                    by_contra hdS
                    exact he_not_cut (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hsS, hdS⟩⟩)
                  · have hdS := (Finset.mem_sdiff.mp hd).1
                    refine ⟨?_, hdS⟩
                    by_contra hsS
                    exact he_not_cut (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hsS, hdS⟩⟩)
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hbothS⟩
                rcases hcr with ⟨hs, hd⟩ | ⟨hs, hd⟩
                · exact Or.inr ⟨(Finset.mem_sdiff.mp hs).2, by
                    by_contra h; exact hd (Finset.mem_sdiff.mpr ⟨hbothS.2, h⟩)⟩
                · exact Or.inl ⟨by
                    by_contra h; exact hs (Finset.mem_sdiff.mpr ⟨hbothS.1, h⟩), (Finset.mem_sdiff.mp hd).2⟩
              have h1 := Finset.card_le_card hY'sub
              have h2 := Finset.card_le_card (Finset.filter_subset (fun e : E1 => e.isLeft) crossH1)
              unfold cutSize at hcutY'
              change 2 ≤ crossH1.card
              omega
            · -- Both a1, a2 ∉ X: neither e1 nor e2 crosses X', so crossH = inner!
              have ha2 : a2 ∉ X := by tauto
              have hsub : crossH ⊆ inner := by
                intro e he
                refine Finset.mem_filter.mpr ⟨he, ?_⟩
                by_contra hnotS
                have hce : e ∈ cutE := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  rcases (Finset.mem_filter.mp he).2 with ⟨hs, _⟩ | ⟨_, hd⟩
                  · exact Or.inl ⟨hX'sub hs, fun hdS => hnotS ⟨hX'sub hs, hdS⟩⟩
                  · exact Or.inr ⟨fun hsS => hnotS ⟨hsS, hX'sub hd⟩, hX'sub hd⟩
                rw [hcutEq] at hce
                have hcr := (Finset.mem_filter.mp he).2
                rcases Finset.mem_insert.mp hce with rfl | h2
                · rcases he1_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                  · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact ha1 ((hmemX' a1).mp (hs ▸ h1))
                    · exact b1.2 (hX'sub (hd ▸ h2))
                  · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact b1.2 (hX'sub (hs ▸ h1))
                    · exact ha1 ((hmemX' a1).mp (hd ▸ h2))
                · rcases Finset.mem_singleton.mp h2 with rfl
                  rcases he2_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                  · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact ha2 ((hmemX' a2).mp (hs ▸ h1))
                    · exact b2.2 (hX'sub (hd ▸ h2))
                  · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact b2.2 (hX'sub (hs ▸ h1))
                    · exact ha2 ((hmemX' a2).mp (hd ▸ h2))
              have h1 := Finset.card_le_card hsub
              have h2 := Finset.card_le_card (Finset.filter_subset (fun e : E1 => e.isLeft) crossH1)
              change 2 ≤ crossH1.card
              change 2 ≤ crossH.card at hcutX'
              omega
        -- Verify H2 is 2-edge-connected (exact same argument on Sᶜ)
        have hH2_2ec : IsTwoEdgeConn H2 := by
          intro X hXne hXuniv
          let X' : Finset V := X.image Subtype.val
          have hX'sub : ∀ v ∈ X', v ∉ S := by
            intro v hv; rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
          have hX'ne : X'.Nonempty := hXne.image Subtype.val
          have hX'univ : X' ≠ Finset.univ := fun h => by
            obtain ⟨s, hs⟩ := hSne
            exact hX'sub s (h ▸ Finset.mem_univ s) hs
          have hcutX' : 2 ≤ cutSize H X' := h2ec X' hX'ne hX'univ
          let crossH := Finset.univ.filter fun e : E =>
            (H.src e ∈ X' ∧ H.dst e ∉ X') ∨ (H.src e ∉ X' ∧ H.dst e ∈ X')
          let crossH2 := Finset.univ.filter fun e : E2 =>
            (H2.src e ∈ X ∧ H2.dst e ∉ X) ∨ (H2.src e ∉ X ∧ H2.dst e ∈ X)
          have hmemX' : ∀ v : V2, v.1 ∈ X' ↔ v ∈ X := by
            intro v; simp [X', Subtype.val_injective.eq_iff]
          let inner := crossH.filter fun e => H.src e ∉ S ∧ H.dst e ∉ S
          have hinner_le : inner.card ≤ (crossH2.filter fun e => e.isLeft).card := by
            refine Finset.card_le_card_of_injOn
              (fun e => if h : H.src e ∉ S ∧ H.dst e ∉ S then Sum.inl ⟨e, h⟩ else Sum.inr ())
              (fun e he => ?_) (fun e₁ he₁ e₂ he₂ h => ?_)
            · have he_in := (Finset.mem_filter.mp he).2
              have he_cr := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
              dsimp only
              rw [dif_pos he_in]
              refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
              simp only [H2, Sum.elim_inl, ← hmemX']
              exact he_cr
            · have h1 := (Finset.mem_filter.mp he₁).2
              have h2 := (Finset.mem_filter.mp he₂).2
              dsimp only at h
              rw [dif_pos h1, dif_pos h2] at h
              injection h with h'
              exact congrArg Subtype.val h'
          have houter_sub : crossH \ inner ⊆ {e₁, e₂} := by
            intro e he
            rcases Finset.mem_sdiff.mp he with ⟨hcr, hnin⟩
            have hnotS : ¬ (H.src e ∉ S ∧ H.dst e ∉ S) := fun h =>
              hnin (Finset.mem_filter.mpr ⟨hcr, h⟩)
            have hcr' := (Finset.mem_filter.mp hcr).2
            have hcut_mem : e ∈ cutE := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hcr' with ⟨hs, _⟩ | ⟨_, hd⟩
              · exact Or.inr ⟨hX'sub _ hs, by by_contra h; exact hnotS ⟨hX'sub _ hs, h⟩⟩
              · exact Or.inl ⟨by by_contra h; exact hnotS ⟨h, hX'sub _ hd⟩, hX'sub _ hd⟩
            rwa [hcutEq] at hcut_mem
          have hsum_cr : inner.card + (crossH \ inner).card = crossH.card := by
            rw [add_comm]
            exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
          by_cases hsplit : (b1 ∈ X ∧ b2 ∉ X) ∨ (b1 ∉ X ∧ b2 ∈ X)
          · have hright : Sum.inr () ∈ crossH2 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsplit⟩
            have hout_le1 : (crossH \ inner).card ≤ 1 := by
              rcases hsplit with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
              · have he2_not : e₂ ∉ crossH \ inner := by
                  intro h; have hcr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
                  rcases he2_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                  · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact hX'sub _ (hs ▸ h1) a2.2
                    · exact hb2 ((hmemX' b2).mp (hd ▸ h2))
                  · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact hb2 ((hmemX' b2).mp (hs ▸ h1))
                    · exact hX'sub _ (hd ▸ h2) a2.2
                have hsub1 : crossH \ inner ⊆ {e₁} := by
                  intro e he
                  rcases Finset.mem_insert.mp (houter_sub he) with rfl | h2
                  · exact Finset.mem_singleton_self _
                  · exact absurd (Finset.mem_singleton.mp h2 ▸ he) he2_not
                exact (Finset.card_le_card hsub1).trans (by simp)
              · have he1_not : e₁ ∉ crossH \ inner := by
                  intro h; have hcr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
                  rcases he1_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                  · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact hX'sub _ (hs ▸ h1) a1.2
                    · exact hb1 ((hmemX' b1).mp (hd ▸ h2))
                  · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact hb1 ((hmemX' b1).mp (hs ▸ h1))
                    · exact hX'sub _ (hd ▸ h2) a1.2
                have hsub1 : crossH \ inner ⊆ {e₂} := by
                  intro e he
                  rcases Finset.mem_insert.mp (houter_sub he) with rfl | h2
                  · exact absurd he he1_not
                  · exact h2
                exact (Finset.card_le_card hsub1).trans (by simp)
            have hcr2_ge : (crossH2.filter fun e => e.isLeft).card + 1 ≤ crossH2.card := by
              have hnotL : Sum.inr () ∉ crossH2.filter fun e => e.isLeft := by simp
              have hsub : insert (Sum.inr ()) (crossH2.filter fun e => e.isLeft) ⊆ crossH2 :=
                Finset.insert_subset hright (Finset.filter_subset _ _)
              have := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem hnotL] at this
              exact this
            change 2 ≤ crossH2.card
            change 2 ≤ crossH.card at hcutX'
            omega
          · by_cases hb1 : b1 ∈ X
            · have hb2 : b2 ∈ X := by tauto
              let Y' : Finset V := (Finset.univ \ S) \ X'
              have hY'ne : Y'.Nonempty := by
                have hne : (Finset.univ \ X).Nonempty := by
                  rw [Finset.nonempty_iff_ne_empty]
                  intro he; apply hXuniv; ext v
                  have : v ∉ Finset.univ \ X := by rw [he]; simp
                  simpa using this
                rcases hne with ⟨y, hy⟩
                refine ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, y.2⟩, ?_⟩⟩
                rw [hmemX']; exact (Finset.mem_sdiff.mp hy).2
              have hY'univ : Y' ≠ Finset.univ := fun h => by
                obtain ⟨s, hs⟩ := hSne
                have : s ∈ Y' := h ▸ Finset.mem_univ s
                exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp this).1).2 hs
              have hcutY' : 2 ≤ cutSize H Y' := h2ec Y' hY'ne hY'univ
              have hY'sub : (Finset.univ.filter fun e : E =>
                  (H.src e ∈ Y' ∧ H.dst e ∉ Y') ∨ (H.src e ∉ Y' ∧ H.dst e ∈ Y')) ⊆ inner := by
                intro e he
                have hcr := (Finset.mem_filter.mp he).2
                have he_not_cut : e ∉ cutE := by
                  intro hce
                  rw [hcutEq] at hce
                  rcases Finset.mem_insert.mp hce with rfl | h2
                  · rcases he1_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                    · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).2 (hs ▸ a1.2)
                      · exact (Finset.mem_sdiff.mp h2).2 (hd ▸ (hmemX' b1).mpr hb1)
                    · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                      · exact (Finset.mem_sdiff.mp h1).2 (hs ▸ (hmemX' b1).mpr hb1)
                      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (hd ▸ a1.2)
                  · rcases Finset.mem_singleton.mp h2 with rfl
                    rcases he2_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                    · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).2 (hs ▸ a2.2)
                      · exact (Finset.mem_sdiff.mp h2).2 (hd ▸ (hmemX' b2).mpr hb2)
                    · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                      · exact (Finset.mem_sdiff.mp h1).2 (hs ▸ (hmemX' b2).mpr hb2)
                      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (hd ▸ a2.2)
                have hbothSc : H.src e ∉ S ∧ H.dst e ∉ S := by
                  rcases hcr with ⟨hs, _⟩ | ⟨_, hd⟩
                  · have hsSc := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hs).1).2
                    refine ⟨hsSc, ?_⟩
                    intro hdS
                    exact he_not_cut (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hsSc, hdS⟩⟩)
                  · have hdSc := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).2
                    refine ⟨?_, hdSc⟩
                    intro hsS
                    exact he_not_cut (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hsS, hdSc⟩⟩)
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hbothSc⟩
                rcases hcr with ⟨hs, hd⟩ | ⟨hs, hd⟩
                · exact Or.inr ⟨(Finset.mem_sdiff.mp hs).2, by
                    by_contra h
                    exact hd (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbothSc.2⟩, h⟩)⟩
                · exact Or.inl ⟨by
                    by_contra h
                    exact hs (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbothSc.1⟩, h⟩),
                    (Finset.mem_sdiff.mp hd).2⟩
              have h1 := Finset.card_le_card hY'sub
              have h2 := Finset.card_le_card (Finset.filter_subset (fun e : E2 => e.isLeft) crossH2)
              unfold cutSize at hcutY'
              change 2 ≤ crossH2.card
              omega
            · have hb2 : b2 ∉ X := by tauto
              have hsub : crossH ⊆ inner := by
                intro e he
                refine Finset.mem_filter.mpr ⟨he, ?_⟩
                by_contra hnotS
                have hce : e ∈ cutE := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  rcases (Finset.mem_filter.mp he).2 with ⟨hs, _⟩ | ⟨_, hd⟩
                  · exact Or.inr ⟨hX'sub _ hs, by by_contra h; exact hnotS ⟨hX'sub _ hs, h⟩⟩
                  · exact Or.inl ⟨by by_contra h; exact hnotS ⟨h, hX'sub _ hd⟩, hX'sub _ hd⟩
                rw [hcutEq] at hce
                have hcr := (Finset.mem_filter.mp he).2
                rcases Finset.mem_insert.mp hce with rfl | h2
                · rcases he1_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                  · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact hX'sub _ (hs ▸ h1) a1.2
                    · exact hb1 ((hmemX' b1).mp (hd ▸ h2))
                  · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact hb1 ((hmemX' b1).mp (hs ▸ h1))
                    · exact hX'sub _ (hd ▸ h2) a1.2
                · rcases Finset.mem_singleton.mp h2 with rfl
                  rcases he2_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                  · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact hX'sub _ (hs ▸ h1) a2.2
                    · exact hb2 ((hmemX' b2).mp (hd ▸ h2))
                  · rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact hb2 ((hmemX' b2).mp (hs ▸ h1))
                    · exact hX'sub _ (hd ▸ h2) a2.2
              have h1 := Finset.card_le_card hsub
              have h2 := Finset.card_le_card (Finset.filter_subset (fun e : E2 => e.isLeft) crossH2)
              change 2 ≤ crossH2.card
              change 2 ≤ crossH.card at hcutX'
              omega
        -- Apply IH to H1 and H2
        obtain ⟨C1, hC1_even, hC1_cov⟩ := ih _ hS_lt H1 hH1_2ec rfl
        obtain ⟨C2_raw, hC2_even_raw, hC2_cov_raw⟩ := ih _ hSc_lt H2 hH2_2ec rfl
        -- Align C2_raw on Sum.inr () to match C1 on Sum.inr ()
        obtain ⟨C2, hC2_even, hC2_cov, hC2_align⟩ :=
          eight_flow_align H2 C2_raw hC2_even_raw hC2_cov_raw (Sum.inr ())
            (fun i => Sum.inr () ∈ C1 i) (hC1_cov (Sum.inr ()))
        -- Glue C1 and C2 into C on H
        let C : Fin 3 → Finset E := fun i =>
          Finset.univ.filter fun e : E =>
            if h1 : H.src e ∈ S ∧ H.dst e ∈ S then Sum.inl ⟨e, h1⟩ ∈ C1 i
            else if h2 : H.src e ∉ S ∧ H.dst e ∉ S then Sum.inl ⟨e, h2⟩ ∈ C2 i
            else Sum.inr () ∈ C1 i
        refine ⟨C, ?_, ?_⟩
        · intro i x
          by_cases hx : x ∈ S
          · -- Degree of x in C i equals degree of ⟨x, hx⟩ in C1 i!
            have hdeg_eq : mdeg H (C i) x = mdeg H1 (C1 i) ⟨x, hx⟩ := by
              -- Count incidence of every edge of H at x vs every edge of H1 at ⟨x, hx⟩
              -- Split C i into edges inside S and edges in {e1, e2}
              let C_in := (C i).filter fun e => H.src e ∈ S ∧ H.dst e ∈ S
              let C_cut := (C i).filter fun e => ¬ (H.src e ∈ S ∧ H.dst e ∈ S)
              have hsplit : C i = C_in ∪ C_cut := by
                ext e; simp only [C_in, C_cut, Finset.mem_union, Finset.mem_filter]; tauto
              have hdisj : Disjoint C_in C_cut := by
                rw [Finset.disjoint_left]; intro e h1 h2
                exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
              rw [hsplit, mdeg_disjoint_union H hdisj]
              -- Also split C1 i into left edges and {Sum.inr ()}
              let C1_in := (C1 i).filter fun e => e.isLeft
              let C1_r := (C1 i).filter fun e => ¬ e.isLeft
              have hsplit1 : C1 i = C1_in ∪ C1_r := by
                ext e; simp only [C1_in, C1_r, Finset.mem_union, Finset.mem_filter]; tauto
              have hdisj1 : Disjoint C1_in C1_r := by
                rw [Finset.disjoint_left]; intro e h1 h2
                exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
              rw [hsplit1, mdeg_disjoint_union H1 hdisj1]
              congr 1
              · -- Inner edges match bijectively
                simp only [mdeg]
                congr 1
                · refine Finset.card_bij (fun e he => Sum.inl ⟨e, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩)
                    (fun e he => ?_) (fun e _ e' _ h => by injection h with h'; exact congrArg Subtype.val h')
                    (fun e he => ?_)
                  · rcases Finset.mem_filter.mp he with ⟨hCin, hsrc⟩
                    rcases Finset.mem_filter.mp hCin with ⟨hCi, hS⟩
                    have hmem := (Finset.mem_filter.mp hCi).2
                    rw [dif_pos hS] at hmem
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem, rfl⟩, Subtype.ext hsrc⟩
                  · rcases Finset.mem_filter.mp he with ⟨hC1in, hsrc⟩
                    rcases Finset.mem_filter.mp hC1in with ⟨hC1i, hisL⟩
                    cases e with
                    | inl e' =>
                      refine ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, e'.2⟩,
                        congrArg Subtype.val hsrc⟩, rfl⟩
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dif_pos e'.2]; exact hC1i⟩
                    | inr u => cases hisL
                · refine Finset.card_bij (fun e he => Sum.inl ⟨e, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩)
                    (fun e he => ?_) (fun e _ e' _ h => by injection h with h'; exact congrArg Subtype.val h')
                    (fun e he => ?_)
                  · rcases Finset.mem_filter.mp he with ⟨hCin, hdst⟩
                    rcases Finset.mem_filter.mp hCin with ⟨hCi, hS⟩
                    have hmem := (Finset.mem_filter.mp hCi).2
                    rw [dif_pos hS] at hmem
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem, rfl⟩, Subtype.ext hdst⟩
                  · rcases Finset.mem_filter.mp he with ⟨hC1in, hdst⟩
                    rcases Finset.mem_filter.mp hC1in with ⟨hC1i, hisL⟩
                    cases e with
                    | inl e' =>
                      refine ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, e'.2⟩,
                        congrArg Subtype.val hdst⟩, rfl⟩
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dif_pos e'.2]; exact hC1i⟩
                    | inr u => cases hisL
              · -- Cut edges at x ∈ S: only e1, e2 can touch x, and iff Sum.inr () ∈ C1 i
                have hCcut_at_x : ∀ e ∈ C_cut, (H.src e = x ∨ H.dst e = x) → e = e₁ ∨ e = e₂ := by
                  intro e he hxy
                  have hnotS := (Finset.mem_filter.mp he).2
                  have hce : e ∈ cutE := by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    rcases hxy with rfl | rfl
                    · exact Or.inl ⟨hx, fun hd => hnotS ⟨hx, hd⟩⟩
                    · exact Or.inr ⟨fun hs => hnotS ⟨hs, hx⟩, hx⟩
                  rw [hcutEq] at hce
                  simpa using hce
                by_cases hr : Sum.inr () ∈ C1 i
                · have hC1r : C1_r = {Sum.inr ()} := by
                    ext e; simp only [C1_r, Finset.mem_filter, Finset.mem_singleton]
                    cases e with
                    | inl _ => simp
                    | inr u => cases u; simp [hr]
                  have he1_in : e₁ ∈ C_cut := by
                    have h1 : ¬ (H.src e₁ ∈ S ∧ H.dst e₁ ∈ S) := by
                      rcases he1_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                      · intro h; exact b1.2 (hd ▸ h.2)
                      · intro h; exact b1.2 (hs ▸ h.1)
                    have h2 : ¬ (H.src e₁ ∉ S ∧ H.dst e₁ ∉ S) := by
                      rcases he1_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                      · intro h; exact h.1 (hs ▸ a1.2)
                      · intro h; exact h.2 (hd ▸ a1.2)
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      rw [dif_neg h1, dif_neg h2]; exact hr⟩, h1⟩
                  have he2_in : e₂ ∈ C_cut := by
                    have h1 : ¬ (H.src e₂ ∈ S ∧ H.dst e₂ ∈ S) := by
                      rcases he2_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                      · intro h; exact b2.2 (hd ▸ h.2)
                      · intro h; exact b2.2 (hs ▸ h.1)
                    have h2 : ¬ (H.src e₂ ∉ S ∧ H.dst e₂ ∉ S) := by
                      rcases he2_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                      · intro h; exact h.1 (hs ▸ a2.2)
                      · intro h; exact h.2 (hd ▸ a2.2)
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      rw [dif_neg h1, dif_neg h2]; exact hr⟩, h1⟩
                  have hm1 : mdeg H1 C1_r ⟨x, hx⟩ =
                      (if a1.1 = x then 1 else 0) + (if a2.1 = x then 1 else 0) := by
                    rw [hC1r]; unfold mdeg
                    have hs1 : ({Sum.inr ()} : Finset E1).filter (fun e => H1.src e = ⟨x, hx⟩) =
                        if a1.1 = x then {Sum.inr ()} else ∅ := by
                      by_cases h : a1.1 = x
                      · rw [if_pos h]; ext e; cases e with
                        | inl _ => simp
                        | inr u => cases u; simp [H1]; exact Subtype.ext h
                      · rw [if_neg h]; ext e; cases e with
                        | inl _ => simp
                        | inr u => cases u; simp [H1]; intro hc; exact h (congrArg Subtype.val hc)
                    have hd1 : ({Sum.inr ()} : Finset E1).filter (fun e => H1.dst e = ⟨x, hx⟩) =
                        if a2.1 = x then {Sum.inr ()} else ∅ := by
                      by_cases h : a2.1 = x
                      · rw [if_pos h]; ext e; cases e with
                        | inl _ => simp
                        | inr u => cases u; simp [H1]; exact Subtype.ext h
                      · rw [if_neg h]; ext e; cases e with
                        | inl _ => simp
                        | inr u => cases u; simp [H1]; intro hc; exact h (congrArg Subtype.val hc)
                    rw [hs1, hd1]
                    by_cases h1 : a1.1 = x <;> by_cases h2 : a2.1 = x <;> simp [h1, h2]
                  rw [hm1]
                  have hpair : mdeg H C_cut x = mdeg H {e₁, e₂} x := by
                    simp only [mdeg]
                    congr 1
                    · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                      constructor
                      · rintro ⟨he, hs⟩; exact ⟨hCcut_at_x e he (Or.inl hs), hs⟩
                      · rintro ⟨rfl | rfl, hs⟩; exact ⟨he1_in, hs⟩; exact ⟨he2_in, hs⟩
                    · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                      constructor
                      · rintro ⟨he, hd⟩; exact ⟨hCcut_at_x e he (Or.inr hd), hd⟩
                      · rintro ⟨rfl | rfl, hd⟩; exact ⟨he1_in, hd⟩; exact ⟨he2_in, hd⟩
                  rw [hpair, mdeg_insert H (Finset.notMem_singleton.mpr he12)]
                  have hsing : mdeg H {e₂} x =
                      (if H.src e₂ = x then 1 else 0) + (if H.dst e₂ = x then 1 else 0) := by
                    simp only [mdeg, Finset.filter_singleton]; split_ifs <;> simp
                  rw [hsing]
                  have hc1 : (if H.src e₁ = x then 1 else 0) + (if H.dst e₁ = x then 1 else 0) =
                      if a1.1 = x then 1 else 0 := by
                    rcases he1_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                    · have : H.dst e₁ ≠ x := fun h => b1.2 (hd ▸ h.symm ▸ hx)
                      simp [hs, this]
                    · have : H.src e₁ ≠ x := fun h => b1.2 (hs ▸ h.symm ▸ hx)
                      simp [hd, this]
                  have hc2 : (if H.src e₂ = x then 1 else 0) + (if H.dst e₂ = x then 1 else 0) =
                      if a2.1 = x then 1 else 0 := by
                    rcases he2_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                    · have : H.dst e₂ ≠ x := fun h => b2.2 (hd ▸ h.symm ▸ hx)
                      simp [hs, this]
                    · have : H.src e₂ ≠ x := fun h => b2.2 (hs ▸ h.symm ▸ hx)
                      simp [hd, this]
                  omega
                · -- Sum.inr () ∉ C1 i: neither e1 nor e2 is in C_cut, and C1_r = ∅
                  have hC1r : C1_r = ∅ := by
                    ext e; simp only [C1_r, Finset.mem_filter, Finset.notMem_empty, iff_false]
                    cases e with
                    | inl _ => simp
                    | inr u => cases u; simp [hr]
                  have hzero : mdeg H C_cut x = 0 := by
                    simp only [mdeg]
                    have h1 : (C_cut.filter fun e => H.src e = x) = ∅ := by
                      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                      intro he hs
                      have hci := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
                      have hnotS := (Finset.mem_filter.mp he).2
                      have hnotSc : ¬ (H.src e ∉ S ∧ H.dst e ∉ S) := fun h => h.1 (hs ▸ hx)
                      rw [dif_neg hnotS, dif_neg hnotSc] at hci
                      exact hr hci
                    have h2 : (C_cut.filter fun e => H.dst e = x) = ∅ := by
                      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                      intro he hd
                      have hci := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
                      have hnotS := (Finset.mem_filter.mp he).2
                      have hnotSc : ¬ (H.src e ∉ S ∧ H.dst e ∉ S) := fun h => h.2 (hd ▸ hx)
                      rw [dif_neg hnotS, dif_neg hnotSc] at hci
                      exact hr hci
                    rw [h1, h2]; simp
                  rw [hC1r, mdeg_empty, hzero]
            rw [hdeg_eq]
            exact hC1_even i ⟨x, hx⟩
          · -- x ∉ S: symmetric, mdeg H (C i) x = mdeg H2 (C2 i) ⟨x, hx⟩
            have hdeg_eq : mdeg H (C i) x = mdeg H2 (C2 i) ⟨x, hx⟩ := by
              let C_in := (C i).filter fun e => H.src e ∉ S ∧ H.dst e ∉ S
              let C_cut := (C i).filter fun e => ¬ (H.src e ∉ S ∧ H.dst e ∉ S)
              have hsplit : C i = C_in ∪ C_cut := by
                ext e; simp only [C_in, C_cut, Finset.mem_union, Finset.mem_filter]; tauto
              have hdisj : Disjoint C_in C_cut := by
                rw [Finset.disjoint_left]; intro e h1 h2
                exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
              rw [hsplit, mdeg_disjoint_union H hdisj]
              let C2_in := (C2 i).filter fun e => e.isLeft
              let C2_r := (C2 i).filter fun e => ¬ e.isLeft
              have hsplit2 : C2 i = C2_in ∪ C2_r := by
                ext e; simp only [C2_in, C2_r, Finset.mem_union, Finset.mem_filter]; tauto
              have hdisj2 : Disjoint C2_in C2_r := by
                rw [Finset.disjoint_left]; intro e h1 h2
                exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
              rw [hsplit2, mdeg_disjoint_union H2 hdisj2]
              congr 1
              · simp only [mdeg]
                congr 1
                · refine Finset.card_bij (fun e he => Sum.inl ⟨e, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩)
                    (fun e he => ?_) (fun e _ e' _ h => by injection h with h'; exact congrArg Subtype.val h')
                    (fun e he => ?_)
                  · rcases Finset.mem_filter.mp he with ⟨hCin, hsrc⟩
                    rcases Finset.mem_filter.mp hCin with ⟨hCi, hSc⟩
                    have hnotS : ¬ (H.src e ∈ S ∧ H.dst e ∈ S) := fun h => hSc.1 h.1
                    have hmem := (Finset.mem_filter.mp hCi).2
                    rw [dif_neg hnotS, dif_pos hSc] at hmem
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem, rfl⟩, Subtype.ext hsrc⟩
                  · rcases Finset.mem_filter.mp he with ⟨hC2in, hsrc⟩
                    rcases Finset.mem_filter.mp hC2in with ⟨hC2i, hisL⟩
                    cases e with
                    | inl e' =>
                      have hnotS : ¬ (H.src e'.1 ∈ S ∧ H.dst e'.1 ∈ S) := fun h => e'.2.1 h.1
                      refine ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, e'.2⟩,
                        congrArg Subtype.val hsrc⟩, rfl⟩
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dif_neg hnotS, dif_pos e'.2]; exact hC2i⟩
                    | inr u => cases hisL
                · refine Finset.card_bij (fun e he => Sum.inl ⟨e, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩)
                    (fun e he => ?_) (fun e _ e' _ h => by injection h with h'; exact congrArg Subtype.val h')
                    (fun e he => ?_)
                  · rcases Finset.mem_filter.mp he with ⟨hCin, hdst⟩
                    rcases Finset.mem_filter.mp hCin with ⟨hCi, hSc⟩
                    have hnotS : ¬ (H.src e ∈ S ∧ H.dst e ∈ S) := fun h => hSc.1 h.1
                    have hmem := (Finset.mem_filter.mp hCi).2
                    rw [dif_neg hnotS, dif_pos hSc] at hmem
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem, rfl⟩, Subtype.ext hdst⟩
                  · rcases Finset.mem_filter.mp he with ⟨hC2in, hdst⟩
                    rcases Finset.mem_filter.mp hC2in with ⟨hC2i, hisL⟩
                    cases e with
                    | inl e' =>
                      have hnotS : ¬ (H.src e'.1 ∈ S ∧ H.dst e'.1 ∈ S) := fun h => e'.2.1 h.1
                      refine ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, e'.2⟩,
                        congrArg Subtype.val hdst⟩, rfl⟩
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dif_neg hnotS, dif_pos e'.2]; exact hC2i⟩
                    | inr u => cases hisL
              · have hCcut_at_x : ∀ e ∈ C_cut, (H.src e = x ∨ H.dst e = x) → e = e₁ ∨ e = e₂ := by
                  intro e he hxy
                  have hnotSc := (Finset.mem_filter.mp he).2
                  have hce : e ∈ cutE := by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    rcases hxy with rfl | rfl
                    · exact Or.inr ⟨hx, by by_contra h; exact hnotSc ⟨hx, h⟩⟩
                    · exact Or.inl ⟨by by_contra h; exact hnotSc ⟨h, hx⟩, hx⟩
                  rw [hcutEq] at hce
                  simpa using hce
                by_cases hr : Sum.inr () ∈ C1 i
                · have hr2 : Sum.inr () ∈ C2 i := (hC2_align i).mpr hr
                  have hC2r : C2_r = {Sum.inr ()} := by
                    ext e; simp only [C2_r, Finset.mem_filter, Finset.mem_singleton]
                    cases e with
                    | inl _ => simp
                    | inr u => cases u; simp [hr2]
                  have he1_in : e₁ ∈ C_cut := by
                    have h1 : ¬ (H.src e₁ ∈ S ∧ H.dst e₁ ∈ S) := by
                      rcases he1_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                      · intro h; exact b1.2 (hd ▸ h.2)
                      · intro h; exact b1.2 (hs ▸ h.1)
                    have h2 : ¬ (H.src e₁ ∉ S ∧ H.dst e₁ ∉ S) := by
                      rcases he1_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                      · intro h; exact h.1 (hs ▸ a1.2)
                      · intro h; exact h.2 (hd ▸ a1.2)
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      rw [dif_neg h1, dif_neg h2]; exact hr⟩, h2⟩
                  have he2_in : e₂ ∈ C_cut := by
                    have h1 : ¬ (H.src e₂ ∈ S ∧ H.dst e₂ ∈ S) := by
                      rcases he2_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                      · intro h; exact b2.2 (hd ▸ h.2)
                      · intro h; exact b2.2 (hs ▸ h.1)
                    have h2 : ¬ (H.src e₂ ∉ S ∧ H.dst e₂ ∉ S) := by
                      rcases he2_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                      · intro h; exact h.1 (hs ▸ a2.2)
                      · intro h; exact h.2 (hd ▸ a2.2)
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      rw [dif_neg h1, dif_neg h2]; exact hr⟩, h2⟩
                  have hm2 : mdeg H2 C2_r ⟨x, hx⟩ =
                      (if b1.1 = x then 1 else 0) + (if b2.1 = x then 1 else 0) := by
                    rw [hC2r]; unfold mdeg
                    have hs2 : ({Sum.inr ()} : Finset E2).filter (fun e => H2.src e = ⟨x, hx⟩) =
                        if b1.1 = x then {Sum.inr ()} else ∅ := by
                      by_cases h : b1.1 = x
                      · rw [if_pos h]; ext e; cases e with
                        | inl _ => simp
                        | inr u => cases u; simp [H2]; exact Subtype.ext h
                      · rw [if_neg h]; ext e; cases e with
                        | inl _ => simp
                        | inr u => cases u; simp [H2]; intro hc; exact h (congrArg Subtype.val hc)
                    have hd2 : ({Sum.inr ()} : Finset E2).filter (fun e => H2.dst e = ⟨x, hx⟩) =
                        if b2.1 = x then {Sum.inr ()} else ∅ := by
                      by_cases h : b2.1 = x
                      · rw [if_pos h]; ext e; cases e with
                        | inl _ => simp
                        | inr u => cases u; simp [H2]; exact Subtype.ext h
                      · rw [if_neg h]; ext e; cases e with
                        | inl _ => simp
                        | inr u => cases u; simp [H2]; intro hc; exact h (congrArg Subtype.val hc)
                    rw [hs2, hd2]
                    by_cases h1 : b1.1 = x <;> by_cases h2 : b2.1 = x <;> simp [h1, h2]
                  rw [hm2]
                  have hpair : mdeg H C_cut x = mdeg H {e₁, e₂} x := by
                    simp only [mdeg]
                    congr 1
                    · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                      constructor
                      · rintro ⟨he, hs⟩; exact ⟨hCcut_at_x e he (Or.inl hs), hs⟩
                      · rintro ⟨rfl | rfl, hs⟩; exact ⟨he1_in, hs⟩; exact ⟨he2_in, hs⟩
                    · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                      constructor
                      · rintro ⟨he, hd⟩; exact ⟨hCcut_at_x e he (Or.inr hd), hd⟩
                      · rintro ⟨rfl | rfl, hd⟩; exact ⟨he1_in, hd⟩; exact ⟨he2_in, hd⟩
                  rw [hpair, mdeg_insert H (Finset.notMem_singleton.mpr he12)]
                  have hsing : mdeg H {e₂} x =
                      (if H.src e₂ = x then 1 else 0) + (if H.dst e₂ = x then 1 else 0) := by
                    simp only [mdeg, Finset.filter_singleton]; split_ifs <;> simp
                  rw [hsing]
                  have hc1 : (if H.src e₁ = x then 1 else 0) + (if H.dst e₁ = x then 1 else 0) =
                      if b1.1 = x then 1 else 0 := by
                    rcases he1_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                    · have : H.src e₁ ≠ x := fun h => hx (h ▸ hs ▸ a1.2)
                      simp [hd, this]
                    · have : H.dst e₁ ≠ x := fun h => hx (h ▸ hd ▸ a1.2)
                      simp [hs, this]
                  have hc2 : (if H.src e₂ = x then 1 else 0) + (if H.dst e₂ = x then 1 else 0) =
                      if b2.1 = x then 1 else 0 := by
                    rcases he2_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
                    · have : H.src e₂ ≠ x := fun h => hx (h ▸ hs ▸ a2.2)
                      simp [hd, this]
                    · have : H.dst e₂ ≠ x := fun h => hx (h ▸ hd ▸ a2.2)
                      simp [hs, this]
                  omega
                · have hr2 : Sum.inr () ∉ C2 i := fun h => hr ((hC2_align i).mp h)
                  have hC2r : C2_r = ∅ := by
                    ext e; simp only [C2_r, Finset.mem_filter, Finset.notMem_empty, iff_false]
                    cases e with
                    | inl _ => simp
                    | inr u => cases u; simp [hr2]
                  have hzero : mdeg H C_cut x = 0 := by
                    simp only [mdeg]
                    have h1 : (C_cut.filter fun e => H.src e = x) = ∅ := by
                      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                      intro he hs
                      have hci := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
                      have hnotSc := (Finset.mem_filter.mp he).2
                      have hnotS : ¬ (H.src e ∈ S ∧ H.dst e ∈ S) := fun h => hx (hs ▸ h.1)
                      rw [dif_neg hnotS, dif_neg hnotSc] at hci
                      exact hr hci
                    have h2 : (C_cut.filter fun e => H.dst e = x) = ∅ := by
                      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                      intro he hd
                      have hci := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
                      have hnotSc := (Finset.mem_filter.mp he).2
                      have hnotS : ¬ (H.src e ∈ S ∧ H.dst e ∈ S) := fun h => hx (hd ▸ h.2)
                      rw [dif_neg hnotS, dif_neg hnotSc] at hci
                      exact hr hci
                    rw [h1, h2]; simp
                  rw [hC2r, mdeg_empty, hzero]
            rw [hdeg_eq]
            exact hC2_even i ⟨x, hx⟩
        · intro e
          by_cases h1 : H.src e ∈ S ∧ H.dst e ∈ S
          · obtain ⟨i, hi⟩ := hC1_cov (Sum.inl ⟨e, h1⟩)
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dif_pos h1]; exact hi⟩⟩
          · by_cases h2 : H.src e ∉ S ∧ H.dst e ∉ S
            · obtain ⟨i, hi⟩ := hC2_cov (Sum.inl ⟨e, h2⟩)
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dif_neg h1, dif_pos h2]; exact hi⟩⟩
            · obtain ⟨i, hi⟩ := hC1_cov (Sum.inr ())
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dif_neg h1, dif_neg h2]; exact hi⟩⟩

end MGraphBasics

/-! ### Section 4: Claw-Free Bridgeless Cubic Graphs and Lifting -/

section ClawFree

open SimpleGraph BergeFulkersonConjecture

private def subgraphOfInvolution {V : Type*} (G : SimpleGraph V) (f : V → V)
    (hadj : ∀ v, G.Adj v (f v)) (hinv : ∀ v, f (f v) = v) : G.Subgraph where
  verts := Set.univ
  Adj u v := f u = v
  adj_sub h := h ▸ hadj _
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => by rw [← h, hinv]⟩

private lemma subgraphOfInvolution_isPerfectMatching {V : Type*} (G : SimpleGraph V) (f : V → V)
    (hadj : ∀ v, G.Adj v (f v)) (hinv : ∀ v, f (f v) = v) :
    (subgraphOfInvolution G f hadj hinv).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro v
  exact ⟨f v, rfl, fun w hw => Eq.symm hw⟩

private lemma exists_unique_third_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hCubic : ∀ v, G.degree v = 3)
    {v a b : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b) :
    ∃ c : V, G.Adj v c ∧ c ≠ a ∧ c ≠ b ∧
      ∀ w, G.Adj v w ↔ w = a ∨ w = b ∨ w = c := by
  have hcard : (G.neighborFinset v).card = 3 := hCubic v
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hb
    · exact (G.mem_neighborFinset v w).mpr hva
    · rw [Finset.mem_singleton.mp hb]; exact (G.mem_neighborFinset v b).mpr hvb
  have h2 : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
  have hdiff : ((G.neighborFinset v) \ {a, b}).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hdiff
  have hc_mem : c ∈ (G.neighborFinset v) \ {a, b} := by rw [hc]; exact Finset.mem_singleton_self c
  rcases Finset.mem_sdiff.mp hc_mem with ⟨hcv, hcab⟩
  have hca : c ≠ a := fun h => hcab (by simp [h])
  have hcb : c ≠ b := fun h => hcab (by simp [h])
  refine ⟨c, (G.mem_neighborFinset v c).mp hcv, hca, hcb, fun w => ?_⟩
  constructor
  · intro hvw
    by_cases hwa : w = a
    · exact Or.inl hwa
    · by_cases hwb : w = b
      · exact Or.inr (Or.inl hwb)
      · right; right
        have hw_diff : w ∈ (G.neighborFinset v) \ {a, b} :=
          Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w).mpr hvw, by simp [hwa, hwb]⟩
        rw [hc] at hw_diff
        exact Finset.mem_singleton.mp hw_diff
  · rintro (rfl | rfl | rfl)
    · exact hva
    · exact hvb
    · exact (G.mem_neighborFinset v w).mp hcv

private lemma neighbor_eq_of_three_distinct {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hCubic : ∀ v, G.degree v = 3)
    {v a b c : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ w, G.Adj v w ↔ w = a ∨ w = b ∨ w = c := by
  obtain ⟨c', hvc', hc'a, hc'b, hall⟩ := exists_unique_third_neighbor G hCubic hva hvb hab
  have hceq : c = c' := by
    rcases (hall c).mp hvc with h | h | h
    · exact absurd h.symm hac
    · exact absurd h.symm hbc
    · exact h
  simpa [hceq] using hall

private lemma walk_crosses_finset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {x y : V} (p : G.Walk x y) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ u v : V, u ∈ U ∧ v ∉ U ∧ G.Adj u v := by
  induction p with
  | nil => exact absurd hx hy
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ U
    · exact ih hb hy
    · exact ⟨a, b, hx, hb, hab⟩

set_option maxHeartbeats 800000 in
private lemma clawFree_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    (hCubic : ∀ v, G.degree v = 3)
    (hBridge : G.IsBridgeless)
    (hTri : ∀ v, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) :
    ∃ f : Fin 3 → V → V,
      (∀ i v, G.Adj v (f i v)) ∧
      (∀ i v, f i (f i v) = v) ∧
      (∀ v, ¬ (f 0 v = f 1 v ∧ f 0 v = f 2 v)) := by
  -- Case 1: G contains a K4
  by_cases hK4 : ∃ v a b d : V,
      G.Adj v a ∧ G.Adj v b ∧ G.Adj v d ∧ G.Adj a b ∧ G.Adj a d ∧ G.Adj b d
  · obtain ⟨v, a, b, d, hva, hvb, hvd, hab, had, hbd⟩ := hK4
    have hne_va : v ≠ a := G.ne_of_adj hva
    have hne_vb : v ≠ b := G.ne_of_adj hvb
    have hne_vd : v ≠ d := G.ne_of_adj hvd
    have hne_ab : a ≠ b := G.ne_of_adj hab
    have hne_ad : a ≠ d := G.ne_of_adj had
    have hne_bd : b ≠ d := G.ne_of_adj hbd
    have hnb_v := neighbor_eq_of_three_distinct G hCubic hva hvb hvd hne_ab hne_ad hne_bd
    have hnb_a := neighbor_eq_of_three_distinct G hCubic hva.symm hab had hne_vb hne_vd hne_bd
    have hnb_b := neighbor_eq_of_three_distinct G hCubic hvb.symm hab.symm hbd hne_va hne_vd hne_ad
    have hnb_d := neighbor_eq_of_three_distinct G hCubic hvd.symm had.symm hbd.symm hne_va hne_vb hne_ab
    have hall : ∀ x : V, x = v ∨ x = a ∨ x = b ∨ x = d := by
      intro x
      obtain ⟨p⟩ := hConn.preconnected v x
      suffices h : ∀ {u w : V}, G.Walk u w → (u = v ∨ u = a ∨ u = b ∨ u = d) →
          (w = v ∨ w = a ∨ w = b ∨ w = d) from h p (Or.inl rfl)
      intro u w q
      induction q with
      | nil => exact id
      | @cons p1 p2 p3 hp _ ih =>
        intro hp1
        apply ih
        rcases hp1 with rfl | rfl | rfl | rfl
        · rcases (hnb_v p2).mp hp with rfl | rfl | rfl <;> tauto
        · rcases (hnb_a p2).mp hp with rfl | rfl | rfl <;> tauto
        · rcases (hnb_b p2).mp hp with rfl | rfl | rfl <;> tauto
        · rcases (hnb_d p2).mp hp with rfl | rfl | rfl <;> tauto
    let f : Fin 3 → V → V := fun i x =>
      if i = 0 then (if x = v then a else if x = a then v else if x = b then d else b)
      else if i = 1 then (if x = v then b else if x = b then v else if x = a then d else a)
      else (if x = v then d else if x = d then v else if x = a then b else a)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i x
      rcases hall x with rfl | rfl | rfl | rfl <;> fin_cases i <;>
        simp [f, hne_va, hne_va.symm, hne_vb, hne_vb.symm, hne_vd, hne_vd.symm,
          hne_ab, hne_ab.symm, hne_ad, hne_ad.symm, hne_bd, hne_bd.symm,
          hva, hva.symm, hvb, hvb.symm, hvd, hvd.symm, hab, hab.symm, had, had.symm, hbd, hbd.symm]
    · intro i x
      rcases hall x with rfl | rfl | rfl | rfl <;> fin_cases i <;>
        simp [f, hne_va, hne_va.symm, hne_vb, hne_vb.symm, hne_vd, hne_vd.symm,
          hne_ab, hne_ab.symm, hne_ad, hne_ad.symm, hne_bd, hne_bd.symm]
    · intro x ⟨h01, _⟩
      rcases hall x with rfl | rfl | rfl | rfl <;>
        simp [f, hne_va, hne_va.symm, hne_vb, hne_vb.symm, hne_vd, hne_vd.symm,
          hne_ab, hne_ab.symm, hne_ad, hne_ad.symm, hne_bd, hne_bd.symm] at h01
  · -- Case 2: No K4 in G
    let TriAdj : V → V → Prop := fun x y => G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z
    have hTriAdj_symm : ∀ {x y}, TriAdj x y → TriAdj y x := fun ⟨hxy, z, hxz, hyz⟩ =>
      ⟨hxy.symm, z, hyz, hxz⟩
    let ClRel : V → V → Prop := Relation.ReflTransGen TriAdj
    let clSetoid : Setoid V :=
      { r := ClRel
        iseqv := ⟨fun _ => Relation.ReflTransGen.refl,
                  fun {a b} h => by
                    induction h with
                    | refl => exact Relation.ReflTransGen.refl
                    | tail _ hs ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hTriAdj_symm hs)) ih,
                  fun h1 h2 => Relation.ReflTransGen.trans h1 h2⟩ }
    let Q := Quotient clSetoid
    let mk : V → Q := Quotient.mk clSetoid
    have hTri_mk : ∀ {x y}, TriAdj x y → mk x = mk y :=
      fun h => Quotient.sound (Relation.ReflTransGen.single h)
    -- Helper: if S is closed under TriAdj and all elements of S have the same mk as v ∈ S,
    -- then mk x = mk v ↔ x ∈ S
    have hcluster_of_closed : ∀ (S : Finset V) (v : V), v ∈ S →
        (∀ x ∈ S, mk x = mk v) →
        (∀ x ∈ S, ∀ y, TriAdj x y → y ∈ S) →
        ∀ x : V, mk x = mk v ↔ x ∈ S := by
      intro S v hvS hsame hclosed x
      constructor
      · intro hmk
        have hrel : ClRel v x := Quotient.exact hmk.symm
        clear hmk
        induction hrel with
        | refl => exact hvS
        | tail _ hstep ih => exact hclosed _ ih _ hstep
      · exact hsame x
    -- Classify every cluster q : Q as either a Triangle or a Diamond
    let IsTriCluster (q : Q) : Prop :=
      ∃ v0 v1 v2 : V, v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧
        G.Adj v0 v1 ∧ G.Adj v0 v2 ∧ G.Adj v1 v2 ∧
        ∀ x : V, mk x = q ↔ x = v0 ∨ x = v1 ∨ x = v2
    let IsDiaCluster (q : Q) : Prop :=
      ∃ v a b d : V, v ≠ a ∧ v ≠ b ∧ v ≠ d ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ G.Adj d a ∧ G.Adj d b ∧ ¬ G.Adj v d ∧
        ∀ x : V, mk x = q ↔ x = v ∨ x = a ∨ x = b ∨ x = d
    have hcluster_classify : ∀ q : Q, IsTriCluster q ∨ IsDiaCluster q := by
      intro q
      induction q using Quotient.inductionOn with | _ v =>
      obtain ⟨a, b, hva, hvb, hab⟩ := hTri v
      have hne_va : v ≠ a := G.ne_of_adj hva
      have hne_vb : v ≠ b := G.ne_of_adj hvb
      have hne_ab : a ≠ b := G.ne_of_adj hab
      -- Helper for a diamond on (u, p, r, d) where (u, p, r) is a triangle and d is adj to p, r
      have mk_dia : ∀ (u p r d : V),
          G.Adj u p → G.Adj u r → G.Adj p r → G.Adj d p → G.Adj d r →
          d ≠ u → d ≠ p → d ≠ r → mk u = mk v → IsDiaCluster (mk v) := by
        intro u p r d hup hur hpr hdp hdr hdu hdp_ne hdr_ne hmuv
        have hne_up : u ≠ p := G.ne_of_adj hup
        have hne_ur : u ≠ r := G.ne_of_adj hur
        have hne_pr : p ≠ r := G.ne_of_adj hpr
        have hnot_ud : ¬ G.Adj u d := fun hud =>
          hK4 ⟨u, p, r, d, hup, hur, hud, hpr, hdp.symm, hdr.symm⟩
        have hnb_p := neighbor_eq_of_three_distinct G hCubic hup.symm hpr hdp.symm
          hne_ur hdu.symm hdr_ne.symm
        have hnb_r := neighbor_eq_of_three_distinct G hCubic hur.symm hpr.symm hdr.symm
          hne_up hdu.symm hdp_ne.symm
        let S : Finset V := {u, p, r, d}
        have hsame : ∀ x ∈ S, mk x = mk u := by
          intro x hx
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · rfl
          · exact (hTri_mk ⟨hup, r, hur, hpr⟩).symm
          · exact (hTri_mk ⟨hur, p, hup, hpr.symm⟩).symm
          · exact (hTri_mk ⟨hdp, r, hdr, hpr⟩).trans (hTri_mk ⟨hup, r, hur, hpr⟩).symm
        have hclosed : ∀ x ∈ S, ∀ y, TriAdj x y → y ∈ S := by
          intro x hx y ⟨hxy, z, hxz, hyz⟩
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl
          · -- x = u
            by_cases hyp : y = p
            · tauto
            · by_cases hyr : y = r
              · tauto
              · obtain ⟨u', _, _, _, hnb_u⟩ := exists_unique_third_neighbor G hCubic hup hur hne_pr
                have hyu' : y = u' := by
                  rcases (hnb_u y).mp hxy with h | h | h
                  · exact absurd h hyp
                  · exact absurd h hyr
                  · exact h
                have hzu : z = p ∨ z = r := by
                  rcases (hnb_u z).mp hxz with h | h | h
                  · exact Or.inl h
                  · exact Or.inr h
                  · exact absurd (hyu'.trans h.symm) (G.ne_of_adj hyz)
                rcases hzu with rfl | rfl
                · rcases (hnb_p y).mp hyz.symm with h | h | h
                  · exact absurd h (G.ne_of_adj hxy).symm
                  · tauto
                  · tauto
                · rcases (hnb_r y).mp hyz.symm with h | h | h
                  · exact absurd h (G.ne_of_adj hxy).symm
                  · tauto
                  · tauto
          · rcases (hnb_p y).mp hxy with rfl | rfl | rfl <;> tauto
          · rcases (hnb_r y).mp hxy with rfl | rfl | rfl <;> tauto
          · -- x = d
            by_cases hyp : y = p
            · tauto
            · by_cases hyr : y = r
              · tauto
              · obtain ⟨d', _, _, _, hnb_d⟩ := exists_unique_third_neighbor G hCubic hdp hdr hne_pr
                have hyd' : y = d' := by
                  rcases (hnb_d y).mp hxy with h | h | h
                  · exact absurd h hyp
                  · exact absurd h hyr
                  · exact h
                have hzd : z = p ∨ z = r := by
                  rcases (hnb_d z).mp hxz with h | h | h
                  · exact Or.inl h
                  · exact Or.inr h
                  · exact absurd (hyd'.trans h.symm) (G.ne_of_adj hyz)
                rcases hzd with rfl | rfl
                · rcases (hnb_p y).mp hyz.symm with h | h | h
                  · tauto
                  · tauto
                  · exact absurd h (G.ne_of_adj hxy).symm
                · rcases (hnb_r y).mp hyz.symm with h | h | h
                  · tauto
                  · tauto
                  · exact absurd h (G.ne_of_adj hxy).symm
        have hcl := hcluster_of_closed S u (by simp [S]) hsame hclosed
        refine ⟨u, p, r, d, hne_up, hne_ur, hdu.symm, hne_pr, hdp_ne.symm, hdr_ne.symm,
          hup, hur, hpr, hdp, hdr, hnot_ud, fun x => ?_⟩
        rw [← hmuv, hcl x]
        simp [S]
      by_cases hdia : ∃ d : V, d ≠ v ∧ d ≠ a ∧ d ≠ b ∧
          ((G.Adj a d ∧ G.Adj b d) ∨ (G.Adj v d ∧ G.Adj b d) ∨ (G.Adj v d ∧ G.Adj a d))
      · right
        obtain ⟨d, hdv, hda, hdb, h1 | h2 | h3⟩ := hdia
        · exact mk_dia v a b d hva hvb hab h1.1.symm h1.2.symm hdv hda hdb rfl
        · exact mk_dia a v b d hva.symm hab hvb h2.1.symm h2.2.symm hda hdv hdb
            (hTri_mk ⟨hva, b, hvb, hab⟩).symm
        · exact mk_dia b v a d hvb.symm hab.symm hva h3.1.symm h3.2.symm hdb hdv hda
            (hTri_mk ⟨hvb, a, hva, hab.symm⟩).symm
      · left
        push_neg at hdia
        let S : Finset V := {v, a, b}
        have hsame : ∀ x ∈ S, mk x = mk v := by
          intro x hx
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · rfl
          · exact (hTri_mk ⟨hva, b, hvb, hab⟩).symm
          · exact (hTri_mk ⟨hvb, a, hva, hab.symm⟩).symm
        have hclosed : ∀ x ∈ S, ∀ y, TriAdj x y → y ∈ S := by
          intro x hx y ⟨hxy, z, hxz, hyz⟩
          by_contra hyS
          have hyv : y ≠ v := fun h => hyS (by simp [S, h])
          have hya : y ≠ a := fun h => hyS (by simp [S, h])
          have hyb : y ≠ b := fun h => hyS (by simp [S, h])
          have hno := hdia y hyv hya hyb
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · obtain ⟨v', _, _, _, hnb_v⟩ := exists_unique_third_neighbor G hCubic hva hvb hne_ab
            have hyv' : y = v' := by
              rcases (hnb_v y).mp hxy with h | h | h
              · exact absurd h hya
              · exact absurd h hyb
              · exact h
            rcases (hnb_v z).mp hxz with rfl | rfl | rfl
            · exact hno.2.2 hxy hyz.symm
            · exact hno.2.1 hxy hyz.symm
            · exact G.ne_of_adj hyz hyv'
          · obtain ⟨a', _, _, _, hnb_a⟩ := exists_unique_third_neighbor G hCubic hva.symm hab hne_vb
            have hya' : y = a' := by
              rcases (hnb_a y).mp hxy with h | h | h
              · exact absurd h hyv
              · exact absurd h hyb
              · exact h
            rcases (hnb_a z).mp hxz with rfl | rfl | rfl
            · exact hno.2.2 hyz.symm hxy
            · exact hno.1 hxy hyz.symm
            · exact G.ne_of_adj hyz hya'
          · obtain ⟨b', _, _, _, hnb_b⟩ := exists_unique_third_neighbor G hCubic hvb.symm hab.symm hne_va
            have hyb' : y = b' := by
              rcases (hnb_b y).mp hxy with h | h | h
              · exact absurd h hyv
              · exact absurd h hya
              · exact h
            rcases (hnb_b z).mp hxz with rfl | rfl | rfl
            · exact hno.2.1 hyz.symm hxy
            · exact hno.1 hyz.symm hxy
            · exact G.ne_of_adj hyz hyb'
        have hcl := hcluster_of_closed S v (by simp [S]) hsame hclosed
        exact ⟨v, a, b, hne_va, hne_vb, hne_ab, hva, hvb, hab, fun x => by simpa [S] using hcl x⟩
    -- Every vertex has at most one neighbor outside its own cluster
    have hext_unique : ∀ x y₁ y₂ : V,
        G.Adj x y₁ → G.Adj x y₂ → mk y₁ ≠ mk x → mk y₂ ≠ mk x → y₁ = y₂ := by
      intro x y₁ y₂ hxy1 hxy2 hne1 hne2
      rcases hcluster_classify (mk x) with
        ⟨v0, v1, v2, h01, h02, h12, ha01, ha02, ha12, hcl⟩ |
        ⟨v, a, b, d, hva_ne, hvb_ne, hvd_ne, hab_ne, had_ne, hbd_ne, hva, hvb, hab, hda, hdb, _, hcl⟩
      · have hx : x = v0 ∨ x = v1 ∨ x = v2 := (hcl x).mp rfl
        have hv0 : mk v0 = mk x := (hcl v0).mpr (Or.inl rfl)
        have hv1 : mk v1 = mk x := (hcl v1).mpr (Or.inr (Or.inl rfl))
        have hv2 : mk v2 = mk x := (hcl v2).mpr (Or.inr (Or.inr rfl))
        rcases hx with rfl | rfl | rfl
        · obtain ⟨c, _, _, _, hnb⟩ := exists_unique_third_neighbor G hCubic ha01 ha02 h12
          have h1 : y₁ = c := by
            rcases (hnb y₁).mp hxy1 with rfl | rfl | rfl
            · exact absurd hv1 hne1
            · exact absurd hv2 hne1
            · rfl
          have h2 : y₂ = c := by
            rcases (hnb y₂).mp hxy2 with rfl | rfl | rfl
            · exact absurd hv1 hne2
            · exact absurd hv2 hne2
            · rfl
          exact h1.trans h2.symm
        · obtain ⟨c, _, _, _, hnb⟩ := exists_unique_third_neighbor G hCubic ha01.symm ha12 h02
          have h1 : y₁ = c := by
            rcases (hnb y₁).mp hxy1 with rfl | rfl | rfl
            · exact absurd hv0 hne1
            · exact absurd hv2 hne1
            · rfl
          have h2 : y₂ = c := by
            rcases (hnb y₂).mp hxy2 with rfl | rfl | rfl
            · exact absurd hv0 hne2
            · exact absurd hv2 hne2
            · rfl
          exact h1.trans h2.symm
        · obtain ⟨c, _, _, _, hnb⟩ := exists_unique_third_neighbor G hCubic ha02.symm ha12.symm h01
          have h1 : y₁ = c := by
            rcases (hnb y₁).mp hxy1 with rfl | rfl | rfl
            · exact absurd hv0 hne1
            · exact absurd hv1 hne1
            · rfl
          have h2 : y₂ = c := by
            rcases (hnb y₂).mp hxy2 with rfl | rfl | rfl
            · exact absurd hv0 hne2
            · exact absurd hv1 hne2
            · rfl
          exact h1.trans h2.symm
      · have hx : x = v ∨ x = a ∨ x = b ∨ x = d := (hcl x).mp rfl
        have hv : mk v = mk x := (hcl v).mpr (Or.inl rfl)
        have ha : mk a = mk x := (hcl a).mpr (Or.inr (Or.inl rfl))
        have hb : mk b = mk x := (hcl b).mpr (Or.inr (Or.inr (Or.inl rfl)))
        have hd : mk d = mk x := (hcl d).mpr (Or.inr (Or.inr (Or.inr rfl)))
        rcases hx with rfl | rfl | rfl | rfl
        · obtain ⟨c, _, _, _, hnb⟩ := exists_unique_third_neighbor G hCubic hva hvb hab_ne
          have h1 : y₁ = c := by
            rcases (hnb y₁).mp hxy1 with rfl | rfl | rfl
            · exact absurd ha hne1
            · exact absurd hb hne1
            · rfl
          have h2 : y₂ = c := by
            rcases (hnb y₂).mp hxy2 with rfl | rfl | rfl
            · exact absurd ha hne2
            · exact absurd hb hne2
            · rfl
          exact h1.trans h2.symm
        · have hnb := neighbor_eq_of_three_distinct G hCubic hva.symm hab hda.symm
            hvb_ne hvd_ne hbd_ne
          rcases (hnb y₁).mp hxy1 with rfl | rfl | rfl
          · exact absurd hv hne1
          · exact absurd hb hne1
          · exact absurd hd hne1
        · have hnb := neighbor_eq_of_three_distinct G hCubic hvb.symm hab.symm hdb.symm
            hva_ne hvd_ne had_ne
          rcases (hnb y₁).mp hxy1 with rfl | rfl | rfl
          · exact absurd hv hne1
          · exact absurd ha hne1
          · exact absurd hd hne1
        · obtain ⟨c, _, _, _, hnb⟩ := exists_unique_third_neighbor G hCubic hda hdb hab_ne
          have h1 : y₁ = c := by
            rcases (hnb y₁).mp hxy1 with rfl | rfl | rfl
            · exact absurd ha hne1
            · exact absurd hb hne1
            · rfl
          have h2 : y₂ = c := by
            rcases (hnb y₂).mp hxy2 with rfl | rfl | rfl
            · exact absurd ha hne2
            · exact absurd hb hne2
            · rfl
          exact h1.trans h2.symm
    -- Build the quotient multigraph H on clusters Q with inter-cluster edges E_H
    let E_H := {e : Sym2 V // e ∈ G.edgeSet ∧ ∀ u v, e = s(u, v) → mk u ≠ mk v}
    let H : MGraph Q E_H :=
      ⟨fun e => mk (Quot.out e.1).1, fun e => mk (Quot.out e.1).2⟩
    have hH_ends : ∀ e : E_H, e.1 = s((Quot.out e.1).1, (Quot.out e.1).2) :=
      fun e => (Quot.out_eq e.1).symm
    have hH_noloop : ∀ e : E_H, H.src e ≠ H.dst e := fun e => e.2.2 _ _ (hH_ends e)
    -- Verify H is 2-edge-connected
    have hH_2ec : IsTwoEdgeConn H := by
      intro S hSne hSuniv
      let U : Finset V := Finset.univ.filter fun x => mk x ∈ S
      have hUne : U.Nonempty := by
        obtain ⟨q, hq⟩ := hSne
        induction q using Quotient.inductionOn with | _ x =>
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
      have hUcne : ∃ y : V, y ∉ U := by
        by_contra hall
        push_neg at hall
        apply hSuniv
        ext q
        simp only [Finset.mem_univ, iff_true]
        induction q using Quotient.inductionOn with | _ x =>
        exact (Finset.mem_filter.mp (hall x)).2
      obtain ⟨x₀, hx₀⟩ := hUne
      obtain ⟨y₀, hy₀⟩ := hUcne
      obtain ⟨p⟩ := hConn.preconnected x₀ y₀
      obtain ⟨u₁, v₁, hu₁, hv₁, hadj₁⟩ := walk_crosses_finset p hx₀ hy₀
      have hmk1_in : mk u₁ ∈ S := (Finset.mem_filter.mp hu₁).2
      have hmk1_out : mk v₁ ∉ S := fun h => hv₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hmk1_ne : mk u₁ ≠ mk v₁ := fun h => hmk1_out (h ▸ hmk1_in)
      have he1_prop : s(u₁, v₁) ∈ G.edgeSet ∧ ∀ a b, s(u₁, v₁) = s(a, b) → mk a ≠ mk b := by
        refine ⟨hadj₁, fun a b hab => ?_⟩
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hmk1_ne
        · exact hmk1_ne.symm
      let e₁ : E_H := ⟨s(u₁, v₁), he1_prop⟩
      have hnb1 : ¬ G.IsBridge s(u₁, v₁) := hBridge s(u₁, v₁) hadj₁
      have hreach2 : (G.deleteEdges {s(u₁, v₁)}).Reachable u₁ v₁ := by
        rw [SimpleGraph.isBridge_iff] at hnb1
        exact not_not.mp hnb1
      obtain ⟨q⟩ := hreach2
      obtain ⟨u₂, v₂, hu₂, hv₂, hadj₂⟩ := walk_crosses_finset q hu₁ hv₁
      have hadj₂G : G.Adj u₂ v₂ := hadj₂.1
      have hne12 : s(u₂, v₂) ≠ s(u₁, v₁) := by
        intro h
        exact hadj₂.2 (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_singleton_iff.mpr h, G.ne_of_adj hadj₂G⟩)
      have hmk2_in : mk u₂ ∈ S := (Finset.mem_filter.mp hu₂).2
      have hmk2_out : mk v₂ ∉ S := fun h => hv₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hmk2_ne : mk u₂ ≠ mk v₂ := fun h => hmk2_out (h ▸ hmk2_in)
      have he2_prop : s(u₂, v₂) ∈ G.edgeSet ∧ ∀ a b, s(u₂, v₂) = s(a, b) → mk a ≠ mk b := by
        refine ⟨hadj₂G, fun a b hab => ?_⟩
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hmk2_ne
        · exact hmk2_ne.symm
      let e₂ : E_H := ⟨s(u₂, v₂), he2_prop⟩
      have he12_ne : e₁ ≠ e₂ := fun h => hne12 (congrArg Subtype.val h).symm
      have he_cross : ∀ (e : E_H) (u v : V), e.1 = s(u, v) → mk u ∈ S → mk v ∉ S →
          (H.src e ∈ S ∧ H.dst e ∉ S) ∨ (H.src e ∉ S ∧ H.dst e ∈ S) := by
        intro e u v heq hu hv
        have heq' : s((Quot.out e.1).1, (Quot.out e.1).2) = s(u, v) :=
          (hH_ends e).symm.trans heq
        rcases Sym2.eq_iff.mp heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨by simpa [H, h1] using hu, by simpa [H, h2] using hv⟩
        · right; exact ⟨by simpa [H, h1] using hv, by simpa [H, h2] using hu⟩
      have hsub : ({e₁, e₂} : Finset E_H) ⊆ Finset.univ.filter fun e : E_H =>
          (H.src e ∈ S ∧ H.dst e ∉ S) ∨ (H.src e ∉ S ∧ H.dst e ∈ S) := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | h2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_cross e₁ u₁ v₁ rfl hmk1_in hmk1_out⟩
        · rw [Finset.mem_singleton.mp h2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_cross e₂ u₂ v₂ rfl hmk2_in hmk2_out⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair he12_ne] at hcard
      exact hcard
    -- Apply Jaeger's 8-flow theorem to H!
    obtain ⟨C, hC_even, hC_cov⟩ := jaeger_eight_flow H hH_2ec
    let inP : Fin 3 → E_H → Prop := fun i e => e ∉ C i
    have hinP_inter : ∀ e : E_H, ¬ (inP 0 e ∧ inP 1 e ∧ inP 2 e) := by
      intro e ⟨h0, h1, h2⟩
      obtain ⟨i, hi⟩ := hC_cov e
      fin_cases i
      · exact h0 hi
      · exact h1 hi
      · exact h2 hi
    -- Helper: mdeg H (C i) q equals the number of edges in C i incident to q
    have hmdeg_inc : ∀ (i : Fin 3) (q : Q),
        mdeg H (C i) q = ((C i).filter fun e => H.src e = q ∨ H.dst e = q).card := by
      intro i q
      unfold mdeg
      have hd : Disjoint ((C i).filter fun e => H.src e = q) ((C i).filter fun e => H.dst e = q) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hH_noloop e ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    -- Helper: constructing an E_H edge from an inter-cluster adjacency
    let mkEdge {x y : V} (hxy : G.Adj x y) (hne : mk x ≠ mk y) : E_H :=
      ⟨s(x, y), hxy, fun a b hab => by
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact hne.symm⟩
    have hmkEdge_val : ∀ {x y : V} (hxy : G.Adj x y) (hne : mk x ≠ mk y),
        (mkEdge hxy hne).1 = s(x, y) := fun _ _ => rfl
    have hmkEdge_symm : ∀ {x y : V} (hxy : G.Adj x y) (hne : mk x ≠ mk y),
        mkEdge hxy hne = mkEdge hxy.symm hne.symm := fun _ _ => Subtype.ext (Sym2.eq_swap)
    have hmkEdge_inc : ∀ {x y : V} (hxy : G.Adj x y) (hne : mk x ≠ mk y),
        H.src (mkEdge hxy hne) = mk x ∨ H.dst (mkEdge hxy hne) = mk x := by
      intro x y hxy hne
      have heq : s((Quot.out (mkEdge hxy hne).1).1, (Quot.out (mkEdge hxy hne).1).2) = s(x, y) :=
        (hH_ends (mkEdge hxy hne)).symm.trans (hmkEdge_val hxy hne)
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · left; simp [H, h1]
      · right; simp [H, h2]
    -- Helper: an edge e : E_H incident to q has endpoints (x, y) with mk x = q, mk y ≠ q, G.Adj x y
    have hinc_endpoints : ∀ {e : E_H} {q : Q}, (H.src e = q ∨ H.dst e = q) →
        ∃ x y : V, mk x = q ∧ mk y ≠ q ∧ G.Adj x y ∧ e.1 = s(x, y) := by
      intro e q hinc
      have hadj : G.Adj (Quot.out e.1).1 (Quot.out e.1).2 := by
        have h1 := e.2.1
        rw [hH_ends e] at h1
        exact h1
      rcases hinc with hs | hd
      · refine ⟨(Quot.out e.1).1, (Quot.out e.1).2, hs, ?_, hadj, hH_ends e⟩
        intro h; exact hH_noloop e (hs.trans h.symm)
      · refine ⟨(Quot.out e.1).2, (Quot.out e.1).1, hd, ?_, hadj.symm, (hH_ends e).trans Sym2.eq_swap⟩
        intro h; exact hH_noloop e (h.trans hd.symm)
    -- External neighbor helper for any vertex with a neighbor outside its cluster
    have hex_ext : ∀ (v a b : V), G.Adj v a → G.Adj v b → a ≠ b →
        mk a = mk v → mk b = mk v →
        (∀ x : V, mk x = mk v → x ≠ v → x ≠ a → x ≠ b → ¬ G.Adj v x) →
        ∃ v' : V, G.Adj v v' ∧ mk v' ≠ mk v := by
      intro v a b hva hvb hab hma hmb hnot
      obtain ⟨c, hvc, hca, hcb, _⟩ := exists_unique_third_neighbor G hCubic hva hvb hab
      refine ⟨c, hvc, fun hmc => ?_⟩
      exact hnot c hmc (G.ne_of_adj hvc).symm hca hcb hvc
    -- Define the matching involution f : Fin 3 → V → V cluster by cluster
    -- First package for each q : Q the local involution + external edge agreement
    have hcluster_local : ∀ q : Q,
        ∃ loc : Fin 3 → {x : V // mk x = q} → V,
          (∀ i x, G.Adj x.1 (loc i x)) ∧
          (∀ i x y (hxy : G.Adj x.1 y) (hne : mk x.1 ≠ mk y),
            (inP i (mkEdge hxy hne) → loc i x = y) ∧
            (¬ inP i (mkEdge hxy hne) → mk (loc i x) = q)) ∧
          (∀ i (x : {x : V // mk x = q}), ∀ (hloc : mk (loc i x) = q),
            loc i ⟨loc i x, hloc⟩ = x.1) ∧
          (∀ x, ¬ (loc 0 x = loc 1 x ∧ loc 0 x = loc 2 x)) := by
      intro q
      rcases hcluster_classify q with
        ⟨v0, v1, v2, h01, h02, h12, ha01, ha02, ha12, hcl⟩ |
        ⟨v, a, b, d, hva_ne, hvb_ne, hvd_ne, hab_ne, had_ne, hbd_ne, hva, hvb, hab, hda, hdb, hnotvd, hcl⟩
      · -- Triangle cluster {v0, v1, v2}
        have hm0 : mk v0 = q := (hcl v0).mpr (Or.inl rfl)
        have hm1 : mk v1 = q := (hcl v1).mpr (Or.inr (Or.inl rfl))
        have hm2 : mk v2 = q := (hcl v2).mpr (Or.inr (Or.inr rfl))
        obtain ⟨v0', hv0', hne0⟩ := hex_ext v0 v1 v2 ha01 ha02 h12 (hm1.trans hm0.symm) (hm2.trans hm0.symm)
          (fun x hx h0 h1 h2 => by rcases (hcl x).mp (hx.trans hm0) with rfl | rfl | rfl <;> contradiction)
        obtain ⟨v1', hv1', hne1⟩ := hex_ext v1 v0 v2 ha01.symm ha12 h02 (hm0.trans hm1.symm) (hm2.trans hm1.symm)
          (fun x hx h1 h0 h2 => by rcases (hcl x).mp (hx.trans hm1) with rfl | rfl | rfl <;> contradiction)
        obtain ⟨v2', hv2', hne2⟩ := hex_ext v2 v0 v1 ha02.symm ha12.symm h01 (hm0.trans hm2.symm) (hm1.trans hm2.symm)
          (fun x hx h2 h0 h1 => by rcases (hcl x).mp (hx.trans hm2) with rfl | rfl | rfl <;> contradiction)
        let e0 : E_H := mkEdge hv0' hne0.symm
        let e1 : E_H := mkEdge hv1' hne1.symm
        let e2 : E_H := mkEdge hv2' hne2.symm
        have he0_val : e0.1 = s(v0, v0') := hmkEdge_val hv0' hne0.symm
        have he1_val : e1.1 = s(v1, v1') := hmkEdge_val hv1' hne1.symm
        have he2_val : e2.1 = s(v2, v2') := hmkEdge_val hv2' hne2.symm
        have he01 : e0 ≠ e1 := fun h => by
          have h1 : s(v0, v0') = s(v1, v1') := he0_val.symm.trans ((congrArg Subtype.val h).trans he1_val)
          rcases Sym2.eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩
          · exact h01 h'
          · exact hne1 (by rw [← h', hm0, hm1])
        have he02 : e0 ≠ e2 := fun h => by
          have h1 : s(v0, v0') = s(v2, v2') := he0_val.symm.trans ((congrArg Subtype.val h).trans he2_val)
          rcases Sym2.eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩
          · exact h02 h'
          · exact hne2 (by rw [← h', hm0, hm2])
        have he12 : e1 ≠ e2 := fun h => by
          have h1 : s(v1, v1') = s(v2, v2') := he1_val.symm.trans ((congrArg Subtype.val h).trans he2_val)
          rcases Sym2.eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩
          · exact h12 h'
          · exact hne2 (by rw [← h', hm1, hm2])
        -- The incident edges of q in H are exactly {e0, e1, e2}
        have hinc_eq : (Finset.univ.filter fun e : E_H => H.src e = q ∨ H.dst e = q) = {e0, e1, e2} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hinc
            obtain ⟨x, y, hmx, hmy, hxy, heq⟩ := hinc_endpoints hinc
            rcases (hcl x).mp hmx with hx0 | hx1 | hx2
            · subst x; left; apply Subtype.ext
              have hy : y = v0' := hext_unique v0 y v0' hxy hv0' (by rw [hm0]; exact hmy) hne0
              exact heq.trans (hy ▸ he0_val.symm)
            · subst x; right; left; apply Subtype.ext
              have hy : y = v1' := hext_unique v1 y v1' hxy hv1' (by rw [hm1]; exact hmy) hne1
              exact heq.trans (hy ▸ he1_val.symm)
            · subst x; right; right; apply Subtype.ext
              have hy : y = v2' := hext_unique v2 y v2' hxy hv2' (by rw [hm2]; exact hmy) hne2
              exact heq.trans (hy ▸ he2_val.symm)
          · rintro (rfl | rfl | rfl)
            · simpa [hm0] using hmkEdge_inc hv0' hne0.symm
            · simpa [hm1] using hmkEdge_inc hv1' hne1.symm
            · simpa [hm2] using hmkEdge_inc hv2' hne2.symm
        -- Parity of inP at q: either all 3 hold, or exactly 1 holds
        have hpar : ∀ i : Fin 3,
            (inP i e0 ∧ inP i e1 ∧ inP i e2) ∨
            (inP i e0 ∧ ¬ inP i e1 ∧ ¬ inP i e2) ∨
            (¬ inP i e0 ∧ inP i e1 ∧ ¬ inP i e2) ∨
            (¬ inP i e0 ∧ ¬ inP i e1 ∧ inP i e2) := by
          intro i
          have hev := hC_even i q
          rw [hmdeg_inc i q] at hev
          have hfilt : ((C i).filter fun e => H.src e = q ∨ H.dst e = q) =
              ({e0, e1, e2} : Finset E_H).filter (· ∈ C i) := by
            ext e
            have h1 : (H.src e = q ∨ H.dst e = q) ↔ e ∈ ({e0, e1, e2} : Finset E_H) := by
              rw [← hinc_eq]; simp
            simp only [Finset.mem_filter, h1]; tauto
          rw [hfilt] at hev
          have hcnt : (({e0, e1, e2} : Finset E_H).filter (· ∈ C i)).card =
              (if e0 ∈ C i then 1 else 0) + (if e1 ∈ C i then 1 else 0) + (if e2 ∈ C i then 1 else 0) := by
            rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
            by_cases h0 : e0 ∈ C i <;> by_cases h1 : e1 ∈ C i <;> by_cases h2 : e2 ∈ C i <;>
              simp [h0, h1, h2, he01, he02, he12]
          rw [hcnt] at hev
          rcases hev with ⟨k, hk⟩
          dsimp only [inP]
          by_cases h0 : e0 ∈ C i <;> by_cases h1 : e1 ∈ C i <;> by_cases h2 : e2 ∈ C i <;>
            simp [h0, h1, h2] at hk ⊢ <;> omega
        let loc : Fin 3 → {x : V // mk x = q} → V := fun i x =>
          if x.1 = v0 then (if inP i e0 then v0' else if inP i e1 then v2 else v1)
          else if x.1 = v1 then (if inP i e1 then v1' else if inP i e0 then v2 else v0)
          else (if inP i e2 then v2' else if inP i e0 then v1 else v0)
        refine ⟨loc, ?_, ?_, ?_, ?_⟩
        · intro i ⟨x, hx⟩
          rcases (hcl x).mp hx with rfl | rfl | rfl <;>
            simp only [loc, h01, h01.symm, h02, h02.symm, h12, h12.symm, ite_true, ite_false]
          · split_ifs <;> first | exact hv0' | exact ha02 | exact ha01
          · split_ifs <;> first | exact hv1' | exact ha12 | exact ha01.symm
          · split_ifs <;> first | exact hv2' | exact ha12.symm | exact ha02.symm
        · intro i ⟨x, hx⟩ y hxy hne
          rcases (hcl x).mp hx with hx0 | hx1 | hx2
          · subst x
            have hy : y = v0' := hext_unique v0 y v0' hxy hv0' hne.symm hne0
            subst hy
            have heq : mkEdge hxy hne = e0 := Subtype.ext ((hmkEdge_val hxy hne).trans he0_val.symm)
            rw [heq]
            simp only [loc, ite_true]
            constructor
            · intro h; simp [h]
            · intro h; simp only [h, ite_false]; split_ifs <;> assumption
          · subst x
            have hy : y = v1' := hext_unique v1 y v1' hxy hv1' hne.symm hne1
            subst hy
            have heq : mkEdge hxy hne = e1 := Subtype.ext ((hmkEdge_val hxy hne).trans he1_val.symm)
            rw [heq]
            simp only [loc, h01.symm, ite_false, ite_true]
            constructor
            · intro h; simp [h]
            · intro h; simp only [h, ite_false]; split_ifs <;> assumption
          · subst x
            have hy : y = v2' := hext_unique v2 y v2' hxy hv2' hne.symm hne2
            subst hy
            have heq : mkEdge hxy hne = e2 := Subtype.ext ((hmkEdge_val hxy hne).trans he2_val.symm)
            rw [heq]
            simp only [loc, h02.symm, h12.symm, ite_false]
            constructor
            · intro h; simp [h]
            · intro h; simp only [h, ite_false]; split_ifs <;> assumption
        · intro i ⟨x, hx⟩ hloc
          rcases hpar i with ⟨p0, p1, p2⟩ | ⟨p0, p1, p2⟩ | ⟨p0, p1, p2⟩ | ⟨p0, p1, p2⟩ <;>
            rcases (hcl x).mp hx with rfl | rfl | rfl <;>
            simp [loc, p0, p1, p2, h01, h01.symm, h02, h02.symm, h12, h12.symm] at hloc ⊢
          · exact absurd (hloc.trans hm0.symm) hne0
          · exact absurd (hloc.trans hm1.symm) hne1
          · exact absurd (hloc.trans hm2.symm) hne2
          · exact absurd (hloc.trans hm0.symm) hne0
          · exact absurd (hloc.trans hm1.symm) hne1
          · exact absurd (hloc.trans hm2.symm) hne2
        · intro ⟨x, hx⟩ ⟨h01_eq, h02_eq⟩
          have hne_v0'_v1 : v0' ≠ v1 := fun h => hne0 (h ▸ hm1.trans hm0.symm)
          have hne_v0'_v2 : v0' ≠ v2 := fun h => hne0 (h ▸ hm2.trans hm0.symm)
          have hne_v1'_v0 : v1' ≠ v0 := fun h => hne1 (h ▸ hm0.trans hm1.symm)
          have hne_v1'_v2 : v1' ≠ v2 := fun h => hne1 (h ▸ hm2.trans hm1.symm)
          have hne_v2'_v0 : v2' ≠ v0 := fun h => hne2 (h ▸ hm0.trans hm2.symm)
          have hne_v2'_v1 : v2' ≠ v1 := fun h => hne2 (h ▸ hm1.trans hm2.symm)
          have htri_not3 : ∀ (eA eB eC : E_H) (yA yB yC : V),
              yA ≠ yB → yA ≠ yC → yB ≠ yC →
              (∀ i : Fin 3, ¬ inP i eA → ¬ inP i eB → inP i eC) →
              ∀ (g : Fin 3 → V),
              (∀ i, g i = if inP i eA then yA else if inP i eB then yC else yB) →
              ¬ (g 0 = g 1 ∧ g 0 = g 2) := by
            intro eA eB eC yA yB yC hAB hAC hBC hpar3 g hg ⟨h01, h02⟩
            by_cases p0A : inP 0 eA
            · have hg0 : g 0 = yA := by simp [hg 0, p0A]
              have p1A : inP 1 eA := by
                by_contra h1
                have h1' : ¬ inP 1 eA := fun hp => hp h1
                have := hg 1; rw [← h01, hg0, if_neg h1'] at this
                split_ifs at this; exact hAC this; exact hAB this
              have p2A : inP 2 eA := by
                by_contra h2
                have h2' : ¬ inP 2 eA := fun hp => hp h2
                have := hg 2; rw [← h02, hg0, if_neg h2'] at this
                split_ifs at this; exact hAC this; exact hAB this
              exact hinP_inter eA ⟨p0A, p1A, p2A⟩
            · by_cases p0B : inP 0 eB
              · have hg0 : g 0 = yC := by simp [hg 0, p0A, p0B]
                have p1B : inP 1 eB := by
                  by_contra h1
                  have h1' : ¬ inP 1 eB := fun hp => hp h1
                  have := hg 1; rw [← h01, hg0] at this
                  by_cases h1A : inP 1 eA
                  · rw [if_pos h1A] at this; exact hAC this.symm
                  · rw [if_neg h1A, if_neg h1'] at this; exact hBC this.symm
                have p2B : inP 2 eB := by
                  by_contra h2
                  have h2' : ¬ inP 2 eB := fun hp => hp h2
                  have := hg 2; rw [← h02, hg0] at this
                  by_cases h2A : inP 2 eA
                  · rw [if_pos h2A] at this; exact hAC this.symm
                  · rw [if_neg h2A, if_neg h2'] at this; exact hBC this.symm
                exact hinP_inter eB ⟨p0B, p1B, p2B⟩
              · have hg0 : g 0 = yB := by simp [hg 0, p0A, p0B]
                have p0C : inP 0 eC := hpar3 0 p0A p0B
                have p1C : inP 1 eC := by
                  apply hpar3 1
                  · intro h1A; have := hg 1; rw [← h01, hg0, if_pos h1A] at this; exact hAB this.symm
                  · intro h1B; have := hg 1; rw [← h01, hg0] at this
                    by_cases h1A : inP 1 eA
                    · rw [if_pos h1A] at this; exact hAB this.symm
                    · rw [if_neg h1A, if_pos h1B] at this; exact hBC this
                have p2C : inP 2 eC := by
                  apply hpar3 2
                  · intro h2A; have := hg 2; rw [← h02, hg0, if_pos h2A] at this; exact hAB this.symm
                  · intro h2B; have := hg 2; rw [← h02, hg0] at this
                    by_cases h2A : inP 2 eA
                    · rw [if_pos h2A] at this; exact hAB this.symm
                    · rw [if_neg h2A, if_pos h2B] at this; exact hBC this
                exact hinP_inter eC ⟨p0C, p1C, p2C⟩
          rcases (hcl x).mp hx with hx0 | hx1 | hx2
          · subst x
            exact htri_not3 e0 e1 e2 v0' v1 v2 hne_v0'_v1 hne_v0'_v2 h12
              (fun i h0 h1 => by
                rcases hpar i with ⟨a0,_,_⟩ | ⟨a0,_,_⟩ | ⟨_,a1,_⟩ | ⟨_,_,a2⟩
                · exact absurd a0 h0
                · exact absurd a0 h0
                · exact absurd a1 h1
                · exact a2)
              (fun i => loc i ⟨v0, hx⟩) (fun i => by dsimp only [loc]; rw [if_pos rfl]) ⟨h01_eq, h02_eq⟩
          · subst x
            exact htri_not3 e1 e0 e2 v1' v0 v2 hne_v1'_v0 hne_v1'_v2 h02
              (fun i h1 h0 => by
                rcases hpar i with ⟨a0,_,_⟩ | ⟨a0,_,_⟩ | ⟨_,a1,_⟩ | ⟨_,_,a2⟩
                · exact absurd a0 h0
                · exact absurd a0 h0
                · exact absurd a1 h1
                · exact a2)
              (fun i => loc i ⟨v1, hx⟩) (fun i => by dsimp only [loc]; rw [if_neg h01.symm, if_pos rfl]) ⟨h01_eq, h02_eq⟩
          · subst x
            exact htri_not3 e2 e0 e1 v2' v0 v1 hne_v2'_v0 hne_v2'_v1 h01
              (fun i h2 h0 => by
                rcases hpar i with ⟨a0,_,_⟩ | ⟨a0,_,_⟩ | ⟨_,a1,_⟩ | ⟨_,_,a2⟩
                · exact absurd a0 h0
                · exact absurd a0 h0
                · exact a1
                · exact absurd a2 h2)
              (fun i => loc i ⟨v2, hx⟩) (fun i => by dsimp only [loc]; rw [if_neg h02.symm, if_neg h12.symm]) ⟨h01_eq, h02_eq⟩
      · -- Diamond cluster {v, a, b, d}
        have hmv : mk v = q := (hcl v).mpr (Or.inl rfl)
        have hma : mk a = q := (hcl a).mpr (Or.inr (Or.inl rfl))
        have hmb : mk b = q := (hcl b).mpr (Or.inr (Or.inr (Or.inl rfl)))
        have hmd : mk d = q := (hcl d).mpr (Or.inr (Or.inr (Or.inr rfl)))
        obtain ⟨v', hv', hnev⟩ := hex_ext v a b hva hvb hab_ne (hma.trans hmv.symm) (hmb.trans hmv.symm)
          (fun x hx h1 h2 h3 => by rcases (hcl x).mp (hx.trans hmv) with rfl | rfl | rfl | rfl; exact absurd rfl h1; exact absurd rfl h2; exact absurd rfl h3; exact hnotvd)
        obtain ⟨d', hd', hned⟩ := hex_ext d a b hda hdb hab_ne (hma.trans hmd.symm) (hmb.trans hmd.symm)
          (fun x hx h1 h2 h3 => by rcases (hcl x).mp (hx.trans hmd) with rfl | rfl | rfl | rfl; exact fun h => hnotvd h.symm; exact absurd rfl h2; exact absurd rfl h3; exact absurd rfl h1)
        let ev : E_H := mkEdge hv' hnev.symm
        let ed : E_H := mkEdge hd' hned.symm
        have hev_val : ev.1 = s(v, v') := hmkEdge_val hv' hnev.symm
        have hed_val : ed.1 = s(d, d') := hmkEdge_val hd' hned.symm
        have hevd : ev ≠ ed := fun h => by
          have h1 : s(v, v') = s(d, d') := hev_val.symm.trans ((congrArg Subtype.val h).trans hed_val)
          rcases Sym2.eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩
          · exact hvd_ne h'
          · exact hned (by rw [← h', hmv, hmd])
        have hnb_a := neighbor_eq_of_three_distinct G hCubic hva.symm hab hda.symm
          hvb_ne hvd_ne hbd_ne
        have hnb_b := neighbor_eq_of_three_distinct G hCubic hvb.symm hab.symm hdb.symm
          hva_ne hvd_ne had_ne
        have hinc_eq : (Finset.univ.filter fun e : E_H => H.src e = q ∨ H.dst e = q) = {ev, ed} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hinc
            obtain ⟨x, y, hmx, hmy, hxy, heq⟩ := hinc_endpoints hinc
            rcases (hcl x).mp hmx with hxv | hxa | hxb | hxd
            · subst x; left; apply Subtype.ext
              have hy : y = v' := hext_unique v y v' hxy hv' (by rw [hmv]; exact hmy) hnev
              exact heq.trans (hy ▸ hev_val.symm)
            · subst x
              rcases (hnb_a y).mp hxy with rfl | rfl | rfl
              · exact absurd hmv hmy
              · exact absurd hmb hmy
              · exact absurd hmd hmy
            · subst x
              rcases (hnb_b y).mp hxy with rfl | rfl | rfl
              · exact absurd hmv hmy
              · exact absurd hma hmy
              · exact absurd hmd hmy
            · subst x; right; apply Subtype.ext
              have hy : y = d' := hext_unique d y d' hxy hd' (by rw [hmd]; exact hmy) hned
              exact heq.trans (hy ▸ hed_val.symm)
          · rintro (rfl | rfl)
            · simpa [hmv] using hmkEdge_inc hv' hnev.symm
            · simpa [hmd] using hmkEdge_inc hd' hned.symm
        have hpar : ∀ i : Fin 3, inP i ev ↔ inP i ed := by
          intro i
          have hev := hC_even i q
          rw [hmdeg_inc i q] at hev
          have hfilt : ((C i).filter fun e => H.src e = q ∨ H.dst e = q) =
              ({ev, ed} : Finset E_H).filter (· ∈ C i) := by
            ext e
            have h1 : (H.src e = q ∨ H.dst e = q) ↔ e ∈ ({ev, ed} : Finset E_H) := by
              rw [← hinc_eq]; simp
            rw [Finset.mem_filter, Finset.mem_filter, h1, and_comm]
          rw [hfilt] at hev
          have hcnt : (({ev, ed} : Finset E_H).filter (· ∈ C i)).card =
              (if ev ∈ C i then 1 else 0) + (if ed ∈ C i then 1 else 0) := by
            rw [Finset.filter_insert, Finset.filter_singleton]
            by_cases h1 : ev ∈ C i <;> by_cases h2 : ed ∈ C i <;> simp [h1, h2, hevd]
          rw [hcnt] at hev
          rcases hev with ⟨k, hk⟩
          dsimp only [inP]
          by_cases h1 : ev ∈ C i <;> by_cases h2 : ed ∈ C i <;> simp [h1, h2] at hk ⊢ <;> try omega
        let loc : Fin 3 → {x : V // mk x = q} → V := fun i x =>
          if inP i ev then
            (if x.1 = v then v' else if x.1 = d then d' else if x.1 = a then b else a)
          else if i ≠ 2 then
            (if x.1 = v then a else if x.1 = a then v else if x.1 = d then b else d)
          else
            (if x.1 = v then b else if x.1 = b then v else if x.1 = d then a else d)
        refine ⟨loc, ?_, ?_, ?_, ?_⟩
        · intro i ⟨x, hx⟩
          rcases (hcl x).mp hx with rfl | rfl | rfl | rfl <;>
            simp only [loc, hva_ne, hva_ne.symm, hvb_ne, hvb_ne.symm, hvd_ne, hvd_ne.symm,
              hab_ne, hab_ne.symm, had_ne, had_ne.symm, hbd_ne, hbd_ne.symm, ite_true, ite_false] <;>
            split_ifs <;>
            first | exact hv' | exact hd' | exact hva | exact hvb | exact hab | exact hab.symm
                  | exact hva.symm | exact hvb.symm | exact hda | exact hdb | exact hda.symm | exact hdb.symm
        · intro i ⟨x, hx⟩ y hxy hne
          rcases (hcl x).mp hx with hxv | hxa | hxb | hxd
          · subst x
            have hy : y = v' := hext_unique v y v' hxy hv' hne.symm hnev
            subst hy
            have heq : mkEdge hxy hne = ev := Subtype.ext ((hmkEdge_val hxy hne).trans hev_val.symm)
            rw [heq]
            simp only [loc, ite_true]
            constructor
            · intro h; simp [h]
            · intro h; simp only [h, ite_false]; split_ifs <;> assumption
          · subst x
            rcases (hnb_a y).mp hxy with rfl | rfl | rfl
            · exact absurd (hma.trans hmv.symm) hne
            · exact absurd (hma.trans hmb.symm) hne
            · exact absurd (hma.trans hmd.symm) hne
          · subst x
            rcases (hnb_b y).mp hxy with rfl | rfl | rfl
            · exact absurd (hmb.trans hmv.symm) hne
            · exact absurd (hmb.trans hma.symm) hne
            · exact absurd (hmb.trans hmd.symm) hne
          · subst x
            have hy : y = d' := hext_unique d y d' hxy hd' hne.symm hned
            subst hy
            have heq : mkEdge hxy hne = ed := Subtype.ext ((hmkEdge_val hxy hne).trans hed_val.symm)
            rw [heq, ← hpar i]
            simp only [loc, hvd_ne.symm, ite_false, ite_true, had_ne.symm, hbd_ne.symm]
            constructor
            · intro h; simp [h]
            · intro h; simp only [h, ite_false]; split_ifs <;> assumption
        · intro i ⟨x, hx⟩ hloc
          by_cases hp : inP i ev
          · rcases (hcl x).mp hx with hxv | hxa | hxb | hxd <;> subst x <;>
              simp [loc, hp, hva_ne, hva_ne.symm, hvb_ne, hvb_ne.symm, hvd_ne, hvd_ne.symm,
                hab_ne, hab_ne.symm, had_ne, had_ne.symm, hbd_ne, hbd_ne.symm] at hloc ⊢
            · exact absurd (hloc.trans hmv.symm) hnev
            · exact absurd (hloc.trans hmd.symm) hned
          · by_cases hi2 : i = 2
            · subst hi2
              rcases (hcl x).mp hx with hxv | hxa | hxb | hxd <;> subst x <;>
                simp [loc, hp, hva_ne, hva_ne.symm, hvb_ne, hvb_ne.symm, hvd_ne, hvd_ne.symm,
                  hab_ne, hab_ne.symm, had_ne, had_ne.symm, hbd_ne, hbd_ne.symm]
            · rcases (hcl x).mp hx with hxv | hxa | hxb | hxd <;> subst x <;>
                simp [loc, hp, hi2, hva_ne, hva_ne.symm, hvb_ne, hvb_ne.symm, hvd_ne, hvd_ne.symm,
                  hab_ne, hab_ne.symm, had_ne, had_ne.symm, hbd_ne, hbd_ne.symm]
        · intro ⟨x, hx⟩ ⟨h01_eq, h02_eq⟩
          have hne_v'_a : v' ≠ a := fun h => hnev (h ▸ hma.trans hmv.symm)
          have hne_v'_b : v' ≠ b := fun h => hnev (h ▸ hmb.trans hmv.symm)
          have hne_d'_a : d' ≠ a := fun h => hned (h ▸ hma.trans hmd.symm)
          have hne_d'_b : d' ≠ b := fun h => hned (h ▸ hmb.trans hmd.symm)
          have hdia_not3 : ∀ (yT y01 y2 : V),
              yT ≠ y01 → yT ≠ y2 → y01 ≠ y2 →
              ∀ (g : Fin 3 → V),
              (∀ i, g i = if inP i ev then yT else if i ≠ 2 then y01 else y2) →
              ¬ (g 0 = g 1 ∧ g 0 = g 2) := by
            intro yT y01 y2 hT01 hT2 h012 g hg ⟨e01, e02⟩
            by_cases p0 : inP 0 ev
            · have hg0 : g 0 = yT := by simp [hg 0, p0]
              have p1 : inP 1 ev := by
                by_contra h1
                have h1' : ¬ inP 1 ev := fun hp => hp h1
                have := hg 1; rw [← e01, hg0, if_neg h1'] at this
                split_ifs at this; exact hT01 this; exact hT2 this
              have p2 : inP 2 ev := by
                by_contra h2
                have h2' : ¬ inP 2 ev := fun hp => hp h2
                have := hg 2; rw [← e02, hg0, if_neg h2'] at this
                split_ifs at this; exact hT01 this; exact hT2 this
              exact hinP_inter ev ⟨p0, p1, p2⟩
            · have hg0 : g 0 = y01 := by simp [hg 0, p0]
              have := hg 2; rw [← e02, hg0] at this
              by_cases p2 : inP 2 ev
              · rw [if_pos p2] at this; exact hT01 this.symm
              · rw [if_neg p2] at this; simp at this; exact h012 this
          rcases (hcl x).mp hx with hxv | hxa | hxb | hxd <;> subst x
          · exact hdia_not3 v' a b hne_v'_a hne_v'_b hab_ne (fun i => loc i ⟨v, hx⟩)
              (fun i => by
                dsimp only [loc]
                by_cases h1 : inP i ev
                · rw [if_pos h1, if_pos h1, if_pos rfl]
                · rw [if_neg h1, if_neg h1]
                  by_cases h2 : i ≠ 2
                  · rw [if_pos h2, if_pos h2, if_pos rfl]
                  · rw [if_neg h2, if_neg h2, if_pos rfl]) ⟨h01_eq, h02_eq⟩
          · exact hdia_not3 b v d hvb_ne.symm hbd_ne hvd_ne (fun i => loc i ⟨a, hx⟩)
              (fun i => by
                dsimp only [loc]
                by_cases h1 : inP i ev
                · rw [if_pos h1, if_pos h1, if_neg hva_ne.symm, if_neg had_ne, if_pos rfl]
                · rw [if_neg h1, if_neg h1]
                  by_cases h2 : i ≠ 2
                  · rw [if_pos h2, if_pos h2, if_neg hva_ne.symm, if_pos rfl]
                  · rw [if_neg h2, if_neg h2, if_neg hva_ne.symm, if_neg hab_ne, if_neg had_ne]) ⟨h01_eq, h02_eq⟩
          · exact hdia_not3 a d v had_ne hva_ne.symm hvd_ne.symm (fun i => loc i ⟨b, hx⟩)
              (fun i => by
                dsimp only [loc]
                by_cases h1 : inP i ev
                · rw [if_pos h1, if_pos h1, if_neg hvb_ne.symm, if_neg hbd_ne, if_neg hab_ne.symm]
                · rw [if_neg h1, if_neg h1]
                  by_cases h2 : i ≠ 2
                  · rw [if_pos h2, if_pos h2, if_neg hvb_ne.symm, if_neg hab_ne.symm, if_neg hbd_ne]
                  · rw [if_neg h2, if_neg h2, if_neg hvb_ne.symm, if_pos rfl]) ⟨h01_eq, h02_eq⟩
          · exact hdia_not3 d' b a hne_d'_b hne_d'_a hab_ne.symm (fun i => loc i ⟨d, hx⟩)
              (fun i => by
                dsimp only [loc]
                by_cases h1 : inP i ev
                · rw [if_pos h1, if_pos h1, if_neg hvd_ne.symm, if_pos rfl]
                · rw [if_neg h1, if_neg h1]
                  by_cases h2 : i ≠ 2
                  · rw [if_pos h2, if_pos h2, if_neg hvd_ne.symm, if_neg had_ne.symm, if_pos rfl]
                  · rw [if_neg h2, if_neg h2, if_neg hvd_ne.symm, if_neg hbd_ne.symm, if_pos rfl]) ⟨h01_eq, h02_eq⟩
    -- Stitch the local involutions across all clusters q : Q
    let locF : (q : Q) → Fin 3 → {x : V // mk x = q} → V :=
      fun q => Classical.choose (hcluster_local q)
    have hloc_spec : ∀ q : Q,
        (∀ i x, G.Adj x.1 (locF q i x)) ∧
        (∀ i x y (hxy : G.Adj x.1 y) (hne : mk x.1 ≠ mk y),
          (inP i (mkEdge hxy hne) → locF q i x = y) ∧
          (¬ inP i (mkEdge hxy hne) → mk (locF q i x) = q)) ∧
        (∀ i (x : {x : V // mk x = q}), ∀ (hloc : mk (locF q i x) = q),
          locF q i ⟨locF q i x, hloc⟩ = x.1) ∧
        (∀ x, ¬ (locF q 0 x = locF q 1 x ∧ locF q 0 x = locF q 2 x)) :=
      fun q => Classical.choose_spec (hcluster_local q)
    let f : Fin 3 → V → V := fun i x => locF (mk x) i ⟨x, rfl⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i x
      exact (hloc_spec (mk x)).1 i ⟨x, rfl⟩
    · intro i x
      let y := f i x
      have hxy : G.Adj x y := (hloc_spec (mk x)).1 i ⟨x, rfl⟩
      have hloc_cast : ∀ {q₁ q₂ : Q} (hq : q₁ = q₂) (z : {u : V // mk u = q₁}),
          locF q₁ i z = locF q₂ i ⟨z.1, z.2.trans hq⟩ := by
        rintro q₁ _ rfl z; rfl
      by_cases hsame : mk y = mk x
      · change locF (mk y) i ⟨y, rfl⟩ = x
        rw [hloc_cast hsame ⟨y, rfl⟩]
        exact (hloc_spec (mk x)).2.2.1 i ⟨x, rfl⟩ hsame
      · have hin : inP i (mkEdge hxy (Ne.symm hsame)) := by
          by_contra hnot
          have hnot' : ¬ inP i (mkEdge hxy (Ne.symm hsame)) := fun hp => hp hnot
          exact hsame (((hloc_spec (mk x)).2.1 i ⟨x, rfl⟩ y hxy (Ne.symm hsame)).2 hnot')
        have hin' : inP i (mkEdge hxy.symm hsame) := by
          rwa [← hmkEdge_symm hxy (Ne.symm hsame)]
        exact ((hloc_spec (mk y)).2.1 i ⟨y, rfl⟩ x hxy.symm hsame).1 hin'
    · intro x
      exact (hloc_spec (mk x)).2.2.2 ⟨x, rfl⟩

private lemma clawFree_all {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hCubic : ∀ v, G.degree v = 3)
    (hBridge : G.IsBridgeless)
    (hTri : ∀ v, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) :
    ∃ f : Fin 3 → V → V,
      (∀ i v, G.Adj v (f i v)) ∧
      (∀ i v, f i (f i v) = v) ∧
      (∀ v, ¬ (f 0 v = f 1 v ∧ f 0 v = f 2 v)) := by
  -- Apply clawFree_connected to each connected component of G
  have hcomp : ∀ c : G.ConnectedComponent,
      ∃ fc : Fin 3 → {v : V // G.connectedComponentMk v = c} → {v : V // G.connectedComponentMk v = c},
        (∀ i v, G.Adj v.1 (fc i v).1) ∧
        (∀ i v, fc i (fc i v) = v) ∧
        (∀ v, ¬ (fc 0 v = fc 1 v ∧ fc 0 v = fc 2 v)) := by
    intro c
    let Vc := {v : V // G.connectedComponentMk v = c}
    let Gc : SimpleGraph Vc :=
      { Adj := fun x y => G.Adj x.1 y.1
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun x h => G.loopless.irrefl x.1 h⟩ }
    have hVc_ne : Nonempty Vc := by
      obtain ⟨v, hv⟩ := c.exists_rep
      exact ⟨⟨v, hv⟩⟩
    have hGc_conn : Gc.Connected := by
      haveI : Nonempty Vc := hVc_ne
      refine ⟨fun x y => ?_⟩
      have hreach : G.Reachable x.1 y.1 :=
        SimpleGraph.ConnectedComponent.exact (x.2.trans y.2.symm)
      obtain ⟨p⟩ := hreach
      suffices h : ∀ {a b : V} (q : G.Walk a b) (ha : G.connectedComponentMk a = c),
          Gc.Reachable ⟨a, ha⟩ ⟨b, (SimpleGraph.ConnectedComponent.sound q.reachable).symm.trans ha⟩ from by
        simpa using h p x.2
      intro a b q ha
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v w huv q' ih =>
        have hv : G.connectedComponentMk v = c :=
          (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huv)).symm.trans ha
        exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable huv) (ih hv)
    have hGc_cubic : ∀ x : Vc, Gc.degree x = 3 := by
      intro x
      have hcard : (Gc.neighborFinset x).card = (G.neighborFinset x.1).card := by
        refine Finset.card_bij (fun y _ => y.1)
          (fun y hy => (G.mem_neighborFinset x.1 y.1).mpr ((Gc.mem_neighborFinset x y).mp hy))
          (fun y _ z _ h => Subtype.ext h)
          (fun w hw => ?_)
        have hadj : G.Adj x.1 w := (G.mem_neighborFinset x.1 w).mp hw
        have hwc : G.connectedComponentMk w = c :=
          (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans x.2
        exact ⟨⟨w, hwc⟩, (Gc.mem_neighborFinset x ⟨w, hwc⟩).mpr hadj, rfl⟩
      rw [SimpleGraph.degree, hcard]
      exact hCubic x.1
    have hGc_bridge : Gc.IsBridgeless := by
      intro e he hbr
      induction e using Sym2.ind with | _ x y =>
      have hadj : G.Adj x.1 y.1 := he
      have hnb : ¬ G.IsBridge s(x.1, y.1) := hBridge s(x.1, y.1) hadj
      rw [SimpleGraph.isBridge_iff] at hbr hnb
      apply hbr
      obtain ⟨p⟩ := not_not.mp hnb
      suffices h : ∀ {a b : V} (q : (G.deleteEdges {s(x.1, y.1)}).Walk a b)
          (ha : G.connectedComponentMk a = c),
          (Gc.deleteEdges {s(x, y)}).Reachable ⟨a, ha⟩
            ⟨b, (SimpleGraph.ConnectedComponent.sound
              ((q.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))).reachable)).symm.trans ha⟩ from by
        simpa using h p x.2
      intro a b q ha
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v w huv q' ih =>
        have huvG : G.Adj u v := huv.1
        have hv : G.connectedComponentMk v = c :=
          (SimpleGraph.ConnectedComponent.sound huvG.reachable).symm.trans ha
        have huv' : (Gc.deleteEdges {s(x, y)}).Adj ⟨u, ha⟩ ⟨v, hv⟩ := by
          refine ⟨huvG, fun hmem => huv.2 ?_⟩
          rw [SimpleGraph.fromEdgeSet_adj] at hmem ⊢
          refine ⟨?_, G.ne_of_adj huvG⟩
          rw [Set.mem_singleton_iff] at hmem ⊢
          rcases Sym2.eq_iff.mp hmem.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h1' : u = x.1 := congrArg Subtype.val h1
            have h2' : v = y.1 := congrArg Subtype.val h2
            rw [h1', h2']
          · have h1' : u = y.1 := congrArg Subtype.val h1
            have h2' : v = x.1 := congrArg Subtype.val h2
            rw [h1', h2', Sym2.eq_swap]
        exact SimpleGraph.Reachable.trans huv'.reachable (ih hv)
    have hGc_tri : ∀ x : Vc, ∃ a b : Vc, Gc.Adj x a ∧ Gc.Adj x b ∧ Gc.Adj a b := by
      intro x
      obtain ⟨a, b, hxa, hxb, hab⟩ := hTri x.1
      have ha : G.connectedComponentMk a = c :=
        (SimpleGraph.ConnectedComponent.sound hxa.reachable).symm.trans x.2
      have hb : G.connectedComponentMk b = c :=
        (SimpleGraph.ConnectedComponent.sound hxb.reachable).symm.trans x.2
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hxa, hxb, hab⟩
    exact clawFree_connected Gc hGc_conn hGc_cubic hGc_bridge hGc_tri
  let fc : (c : G.ConnectedComponent) → Fin 3 →
      {v : V // G.connectedComponentMk v = c} → {v : V // G.connectedComponentMk v = c} :=
    fun c => Classical.choose (hcomp c)
  have hfc_spec : ∀ c,
      (∀ i v, G.Adj v.1 (fc c i v).1) ∧
      (∀ i v, fc c i (fc c i v) = v) ∧
      (∀ v, ¬ (fc c 0 v = fc c 1 v ∧ fc c 0 v = fc c 2 v)) :=
    fun c => Classical.choose_spec (hcomp c)
  let f : Fin 3 → V → V := fun i v => (fc (G.connectedComponentMk v) i ⟨v, rfl⟩).1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i v
    exact (hfc_spec (G.connectedComponentMk v)).1 i ⟨v, rfl⟩
  · intro i v
    let c := G.connectedComponentMk v
    let w := fc c i ⟨v, rfl⟩
    have hwc : G.connectedComponentMk w.1 = c := w.2
    have hfc_cast : ∀ {c₁ c₂ : G.ConnectedComponent} (h : c₁ = c₂)
        (x : {u : V // G.connectedComponentMk u = c₁}),
        (fc c₁ i x).1 = (fc c₂ i ⟨x.1, x.2.trans h⟩).1 := by
      rintro c₁ _ rfl x; rfl
    change (fc (G.connectedComponentMk w.1) i ⟨w.1, rfl⟩).1 = v
    rw [hfc_cast hwc ⟨w.1, rfl⟩]
    exact congrArg Subtype.val ((hfc_spec c).2.1 i ⟨v, rfl⟩)
  · intro v ⟨h01, h02⟩
    apply (hfc_spec (G.connectedComponentMk v)).2.2 ⟨v, rfl⟩
    exact ⟨Subtype.ext h01, Subtype.ext h02⟩

end ClawFree

end OMA.FanRaspaudR3H1

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3.H1 := by
  intro V _ _ G _ hCubic hBridge hTri
  obtain ⟨f, hadj, hinv, hnot3⟩ := OMA.FanRaspaudR3H1.clawFree_all G hCubic hBridge hTri
  refine ⟨fun i => OMA.FanRaspaudR3H1.subgraphOfInvolution G (f i) (hadj i) (hinv i), ?_, ?_⟩
  · intro i
    exact OMA.FanRaspaudR3H1.subgraphOfInvolution_isPerfectMatching G (f i) (hadj i) (hinv i)
  · intro e ⟨h0, h1, h2⟩
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.Subgraph.mem_edgeSet] at h0 h1 h2
    have h0' : f 0 u = v := h0
    have h1' : f 1 u = v := h1
    have h2' : f 2 u = v := h2
    exact hnot3 u ⟨h0'.trans h1'.symm, h0'.trans h2'.symm⟩

