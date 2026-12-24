import OMAReductions.R_opg_kriesells_conjecture_R1_H1_R1
-- Step opg-kriesells-conjecture.R1.H1.R1.H1
-- Credit: @mjkang-estrella
-- Tutte–Nash-Williams packing theorem, formalized by maha1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud.R3.H1.lean#L10-L1001 (via LTS Wiki)
namespace OMA.KriesellPacking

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
private noncomputable def cutSize {V E : Type*} [Fintype E] [DecidableEq V]
    (H : MGraph V E) (S : Finset V) : ℕ :=
  (Finset.univ.filter fun e : E =>
    (H.src e ∈ S ∧ H.dst e ∉ S) ∨ (H.src e ∉ S ∧ H.dst e ∈ S)).card
end MGraphBasics
-- Partition double count adapted from maha1, same source, lines 1566–1642.
private lemma partitions {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (H : MGraph V E)
    (hc : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 4 ≤ cutSize H S)
    (P : Setoid V) : 2 * (Fintype.card (Quotient P) - 1) ≤
      (Finset.univ.filter fun e : E => ¬ P.r (H.src e) (H.dst e)).card := by
  by_cases hq1 : Fintype.card (Quotient P) ≤ 1
  · have : Fintype.card (Quotient P) - 1 = 0 := by omega
    rw [this, mul_zero]; exact Nat.zero_le _
  · -- Every equivalence class B has cutSize H B ≥ 4
    let block : Quotient P → Finset V := fun q => Finset.univ.filter fun v => Quotient.mk P v = q
    have hblock_cut : ∀ q : Quotient P, 4 ≤ cutSize H (block q) := by
      intro q
      apply hc (block q)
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
    have hsum_ge : 4 * Fintype.card (Quotient P) ≤ ∑ q : Quotient P, cutSize H (block q) := by
      calc 4 * Fintype.card (Quotient P)
          = ∑ _q : Quotient P, 4 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ q : Quotient P, cutSize H (block q) := Finset.sum_le_sum (fun q _ => hblock_cut q)
    change 2 * (Fintype.card (Quotient P) - 1) ≤ crossH.card
    omega

open SimpleGraph OMA.S_opg_kriesells_conjecture

-- A walk leaving S supplies an actual edge in its list, so disjoint walks
-- give distinct witnesses even when the orientations of the edges differ.
private lemma exits {V : Type} {G : SimpleGraph V} (S : Finset V)
    {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ s(x,y) ∈ p.edges := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab p ih =>
    by_cases hb : b ∈ S
    · obtain ⟨x,hx,y,hy,hxy,he⟩ := ih hb hv
      exact ⟨x,hx,y,hy,hxy,by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ he⟩
    · exact ⟨a,hu,b,hb,hab,by rw [Walk.edges_cons]; exact List.mem_cons_self⟩

private lemma four {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (H : MGraph V G.edgeSet)
    (rep : ∀ e, s(H.src e,H.dst e) = e.val)
    (paths : ∀ u v, HasEdgeDisjointPaths G u v 4)
    (S : Finset V) (hne : S.Nonempty) (hproper : S ≠ univ) : 4 ≤ cutSize H S := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨v,hv⟩ : ∃ v, v ∉ S := by
    by_contra! h
    exact hproper (Finset.eq_univ_of_forall h)
  obtain ⟨P,_,hd⟩ := paths u v
  choose x hx y hy ha hm using fun i => exits S (P i) hu hv
  let f : Fin 4 → G.edgeSet := fun i => ⟨s(x i,y i),ha i⟩
  have inj : Function.Injective f := by
    intro i j hij
    by_contra h
    have he : (f i).val ∈ (P i).edges := hm i
    rw [hij] at he
    exact hd i j h he (hm j)
  unfold cutSize
  rw [← Fintype.card_fin 4, ← Finset.card_univ, ← Finset.card_image_of_injective _ inj]
  apply Finset.card_le_card
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have heq : s(H.src (f i), H.dst (f i)) = s(x i,y i) := rep _
  rcases Sym2.eq_iff.mp heq with ⟨hs,hdst⟩ | ⟨hs,hdst⟩
  · rw [hs,hdst]; exact Or.inl ⟨hx i,hy i⟩
  · rw [hs,hdst]; exact Or.inr ⟨hy i,hx i⟩

-- A connected packed forest must cross the given cut.
private lemma crosses {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (H : MGraph V E) (F : Finset E) (h : numComp H F = 1)
    (S : Set V) (u v : V) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ e ∈ F, (H.src e ∈ S ∧ H.dst e ∉ S) ∨ (H.dst e ∈ S ∧ H.src e ∉ S) := by
  haveI : Subsingleton (Quotient (mreachSetoid H F)) :=
    Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h)
  have hr : MReach H F u v := Quotient.exact
    (Subsingleton.elim (Quotient.mk (mreachSetoid H F) u) (Quotient.mk _ v))
  by_contra hn
  apply hv
  clear hv
  induction hr with
  | refl => exact hu
  | @tail b c _ hbc ih =>
    by_contra hc
    obtain ⟨e,he,⟨hs,hd⟩ | ⟨hs,hd⟩⟩ := hbc
    · exact hn ⟨e,he,Or.inl ⟨hs.symm ▸ ih,hd.symm ▸ hc⟩⟩
    · exact hn ⟨e,he,Or.inr ⟨hd.symm ▸ ih,hs.symm ▸ hc⟩⟩

end OMA.KriesellPacking

open OMA.KriesellPacking SimpleGraph

theorem OMA.solution : OMA.R_opg_kriesells_conjecture_R1_H1_R1.H1 := by
  classical
  intro V _ G hn paths
  haveI : Nonempty V := ⟨hn.choose⟩
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  have reprs : ∀ e : Sym2 V, ∃ x y, s(x,y) = e := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,rfl⟩
  choose a b hab using reprs
  let H : MGraph V G.edgeSet := ⟨fun e => a e.val, fun e => b e.val⟩
  have rep : ∀ e, s(H.src e,H.dst e) = e.val := fun e => hab e.val
  obtain ⟨F,_,conn,disj⟩ := tutte_nash_williams H 2
    (partitions H (four G H rep (fun u v => paths u trivial v trivial)))
  let c : Sym2 V → Fin 2 := fun z => if ∃ e ∈ F 0, e.val = z then 0 else 1
  have col (i : Fin 2) (e : G.edgeSet) (he : e ∈ F i) : c e.val = i := by
    unfold c
    split
    · next h =>
        obtain ⟨d,hd,heq⟩ := h
        by_contra hi
        exact Finset.disjoint_left.mp (disj 0 i hi) (Subtype.ext heq ▸ hd) he
    · next h =>
        have : i ≠ 0 := by rintro rfl; exact h ⟨e,he,rfl⟩
        omega
  refine ⟨c, ?_⟩
  intro i S hu hv
  obtain ⟨u,_,hu⟩ := hu
  obtain ⟨v,_,hv⟩ := hv
  obtain ⟨e,he,hs⟩ := crosses H (F i) (conn i) S u v hu hv
  have adj : G.Adj (H.src e) (H.dst e) := by
    rw [← SimpleGraph.mem_edgeSet, rep]; exact e.property
  have hc : c s(H.src e,H.dst e) = i := by rw [rep]; exact col i e he
  rcases hs with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · exact ⟨_,hx,_,hy,adj,hc⟩
  · exact ⟨_,hy,_,hx,adj.symm,by rw [Sym2.eq_swap]; exact hc⟩
