import OMAStatements.S_arxiv_1806_09209

namespace Arxiv180609209

/-! ### Public definitions -/

def FinDigraph : Type := Σ n : ℕ, Digraph (Fin (n + 1))

def IsIsoRel (G H : FinDigraph) : Prop :=
  ∃ e : Fin (G.1 + 1) ≃ Fin (H.1 + 1), ∀ a b, G.2.Adj a b ↔ H.2.Adj (e a) (e b)

def IsSubstructure (G H : FinDigraph) : Prop :=
  ∃ f : Fin (G.1 + 1) → Fin (H.1 + 1), Function.Injective f ∧
    ∀ a b, G.2.Adj a b ↔ H.2.Adj (f a) (f b)

def D : Type := Quot IsIsoRel

def SubLE (x y : D) : Prop :=
  ∃ G H : FinDigraph, Quot.mk _ G = x ∧ Quot.mk _ H = y ∧ IsSubstructure G H

def vertexCount : D → ℕ :=
  Quot.lift (fun G : FinDigraph => G.1 + 1) fun G H ⟨e, _⟩ =>
    (Fintype.card_fin (G.1 + 1)).symm.trans
      ((Fintype.card_congr e).trans (Fintype.card_fin (H.1 + 1)))

abbrev N : Type := (Fin 4 → Multiplicative (ZMod 2)) × Equiv.Perm (Fin 4)

def coordSwap : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

def alphaOne : N ≃* N where
  toFun x := (fun i => x.1 (coordSwap i), Equiv.swap 1 2 * x.2 * Equiv.swap 1 2)
  invFun x := (fun i => x.1 (coordSwap i), Equiv.swap 1 2 * x.2 * Equiv.swap 1 2)
  left_inv x := Prod.ext
    (funext fun ⟨i, hi⟩ => congr_arg x.1
      (match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl))
    (Equiv.ext fun k => by simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self])
  right_inv x := Prod.ext
    (funext fun ⟨i, hi⟩ => congr_arg x.1
      (match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl))
    (Equiv.ext fun k => by simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self])
  map_mul' x y := Prod.ext rfl
    (Equiv.ext fun k => by simp only [Prod.snd_mul, Equiv.Perm.mul_apply, Equiv.swap_apply_self])

def alpha : Multiplicative (ZMod 2) →* MulAut N where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else alphaOne
  map_one' := if_pos rfl
  map_mul' g h :=
    (show ∀ a b : ZMod 2,
        (if a + b = 0 then (1 : MulAut N) else alphaOne) =
          (if a = 0 then 1 else alphaOne) * (if b = 0 then 1 else alphaOne) from
      fun ⟨a, ha⟩ ⟨b, hb⟩ =>
        match a, ha, b, hb with
        | 0, _, 0, _ => (one_mul (1 : MulAut N)).symm
        | 0, _, 1, _ => (one_mul (alphaOne : MulAut N)).symm
        | 1, _, 0, _ => (mul_one (alphaOne : MulAut N)).symm
        | 1, _, 1, _ => MulEquiv.ext fun x => (alphaOne.left_inv x).symm)
      (Multiplicative.toAdd g) (Multiplicative.toAdd h)

/-! ### Section 1: Arbitrary-type digraph models, poset grading, and the 768-element action -/

private structure Model where
  V : Type
  instFin : Fintype V
  instNe : Nonempty V
  adj : V → V → Prop

private lemma coordSwap_invol (i : Fin 4) : coordSwap (coordSwap i) = i :=
  match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

private def ModelEmbed (M₁ M₂ : Model) : Prop :=
  ∃ f : M₁.V → M₂.V, Function.Injective f ∧ ∀ a b, M₁.adj a b ↔ M₂.adj (f a) (f b)

private def ModelIso (M₁ M₂ : Model) : Prop :=
  ∃ e : M₁.V ≃ M₂.V, ∀ a b, M₁.adj a b ↔ M₂.adj (e a) (e b)

private def Model.card (M : Model) : ℕ := @Fintype.card M.V M.instFin

private lemma Model.card_pos (M : Model) : 0 < M.card :=
  @Fintype.card_pos M.V M.instFin M.instNe

private def ofFinDigraph (G : FinDigraph) : Model :=
  ⟨Fin (G.1 + 1), inferInstance, inferInstance, G.2.Adj⟩

private noncomputable def Model.toFin (M : Model) : FinDigraph :=
  let e : Fin (M.card - 1 + 1) ≃ M.V :=
    (@Fintype.equivFinOfCardEq M.V M.instFin (M.card - 1 + 1)
      (Nat.sub_add_cancel M.card_pos).symm).symm
  ⟨M.card - 1, ⟨fun a b => M.adj (e a) (e b)⟩⟩

private noncomputable def Model.toD (M : Model) : D :=
  Quot.mk IsIsoRel M.toFin

private lemma model_toFin_iso (M : Model) : ModelIso (ofFinDigraph M.toFin) M :=
  ⟨(@Fintype.equivFinOfCardEq M.V M.instFin (M.card - 1 + 1)
      (Nat.sub_add_cancel M.card_pos).symm).symm,
   fun _ _ => Iff.rfl⟩

private lemma isIsoRel_refl (G : FinDigraph) : IsIsoRel G G :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

private lemma isIsoRel_symm {G H : FinDigraph} : IsIsoRel G H → IsIsoRel H G :=
  fun ⟨e, he⟩ => ⟨e.symm, fun a b => by
    simpa only [Equiv.apply_symm_apply] using (he (e.symm a) (e.symm b)).symm⟩

private lemma isIsoRel_trans {G H K : FinDigraph} :
    IsIsoRel G H → IsIsoRel H K → IsIsoRel G K :=
  fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ => ⟨e₁.trans e₂, fun a b => (h₁ a b).trans (h₂ (e₁ a) (e₁ b))⟩

private lemma quot_eq_iff_isIsoRel (G H : FinDigraph) :
    Quot.mk IsIsoRel G = Quot.mk IsIsoRel H ↔ IsIsoRel G H := by
  refine ⟨?_, Quot.sound⟩
  have heqv : Equivalence IsIsoRel := ⟨isIsoRel_refl, isIsoRel_symm, isIsoRel_trans⟩
  intro h
  exact @Quotient.exact FinDigraph ⟨IsIsoRel, heqv⟩ G H h

private lemma modelEmbed_refl (M : Model) : ModelEmbed M M :=
  ⟨id, Function.injective_id, fun _ _ => Iff.rfl⟩

private lemma modelEmbed_trans {M₁ M₂ M₃ : Model} :
    ModelEmbed M₁ M₂ → ModelEmbed M₂ M₃ → ModelEmbed M₁ M₃ :=
  fun ⟨f, hf, hfa⟩ ⟨g, hg, hga⟩ =>
    ⟨g ∘ f, hg.comp hf, fun a b => (hfa a b).trans (hga (f a) (f b))⟩

private lemma modelIso_refl (M : Model) : ModelIso M M :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

private lemma modelIso_symm {M₁ M₂ : Model} : ModelIso M₁ M₂ → ModelIso M₂ M₁ :=
  fun ⟨e, he⟩ => ⟨e.symm, fun a b => by
    simpa only [Equiv.apply_symm_apply] using (he (e.symm a) (e.symm b)).symm⟩

private lemma modelIso_trans {M₁ M₂ M₃ : Model} :
    ModelIso M₁ M₂ → ModelIso M₂ M₃ → ModelIso M₁ M₃ :=
  fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ => ⟨e₁.trans e₂, fun a b => (h₁ a b).trans (h₂ (e₁ a) (e₁ b))⟩

private lemma modelEmbed_of_iso {M₁ M₂ : Model} : ModelIso M₁ M₂ → ModelEmbed M₁ M₂ :=
  fun ⟨e, he⟩ => ⟨e, e.injective, he⟩

private lemma modelEmbed_card_le {M₁ M₂ : Model} (h : ModelEmbed M₁ M₂) :
    M₁.card ≤ M₂.card := by
  rcases h with ⟨f, hf, _⟩
  exact @Fintype.card_le_of_injective M₁.V M₂.V M₁.instFin M₂.instFin f hf

private lemma modelIso_card_eq {M₁ M₂ : Model} (h : ModelIso M₁ M₂) :
    M₁.card = M₂.card := by
  rcases h with ⟨e, _⟩
  exact @Fintype.card_congr M₁.V M₂.V M₁.instFin M₂.instFin e

private lemma modelIso_of_embed_of_card_eq {M₁ M₂ : Model}
    (h : ModelEmbed M₁ M₂) (hc : M₁.card = M₂.card) : ModelIso M₁ M₂ := by
  rcases h with ⟨f, hf, hfa⟩
  have hbij : Function.Bijective f :=
    (@Fintype.bijective_iff_injective_and_card M₁.V M₂.V M₁.instFin M₂.instFin f).2 ⟨hf, hc⟩
  exact ⟨Equiv.ofBijective f hbij, hfa⟩

private lemma model_toD_eq_iff (M₁ M₂ : Model) : M₁.toD = M₂.toD ↔ ModelIso M₁ M₂ := by
  change Quot.mk IsIsoRel M₁.toFin = Quot.mk IsIsoRel M₂.toFin ↔ ModelIso M₁ M₂
  rw [quot_eq_iff_isIsoRel]
  rcases model_toFin_iso M₁ with ⟨e₁, h₁⟩
  rcases model_toFin_iso M₂ with ⟨e₂, h₂⟩
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e₁.symm.trans (e.trans e₂), fun a b => ?_⟩
    have ha := (h₁ (e₁.symm a) (e₁.symm b)).symm
    simp only [Equiv.apply_symm_apply] at ha
    exact ha.trans ((he _ _).trans (h₂ _ _))
  · rintro ⟨e, he⟩
    refine ⟨e₁.trans (e.trans e₂.symm), fun a b => (h₁ a b).trans ((he _ _).trans ?_)⟩
    have hb := (h₂ (e₂.symm (e (e₁ a))) (e₂.symm (e (e₁ b)))).symm
    simp only [Equiv.apply_symm_apply] at hb
    exact hb

private lemma ofFinDigraph_toD (G : FinDigraph) : (ofFinDigraph G).toD = Quot.mk IsIsoRel G :=
  Quot.sound (model_toFin_iso (ofFinDigraph G))

private lemma exists_model (x : D) : ∃ M : Model, M.toD = x := by
  rcases Quot.exists_rep x with ⟨G, rfl⟩
  exact ⟨ofFinDigraph G, ofFinDigraph_toD G⟩

private lemma vertexCount_toD (M : Model) : vertexCount M.toD = M.card := by
  dsimp only [Model.toD, vertexCount]
  exact Nat.sub_add_cancel M.card_pos

private lemma vertexCount_pos (x : D) : 0 < vertexCount x := by
  rcases exists_model x with ⟨M, rfl⟩
  rw [vertexCount_toD]
  exact M.card_pos

private lemma subLE_quot_iff (G H : FinDigraph) :
    SubLE (Quot.mk IsIsoRel G) (Quot.mk IsIsoRel H) ↔ IsSubstructure G H := by
  constructor
  · rintro ⟨G', H', hG, hH, f, hf, hfa⟩
    rcases (quot_eq_iff_isIsoRel G' G).1 hG with ⟨eG, heG⟩
    rcases (quot_eq_iff_isIsoRel H' H).1 hH with ⟨eH, heH⟩
    refine ⟨eH ∘ f ∘ eG.symm, eH.injective.comp (hf.comp eG.symm.injective), fun a b => ?_⟩
    have h1 := (heG (eG.symm a) (eG.symm b)).symm
    simp only [Equiv.apply_symm_apply] at h1
    exact h1.trans ((hfa _ _).trans (heH _ _))
  · exact fun h => ⟨G, H, rfl, rfl, h⟩

private lemma model_subLE_iff (M₁ M₂ : Model) :
    SubLE M₁.toD M₂.toD ↔ ModelEmbed M₁ M₂ := by
  change SubLE (Quot.mk IsIsoRel M₁.toFin) (Quot.mk IsIsoRel M₂.toFin) ↔ ModelEmbed M₁ M₂
  rw [subLE_quot_iff]
  rcases model_toFin_iso M₁ with ⟨e₁, h₁⟩
  rcases model_toFin_iso M₂ with ⟨e₂, h₂⟩
  constructor
  · rintro ⟨f, hf, hfa⟩
    refine ⟨e₂ ∘ f ∘ e₁.symm, e₂.injective.comp (hf.comp e₁.symm.injective), fun a b => ?_⟩
    have ha := (h₁ (e₁.symm a) (e₁.symm b)).symm
    simp only [Equiv.apply_symm_apply] at ha
    exact ha.trans ((hfa _ _).trans (h₂ _ _))
  · rintro ⟨f, hf, hfa⟩
    refine ⟨e₂.symm ∘ f ∘ e₁, e₂.symm.injective.comp (hf.comp e₁.injective), fun a b => ?_⟩
    refine (h₁ a b).trans ((hfa _ _).trans ?_)
    have hb := (h₂ (e₂.symm (f (e₁ a))) (e₂.symm (f (e₁ b)))).symm
    simp only [Equiv.apply_symm_apply] at hb
    exact hb

private noncomputable def Model.induce (M : Model) (S : Set M.V) (hne : S.Nonempty) : Model :=
  ⟨{v : M.V // v ∈ S},
   @Subtype.fintype M.V (· ∈ S) (fun v => Classical.propDecidable (v ∈ S)) M.instFin,
   let ⟨v, hv⟩ := hne; ⟨⟨v, hv⟩⟩,
   fun a b => M.adj a.1 b.1⟩

private lemma Model.induce_embed (M : Model) (S : Set M.V) (hne : S.Nonempty) :
    ModelEmbed (M.induce S hne) M :=
  ⟨Subtype.val, Subtype.val_injective, fun _ _ => Iff.rfl⟩

private lemma Model.card_induce_compl_singleton (M : Model) (v : M.V)
    (hne : ({w : M.V | w ≠ v}).Nonempty) :
    (M.induce {w : M.V | w ≠ v} hne).card + 1 = M.card := by
  let _ : Fintype M.V := M.instFin
  let _ : DecidableEq M.V := Classical.decEq M.V
  let I := M.induce {w : M.V | w ≠ v} hne
  let _ : Fintype I.V := I.instFin
  have hcard : Fintype.card (Option I.V) = Fintype.card M.V :=
    Fintype.card_congr
      { toFun := fun o => match o with | none => v | some u => u.1
        invFun := fun w => if h : w = v then none else some ⟨w, h⟩
        left_inv := fun o => by
          cases o with
          | none => simp
          | some u => exact dif_neg u.2
        right_inv := fun w => by
          by_cases h : w = v
          · subst h; simp
          · simp [dif_neg h] }
  rw [Fintype.card_option] at hcard
  exact hcard

private lemma subLE_refl (x : D) : SubLE x x := by
  rcases exists_model x with ⟨M, rfl⟩
  exact (model_subLE_iff M M).2 (modelEmbed_refl M)

private lemma subLE_trans {x y z : D} (h1 : SubLE x y) (h2 : SubLE y z) : SubLE x z := by
  rcases exists_model x with ⟨M₁, rfl⟩
  rcases exists_model y with ⟨M₂, rfl⟩
  rcases exists_model z with ⟨M₃, rfl⟩
  exact (model_subLE_iff M₁ M₃).2
    (modelEmbed_trans ((model_subLE_iff M₁ M₂).1 h1) ((model_subLE_iff M₂ M₃).1 h2))

private lemma subLE_vertexCount_le {x y : D} (h : SubLE x y) :
    vertexCount x ≤ vertexCount y := by
  rcases exists_model x with ⟨M₁, rfl⟩
  rcases exists_model y with ⟨M₂, rfl⟩
  rw [vertexCount_toD, vertexCount_toD]
  exact modelEmbed_card_le ((model_subLE_iff M₁ M₂).1 h)

private lemma eq_of_subLE_of_vertexCount_eq {x y : D} (h : SubLE x y)
    (hc : vertexCount x = vertexCount y) : x = y := by
  rcases exists_model x with ⟨M₁, rfl⟩
  rcases exists_model y with ⟨M₂, rfl⟩
  rw [vertexCount_toD, vertexCount_toD] at hc
  exact (model_toD_eq_iff M₁ M₂).2 (modelIso_of_embed_of_card_eq ((model_subLE_iff M₁ M₂).1 h) hc)

private lemma subLE_antisymm {x y : D} (h1 : SubLE x y) (h2 : SubLE y x) : x = y :=
  eq_of_subLE_of_vertexCount_eq h1
    (Nat.le_antisymm (subLE_vertexCount_le h1) (subLE_vertexCount_le h2))

private def SubLt (x y : D) : Prop := SubLE x y ∧ x ≠ y

private lemma subLt_iff (x y : D) :
    SubLt x y ↔ SubLE x y ∧ vertexCount x < vertexCount y :=
  ⟨fun ⟨h, hne⟩ => ⟨h, lt_of_le_of_ne (subLE_vertexCount_le h)
      fun hc => hne (eq_of_subLE_of_vertexCount_eq h hc)⟩,
   fun ⟨h, hlt⟩ => ⟨h, fun heq => (heq ▸ hlt).false⟩⟩

private def SubCov (x y : D) : Prop :=
  SubLt x y ∧ ∀ z : D, SubLt x z → SubLt z y → False

private lemma subCov_iff (x y : D) :
    SubCov x y ↔ SubLE x y ∧ vertexCount y = vertexCount x + 1 := by
  constructor
  · rintro ⟨hxy, hno⟩
    rcases (subLt_iff x y).1 hxy with ⟨hle, hlt⟩
    refine ⟨hle, ?_⟩
    by_contra hne
    have hge2 : vertexCount x + 2 ≤ vertexCount y := by omega
    rcases exists_model x with ⟨M₁, rfl⟩
    rcases exists_model y with ⟨M₂, rfl⟩
    rw [vertexCount_toD, vertexCount_toD] at hge2
    rcases (model_subLE_iff M₁ M₂).1 hle with ⟨f, hf, hfa⟩
    let _ : Fintype M₁.V := M₁.instFin
    let _ : Fintype M₂.V := M₂.instFin
    let _ : DecidableEq M₂.V := Classical.decEq M₂.V
    let im : Finset M₂.V := Finset.univ.image f
    have him : im.card = M₁.card := Finset.card_image_of_injective Finset.univ hf
    have hex_w : ∃ w : M₂.V, w ∉ im := by
      by_contra hall
      have hsub : (Finset.univ : Finset M₂.V) ⊆ im :=
        fun w _ => Classical.byContradiction fun hw => hall ⟨w, hw⟩
      have hle' : M₂.card ≤ M₁.card := him ▸ Finset.card_le_card hsub
      omega
    rcases hex_w with ⟨w, hw⟩
    let S : Set M₂.V := {u | u ∈ insert w im}
    have hSne : S.Nonempty := ⟨w, Finset.mem_insert_self w im⟩
    let Mz := M₂.induce S hSne
    have hcard_z : Mz.card = M₁.card + 1 := by
      let _ : Fintype Mz.V := Mz.instFin
      have heq : Mz.card = (insert w im).card := by
        rw [← Fintype.card_coe (insert w im)]
        exact Fintype.card_congr (Equiv.refl _)
      rw [heq, Finset.card_insert_of_notMem hw, him]
    have hxz : SubLE M₁.toD Mz.toD := (model_subLE_iff M₁ Mz).2
      ⟨fun a => ⟨f a, Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ a))⟩,
       fun a b h => hf (congr_arg Subtype.val h), hfa⟩
    have hzy : SubLE Mz.toD M₂.toD := (model_subLE_iff Mz M₂).2 (M₂.induce_embed S hSne)
    apply hno Mz.toD
    · exact (subLt_iff _ _).2 ⟨hxz, by rw [vertexCount_toD, vertexCount_toD, hcard_z]; omega⟩
    · exact (subLt_iff _ _).2 ⟨hzy, by rw [vertexCount_toD, vertexCount_toD, hcard_z]; omega⟩
  · rintro ⟨hle, hc⟩
    refine ⟨(subLt_iff x y).2 ⟨hle, by omega⟩, fun z hxz hzy => ?_⟩
    have h1 := ((subLt_iff x z).1 hxz).2
    have h2 := ((subLt_iff z y).1 hzy).2
    omega

private lemma exists_subCov_of_succ {y : D} {n : ℕ} (hn : 1 ≤ n)
    (hy : vertexCount y = n + 1) : ∃ x : D, vertexCount x = n ∧ SubCov x y := by
  rcases exists_model y with ⟨M, rfl⟩
  rw [vertexCount_toD] at hy
  let _ : Fintype M.V := M.instFin
  rcases M.instNe with ⟨v⟩
  have hne : ({w : M.V | w ≠ v}).Nonempty := by
    by_contra hemp
    have hsub : ∀ w : M.V, w = v := fun w => Classical.byContradiction fun h => hemp ⟨w, h⟩
    have hle1 : M.card ≤ 1 := by
      change Fintype.card M.V ≤ 1
      exact Fintype.card_le_one_iff.2 fun a b => (hsub a).trans (hsub b).symm
    omega
  let Mx := M.induce {w : M.V | w ≠ v} hne
  have hcx : Mx.card = n := by
    have h : Mx.card + 1 = M.card := M.card_induce_compl_singleton v hne
    omega
  refine ⟨Mx.toD, by rw [vertexCount_toD, hcx], (subCov_iff _ _).2 ?_⟩
  exact ⟨(model_subLE_iff Mx M).2 (M.induce_embed _ hne),
    by rw [vertexCount_toD, vertexCount_toD, hcx, hy]⟩

private lemma minimal_iff_vertexCount_one (x : D) :
    (∀ z : D, ¬ SubLt z x) ↔ vertexCount x = 1 := by
  constructor
  · intro hmin
    have hpos := vertexCount_pos x
    by_contra hne
    rcases exists_subCov_of_succ (y := x) (n := vertexCount x - 1) (by omega) (by omega) with
      ⟨z, _, hz⟩
    exact hmin z hz.1
  · intro h1 z hz
    have hpos := vertexCount_pos z
    have hlt := ((subLt_iff z x).1 hz).2
    omega

private lemma aut_subLt_iff (φ : SubLE ≃r SubLE) {x y : D} :
    SubLt (φ x) (φ y) ↔ SubLt x y :=
  and_congr φ.map_rel_iff (not_congr φ.injective.eq_iff)

private lemma aut_subCov_iff (φ : SubLE ≃r SubLE) {x y : D} :
    SubCov (φ x) (φ y) ↔ SubCov x y := by
  refine and_congr (aut_subLt_iff φ) ⟨fun h z h1 h2 => ?_, fun h z h1 h2 => ?_⟩
  · exact h (φ z) ((aut_subLt_iff φ).2 h1) ((aut_subLt_iff φ).2 h2)
  · have h1' : SubLt x (φ.symm z) := by
      rw [← aut_subLt_iff φ, φ.apply_symm_apply]; exact h1
    have h2' : SubLt (φ.symm z) y := by
      rw [← aut_subLt_iff φ, φ.apply_symm_apply]; exact h2
    exact h (φ.symm z) h1' h2'

private lemma aut_vertexCount (φ : SubLE ≃r SubLE) (x : D) :
    vertexCount (φ x) = vertexCount x := by
  have step : ∀ m : ℕ, 1 ≤ m → ∀ φ : SubLE ≃r SubLE, ∀ x : D,
      vertexCount x = m → vertexCount (φ x) = m := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ k ih =>
      intro _ φ x hx
      by_cases hk : k = 0
      · subst hk
        apply (minimal_iff_vertexCount_one (φ x)).1
        intro z hz
        have hz' : SubLt (φ.symm z) x := by
          rw [← aut_subLt_iff φ, φ.apply_symm_apply]; exact hz
        exact (minimal_iff_vertexCount_one x).2 hx (φ.symm z) hz'
      · rcases exists_subCov_of_succ (show 1 ≤ k by omega) hx with ⟨z, hz, hcov⟩
        have hcov' : SubCov (φ z) (φ x) := (aut_subCov_iff φ).2 hcov
        rw [((subCov_iff _ _).1 hcov').2, ih (by omega) φ z hz]
  exact step (vertexCount x) (vertexCount_pos x) φ x rfl

private lemma fixed_of_injective_mono {α : Type*} {f : α → α} (hf : Function.Injective f)
    {B : ℕ} {μ : α → ℕ} (hB : ∀ x, μ x ≤ B) (hmono : ∀ x, μ x ≤ μ (f x))
    (heq_fix : ∀ x, μ x = μ (f x) → f x = x) : ∀ x, f x = x := by
  suffices ∀ d x, B - μ x = d → f x = x from fun x => this (B - μ x) x rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x hd
    rcases lt_or_eq_of_le (hmono x) with hlt | heq
    · have hfx_le : μ (f x) ≤ B := hB (f x)
      have hff : f (f x) = f x := ih (B - μ (f x)) (by omega) (f x) rfl
      exact hf hff
    · exact heq_fix x heq

/-! #### Ordered pair types and the 768-element semidirect-product action -/

private def swapBC : Equiv.Perm (Fin 4) := Equiv.swap 1 2
private def swapAD : Equiv.Perm (Fin 4) := Equiv.swap 0 3

private def encPair : Bool → Bool → Fin 4
  | false, false => 0
  | true, false => 1
  | false, true => 2
  | true, true => 3

private def fstBit (t : Fin 4) : Bool :=
  match t with | ⟨0, _⟩ => false | ⟨1, _⟩ => true | ⟨2, _⟩ => false | ⟨3, _⟩ => true

private def sndBit (t : Fin 4) : Bool :=
  match t with | ⟨0, _⟩ => false | ⟨1, _⟩ => false | ⟨2, _⟩ => true | ⟨3, _⟩ => true

private lemma fstBit_encPair (a b : Bool) : fstBit (encPair a b) = a := by
  cases a <;> cases b <;> rfl

private lemma sndBit_encPair (a b : Bool) : sndBit (encPair a b) = b := by
  cases a <;> cases b <;> rfl

private lemma encPair_bits (t : Fin 4) : encPair (fstBit t) (sndBit t) = t :=
  match t with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

private lemma encPair_swap (a b : Bool) : encPair b a = swapBC (encPair a b) := by
  cases a <;> cases b <;> rfl

private lemma fstBit_swapBC (t : Fin 4) : fstBit (swapBC t) = sndBit t :=
  match t with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

private lemma sndBit_swapBC (t : Fin 4) : sndBit (swapBC t) = fstBit t :=
  match t with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

private lemma swapBC_invol (t : Fin 4) : swapBC (swapBC t) = t :=
  match t with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

private lemma swapAD_invol (t : Fin 4) : swapAD (swapAD t) = t :=
  match t with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

private lemma swapAD_swapBC (t : Fin 4) : swapAD (swapBC t) = swapBC (swapAD t) :=
  match t with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

private noncomputable def pbool (P : Prop) : Bool :=
  @ite Bool P (Classical.propDecidable P) true false

private lemma pbool_eq_true_iff (P : Prop) : pbool P = true ↔ P := by
  unfold pbool
  by_cases h : P
  · rw [@if_pos _ (Classical.propDecidable P) h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [@if_neg _ (Classical.propDecidable P) h]; exact ⟨Bool.noConfusion, fun hp => (h hp).elim⟩

private lemma pbool_eq_false_iff (P : Prop) : pbool P = false ↔ ¬ P := by
  unfold pbool
  by_cases h : P
  · rw [@if_pos _ (Classical.propDecidable P) h]
    exact ⟨Bool.noConfusion, fun hnp => (hnp h).elim⟩
  · rw [@if_neg _ (Classical.propDecidable P) h]; exact ⟨fun _ => h, fun _ => rfl⟩

private lemma pbool_not (P : Prop) : pbool (¬ P) = !(pbool P) := by
  by_cases h : P
  · rw [(pbool_eq_true_iff P).2 h, (pbool_eq_false_iff (¬ P)).2 (not_not.2 h)]; rfl
  · rw [(pbool_eq_false_iff P).2 h, (pbool_eq_true_iff (¬ P)).2 h]; rfl

private lemma pbool_congr {P Q : Prop} (h : P ↔ Q) : pbool P = pbool Q := by
  by_cases hp : P
  · rw [(pbool_eq_true_iff P).2 hp, (pbool_eq_true_iff Q).2 (h.1 hp)]
  · rw [(pbool_eq_false_iff P).2 hp, (pbool_eq_false_iff Q).2 (fun hq => hp (h.2 hq))]

private noncomputable def loopBit (M : Model) (v : M.V) : Bool := pbool (M.adj v v)

private noncomputable def pairType (M : Model) (u v : M.V) : Fin 4 :=
  encPair (pbool (M.adj u v)) (pbool (M.adj v u))

private lemma pairType_symm (M : Model) (u v : M.V) :
    pairType M v u = swapBC (pairType M u v) :=
  encPair_swap _ _

private lemma adj_iff_fstBit_pairType (M : Model) (u v : M.V) :
    M.adj u v ↔ fstBit (pairType M u v) = true := by
  rw [pairType, fstBit_encPair, pbool_eq_true_iff]

private lemma pairType_eq_iff (M : Model) (u v : M.V) (t : Fin 4) :
    pairType M u v = t ↔
      (M.adj u v ↔ fstBit t = true) ∧ (M.adj v u ↔ sndBit t = true) := by
  constructor
  · rintro rfl
    exact ⟨by rw [pairType, fstBit_encPair, pbool_eq_true_iff],
           by rw [pairType, sndBit_encPair, pbool_eq_true_iff]⟩
  · rintro ⟨h1, h2⟩
    have b1 : pbool (M.adj u v) = fstBit t := by
      cases hb : fstBit t
      · exact (pbool_eq_false_iff _).2 fun h => Bool.noConfusion (hb.symm.trans (h1.1 h))
      · exact (pbool_eq_true_iff _).2 (h1.2 hb)
    have b2 : pbool (M.adj v u) = sndBit t := by
      cases hb : sndBit t
      · exact (pbool_eq_false_iff _).2 fun h => Bool.noConfusion (hb.symm.trans (h2.1 h))
      · exact (pbool_eq_true_iff _).2 (h2.2 hb)
    rw [pairType, b1, b2, encPair_bits]

private lemma modelEmbed_iff_loop_pair (M₁ M₂ : Model) :
    ModelEmbed M₁ M₂ ↔ ∃ f : M₁.V → M₂.V, Function.Injective f ∧
      (∀ v, loopBit M₁ v = loopBit M₂ (f v)) ∧
      (∀ u v, u ≠ v → pairType M₁ u v = pairType M₂ (f u) (f v)) := by
  constructor
  · rintro ⟨f, hf, hfa⟩
    exact ⟨f, hf, fun v => pbool_congr (hfa v v),
      fun u v _ => by simp only [pairType, pbool_congr (hfa u v), pbool_congr (hfa v u)]⟩
  · rintro ⟨f, hf, hl, hp⟩
    refine ⟨f, hf, fun u v => ?_⟩
    by_cases h : u = v
    · subst h
      rw [← pbool_eq_true_iff (M₁.adj u u), ← pbool_eq_true_iff (M₂.adj (f u) (f u))]
      exact Eq.congr_left (hl u)
    · rw [adj_iff_fstBit_pairType M₁ u v, adj_iff_fstBit_pairType M₂ (f u) (f v), hp u v h]

private def pairPerm (x : N) (b₁ b₂ : Bool) : Equiv.Perm (Fin 4) :=
  match b₁, b₂ with
  | false, false =>
      (if Multiplicative.toAdd (x.1 0) = 0 then 1 else swapAD) *
        (if Multiplicative.toAdd (x.1 2) = 0 then 1 else swapBC)
  | true, true =>
      (if Multiplicative.toAdd (x.1 1) = 0 then 1 else swapAD) *
        (if Multiplicative.toAdd (x.1 3) = 0 then 1 else swapBC)
  | false, true => x.2
  | true, false => swapBC * x.2 * swapBC

private lemma zmod2_perm_add (σ : Equiv.Perm (Fin 4)) (hinv : ∀ t, σ (σ t) = t)
    (a b : ZMod 2) :
    (if a + b = 0 then (1 : Equiv.Perm (Fin 4)) else σ) =
      (if a = 0 then 1 else σ) * (if b = 0 then 1 else σ) := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  match a, ha, b, hb with
  | 0, _, 0, _ => exact (one_mul 1).symm
  | 0, _, 1, _ => exact (one_mul σ).symm
  | 1, _, 0, _ => exact (mul_one σ).symm
  | 1, _, 1, _ => exact Equiv.ext fun t => (hinv t).symm

private lemma pairPerm_one (b₁ b₂ : Bool) : pairPerm 1 b₁ b₂ = 1 := by
  cases b₁ <;> cases b₂ <;> apply Equiv.ext <;> intro t
  · rfl
  · rfl
  · exact swapBC_invol t
  · rfl

private lemma pairPerm_mul (x y : N) (b₁ b₂ : Bool) :
    pairPerm (x * y) b₁ b₂ = pairPerm x b₁ b₂ * pairPerm y b₁ b₂ := by
  have comm_ab : ∀ (c : ZMod 2) (d : ZMod 2),
      (if d = 0 then (1 : Equiv.Perm (Fin 4)) else swapBC) *
        (if c = 0 then 1 else swapAD) =
      (if c = 0 then 1 else swapAD) * (if d = 0 then 1 else swapBC) := by
    rintro ⟨c, hc⟩ ⟨d, hd⟩
    match c, hc, d, hd with
    | 0, _, 0, _ => rfl
    | 0, _, 1, _ => exact (one_mul swapBC).trans (mul_one swapBC).symm
    | 1, _, 0, _ => exact (mul_one swapAD).trans (one_mul swapAD).symm
    | 1, _, 1, _ => exact Equiv.ext fun t => (swapAD_swapBC t).symm
  cases b₁ <;> cases b₂
  · dsimp only [pairPerm]
    change (if Multiplicative.toAdd (x.1 0) + Multiplicative.toAdd (y.1 0) = 0 then 1 else swapAD) *
        (if Multiplicative.toAdd (x.1 2) + Multiplicative.toAdd (y.1 2) = 0 then 1 else swapBC) = _
    rw [zmod2_perm_add swapAD swapAD_invol, zmod2_perm_add swapBC swapBC_invol]
    simp only [mul_assoc]
    congr 1
    simp only [← mul_assoc]
    congr 1
    exact (comm_ab _ _).symm
  · rfl
  · dsimp only [pairPerm]
    apply Equiv.ext
    intro t
    simp only [Prod.snd_mul, Equiv.Perm.mul_apply, swapBC_invol]
  · dsimp only [pairPerm]
    change (if Multiplicative.toAdd (x.1 1) + Multiplicative.toAdd (y.1 1) = 0 then 1 else swapAD) *
        (if Multiplicative.toAdd (x.1 3) + Multiplicative.toAdd (y.1 3) = 0 then 1 else swapBC) = _
    rw [zmod2_perm_add swapAD swapAD_invol, zmod2_perm_add swapBC swapBC_invol]
    simp only [mul_assoc]
    congr 1
    simp only [← mul_assoc]
    congr 1
    exact (comm_ab _ _).symm

private lemma pairPerm_swap (x : N) (b₁ b₂ : Bool) (t : Fin 4) :
    pairPerm x b₂ b₁ (swapBC t) = swapBC (pairPerm x b₁ b₂ t) := by
  have hAD : ∀ a : ZMod 2, ∀ u : Fin 4,
      (if a = 0 then (1 : Equiv.Perm (Fin 4)) else swapAD) (swapBC u) =
        swapBC ((if a = 0 then (1 : Equiv.Perm (Fin 4)) else swapAD) u) := by
    rintro ⟨a, ha⟩ u
    match a, ha with | 0, _ => rfl | 1, _ => exact swapAD_swapBC u
  have hBC : ∀ a : ZMod 2, ∀ u : Fin 4,
      (if a = 0 then (1 : Equiv.Perm (Fin 4)) else swapBC) (swapBC u) =
        swapBC ((if a = 0 then (1 : Equiv.Perm (Fin 4)) else swapBC) u) := by
    rintro ⟨a, ha⟩ u
    match a, ha with | 0, _ => rfl | 1, _ => rfl
  cases b₁ <;> cases b₂
  · dsimp only [pairPerm, Equiv.Perm.mul_apply]
    rw [hBC, hAD]
  · dsimp only [pairPerm, Equiv.Perm.mul_apply]
    rw [swapBC_invol]
  · dsimp only [pairPerm, Equiv.Perm.mul_apply]
    rw [swapBC_invol]
  · dsimp only [pairPerm, Equiv.Perm.mul_apply]
    rw [hBC, hAD]

private lemma pairPerm_not (x : N) (b₁ b₂ : Bool) :
    pairPerm x (!b₁) (!b₂) = pairPerm (alphaOne x) b₁ b₂ := by
  cases b₁ <;> cases b₂ <;> apply Equiv.ext <;> intro t
  · rfl
  · rfl
  · change x.2 t = swapBC (swapBC (x.2 (swapBC (swapBC t))))
    rw [swapBC_invol, swapBC_invol]
  · rfl

private noncomputable def actNModel (x : N) (M : Model) : Model :=
  ⟨M.V, M.instFin, M.instNe,
   fun u v => @ite Prop (u = v) (Classical.propDecidable (u = v)) (M.adj u u)
     (fstBit (pairPerm x (loopBit M u) (loopBit M v) (pairType M u v)) = true)⟩

private lemma actNModel_adj_self (x : N) (M : Model) (v : M.V) :
    (actNModel x M).adj v v ↔ M.adj v v := by
  change @ite Prop (v = v) (Classical.propDecidable _) _ _ ↔ _
  rw [@if_pos _ (Classical.propDecidable _) rfl]

private lemma actNModel_adj_ne (x : N) (M : Model) {u v : M.V} (h : u ≠ v) :
    (actNModel x M).adj u v ↔
      fstBit (pairPerm x (loopBit M u) (loopBit M v) (pairType M u v)) = true := by
  change @ite Prop (u = v) (Classical.propDecidable _) _ _ ↔ _
  rw [@if_neg _ (Classical.propDecidable _) h]

private lemma loopBit_actN (x : N) (M : Model) (v : M.V) :
    loopBit (actNModel x M) v = loopBit M v :=
  pbool_congr (actNModel_adj_self x M v)

private lemma pairType_actN (x : N) (M : Model) {u v : M.V} (h : u ≠ v) :
    pairType (actNModel x M) u v = pairPerm x (loopBit M u) (loopBit M v) (pairType M u v) := by
  exact (pairType_eq_iff (actNModel x M) u v _).2 ⟨actNModel_adj_ne x M h, by
    rw [actNModel_adj_ne x M (Ne.symm h), pairType_symm M v u, pairPerm_swap,
        sndBit_swapBC]⟩

private lemma actNModel_embed (x : N) {M₁ M₂ : Model} (h : ModelEmbed M₁ M₂) :
    ModelEmbed (actNModel x M₁) (actNModel x M₂) := by
  rcases (modelEmbed_iff_loop_pair M₁ M₂).1 h with ⟨f, hf, hl, hp⟩
  refine (modelEmbed_iff_loop_pair (actNModel x M₁) (actNModel x M₂)).2
    ⟨f, hf, fun v : M₁.V => ?_, fun (u v : M₁.V) (huv : u ≠ v) => ?_⟩
  · exact (loopBit_actN x M₁ v).trans ((hl v).trans (loopBit_actN x M₂ (f v)).symm)
  · have hmid : pairPerm x (loopBit M₁ u) (loopBit M₁ v) (pairType M₁ u v) =
        pairPerm x (loopBit M₂ (f u)) (loopBit M₂ (f v)) (pairType M₂ (f u) (f v)) := by
      rw [hl u, hl v, hp u v huv]
    exact (pairType_actN x M₁ huv).trans (hmid.trans (pairType_actN x M₂ (hf.ne huv)).symm)

private lemma actNModel_one_iso (M : Model) : ModelIso (actNModel 1 M) M :=
  ⟨Equiv.refl M.V, fun (u v : M.V) => by
    by_cases h : u = v
    · subst h; exact actNModel_adj_self 1 M u
    · refine (actNModel_adj_ne 1 M h).trans ?_
      rw [pairPerm_one, Equiv.Perm.one_apply]
      exact (adj_iff_fstBit_pairType M u v).symm⟩

private lemma actNModel_mul_iso (x y : N) (M : Model) :
    ModelIso (actNModel x (actNModel y M)) (actNModel (x * y) M) :=
  ⟨Equiv.refl M.V, fun (u v : M.V) => by
    by_cases h : u = v
    · subst h
      exact (actNModel_adj_self x (actNModel y M) u).trans
        ((actNModel_adj_self y M u).trans (actNModel_adj_self (x * y) M u).symm)
    · have h1 := actNModel_adj_ne x (actNModel y M) (u := u) (v := v) h
      have h2 := actNModel_adj_ne (x * y) M h
      have heq : fstBit (pairPerm x (loopBit (actNModel y M) u) (loopBit (actNModel y M) v)
            (pairType (actNModel y M) u v)) =
          fstBit (pairPerm (x * y) (loopBit M u) (loopBit M v) (pairType M u v)) := by
        rw [pairType_actN y M h, loopBit_actN y M u, loopBit_actN y M v,
            pairPerm_mul, Equiv.Perm.mul_apply]
      exact h1.trans ((Eq.congr_left heq).trans h2.symm)⟩

private noncomputable def toggleModel (M : Model) : Model :=
  ⟨M.V, M.instFin, M.instNe,
   fun u v => @ite Prop (u = v) (Classical.propDecidable (u = v)) (¬ M.adj u u) (M.adj u v)⟩

private lemma toggleModel_adj_self (M : Model) (v : M.V) :
    (toggleModel M).adj v v ↔ ¬ M.adj v v := by
  change @ite Prop (v = v) (Classical.propDecidable _) _ _ ↔ _
  rw [@if_pos _ (Classical.propDecidable _) rfl]

private lemma toggleModel_adj_ne (M : Model) {u v : M.V} (h : u ≠ v) :
    (toggleModel M).adj u v ↔ M.adj u v := by
  change @ite Prop (u = v) (Classical.propDecidable _) _ _ ↔ _
  rw [@if_neg _ (Classical.propDecidable _) h]

private lemma loopBit_toggle (M : Model) (v : M.V) :
    loopBit (toggleModel M) v = !(loopBit M v) :=
  (pbool_congr (toggleModel_adj_self M v)).trans (pbool_not (M.adj v v))

private lemma pairType_toggle (M : Model) {u v : M.V} (h : u ≠ v) :
    pairType (toggleModel M) u v = pairType M u v := by
  simp only [pairType, pbool_congr (toggleModel_adj_ne M h),
    pbool_congr (toggleModel_adj_ne M (Ne.symm h))]

private lemma toggleModel_embed {M₁ M₂ : Model} (h : ModelEmbed M₁ M₂) :
    ModelEmbed (toggleModel M₁) (toggleModel M₂) := by
  rcases h with ⟨f, hf, hfa⟩
  refine ⟨f, hf, fun (u v : M₁.V) => ?_⟩
  by_cases huv : u = v
  · subst huv
    exact (toggleModel_adj_self M₁ u).trans
      ((not_congr (hfa u u)).trans (toggleModel_adj_self M₂ (f u)).symm)
  · exact (toggleModel_adj_ne M₁ huv).trans
      ((hfa u v).trans (toggleModel_adj_ne M₂ (hf.ne huv)).symm)

private lemma toggleModel_invol_iso (M : Model) :
    ModelIso (toggleModel (toggleModel M)) M :=
  ⟨Equiv.refl M.V, fun (u v : M.V) => by
    by_cases h : u = v
    · subst h
      exact (toggleModel_adj_self (toggleModel M) u).trans
        ((not_congr (toggleModel_adj_self M u)).trans not_not)
    · exact (toggleModel_adj_ne (toggleModel M) (u := u) (v := v) h).trans
        (toggleModel_adj_ne M h)⟩

private lemma toggle_actN_toggle_iso (x : N) (M : Model) :
    ModelIso (toggleModel (actNModel x (toggleModel M))) (actNModel (alphaOne x) M) :=
  ⟨Equiv.refl M.V, fun (u v : M.V) => by
    by_cases h : u = v
    · subst h
      exact (toggleModel_adj_self (actNModel x (toggleModel M)) u).trans <|
        (not_congr ((actNModel_adj_self x (toggleModel M) u).trans
          (toggleModel_adj_self M u))).trans <|
        not_not.trans (actNModel_adj_self (alphaOne x) M u).symm
    · have h1 := (toggleModel_adj_ne (actNModel x (toggleModel M)) (u := u) (v := v) h).trans
        (actNModel_adj_ne x (toggleModel M) (u := u) (v := v) h)
      have h2 := actNModel_adj_ne (alphaOne x) M h
      have heq : fstBit (pairPerm x (loopBit (toggleModel M) u) (loopBit (toggleModel M) v)
            (pairType (toggleModel M) u v)) =
          fstBit (pairPerm (alphaOne x) (loopBit M u) (loopBit M v) (pairType M u v)) := by
        rw [pairType_toggle M h, loopBit_toggle M u, loopBit_toggle M v, pairPerm_not]
      exact h1.trans ((Eq.congr_left heq).trans h2.symm)⟩

private noncomputable def actNFun (x : N) : D → D :=
  Quot.lift (fun G => (actNModel x (ofFinDigraph G)).toD) fun G H hGH =>
    (model_toD_eq_iff _ _).2 <|
      modelIso_of_embed_of_card_eq
        (actNModel_embed x (modelEmbed_of_iso (M₁ := ofFinDigraph G) (M₂ := ofFinDigraph H) hGH))
        (show (ofFinDigraph G).card = (ofFinDigraph H).card from
          modelIso_card_eq (M₁ := ofFinDigraph G) (M₂ := ofFinDigraph H) hGH)

private lemma actNFun_toD (x : N) (M : Model) : actNFun x M.toD = (actNModel x M).toD := by
  rcases Quot.exists_rep M.toD with ⟨G, hG⟩
  have hiso : ModelIso (ofFinDigraph G) M :=
    (model_toD_eq_iff _ _).1 ((ofFinDigraph_toD G).trans hG)
  rw [← hG]
  exact (model_toD_eq_iff _ _).2 <|
    modelIso_of_embed_of_card_eq
      (actNModel_embed x (modelEmbed_of_iso hiso))
      (show (ofFinDigraph G).card = M.card from modelIso_card_eq hiso)

private lemma actNFun_one (z : D) : actNFun 1 z = z := by
  rcases exists_model z with ⟨M, rfl⟩
  rw [actNFun_toD]
  exact (model_toD_eq_iff _ _).2 (actNModel_one_iso M)

private lemma actNFun_mul (x y : N) (z : D) : actNFun x (actNFun y z) = actNFun (x * y) z := by
  rcases exists_model z with ⟨M, rfl⟩
  rw [actNFun_toD, actNFun_toD, actNFun_toD]
  exact (model_toD_eq_iff _ _).2 (actNModel_mul_iso x y M)

private noncomputable def actNHom : N →* (SubLE ≃r SubLE) where
  toFun x :=
    { toFun := actNFun x
      invFun := actNFun x⁻¹
      left_inv := fun z => by rw [actNFun_mul, inv_mul_cancel, actNFun_one]
      right_inv := fun z => by rw [actNFun_mul, mul_inv_cancel, actNFun_one]
      map_rel_iff' := fun {z₁ z₂} => by
        change SubLE (actNFun x z₁) (actNFun x z₂) ↔ SubLE z₁ z₂
        rcases exists_model z₁ with ⟨M₁, rfl⟩
        rcases exists_model z₂ with ⟨M₂, rfl⟩
        rw [actNFun_toD, actNFun_toD, model_subLE_iff, model_subLE_iff]
        refine ⟨fun h => ?_, actNModel_embed x⟩
        have h' := actNModel_embed x⁻¹ h
        have e1 : ModelIso (actNModel x⁻¹ (actNModel x M₁)) M₁ :=
          modelIso_trans (actNModel_mul_iso x⁻¹ x M₁)
            (by rw [inv_mul_cancel]; exact actNModel_one_iso M₁)
        have e2 : ModelIso (actNModel x⁻¹ (actNModel x M₂)) M₂ :=
          modelIso_trans (actNModel_mul_iso x⁻¹ x M₂)
            (by rw [inv_mul_cancel]; exact actNModel_one_iso M₂)
        exact modelEmbed_trans (modelEmbed_of_iso (modelIso_symm e1))
          (modelEmbed_trans h' (modelEmbed_of_iso e2)) }
  map_one' := RelIso.ext actNFun_one
  map_mul' x y := RelIso.ext fun z => (actNFun_mul x y z).symm

private noncomputable def toggleFun : D → D :=
  Quot.lift (fun G => (toggleModel (ofFinDigraph G)).toD) fun G H hGH =>
    (model_toD_eq_iff _ _).2 <|
      modelIso_of_embed_of_card_eq
        (toggleModel_embed (modelEmbed_of_iso (M₁ := ofFinDigraph G) (M₂ := ofFinDigraph H) hGH))
        (modelIso_card_eq (M₁ := ofFinDigraph G) (M₂ := ofFinDigraph H) hGH)

private lemma toggleFun_toD (M : Model) : toggleFun M.toD = (toggleModel M).toD := by
  rcases Quot.exists_rep M.toD with ⟨G, hG⟩
  have hiso : ModelIso (ofFinDigraph G) M :=
    (model_toD_eq_iff _ _).1 ((ofFinDigraph_toD G).trans hG)
  have hcard : (toggleModel (ofFinDigraph G)).card = (toggleModel M).card :=
    show (ofFinDigraph G).card = M.card from modelIso_card_eq hiso
  rw [← hG]
  exact (model_toD_eq_iff _ _).2 <|
    modelIso_of_embed_of_card_eq (toggleModel_embed (modelEmbed_of_iso hiso)) hcard

private lemma toggleFun_invol (z : D) : toggleFun (toggleFun z) = z := by
  rcases exists_model z with ⟨M, rfl⟩
  rw [toggleFun_toD, toggleFun_toD]
  exact (model_toD_eq_iff _ _).2 (toggleModel_invol_iso M)

private noncomputable def toggleAut : SubLE ≃r SubLE where
  toFun := toggleFun
  invFun := toggleFun
  left_inv := toggleFun_invol
  right_inv := toggleFun_invol
  map_rel_iff' := fun {z₁ z₂} => by
    change SubLE (toggleFun z₁) (toggleFun z₂) ↔ SubLE z₁ z₂
    rcases exists_model z₁ with ⟨M₁, rfl⟩
    rcases exists_model z₂ with ⟨M₂, rfl⟩
    rw [toggleFun_toD, toggleFun_toD, model_subLE_iff, model_subLE_iff]
    refine ⟨fun h => ?_, toggleModel_embed⟩
    exact modelEmbed_trans (modelEmbed_of_iso (modelIso_symm (toggleModel_invol_iso M₁)))
      (modelEmbed_trans (toggleModel_embed h) (modelEmbed_of_iso (toggleModel_invol_iso M₂)))

private noncomputable def actLHom : Multiplicative (ZMod 2) →* (SubLE ≃r SubLE) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else toggleAut
  map_one' := if_pos rfl
  map_mul' g h := by
    have key : ∀ a b : ZMod 2,
        (if a + b = 0 then (1 : SubLE ≃r SubLE) else toggleAut) =
          (if a = 0 then 1 else toggleAut) * (if b = 0 then 1 else toggleAut) := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      match a, ha, b, hb with
      | 0, _, 0, _ => exact (one_mul 1).symm
      | 0, _, 1, _ => exact (one_mul toggleAut).symm
      | 1, _, 0, _ => exact (mul_one toggleAut).symm
      | 1, _, 1, _ => exact RelIso.ext fun z => (toggleFun_invol z).symm
    exact key (Multiplicative.toAdd g) (Multiplicative.toAdd h)

private lemma actL_conj_actN (g : Multiplicative (ZMod 2)) :
    actNHom.comp (alpha g).toMonoidHom =
      (MulAut.conj (actLHom g)).toMonoidHom.comp actNHom := by
  ext x z
  change actNHom ((if Multiplicative.toAdd g = 0 then (1 : MulAut N) else alphaOne) x) z =
    ((if Multiplicative.toAdd g = 0 then (1 : SubLE ≃r SubLE) else toggleAut) * actNHom x *
      (if Multiplicative.toAdd g = 0 then (1 : SubLE ≃r SubLE) else toggleAut)⁻¹) z
  by_cases ha : Multiplicative.toAdd g = 0
  · rw [if_pos ha, if_pos ha, one_mul, inv_one, mul_one]; rfl
  · have hinv : toggleAut⁻¹ = toggleAut :=
      inv_eq_of_mul_eq_one_right (RelIso.ext toggleFun_invol)
    rw [if_neg ha, if_neg ha, hinv]
    rcases exists_model z with ⟨M, rfl⟩
    change actNFun (alphaOne x) M.toD = toggleFun (actNFun x (toggleFun M.toD))
    rw [toggleFun_toD M, actNFun_toD x (toggleModel M),
        toggleFun_toD (actNModel x (toggleModel M)), actNFun_toD (alphaOne x) M]
    exact (model_toD_eq_iff _ _).2 (modelIso_symm (toggle_actN_toggle_iso x M))

private noncomputable def actionHom :
    (N ⋊[alpha] Multiplicative (ZMod 2)) →* (SubLE ≃r SubLE) :=
  SemidirectProduct.lift actNHom actLHom actL_conj_actN

private lemma card_target_group :
    Nat.card (N ⋊[alpha] Multiplicative (ZMod 2)) = 768 := by
  have e : (N ⋊[alpha] Multiplicative (ZMod 2)) ≃
      ((Fin 4 → ZMod 2) × Equiv.Perm (Fin 4)) × ZMod 2 :=
    { toFun := fun g => ((fun i => Multiplicative.toAdd (g.left.1 i), g.left.2),
        Multiplicative.toAdd g.right)
      invFun := fun p => ⟨(fun i => Multiplicative.ofAdd (p.1.1 i), p.1.2),
        Multiplicative.ofAdd p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, ZMod.card 2, Nat.factorial]
  rfl

/-! ### Section 2: Small digraphs, injectivity, and normalization on the first three levels -/

private abbrev finModel (n : ℕ) (adj : Fin (n + 1) → Fin (n + 1) → Prop) : Model :=
  ⟨Fin (n + 1), inferInstance, inferInstance, adj⟩

private lemma finModel_card (n : ℕ) (adj : Fin (n + 1) → Fin (n + 1) → Prop) :
    (finModel n adj).card = n + 1 :=
  Fintype.card_fin (n + 1)

private lemma vertexCount_finModel (n : ℕ) (adj : Fin (n + 1) → Fin (n + 1) → Prop) :
    vertexCount (finModel n adj).toD = n + 1 := by
  rw [vertexCount_toD, finModel_card]

private lemma exists_finModel_of_vertexCount {x : D} {n : ℕ} (hx : vertexCount x = n + 1) :
    ∃ adj : Fin (n + 1) → Fin (n + 1) → Prop, x = (finModel n adj).toD := by
  rcases Quot.exists_rep x with ⟨⟨m, G⟩, rfl⟩
  have hmn : m = n := Nat.succ.inj hx
  subst hmn
  exact ⟨G.Adj, (ofFinDigraph_toD ⟨m, G⟩).symm⟩

private lemma modelIso_iff_loop_pair (M₁ M₂ : Model) :
    ModelIso M₁ M₂ ↔ ∃ e : M₁.V ≃ M₂.V,
      (∀ v, loopBit M₁ v = loopBit M₂ (e v)) ∧
      (∀ u v, u ≠ v → pairType M₁ u v = pairType M₂ (e u) (e v)) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun v => pbool_congr (he v v),
      fun u v _ => by simp only [pairType, pbool_congr (he u v), pbool_congr (he v u)]⟩
  · rintro ⟨e, hl, hp⟩
    refine ⟨e, fun u v => ?_⟩
    by_cases h : u = v
    · subst h
      rw [← pbool_eq_true_iff (M₁.adj u u), ← pbool_eq_true_iff (M₂.adj (e u) (e u))]
      exact Eq.congr_left (hl u)
    · rw [adj_iff_fstBit_pairType M₁ u v, adj_iff_fstBit_pairType M₂ (e u) (e v), hp u v h]

private lemma pairType_eq_zero_iff (M : Model) (u v : M.V) :
    pairType M u v = 0 ↔ ¬ M.adj u v ∧ ¬ M.adj v u := by
  rw [pairType_eq_iff]; simp [fstBit, sndBit]

private lemma pairType_eq_one_iff (M : Model) (u v : M.V) :
    pairType M u v = 1 ↔ M.adj u v ∧ ¬ M.adj v u := by
  rw [pairType_eq_iff]; simp [fstBit, sndBit]

private lemma pairType_eq_two_iff (M : Model) (u v : M.V) :
    pairType M u v = 2 ↔ ¬ M.adj u v ∧ M.adj v u := by
  rw [pairType_eq_iff]; simp [fstBit, sndBit]

private lemma pairType_eq_three_iff (M : Model) (u v : M.V) :
    pairType M u v = 3 ↔ M.adj u v ∧ M.adj v u := by
  rw [pairType_eq_iff]; simp [fstBit, sndBit]

private lemma loopBit_eq_iff (M : Model) (v : M.V) (b : Bool) :
    loopBit M v = b ↔ (M.adj v v ↔ b = true) := by
  unfold loopBit
  cases b
  · simpa using pbool_eq_false_iff (M.adj v v)
  · simpa using pbool_eq_true_iff (M.adj v v)

private lemma fin4_cases (t : Fin 4) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 :=
  match t with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr rfl))

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 :=
  match a with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  match i with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr rfl)

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 :=
  match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private abbrev mLoop (b : Bool) : Model := finModel 0 fun _ _ => b = true

private noncomputable def dLoop (b : Bool) : D := (mLoop b).toD

private lemma vertexCount_dLoop (b : Bool) : vertexCount (dLoop b) = 1 :=
  vertexCount_finModel 0 _

private lemma loopBit_mLoop (b : Bool) (i : Fin 1) : loopBit (mLoop b) i = b :=
  (loopBit_eq_iff (mLoop b) i b).2 Iff.rfl

private lemma subLE_dLoop_iff (b : Bool) (M : Model) :
    SubLE (dLoop b) M.toD ↔ ∃ v : M.V, loopBit M v = b := by
  rw [dLoop, model_subLE_iff, modelEmbed_iff_loop_pair]
  constructor
  · rintro ⟨f, _, hl, _⟩
    exact ⟨f 0, (hl 0).symm.trans (loopBit_mLoop b 0)⟩
  · rintro ⟨v, hv⟩
    exact ⟨fun _ => v, fun i j _ => Subsingleton.elim (α := Fin 1) i j,
      fun i => (loopBit_mLoop b i).trans hv.symm,
      fun i j h => (h (Subsingleton.elim (α := Fin 1) i j)).elim⟩

private lemma dLoop_injective : Function.Injective dLoop := by
  intro b₁ b₂ h
  have hle : SubLE (dLoop b₁) (mLoop b₂).toD := h ▸ subLE_refl (dLoop b₁)
  rcases (subLE_dLoop_iff b₁ (mLoop b₂)).1 hle with ⟨i, hi⟩
  exact hi.symm.trans (loopBit_mLoop b₂ i)

private lemma dLoop_false_ne_true : dLoop false ≠ dLoop true :=
  fun h => Bool.noConfusion (dLoop_injective h)

private lemma eq_dLoop_of_vertexCount_one {x : D} (hx : vertexCount x = 1) :
    x = dLoop false ∨ x = dLoop true := by
  rcases exists_finModel_of_vertexCount hx with ⟨adj, rfl⟩
  let M := finModel 0 adj
  cases hb : loopBit M 0
  · refine Or.inl (eq_of_subLE_of_vertexCount_eq ?_ (by rw [vertexCount_dLoop, hx])).symm
    exact (subLE_dLoop_iff false M).2 ⟨0, hb⟩
  · refine Or.inr (eq_of_subLE_of_vertexCount_eq ?_ (by rw [vertexCount_dLoop, hx])).symm
    exact (subLE_dLoop_iff true M).2 ⟨0, hb⟩

private lemma actNHom_dLoop (g : N) (b : Bool) : actNHom g (dLoop b) = dLoop b := by
  change actNFun g (mLoop b).toD = (mLoop b).toD
  rw [actNFun_toD]
  refine (model_toD_eq_iff _ _).2 ((modelIso_iff_loop_pair _ _).2 ⟨Equiv.refl _, ?_, ?_⟩)
  · intro i; exact loopBit_actN g (mLoop b) i
  · intro i j h; exact (h (Subsingleton.elim (α := Fin 1) i j)).elim

private lemma toggleAut_dLoop (b : Bool) : toggleAut (dLoop b) = dLoop (!b) := by
  change toggleFun (mLoop b).toD = (mLoop (!b)).toD
  rw [toggleFun_toD]
  refine (model_toD_eq_iff _ _).2 ((modelIso_iff_loop_pair _ _).2 ⟨Equiv.refl _, ?_, ?_⟩)
  · intro i
    exact (loopBit_toggle (mLoop b) i).trans
      ((congr_arg Bool.not (loopBit_mLoop b i)).trans (loopBit_mLoop (!b) i).symm)
  · intro i j h; exact (h (Subsingleton.elim (α := Fin 1) i j)).elim

private def IsHom (b : Bool) (x : D) : Prop := ¬ SubLE (dLoop (!b)) x

private lemma isHom_toD_iff (b : Bool) (M : Model) :
    IsHom b M.toD ↔ ∀ v : M.V, loopBit M v = b := by
  rw [IsHom, subLE_dLoop_iff]
  constructor
  · intro h v
    cases hb : loopBit M v <;> cases b
    · rfl
    · exact (h ⟨v, hb⟩).elim
    · exact (h ⟨v, hb⟩).elim
    · rfl
  · rintro h ⟨v, hv⟩
    have := (h v).symm.trans hv
    cases b <;> exact Bool.noConfusion this

private abbrev mHom2 (b : Bool) (t : Fin 4) : Model :=
  finModel 1 fun i j =>
    if i = j then b = true else if i < j then fstBit t = true else sndBit t = true

private noncomputable def dHom2 (b : Bool) (t : Fin 4) : D := (mHom2 b t).toD

private lemma vertexCount_dHom2 (b : Bool) (t : Fin 4) : vertexCount (dHom2 b t) = 2 :=
  vertexCount_finModel 1 _

private lemma loopBit_mHom2 (b : Bool) (t : Fin 4) (i : Fin 2) : loopBit (mHom2 b t) i = b :=
  (loopBit_eq_iff (mHom2 b t) i b).2 (by simp)

private lemma pairType_mHom2_01 (b : Bool) (t : Fin 4) : pairType (mHom2 b t) 0 1 = t :=
  (pairType_eq_iff (mHom2 b t) 0 1 t).2 ⟨by simp,
    by simp⟩

private lemma pairType_mHom2_10 (b : Bool) (t : Fin 4) :
    pairType (mHom2 b t) 1 0 = swapBC t :=
  (pairType_symm (mHom2 b t) 0 1).trans (congr_arg swapBC (pairType_mHom2_01 b t))

private lemma isHom_dHom2 (b : Bool) (t : Fin 4) : IsHom b (dHom2 b t) :=
  (isHom_toD_iff b (mHom2 b t)).2 (loopBit_mHom2 b t)

private lemma subLE_dHom2_iff (b : Bool) (t : Fin 4) (M : Model) :
    SubLE (dHom2 b t) M.toD ↔
      ∃ u v : M.V, u ≠ v ∧ loopBit M u = b ∧ loopBit M v = b ∧ pairType M u v = t := by
  rw [dHom2, model_subLE_iff, modelEmbed_iff_loop_pair]
  constructor
  · rintro ⟨f, hf, hl, hp⟩
    refine ⟨f 0, f 1, hf.ne (by simp), ?_, ?_, ?_⟩
    · exact (hl 0).symm.trans (loopBit_mHom2 b t 0)
    · exact (hl 1).symm.trans (loopBit_mHom2 b t 1)
    · exact (hp 0 1 (by simp)).symm.trans (pairType_mHom2_01 b t)
  · rintro ⟨u, v, huv, hu, hv, hp⟩
    let f : Fin 2 → M.V := fun i => if i = 0 then u else v
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i j hij
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · rfl
      · exact (huv hij).elim
      · exact (huv hij.symm).elim
      · rfl
    · intro i
      rcases fin2_cases i with rfl | rfl
      · exact (loopBit_mHom2 b t 0).trans hu.symm
      · exact (loopBit_mHom2 b t 1).trans hv.symm
    · intro i j hij
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · exact (hij rfl).elim
      · exact (pairType_mHom2_01 b t).trans hp.symm
      · exact (pairType_mHom2_10 b t).trans
          ((congr_arg swapBC hp.symm).trans (pairType_symm M u v).symm)
      · exact (hij rfl).elim

private lemma dHom2_swapBC (b : Bool) (t : Fin 4) : dHom2 b (swapBC t) = dHom2 b t := by
  refine eq_of_subLE_of_vertexCount_eq ?_ (by rw [vertexCount_dHom2, vertexCount_dHom2])
  exact (subLE_dHom2_iff b (swapBC t) (mHom2 b t)).2
    ⟨1, 0, by simp, loopBit_mHom2 b t 1, loopBit_mHom2 b t 0, pairType_mHom2_10 b t⟩

private lemma dHom2_two_eq_one (b : Bool) : dHom2 b 2 = dHom2 b 1 :=
  dHom2_swapBC b 1

private lemma dHom2_eq_iff (b : Bool) (s t : Fin 4) :
    dHom2 b s = dHom2 b t ↔ s = t ∨ s = swapBC t := by
  constructor
  · intro h
    have hle : SubLE (dHom2 b s) (mHom2 b t).toD := h ▸ subLE_refl (dHom2 b s)
    rcases (subLE_dHom2_iff b s (mHom2 b t)).1 hle with ⟨i, j, hij, _, _, hp⟩
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact (hij rfl).elim
    · exact Or.inl (hp.symm.trans (pairType_mHom2_01 b t))
    · exact Or.inr (hp.symm.trans (pairType_mHom2_10 b t))
    · exact (hij rfl).elim
  · rintro (rfl | rfl)
    · rfl
    · exact dHom2_swapBC b t

private lemma eq_dHom2_of_isHom_two {b : Bool} {x : D} (hx : vertexCount x = 2)
    (hh : IsHom b x) : x = dHom2 b 0 ∨ x = dHom2 b 1 ∨ x = dHom2 b 3 := by
  rcases exists_finModel_of_vertexCount hx with ⟨adj, rfl⟩
  let M := finModel 1 adj
  have hl := (isHom_toD_iff b M).1 hh
  have heq : M.toD = dHom2 b (pairType M 0 1) :=
    (eq_of_subLE_of_vertexCount_eq
      ((subLE_dHom2_iff b (pairType M 0 1) M).2 ⟨0, 1, by simp, hl 0, hl 1, rfl⟩)
      (by rw [vertexCount_dHom2, hx])).symm
  rcases fin4_cases (pairType M 0 1) with ht | ht | ht | ht <;> rw [heq, ht]
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · rw [dHom2_two_eq_one]; exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma actNHom_dHom2 (g : N) (b : Bool) (t : Fin 4) :
    actNHom g (dHom2 b t) = dHom2 b (pairPerm g b b t) := by
  change actNFun g (mHom2 b t).toD = dHom2 b (pairPerm g b b t)
  rw [actNFun_toD]
  refine (eq_of_subLE_of_vertexCount_eq ?_
    (by rw [vertexCount_dHom2, vertexCount_toD]; rfl)).symm
  refine (subLE_dHom2_iff b (pairPerm g b b t) (actNModel g (mHom2 b t))).2
    ⟨(0 : Fin 2), (1 : Fin 2), (fun h => by cases h), ?_, ?_, ?_⟩
  · exact (loopBit_actN g (mHom2 b t) 0).trans (loopBit_mHom2 b t 0)
  · exact (loopBit_actN g (mHom2 b t) 1).trans (loopBit_mHom2 b t 1)
  · exact (pairType_actN g (mHom2 b t) (u := (0 : Fin 2)) (v := (1 : Fin 2))
        (fun h => by cases h)).trans
      (by rw [loopBit_mHom2, loopBit_mHom2, pairType_mHom2_01])

private abbrev mMix2 (t : Fin 4) : Model :=
  finModel 1 fun i j =>
    if i = j then i = 1 else if i < j then fstBit t = true else sndBit t = true

private noncomputable def dMix2 (t : Fin 4) : D := (mMix2 t).toD

private lemma vertexCount_dMix2 (t : Fin 4) : vertexCount (dMix2 t) = 2 :=
  vertexCount_finModel 1 _

private lemma loopBit_mMix2_0 (t : Fin 4) : loopBit (mMix2 t) 0 = false :=
  (loopBit_eq_iff (mMix2 t) 0 false).2 (by simp)

private lemma loopBit_mMix2_1 (t : Fin 4) : loopBit (mMix2 t) 1 = true :=
  (loopBit_eq_iff (mMix2 t) 1 true).2 (by simp)

private lemma pairType_mMix2_01 (t : Fin 4) : pairType (mMix2 t) 0 1 = t :=
  (pairType_eq_iff (mMix2 t) 0 1 t).2 ⟨by simp,
    by simp⟩

private lemma subLE_dMix2_iff (t : Fin 4) (M : Model) :
    SubLE (dMix2 t) M.toD ↔
      ∃ u v : M.V, loopBit M u = false ∧ loopBit M v = true ∧ pairType M u v = t := by
  rw [dMix2, model_subLE_iff, modelEmbed_iff_loop_pair]
  constructor
  · rintro ⟨f, _, hl, hp⟩
    exact ⟨f 0, f 1, (hl 0).symm.trans (loopBit_mMix2_0 t),
      (hl 1).symm.trans (loopBit_mMix2_1 t),
      (hp 0 1 (by simp)).symm.trans (pairType_mMix2_01 t)⟩
  · rintro ⟨u, v, hu, hv, hp⟩
    have huv : u ≠ v := fun h => by subst h; exact Bool.noConfusion (hu.symm.trans hv)
    let f : Fin 2 → M.V := fun i => if i = 0 then u else v
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i j hij
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · rfl
      · exact (huv hij).elim
      · exact (huv hij.symm).elim
      · rfl
    · intro i
      rcases fin2_cases i with rfl | rfl
      · exact (loopBit_mMix2_0 t).trans hu.symm
      · exact (loopBit_mMix2_1 t).trans hv.symm
    · intro i j hij
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · exact (hij rfl).elim
      · exact (pairType_mMix2_01 t).trans hp.symm
      · exact (pairType_symm (mMix2 t) 0 1).trans
          ((congr_arg swapBC ((pairType_mMix2_01 t).trans hp.symm)).trans
            (pairType_symm M u v).symm)
      · exact (hij rfl).elim

private lemma dMix2_injective : Function.Injective dMix2 := by
  intro s t h
  have hle : SubLE (dMix2 s) (mMix2 t).toD := h ▸ subLE_refl (dMix2 s)
  rcases (subLE_dMix2_iff s (mMix2 t)).1 hle with ⟨i, j, hi, hj, hp⟩
  have hi0 : i = 0 := by
    rcases fin2_cases i with rfl | rfl
    · rfl
    · exact Bool.noConfusion ((loopBit_mMix2_1 t).symm.trans hi)
  have hj1 : j = 1 := by
    rcases fin2_cases j with rfl | rfl
    · exact Bool.noConfusion ((loopBit_mMix2_0 t).symm.trans hj)
    · rfl
  subst hi0; subst hj1
  exact hp.symm.trans (pairType_mMix2_01 t)

private lemma isMix_dMix2 (t : Fin 4) :
    SubLE (dLoop false) (dMix2 t) ∧ SubLE (dLoop true) (dMix2 t) :=
  ⟨(subLE_dLoop_iff false (mMix2 t)).2 ⟨0, loopBit_mMix2_0 t⟩,
   (subLE_dLoop_iff true (mMix2 t)).2 ⟨1, loopBit_mMix2_1 t⟩⟩

private lemma eq_dMix2_of_mix_two {x : D} (hx : vertexCount x = 2)
    (h0 : SubLE (dLoop false) x) (h1 : SubLE (dLoop true) x) :
    ∃ t : Fin 4, x = dMix2 t := by
  rcases exists_finModel_of_vertexCount hx with ⟨adj, rfl⟩
  let M := finModel 1 adj
  rcases (subLE_dLoop_iff false M).1 h0 with ⟨u, hu⟩
  rcases (subLE_dLoop_iff true M).1 h1 with ⟨v, hv⟩
  refine ⟨pairType M u v, (eq_of_subLE_of_vertexCount_eq ?_
    (by rw [vertexCount_dMix2, hx])).symm⟩
  exact (subLE_dMix2_iff (pairType M u v) M).2 ⟨u, v, hu, hv, rfl⟩

private lemma actNHom_dMix2 (g : N) (t : Fin 4) : actNHom g (dMix2 t) = dMix2 (g.2 t) := by
  change actNFun g (mMix2 t).toD = dMix2 (g.2 t)
  rw [actNFun_toD]
  refine (eq_of_subLE_of_vertexCount_eq ?_
    (by rw [vertexCount_dMix2, vertexCount_toD]; rfl)).symm
  refine (subLE_dMix2_iff (g.2 t) (actNModel g (mMix2 t))).2
    ⟨(0 : Fin 2), (1 : Fin 2), ?_, ?_, ?_⟩
  · exact (loopBit_actN g (mMix2 t) 0).trans (loopBit_mMix2_0 t)
  · exact (loopBit_actN g (mMix2 t) 1).trans (loopBit_mMix2_1 t)
  · exact (pairType_actN g (mMix2 t) (u := (0 : Fin 2)) (v := (1 : Fin 2))
        (fun h => by cases h)).trans
      (by rw [loopBit_mMix2_0, loopBit_mMix2_1, pairType_mMix2_01]; rfl)

private abbrev mStarOut (b : Bool) : Model :=
  finModel 2 fun i j => if i = j then b = true else i = 0

private abbrev mStarIn (b : Bool) : Model :=
  finModel 2 fun i j => if i = j then b = true else j = 0

private noncomputable def dStarOut (b : Bool) : D := (mStarOut b).toD
private noncomputable def dStarIn (b : Bool) : D := (mStarIn b).toD

private lemma vertexCount_dStarOut (b : Bool) : vertexCount (dStarOut b) = 3 :=
  vertexCount_finModel 2 _

private lemma vertexCount_dStarIn (b : Bool) : vertexCount (dStarIn b) = 3 :=
  vertexCount_finModel 2 _

private lemma loopBit_mStarOut (b : Bool) (i : Fin 3) : loopBit (mStarOut b) i = b :=
  (loopBit_eq_iff (mStarOut b) i b).2 (by simp)

private lemma loopBit_mStarIn (b : Bool) (i : Fin 3) : loopBit (mStarIn b) i = b :=
  (loopBit_eq_iff (mStarIn b) i b).2 (by simp)

private lemma isHom_dStarOut (b : Bool) : IsHom b (dStarOut b) :=
  (isHom_toD_iff b (mStarOut b)).2 (loopBit_mStarOut b)

private lemma isHom_dStarIn (b : Bool) : IsHom b (dStarIn b) :=
  (isHom_toD_iff b (mStarIn b)).2 (loopBit_mStarIn b)

private lemma subLE_dStarOut_iff (b : Bool) (M : Model) :
    SubLE (dStarOut b) M.toD ↔ ∃ u₀ u₁ u₂ : M.V,
      u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧
      loopBit M u₀ = b ∧ loopBit M u₁ = b ∧ loopBit M u₂ = b ∧
      pairType M u₀ u₁ = 1 ∧ pairType M u₀ u₂ = 1 ∧ pairType M u₁ u₂ = 0 := by
  rw [dStarOut, model_subLE_iff]
  constructor
  · rintro ⟨f, hf, hfa⟩
    have hl : ∀ i, loopBit M (f i) = b := fun i =>
      (pbool_congr (hfa i i)).symm.trans (loopBit_mStarOut b i)
    have hne : ∀ {i j : Fin 3}, i ≠ j → (M.adj (f i) (f j) ↔ i = 0) := fun {i j} hij => by
      refine (hfa i j).symm.trans ?_
      change (if i = j then _ else i = 0) ↔ i = 0
      rw [if_neg hij]
    refine ⟨f 0, f 1, f 2, hf.ne (by simp), hf.ne (by simp), hf.ne (by simp),
      hl 0, hl 1, hl 2, ?_, ?_, ?_⟩
    · exact (pairType_eq_one_iff M _ _).2
        ⟨(hne (by simp)).2 rfl, fun h => by have := (hne (by simp)).1 h; omega⟩
    · exact (pairType_eq_one_iff M _ _).2
        ⟨(hne (by simp)).2 rfl, fun h => by have := (hne (by simp)).1 h; omega⟩
    · exact (pairType_eq_zero_iff M _ _).2
        ⟨fun h => by have := (hne (by simp)).1 h; omega,
         fun h => by have := (hne (by simp)).1 h; omega⟩
  · rintro ⟨u₀, u₁, u₂, h01, h02, h12, hl0, hl1, hl2, hp01, hp02, hp12⟩
    let f : Fin 3 → M.V := fun i => match i with | ⟨0, _⟩ => u₀ | ⟨1, _⟩ => u₁ | ⟨2, _⟩ => u₂
    rcases (pairType_eq_one_iff M u₀ u₁).1 hp01 with ⟨e01, ne10⟩
    rcases (pairType_eq_one_iff M u₀ u₂).1 hp02 with ⟨e02, ne20⟩
    rcases (pairType_eq_zero_iff M u₁ u₂).1 hp12 with ⟨ne12, ne21⟩
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      all_goals
        first | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim |
            exact (h02 hij).elim | exact (h02 hij.symm).elim |
            exact (h12 hij).elim | exact (h12 hij.symm).elim
    · intro i j
      change (if i = j then b = true else i = 0) ↔ M.adj (f i) (f j)
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      · simpa using ((loopBit_eq_iff M u₀ b).1 hl0).symm
      · simpa using e01
      · simpa using e02
      · simpa using ne10
      · simpa using ((loopBit_eq_iff M u₁ b).1 hl1).symm
      · simpa using ne12
      · simpa using ne20
      · simpa using ne21
      · simpa using ((loopBit_eq_iff M u₂ b).1 hl2).symm

private lemma subLE_dStarIn_iff (b : Bool) (M : Model) :
    SubLE (dStarIn b) M.toD ↔ ∃ u₀ u₁ u₂ : M.V,
      u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧
      loopBit M u₀ = b ∧ loopBit M u₁ = b ∧ loopBit M u₂ = b ∧
      pairType M u₁ u₀ = 1 ∧ pairType M u₂ u₀ = 1 ∧ pairType M u₁ u₂ = 0 := by
  rw [dStarIn, model_subLE_iff]
  constructor
  · rintro ⟨f, hf, hfa⟩
    have hl : ∀ i, loopBit M (f i) = b := fun i =>
      (pbool_congr (hfa i i)).symm.trans (loopBit_mStarIn b i)
    have hne : ∀ {i j : Fin 3}, i ≠ j → (M.adj (f i) (f j) ↔ j = 0) := fun {i j} hij => by
      refine (hfa i j).symm.trans ?_
      change (if i = j then _ else j = 0) ↔ j = 0
      rw [if_neg hij]
    refine ⟨f 0, f 1, f 2, hf.ne (by simp), hf.ne (by simp), hf.ne (by simp),
      hl 0, hl 1, hl 2, ?_, ?_, ?_⟩
    · exact (pairType_eq_one_iff M _ _).2
        ⟨(hne (by simp)).2 rfl, fun h => by have := (hne (by simp)).1 h; omega⟩
    · exact (pairType_eq_one_iff M _ _).2
        ⟨(hne (by simp)).2 rfl, fun h => by have := (hne (by simp)).1 h; omega⟩
    · exact (pairType_eq_zero_iff M _ _).2
        ⟨fun h => by have := (hne (by simp)).1 h; omega,
         fun h => by have := (hne (by simp)).1 h; omega⟩
  · rintro ⟨u₀, u₁, u₂, h01, h02, h12, hl0, hl1, hl2, hp10, hp20, hp12⟩
    let f : Fin 3 → M.V := fun i => match i with | ⟨0, _⟩ => u₀ | ⟨1, _⟩ => u₁ | ⟨2, _⟩ => u₂
    rcases (pairType_eq_one_iff M u₁ u₀).1 hp10 with ⟨e10, ne01⟩
    rcases (pairType_eq_one_iff M u₂ u₀).1 hp20 with ⟨e20, ne02⟩
    rcases (pairType_eq_zero_iff M u₁ u₂).1 hp12 with ⟨ne12, ne21⟩
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      all_goals
        first | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim |
            exact (h02 hij).elim | exact (h02 hij.symm).elim |
            exact (h12 hij).elim | exact (h12 hij.symm).elim
    · intro i j
      change (if i = j then b = true else j = 0) ↔ M.adj (f i) (f j)
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      · simpa using ((loopBit_eq_iff M u₀ b).1 hl0).symm
      · simpa using ne01
      · simpa using ne02
      · simpa using e10
      · simpa using ((loopBit_eq_iff M u₁ b).1 hl1).symm
      · simpa using ne12
      · simpa using e20
      · simpa using ne21
      · simpa using ((loopBit_eq_iff M u₂ b).1 hl2).symm

private lemma dStarOut_ne_dStarIn (b : Bool) : dStarOut b ≠ dStarIn b := by
  intro h
  have hle : SubLE (dStarOut b) (mStarIn b).toD := h ▸ subLE_refl (dStarOut b)
  rcases (subLE_dStarOut_iff b (mStarIn b)).1 hle with
    ⟨u₀, u₁, u₂, h01, h02, h12, _, _, _, hp01, hp02, _⟩
  have e1 : (mStarIn b).adj u₀ u₁ := ((pairType_eq_one_iff _ _ _).1 hp01).1
  have e2 : (mStarIn b).adj u₀ u₂ := ((pairType_eq_one_iff _ _ _).1 hp02).1
  change (if u₀ = u₁ then b = true else u₁ = 0) at e1
  change (if u₀ = u₂ then b = true else u₂ = 0) at e2
  rw [if_neg h01] at e1
  rw [if_neg h02] at e2
  exact h12 (e1.trans e2.symm)

private def elemZ (i : Fin 4) : N :=
  (fun j => if j = i then Multiplicative.ofAdd (1 : ZMod 2) else 1, 1)

private lemma actNHom_starOut_swap (b : Bool) (g : N)
    (h0 : pairPerm g b b 0 = 0) (h1 : pairPerm g b b 1 = 2) :
    actNHom g (dStarOut b) = dStarIn b := by
  change actNFun g (mStarOut b).toD = dStarIn b
  rw [actNFun_toD]
  refine (eq_of_subLE_of_vertexCount_eq ?_
    (by rw [vertexCount_dStarIn, vertexCount_toD]; rfl)).symm
  have h2 : pairPerm g b b 2 = 1 := by
    have := pairPerm_swap g b b 1
    change pairPerm g b b 2 = swapBC (pairPerm g b b 1) at this
    rw [h1] at this; exact this
  refine (subLE_dStarIn_iff b (actNModel g (mStarOut b))).2
    ⟨(0 : Fin 3), (1 : Fin 3), (2 : Fin 3), (fun h => by cases h), (fun h => by cases h),
      (fun h => by cases h),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (loopBit_actN g (mStarOut b) 0).trans (loopBit_mStarOut b 0)
  · exact (loopBit_actN g (mStarOut b) 1).trans (loopBit_mStarOut b 1)
  · exact (loopBit_actN g (mStarOut b) 2).trans (loopBit_mStarOut b 2)
  · have hp : pairType (mStarOut b) 1 0 = 2 :=
      (pairType_eq_two_iff _ _ _).2 ⟨by simp,
        by simp⟩
    exact (pairType_actN g (mStarOut b) (u := (1 : Fin 3)) (v := (0 : Fin 3))
        (fun h => by cases h)).trans
      (by rw [loopBit_mStarOut, loopBit_mStarOut, hp, h2])
  · have hp : pairType (mStarOut b) 2 0 = 2 :=
      (pairType_eq_two_iff _ _ _).2 ⟨by simp,
        by simp⟩
    exact (pairType_actN g (mStarOut b) (u := (2 : Fin 3)) (v := (0 : Fin 3))
        (fun h => by cases h)).trans
      (by rw [loopBit_mStarOut, loopBit_mStarOut, hp, h2])
  · have hp : pairType (mStarOut b) 1 2 = 0 :=
      (pairType_eq_zero_iff _ _ _).2 ⟨by simp,
        by simp⟩
    exact (pairType_actN g (mStarOut b) (u := (1 : Fin 3)) (v := (2 : Fin 3))
        (fun h => by cases h)).trans
      (by rw [loopBit_mStarOut, loopBit_mStarOut, hp, h0])

private lemma actNHom_starOut_fix (b : Bool) (g : N)
    (h0 : pairPerm g b b 0 = 0) (h1 : pairPerm g b b 1 = 1) :
    actNHom g (dStarOut b) = dStarOut b := by
  change actNFun g (mStarOut b).toD = dStarOut b
  rw [actNFun_toD]
  refine (eq_of_subLE_of_vertexCount_eq ?_
    (by rw [vertexCount_dStarOut, vertexCount_toD]; rfl)).symm
  refine (subLE_dStarOut_iff b (actNModel g (mStarOut b))).2
    ⟨(0 : Fin 3), (1 : Fin 3), (2 : Fin 3), (fun h => by cases h), (fun h => by cases h),
      (fun h => by cases h),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (loopBit_actN g (mStarOut b) 0).trans (loopBit_mStarOut b 0)
  · exact (loopBit_actN g (mStarOut b) 1).trans (loopBit_mStarOut b 1)
  · exact (loopBit_actN g (mStarOut b) 2).trans (loopBit_mStarOut b 2)
  · have hp : pairType (mStarOut b) 0 1 = 1 :=
      (pairType_eq_one_iff _ _ _).2 ⟨by simp,
        by simp⟩
    exact (pairType_actN g (mStarOut b) (u := (0 : Fin 3)) (v := (1 : Fin 3))
        (fun h => by cases h)).trans
      (by rw [loopBit_mStarOut, loopBit_mStarOut, hp, h1])
  · have hp : pairType (mStarOut b) 0 2 = 1 :=
      (pairType_eq_one_iff _ _ _).2 ⟨by simp,
        by simp⟩
    exact (pairType_actN g (mStarOut b) (u := (0 : Fin 3)) (v := (2 : Fin 3))
        (fun h => by cases h)).trans
      (by rw [loopBit_mStarOut, loopBit_mStarOut, hp, h1])
  · have hp : pairType (mStarOut b) 1 2 = 0 :=
      (pairType_eq_zero_iff _ _ _).2 ⟨by simp,
        by simp⟩
    exact (pairType_actN g (mStarOut b) (u := (1 : Fin 3)) (v := (2 : Fin 3))
        (fun h => by cases h)).trans
      (by rw [loopBit_mStarOut, loopBit_mStarOut, hp, h0])

private lemma actionHom_injective : Function.Injective actionHom := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro g hg
  have happ : ∀ z : D, actNHom g.left (actLHom g.right z) = z := by
    intro z
    have h1 : actionHom g z = z := by rw [MonoidHom.mem_ker.1 hg]; rfl
    exact h1
  have hr : g.right = 1 := by
    rcases zmod2_cases (Multiplicative.toAdd g.right) with h0 | h1
    · exact h0
    · have hz := happ (dLoop false)
      have hact : actLHom g.right (dLoop false) = dLoop true := by
        change (if Multiplicative.toAdd g.right = 0 then (1 : SubLE ≃r SubLE) else toggleAut)
          (dLoop false) = dLoop true
        rw [if_neg (by rw [h1]; exact one_ne_zero)]
        exact toggleAut_dLoop false
      rw [hact, actNHom_dLoop] at hz
      exact (dLoop_false_ne_true hz.symm).elim
  have happN : ∀ z : D, actNHom g.left z = z := fun z => by
    simpa only [hr, map_one, RelIso.one_apply] using happ z
  have hv0 : g.left.1 0 = 1 := by
    rcases zmod2_cases (Multiplicative.toAdd (g.left.1 0)) with h0 | h1
    · exact h0
    · have hz := happN (dHom2 false 0)
      rw [actNHom_dHom2] at hz
      have hp : pairPerm g.left false false 0 = 3 := by
        dsimp only [pairPerm, Equiv.Perm.mul_apply]
        rcases zmod2_cases (Multiplicative.toAdd (g.left.1 2)) with hc | hc <;>
          rw [h1, hc] <;> rfl
      rw [hp, dHom2_eq_iff] at hz
      rcases hz with h | h <;> cases h
  have hv1 : g.left.1 1 = 1 := by
    rcases zmod2_cases (Multiplicative.toAdd (g.left.1 1)) with h0 | h1
    · exact h0
    · have hz := happN (dHom2 true 0)
      rw [actNHom_dHom2] at hz
      have hp : pairPerm g.left true true 0 = 3 := by
        dsimp only [pairPerm, Equiv.Perm.mul_apply]
        rcases zmod2_cases (Multiplicative.toAdd (g.left.1 3)) with hc | hc <;>
          rw [h1, hc] <;> rfl
      rw [hp, dHom2_eq_iff] at hz
      rcases hz with h | h <;> cases h
  have hv2 : g.left.1 2 = 1 := by
    rcases zmod2_cases (Multiplicative.toAdd (g.left.1 2)) with h0 | h1
    · exact h0
    · have hsw : actNHom g.left (dStarOut false) = dStarIn false :=
        actNHom_starOut_swap false g.left
          (by dsimp only [pairPerm, Equiv.Perm.mul_apply]; rw [show Multiplicative.toAdd
              (g.left.1 0) = 0 from hv0, h1]; rfl)
          (by dsimp only [pairPerm, Equiv.Perm.mul_apply]; rw [show Multiplicative.toAdd
              (g.left.1 0) = 0 from hv0, h1]; rfl)
      exact (dStarOut_ne_dStarIn false ((happN (dStarOut false)).symm.trans hsw)).elim
  have hv3 : g.left.1 3 = 1 := by
    rcases zmod2_cases (Multiplicative.toAdd (g.left.1 3)) with h0 | h1
    · exact h0
    · have hsw : actNHom g.left (dStarOut true) = dStarIn true :=
        actNHom_starOut_swap true g.left
          (by dsimp only [pairPerm, Equiv.Perm.mul_apply]; rw [show Multiplicative.toAdd
              (g.left.1 1) = 0 from hv1, h1]; rfl)
          (by dsimp only [pairPerm, Equiv.Perm.mul_apply]; rw [show Multiplicative.toAdd
              (g.left.1 1) = 0 from hv1, h1]; rfl)
      exact (dStarOut_ne_dStarIn true ((happN (dStarOut true)).symm.trans hsw)).elim
  have hpi : g.left.2 = 1 := Equiv.ext fun t =>
    dMix2_injective ((actNHom_dMix2 g.left t).symm.trans (happN (dMix2 t)))
  have hv : g.left.1 = 1 := funext fun i =>
    match i with | ⟨0, _⟩ => hv0 | ⟨1, _⟩ => hv1 | ⟨2, _⟩ => hv2 | ⟨3, _⟩ => hv3
  exact SemidirectProduct.ext (Prod.ext hv hpi) hr

private lemma exists_ne_id_fixes_le_two :
    ∃ φ : SubLE ≃r SubLE, φ ≠ 1 ∧ ∀ x : D, vertexCount x ≤ 2 → φ x = x := by
  refine ⟨actNHom (elemZ 2), ?_, ?_⟩
  · intro h
    have h1 : actNHom (elemZ 2) (dStarOut false) = dStarOut false := by rw [h]; rfl
    have h2 : actNHom (elemZ 2) (dStarOut false) = dStarIn false :=
      actNHom_starOut_swap false (elemZ 2) rfl rfl
    exact dStarOut_ne_dStarIn false (h1.symm.trans h2)
  · intro x hx
    have hpos := vertexCount_pos x
    have h12 : vertexCount x = 1 ∨ vertexCount x = 2 := by omega
    rcases h12 with h1 | h2
    · rcases eq_dLoop_of_vertexCount_one h1 with rfl | rfl <;> exact actNHom_dLoop _ _
    · by_cases hl0 : SubLE (dLoop false) x
      · by_cases hl1 : SubLE (dLoop true) x
        · rcases eq_dMix2_of_mix_two h2 hl0 hl1 with ⟨t, rfl⟩
          exact actNHom_dMix2 (elemZ 2) t
        · rcases eq_dHom2_of_isHom_two (b := false) h2 hl1 with rfl | rfl | rfl
          · exact actNHom_dHom2 (elemZ 2) false 0
          · exact (actNHom_dHom2 (elemZ 2) false 1).trans (dHom2_two_eq_one false)
          · exact actNHom_dHom2 (elemZ 2) false 3
      · rcases eq_dHom2_of_isHom_two (b := true) h2 hl0 with rfl | rfl | rfl <;>
          exact actNHom_dHom2 (elemZ 2) true _

private def IsNormalized (φ : SubLE ≃r SubLE) : Prop :=
  (∀ b : Bool, φ (dLoop b) = dLoop b) ∧
  (∀ b : Bool, ∀ t : Fin 4, φ (dHom2 b t) = dHom2 b t) ∧
  (∀ t : Fin 4, φ (dMix2 t) = dMix2 t) ∧
  (∀ b : Bool, φ (dStarOut b) = dStarOut b ∧ φ (dStarIn b) = dStarIn b)

private lemma isNormalized_of_fixes_le_three {φ : SubLE ≃r SubLE}
    (h : ∀ x : D, vertexCount x ≤ 3 → φ x = x) : IsNormalized φ :=
  ⟨fun b => h (dLoop b) (by rw [vertexCount_dLoop]; simp),
   fun b t => h (dHom2 b t) (by rw [vertexCount_dHom2]; simp),
   fun t => h (dMix2 t) (by rw [vertexCount_dMix2]; simp),
   fun b => ⟨h (dStarOut b) (by rw [vertexCount_dStarOut]),
             h (dStarIn b) (by rw [vertexCount_dStarIn])⟩⟩

private lemma aut_isHom_iff {φ : SubLE ≃r SubLE} (hl : ∀ b, φ (dLoop b) = dLoop b)
    (b : Bool) (x : D) : IsHom b (φ x) ↔ IsHom b x := by
  unfold IsHom
  conv_lhs => rw [← hl (!b)]
  exact not_congr φ.map_rel_iff

private def HasTwoHom3Covers (b : Bool) (u : D) : Prop :=
  ∃ z₁ z₂ : D, z₁ ≠ z₂ ∧ vertexCount z₁ = 3 ∧ vertexCount z₂ = 3 ∧
    IsHom b z₁ ∧ IsHom b z₂ ∧
    (∀ y : D, vertexCount y = 2 → (SubLE y z₁ ↔ y = u)) ∧
    (∀ y : D, vertexCount y = 2 → (SubLE y z₂ ↔ y = u))

private lemma hasTwoHom3Covers_dHom2_one (b : Bool) : HasTwoHom3Covers b (dHom2 b 1) := by
  let mTT : Model := finModel 2 fun i j => if i = j then b = true else i < j
  let mC3 : Model := finModel 2 fun i j =>
    if i = j then b = true else (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
  have hTT_hom : ∀ i, loopBit mTT i = b := fun i =>
    (loopBit_eq_iff mTT i b).2 (by simp [mTT])
  have hC3_hom : ∀ i, loopBit mC3 i = b := fun i =>
    (loopBit_eq_iff mC3 i b).2 (by simp [mC3])
  have hTT_pair : ∀ i j : Fin 3, i ≠ j →
      pairType mTT i j = 1 ∨ pairType mTT i j = 2 := fun i j hij => by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Or.inl ((pairType_eq_one_iff mTT i j).2 ?_)
      change (if i = j then _ else i < j) ∧ ¬ (if j = i then _ else j < i)
      rw [if_neg hij, if_neg hij.symm]; exact ⟨hlt, by omega⟩
    · refine Or.inr ((pairType_eq_two_iff mTT i j).2 ?_)
      change ¬ (if i = j then _ else i < j) ∧ (if j = i then _ else j < i)
      rw [if_neg hij, if_neg hij.symm]; exact ⟨by omega, hgt⟩
  have hC3_pair : ∀ i j : Fin 3, i ≠ j →
      pairType mC3 i j = 1 ∨ pairType mC3 i j = 2 := fun i j hij => by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    · exact (hij rfl).elim
    · exact Or.inl ((pairType_eq_one_iff mC3 0 1).2
        ⟨by simp [mC3], by simp [mC3]⟩)
    · exact Or.inr ((pairType_eq_two_iff mC3 0 2).2
        ⟨by simp [mC3], by simp [mC3]⟩)
    · exact Or.inr ((pairType_eq_two_iff mC3 1 0).2
        ⟨by simp [mC3], by simp [mC3]⟩)
    · exact (hij rfl).elim
    · exact Or.inl ((pairType_eq_one_iff mC3 1 2).2
        ⟨by simp [mC3], by simp [mC3]⟩)
    · exact Or.inl ((pairType_eq_one_iff mC3 2 0).2
        ⟨by simp [mC3], by simp [mC3]⟩)
    · exact Or.inr ((pairType_eq_two_iff mC3 2 1).2
        ⟨by simp [mC3], by simp [mC3]⟩)
    · exact (hij rfl).elim
  have hdeck : ∀ (M : Model), (∀ v, loopBit M v = b) →
      (∀ u v, u ≠ v → pairType M u v = 1 ∨ pairType M u v = 2) →
      (∃ u v, u ≠ v ∧ pairType M u v = 1) →
      ∀ y : D, vertexCount y = 2 → (SubLE y M.toD ↔ y = dHom2 b 1) := by
    intro M hl hp hex y hy
    refine ⟨fun hle => ?_, fun h => ?_⟩
    · have hhy : IsHom b y := fun hd => (isHom_toD_iff b M).2 hl (subLE_trans hd hle)
      rcases eq_dHom2_of_isHom_two hy hhy with rfl | rfl | rfl
      · rcases (subLE_dHom2_iff b 0 M).1 hle with ⟨u, v, huv, _, _, h0⟩
        rcases hp u v huv with h1 | h2 <;> exact absurd (congr_arg Fin.val (h0.symm.trans ‹_›))
          (by simp)
      · rfl
      · rcases (subLE_dHom2_iff b 3 M).1 hle with ⟨u, v, huv, _, _, h3⟩
        rcases hp u v huv with h1 | h2 <;> exact absurd (congr_arg Fin.val (h3.symm.trans ‹_›))
          (by simp)
    · subst h
      rcases hex with ⟨u, v, huv, h1⟩
      exact (subLE_dHom2_iff b 1 M).2 ⟨u, v, huv, hl u, hl v, h1⟩
  have hne : mTT.toD ≠ mC3.toD := by
    intro heq
    rcases (model_toD_eq_iff mTT mC3).1 heq with ⟨e, he⟩
    have h01 : mC3.adj (e 0) (e 1) := (he 0 1).1 (by simp [mTT])
    have h02 : mC3.adj (e 0) (e 2) := (he 0 2).1 (by simp [mTT])
    have hne1 : e 0 ≠ e 1 := e.injective.ne (fun h => by cases h)
    have hne2 : e 0 ≠ e 2 := e.injective.ne (fun h => by cases h)
    have hne12 : e 1 ≠ e 2 := e.injective.ne (fun h => by cases h)
    change if e 0 = e 1 then _ else _ at h01
    change if e 0 = e 2 then _ else _ at h02
    rw [if_neg hne1] at h01
    rw [if_neg hne2] at h02
    rcases h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases h02 with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩
    all_goals first | exact hne12 (hb.trans hd.symm) |
      cases ha.symm.trans hc
  refine ⟨mTT.toD, mC3.toD, hne, vertexCount_finModel 2 _, vertexCount_finModel 2 _,
    (isHom_toD_iff b mTT).2 hTT_hom, (isHom_toD_iff b mC3).2 hC3_hom, ?_, ?_⟩
  · refine hdeck mTT hTT_hom hTT_pair ⟨0, 1, by simp, ?_⟩
    exact (pairType_eq_one_iff mTT 0 1).2 ⟨by simp [mTT], by simp [mTT]⟩
  · refine hdeck mC3 hC3_hom hC3_pair ⟨0, 1, by simp, ?_⟩
    exact (pairType_eq_one_iff mC3 0 1).2 ⟨by simp [mC3], by simp [mC3]⟩

private lemma not_hasTwoHom3Covers_sym (b : Bool) {t : Fin 4} (ht : t = 0 ∨ t = 3) :
    ¬ HasTwoHom3Covers b (dHom2 b t) := by
  rintro ⟨z₁, z₂, hne, hc₁, hc₂, hh₁, hh₂, hd₁, hd₂⟩
  have huniq : ∀ z : D, vertexCount z = 3 → IsHom b z →
      (∀ y, vertexCount y = 2 → (SubLE y z ↔ y = dHom2 b t)) →
      z = (finModel 2 fun i j => if i = j then b = true else fstBit t = true).toD := by
    intro z hcz hhz hdz
    rcases exists_finModel_of_vertexCount hcz with ⟨adj, rfl⟩
    let M := finModel 2 adj
    let K := finModel 2 fun i j => if i = j then b = true else fstBit t = true
    have hl := (isHom_toD_iff b M).1 hhz
    refine (model_toD_eq_iff M K).2 ((modelIso_iff_loop_pair M K).2 ⟨Equiv.refl _, ?_, ?_⟩)
    · intro i
      exact (hl i).trans ((loopBit_eq_iff K i b).2 (by simp [K])).symm
    · intro i j hij
      have hle : SubLE (dHom2 b (pairType M i j)) M.toD :=
        (subLE_dHom2_iff b (pairType M i j) M).2 ⟨i, j, hij, hl i, hl j, rfl⟩
      have heq := (hdz _ (vertexCount_dHom2 b _)).1 hle
      have hpt : pairType M i j = t := by
        rcases (dHom2_eq_iff b _ t).1 heq with h | h
        · exact h
        · rcases ht with rfl | rfl <;> exact h
      have hk : pairType K i j = t := by
        refine (pairType_eq_iff K i j t).2 ?_
        have hst : sndBit t = fstBit t := by rcases ht with rfl | rfl <;> rfl
        rw [hst]
        exact ⟨by change (if i = j then _ else _) ↔ _; rw [if_neg hij],
               by change (if j = i then _ else _) ↔ _; rw [if_neg hij.symm]⟩
      exact hpt.trans hk.symm
  exact hne ((huniq z₁ hc₁ hh₁ hd₁).trans (huniq z₂ hc₂ hh₂ hd₂).symm)

private def HasUniformHom4Cover (b : Bool) (z : D) : Prop :=
  ∃ w : D, vertexCount w = 4 ∧ IsHom b w ∧
    ∀ z' : D, vertexCount z' = 3 → (SubLE z' w ↔ z' = z)

private abbrev mArcIso (b : Bool) : Model :=
  finModel 2 fun i j => if i = j then b = true else i = 0 ∧ j = 1

private abbrev mDirPath3 (b : Bool) : Model :=
  finModel 2 fun i j => if i = j then b = true else (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

private noncomputable def dArcIso (b : Bool) : D := (mArcIso b).toD
private noncomputable def dDirPath3 (b : Bool) : D := (mDirPath3 b).toD

private lemma subLE_dArcIso_iff (b : Bool) (M : Model) :
    SubLE (dArcIso b) M.toD ↔ ∃ u₀ u₁ u₂ : M.V,
      u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧
      loopBit M u₀ = b ∧ loopBit M u₁ = b ∧ loopBit M u₂ = b ∧
      pairType M u₀ u₁ = 1 ∧ pairType M u₀ u₂ = 0 ∧ pairType M u₁ u₂ = 0 := by
  rw [dArcIso, model_subLE_iff]
  constructor
  · rintro ⟨f, hf, hfa⟩
    have hl : ∀ i, loopBit M (f i) = b := fun i =>
      (pbool_congr (hfa i i)).symm.trans
        ((loopBit_eq_iff (mArcIso b) i b).2 (by simp))
    have hne : ∀ {i j : Fin 3}, i ≠ j → (M.adj (f i) (f j) ↔ i = 0 ∧ j = 1) :=
      fun {i j} hij => (hfa i j).symm.trans
        (by change (if i = j then _ else _) ↔ _; rw [if_neg hij])
    refine ⟨f 0, f 1, f 2, hf.ne (by simp), hf.ne (by simp), hf.ne (by simp),
      hl 0, hl 1, hl 2, ?_, ?_, ?_⟩
    · exact (pairType_eq_one_iff M _ _).2
        ⟨(hne (by simp)).2 ⟨rfl, rfl⟩, fun h => by have := ((hne (by simp)).1 h).1; omega⟩
    · exact (pairType_eq_zero_iff M _ _).2
        ⟨fun h => by have := ((hne (by simp)).1 h).2; omega,
         fun h => by have := ((hne (by simp)).1 h).1; omega⟩
    · exact (pairType_eq_zero_iff M _ _).2
        ⟨fun h => by have := ((hne (by simp)).1 h).1; omega,
         fun h => by have := ((hne (by simp)).1 h).1; omega⟩
  · rintro ⟨u₀, u₁, u₂, h01, h02, h12, hl0, hl1, hl2, hp01, hp02, hp12⟩
    let f : Fin 3 → M.V := fun i => match i with | ⟨0, _⟩ => u₀ | ⟨1, _⟩ => u₁ | ⟨2, _⟩ => u₂
    rcases (pairType_eq_one_iff M u₀ u₁).1 hp01 with ⟨e01, ne10⟩
    rcases (pairType_eq_zero_iff M u₀ u₂).1 hp02 with ⟨ne02, ne20⟩
    rcases (pairType_eq_zero_iff M u₁ u₂).1 hp12 with ⟨ne12, ne21⟩
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      all_goals
        first | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim |
            exact (h02 hij).elim | exact (h02 hij.symm).elim |
            exact (h12 hij).elim | exact (h12 hij.symm).elim
    · intro i j
      change (if i = j then b = true else i = 0 ∧ j = 1) ↔ M.adj (f i) (f j)
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      · simpa using ((loopBit_eq_iff M u₀ b).1 hl0).symm
      · simpa using e01
      · simpa using ne02
      · simpa using ne10
      · simpa using ((loopBit_eq_iff M u₁ b).1 hl1).symm
      · simpa using ne12
      · simpa using ne20
      · simpa using ne21
      · simpa using ((loopBit_eq_iff M u₂ b).1 hl2).symm

private lemma subLE_dDirPath3_iff (b : Bool) (M : Model) :
    SubLE (dDirPath3 b) M.toD ↔ ∃ u₀ u₁ u₂ : M.V,
      u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧
      loopBit M u₀ = b ∧ loopBit M u₁ = b ∧ loopBit M u₂ = b ∧
      pairType M u₀ u₁ = 1 ∧ pairType M u₁ u₂ = 1 ∧ pairType M u₀ u₂ = 0 := by
  rw [dDirPath3, model_subLE_iff]
  constructor
  · rintro ⟨f, hf, hfa⟩
    have hl : ∀ i, loopBit M (f i) = b := fun i =>
      (pbool_congr (hfa i i)).symm.trans
        ((loopBit_eq_iff (mDirPath3 b) i b).2 (by simp))
    have hne : ∀ {i j : Fin 3}, i ≠ j →
        (M.adj (f i) (f j) ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)) :=
      fun {i j} hij => (hfa i j).symm.trans
        (by change (if i = j then _ else _) ↔ _; rw [if_neg hij])
    refine ⟨f 0, f 1, f 2, hf.ne (by simp), hf.ne (by simp), hf.ne (by simp),
      hl 0, hl 1, hl 2, ?_, ?_, ?_⟩
    · exact (pairType_eq_one_iff M _ _).2
        ⟨(hne (by simp)).2 (Or.inl ⟨rfl, rfl⟩),
         fun h => by rcases (hne (by simp)).1 h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega⟩
    · exact (pairType_eq_one_iff M _ _).2
        ⟨(hne (by simp)).2 (Or.inr ⟨rfl, rfl⟩),
         fun h => by rcases (hne (by simp)).1 h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega⟩
    · exact (pairType_eq_zero_iff M _ _).2
        ⟨fun h => by rcases (hne (by simp)).1 h with ⟨_, hb⟩ | ⟨ha, _⟩ <;> omega,
         fun h => by rcases (hne (by simp)).1 h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega⟩
  · rintro ⟨u₀, u₁, u₂, h01, h02, h12, hl0, hl1, hl2, hp01, hp12, hp02⟩
    let f : Fin 3 → M.V := fun i => match i with | ⟨0, _⟩ => u₀ | ⟨1, _⟩ => u₁ | ⟨2, _⟩ => u₂
    rcases (pairType_eq_one_iff M u₀ u₁).1 hp01 with ⟨e01, ne10⟩
    rcases (pairType_eq_one_iff M u₁ u₂).1 hp12 with ⟨e12, ne21⟩
    rcases (pairType_eq_zero_iff M u₀ u₂).1 hp02 with ⟨ne02, ne20⟩
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      all_goals
        first | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim |
            exact (h02 hij).elim | exact (h02 hij.symm).elim |
            exact (h12 hij).elim | exact (h12 hij.symm).elim
    · intro i j
      change (if i = j then b = true else (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)) ↔ M.adj (f i) (f j)
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      · simpa using ((loopBit_eq_iff M u₀ b).1 hl0).symm
      · simpa using e01
      · simpa using ne02
      · simpa using ne10
      · simpa using ((loopBit_eq_iff M u₁ b).1 hl1).symm
      · simpa using e12
      · simpa using ne20
      · simpa using ne21
      · simpa using ((loopBit_eq_iff M u₂ b).1 hl2).symm

private lemma hom3_zero_one_classify (b : Bool) {z : D} (hcz : vertexCount z = 3)
    (hhz : IsHom b z) (h0 : SubLE (dHom2 b 0) z) (h1 : SubLE (dHom2 b 1) z)
    (hno3 : ¬ SubLE (dHom2 b 3) z) :
    z = dArcIso b ∨ z = dDirPath3 b ∨ z = dStarOut b ∨ z = dStarIn b := by
  rcases exists_finModel_of_vertexCount hcz with ⟨adj, rfl⟩
  let M := finModel 2 adj
  have hl := (isHom_toD_iff b M).1 hhz
  have hpt : ∀ u v : Fin 3, u ≠ v →
      pairType M u v = 0 ∨ pairType M u v = 1 ∨ pairType M u v = 2 := by
    intro u v huv
    rcases fin4_cases (pairType M u v) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (hno3 ((subLE_dHom2_iff b 3 M).2 ⟨u, v, huv, hl u, hl v, h⟩)).elim
  rcases (subLE_dHom2_iff b 0 M).1 h0 with ⟨u, v, huv, _, _, hpuv⟩
  obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
    rcases fin3_cases u with rfl | rfl | rfl <;> rcases fin3_cases v with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact ⟨2, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨2, by simp, by simp⟩
    · exact (huv rfl).elim
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · exact (huv rfl).elim
  have hsym0 : ∀ {a c : Fin 3}, pairType M a c = 0 → pairType M c a = 0 := fun {a c} h =>
    (pairType_symm M a c).trans (by rw [h]; rfl)
  have hsym1 : ∀ {a c : Fin 3}, pairType M a c = 2 → pairType M c a = 1 := fun {a c} h =>
    (pairType_symm M a c).trans (by rw [h]; rfl)
  have eq3 : ∀ {y : D}, vertexCount y = 3 → SubLE y M.toD → M.toD = y :=
    fun {y} hy hle => (eq_of_subLE_of_vertexCount_eq hle (by rw [hy, hcz])).symm
  rcases hpt w u hwu with h0u | h1u | h2u <;> rcases hpt w v hwv with h0v | h1v | h2v
  · -- all pairs 0: contradicts `h1`
    rcases (subLE_dHom2_iff b 1 M).1 h1 with ⟨a, c, hac, _, _, hac1⟩
    have hmem : ∀ x : Fin 3, x = u ∨ x = v ∨ x = w := by
      intro x; by_contra hall
      rcases fin3_cases u with rfl | rfl | rfl <;> rcases fin3_cases v with rfl | rfl | rfl <;>
        rcases fin3_cases w with rfl | rfl | rfl <;> rcases fin3_cases x with rfl | rfl | rfl <;>
        first | exact huv rfl | exact hwu rfl | exact hwv rfl |
          exact hall (Or.inl rfl) | exact hall (Or.inr (Or.inl rfl)) |
          exact hall (Or.inr (Or.inr rfl))
    have hzero : pairType M a c = 0 := by
      rcases hmem a with rfl | rfl | rfl <;> rcases hmem c with rfl | rfl | rfl
      all_goals
        first | exact (hac rfl).elim | exact hpuv | exact hsym0 hpuv |
            exact h0u | exact hsym0 h0u | exact h0v | exact hsym0 h0v
    exact absurd (congr_arg Fin.val (hzero.symm.trans hac1)) (by simp)
  · exact Or.inl (eq3 (vertexCount_finModel 2 _) ((subLE_dArcIso_iff b M).2
      ⟨w, v, u, hwv, hwu, huv.symm, hl w, hl v, hl u, h1v, h0u, hsym0 hpuv⟩))
  · exact Or.inl (eq3 (vertexCount_finModel 2 _) ((subLE_dArcIso_iff b M).2
      ⟨v, w, u, hwv.symm, huv.symm, hwu, hl v, hl w, hl u, hsym1 h2v, hsym0 hpuv, h0u⟩))
  · exact Or.inl (eq3 (vertexCount_finModel 2 _) ((subLE_dArcIso_iff b M).2
      ⟨w, u, v, hwu, hwv, huv, hl w, hl u, hl v, h1u, h0v, hpuv⟩))
  · exact Or.inr (Or.inr (Or.inl (eq3 (vertexCount_dStarOut b) ((subLE_dStarOut_iff b M).2
      ⟨w, u, v, hwu, hwv, huv, hl w, hl u, hl v, h1u, h1v, hpuv⟩))))
  · exact Or.inr (Or.inl (eq3 (vertexCount_finModel 2 _) ((subLE_dDirPath3_iff b M).2
      ⟨v, w, u, hwv.symm, huv.symm, hwu, hl v, hl w, hl u, hsym1 h2v, h1u, hsym0 hpuv⟩)))
  · exact Or.inl (eq3 (vertexCount_finModel 2 _) ((subLE_dArcIso_iff b M).2
      ⟨u, w, v, hwu.symm, huv, hwv, hl u, hl w, hl v, hsym1 h2u, hpuv, h0v⟩))
  · exact Or.inr (Or.inl (eq3 (vertexCount_finModel 2 _) ((subLE_dDirPath3_iff b M).2
      ⟨u, w, v, hwu.symm, huv, hwv, hl u, hl w, hl v, hsym1 h2u, h1v, hpuv⟩)))
  · exact Or.inr (Or.inr (Or.inr (eq3 (vertexCount_dStarIn b) ((subLE_dStarIn_iff b M).2
      ⟨w, u, v, hwu, hwv, huv, hl w, hl u, hl v, hsym1 h2u, hsym1 h2v, hpuv⟩))))

private lemma hasUniformHom4Cover_dArcIso (b : Bool) : HasUniformHom4Cover b (dArcIso b) := by
  let W : Model := finModel 3 fun i j =>
    if i = j then b = true else (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)
  have hl : ∀ i, loopBit W i = b := fun i =>
    (loopBit_eq_iff W i b).2 (by simp [W])
  have hsub : ∀ k : Fin 4, ∃ u₀ u₁ u₂ : Fin 4,
      u₀ ≠ k ∧ u₁ ≠ k ∧ u₂ ≠ k ∧ u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧
      pairType W u₀ u₁ = 1 ∧ pairType W u₀ u₂ = 0 ∧ pairType W u₁ u₂ = 0 := by
    rintro ⟨k, hk⟩
    match k, hk with
    | 0, _ => refine ⟨2, 3, 1, by simp, by simp, by simp, by simp, by simp, by simp,
        (pairType_eq_one_iff W 2 3).2 ⟨by simp [W], by simp [W]⟩,
        (pairType_eq_zero_iff W 2 1).2 ⟨by simp [W], by simp [W]⟩,
        (pairType_eq_zero_iff W 3 1).2 ⟨by simp [W], by simp [W]⟩⟩
    | 1, _ => refine ⟨2, 3, 0, by simp, by simp, by simp, by simp, by simp, by simp,
        (pairType_eq_one_iff W 2 3).2 ⟨by simp [W], by simp [W]⟩,
        (pairType_eq_zero_iff W 2 0).2 ⟨by simp [W], by simp [W]⟩,
        (pairType_eq_zero_iff W 3 0).2 ⟨by simp [W], by simp [W]⟩⟩
    | 2, _ => refine ⟨0, 1, 3, by simp, by simp, by simp, by simp, by simp, by simp,
        (pairType_eq_one_iff W 0 1).2 ⟨by simp [W], by simp [W]⟩,
        (pairType_eq_zero_iff W 0 3).2 ⟨by simp [W], by simp [W]⟩,
        (pairType_eq_zero_iff W 1 3).2 ⟨by simp [W], by simp [W]⟩⟩
    | 3, _ => refine ⟨0, 1, 2, by simp, by simp, by simp, by simp, by simp, by simp,
        (pairType_eq_one_iff W 0 1).2 ⟨by simp [W], by simp [W]⟩,
        (pairType_eq_zero_iff W 0 2).2 ⟨by simp [W], by simp [W]⟩,
        (pairType_eq_zero_iff W 1 2).2 ⟨by simp [W], by simp [W]⟩⟩
  refine ⟨W.toD, vertexCount_finModel 3 _, (isHom_toD_iff b W).2 hl, fun z' hz' => ⟨?_, ?_⟩⟩
  · intro hle
    rcases exists_finModel_of_vertexCount hz' with ⟨adj, rfl⟩
    let Z := finModel 2 adj
    rcases (model_subLE_iff Z W).1 hle with ⟨f, hf, hfa⟩
    have hexk : ∃ k : Fin 4, ∀ i : Fin 3, f i ≠ k := by
      by_contra hall
      have hsurj : Function.Surjective f := fun k =>
        Classical.byContradiction fun hk => hall ⟨k, fun i hi => hk ⟨i, hi⟩⟩
      have : 4 ≤ 3 := by simpa [W, Z] using Fintype.card_le_of_surjective f hsurj
      omega
    rcases hexk with ⟨k, hk⟩
    rcases hsub k with ⟨u₀, u₁, u₂, hk0, hk1, hk2, h01, h02, h12, hp01, hp02, hp12⟩
    have hmem : ∀ u : Fin 4, u ≠ k → ∃ i : Fin 3, f i = u := by
      intro u huk
      by_contra hno
      have hinj : Function.Injective (Option.elim' u f : Option (Fin 3) → Fin 4) := by
        intro a c hac
        cases a <;> cases c
        · rfl
        · exact (hno ⟨_, hac.symm⟩).elim
        · exact (hno ⟨_, hac⟩).elim
        · exact congr_arg some (hf hac)
      have hsurj : Function.Surjective (Option.elim' u f) :=
        (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩ |>.2
      rcases hsurj k with (_ | i) <;> rename_i hki
      · exact huk hki
      · exact hk i hki
    rcases hmem u₀ hk0 with ⟨i₀, rfl⟩
    rcases hmem u₁ hk1 with ⟨i₁, rfl⟩
    rcases hmem u₂ hk2 with ⟨i₂, rfl⟩
    have hlp : ∀ i, loopBit Z i = b := fun i => (pbool_congr (hfa i i)).trans (hl (f i))
    have hpt : ∀ i j, pairType Z i j = pairType W (f i) (f j) := fun i j => by
      simp only [pairType, pbool_congr (hfa i j), pbool_congr (hfa j i)]
    refine (eq_of_subLE_of_vertexCount_eq ?_ ((vertexCount_finModel 2 _).trans hz'.symm)).symm
    exact (subLE_dArcIso_iff b Z).2 ⟨i₀, i₁, i₂, fun h => h01 (congr_arg f h),
      fun h => h02 (congr_arg f h), fun h => h12 (congr_arg f h), hlp i₀, hlp i₁, hlp i₂,
      (hpt i₀ i₁).trans hp01, (hpt i₀ i₂).trans hp02, (hpt i₁ i₂).trans hp12⟩
  · rintro rfl
    rcases hsub 3 with ⟨u₀, u₁, u₂, _, _, _, h01, h02, h12, hp01, hp02, hp12⟩
    exact (subLE_dArcIso_iff b W).2
      ⟨u₀, u₁, u₂, h01, h02, h12, hl u₀, hl u₁, hl u₂, hp01, hp02, hp12⟩

private lemma hasUniformHom4Cover_dDirPath3 (b : Bool) : HasUniformHom4Cover b (dDirPath3 b) := by
  let W : Model := finModel 3 fun i j =>
    if i = j then b = true else
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0)
  have hl : ∀ i, loopBit W i = b := fun i =>
    (loopBit_eq_iff W i b).2 (by simp [W])
  have hsub : ∀ k : Fin 4, ∃ u₀ u₁ u₂ : Fin 4,
      u₀ ≠ k ∧ u₁ ≠ k ∧ u₂ ≠ k ∧ u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧
      pairType W u₀ u₁ = 1 ∧ pairType W u₁ u₂ = 1 ∧ pairType W u₀ u₂ = 0 := by
    rintro ⟨k, hk⟩
    match k, hk with
    | 0, _ => refine ⟨1, 2, 3, by simp, by simp, by simp, by simp, by simp, by simp,
        (pairType_eq_one_iff W 1 2).2 ⟨by simp [W], by simp [W]⟩,
        (pairType_eq_one_iff W 2 3).2 ⟨by simp [W], by simp [W]⟩,
        (pairType_eq_zero_iff W 1 3).2 ⟨by simp [W], by simp [W]⟩⟩
    | 1, _ => refine ⟨2, 3, 0, by simp, by simp, by simp, by simp, by simp, by simp,
        (pairType_eq_one_iff W 2 3).2 ⟨by simp [W], by simp [W]⟩,
        (pairType_eq_one_iff W 3 0).2 ⟨by simp [W], by simp [W]⟩,
        (pairType_eq_zero_iff W 2 0).2 ⟨by simp [W], by simp [W]⟩⟩
    | 2, _ => refine ⟨3, 0, 1, by simp, by simp, by simp, by simp, by simp, by simp,
        (pairType_eq_one_iff W 3 0).2 ⟨by simp [W], by simp [W]⟩,
        (pairType_eq_one_iff W 0 1).2 ⟨by simp [W], by simp [W]⟩,
        (pairType_eq_zero_iff W 3 1).2 ⟨by simp [W], by simp [W]⟩⟩
    | 3, _ => refine ⟨0, 1, 2, by simp, by simp, by simp, by simp, by simp, by simp,
        (pairType_eq_one_iff W 0 1).2 ⟨by simp [W], by simp [W]⟩,
        (pairType_eq_one_iff W 1 2).2 ⟨by simp [W], by simp [W]⟩,
        (pairType_eq_zero_iff W 0 2).2 ⟨by simp [W], by simp [W]⟩⟩
  refine ⟨W.toD, vertexCount_finModel 3 _, (isHom_toD_iff b W).2 hl, fun z' hz' => ⟨?_, ?_⟩⟩
  · intro hle
    rcases exists_finModel_of_vertexCount hz' with ⟨adj, rfl⟩
    let Z := finModel 2 adj
    rcases (model_subLE_iff Z W).1 hle with ⟨f, hf, hfa⟩
    have hexk : ∃ k : Fin 4, ∀ i : Fin 3, f i ≠ k := by
      by_contra hall
      have hsurj : Function.Surjective f := fun k =>
        Classical.byContradiction fun hk => hall ⟨k, fun i hi => hk ⟨i, hi⟩⟩
      have : 4 ≤ 3 := by simpa [W, Z] using Fintype.card_le_of_surjective f hsurj
      omega
    rcases hexk with ⟨k, hk⟩
    rcases hsub k with ⟨u₀, u₁, u₂, hk0, hk1, hk2, h01, h02, h12, hp01, hp12, hp02⟩
    have hmem : ∀ u : Fin 4, u ≠ k → ∃ i : Fin 3, f i = u := by
      intro u huk
      by_contra hno
      have hinj : Function.Injective (Option.elim' u f : Option (Fin 3) → Fin 4) := by
        intro a c hac
        cases a <;> cases c
        · rfl
        · exact (hno ⟨_, hac.symm⟩).elim
        · exact (hno ⟨_, hac⟩).elim
        · exact congr_arg some (hf hac)
      have hsurj : Function.Surjective (Option.elim' u f) :=
        (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩ |>.2
      rcases hsurj k with (_ | i) <;> rename_i hki
      · exact huk hki
      · exact hk i hki
    rcases hmem u₀ hk0 with ⟨i₀, rfl⟩
    rcases hmem u₁ hk1 with ⟨i₁, rfl⟩
    rcases hmem u₂ hk2 with ⟨i₂, rfl⟩
    have hlp : ∀ i, loopBit Z i = b := fun i => (pbool_congr (hfa i i)).trans (hl (f i))
    have hpt : ∀ i j, pairType Z i j = pairType W (f i) (f j) := fun i j => by
      simp only [pairType, pbool_congr (hfa i j), pbool_congr (hfa j i)]
    refine (eq_of_subLE_of_vertexCount_eq ?_ ((vertexCount_finModel 2 _).trans hz'.symm)).symm
    exact (subLE_dDirPath3_iff b Z).2 ⟨i₀, i₁, i₂, fun h => h01 (congr_arg f h),
      fun h => h02 (congr_arg f h), fun h => h12 (congr_arg f h), hlp i₀, hlp i₁, hlp i₂,
      (hpt i₀ i₁).trans hp01, (hpt i₁ i₂).trans hp12, (hpt i₀ i₂).trans hp02⟩
  · rintro rfl
    rcases hsub 3 with ⟨u₀, u₁, u₂, _, _, _, h01, h02, h12, hp01, hp12, hp02⟩
    exact (subLE_dDirPath3_iff b W).2
      ⟨u₀, u₁, u₂, h01, h02, h12, hl u₀, hl u₁, hl u₂, hp01, hp12, hp02⟩

private def quadFun {α : Type*} (x₀ x₁ x₂ x₃ : α) : Fin 4 → α
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂
  | ⟨3, _⟩ => x₃

private def tripleFun {α : Type*} (x₀ x₁ x₂ : α) : Fin 3 → α
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂

private abbrev tripleModel (M : Model) (x₀ x₁ x₂ : M.V) : Model :=
  finModel 2 fun i j => M.adj (tripleFun x₀ x₁ x₂ i) (tripleFun x₀ x₁ x₂ j)

private lemma tripleModel_subLE (M : Model) {x₀ x₁ x₂ : M.V}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    SubLE (tripleModel M x₀ x₁ x₂).toD M.toD := by
  refine (model_subLE_iff _ M).2 ⟨tripleFun x₀ x₁ x₂, ?_, fun _ _ => Iff.rfl⟩
  intro i j hij
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  all_goals
    first | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim |
        exact (h02 hij).elim | exact (h02 hij.symm).elim |
        exact (h12 hij).elim | exact (h12 hij.symm).elim

private lemma not_hasUniformHom4Cover_dStarOut (b : Bool) :
    ¬ HasUniformHom4Cover b (dStarOut b) := by
  rintro ⟨w, hcw, _, hdeck⟩
  rcases exists_finModel_of_vertexCount hcw with ⟨adj, rfl⟩
  let W := finModel 3 adj
  have hle : SubLE (dStarOut b) W.toD := (hdeck _ (vertexCount_dStarOut b)).2 rfl
  rcases (subLE_dStarOut_iff b W).1 hle with
    ⟨u₀, u₁, u₂, h01, h02, h12, _, _, _, hp01, _, hp12⟩
  have hex3 : ∃ u₃ : Fin 4, u₃ ≠ u₀ ∧ u₃ ≠ u₁ ∧ u₃ ≠ u₂ := by
    by_contra hall
    have hsub : (Finset.univ : Finset (Fin 4)) ⊆ {u₀, u₁, u₂} := fun x _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Classical.byContradiction fun hx => hall ⟨x,
        fun h => hx (Or.inl h), fun h => hx (Or.inr (Or.inl h)),
        fun h => hx (Or.inr (Or.inr h))⟩
    have hc : 4 ≤ ({u₀, u₁, u₂} : Finset (Fin 4)).card := Finset.card_le_card hsub
    have hle3 : ({u₀, u₁, u₂} : Finset (Fin 4)).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
    omega
  rcases hex3 with ⟨u₃, h30, h31, h32⟩
  -- Induced triple `{u₁, u₂, u₃}` must be `dStarOut b`; since `(u₁, u₂) = 0`, its source is `u₃`.
  let T₁ := tripleModel W u₁ u₂ u₃
  have hT₁ : T₁.toD = dStarOut b :=
    (hdeck T₁.toD (vertexCount_finModel 2 _)).1 (tripleModel_subLE W h12 h31.symm h32.symm)
  rcases (subLE_dStarOut_iff b T₁).1 (hT₁ ▸ subLE_refl T₁.toD) with
    ⟨c, a₁, a₂, hca₁, hca₂, ha₁₂, _, _, _, hpc1, hpc2, _⟩
  have he31 : W.adj u₃ u₁ := by
    have he1 : T₁.adj c a₁ := ((pairType_eq_one_iff T₁ c a₁).1 hpc1).1
    have he2 : T₁.adj c a₂ := ((pairType_eq_one_iff T₁ c a₂).1 hpc2).1
    have hno12 : ¬ W.adj u₁ u₂ ∧ ¬ W.adj u₂ u₁ := (pairType_eq_zero_iff W u₁ u₂).1 hp12
    have hc2 : c = 2 := by
      rcases fin3_cases c with rfl | rfl | rfl
      · rcases fin3_cases a₁ with rfl | rfl | rfl <;> rcases fin3_cases a₂ with rfl | rfl | rfl
        all_goals
          first | exact (hca₁ rfl).elim | exact (hca₂ rfl).elim | exact (ha₁₂ rfl).elim |
          exact (hno12.1 he1).elim | exact (hno12.1 he2).elim
      · rcases fin3_cases a₁ with rfl | rfl | rfl <;> rcases fin3_cases a₂ with rfl | rfl | rfl
        all_goals
          first | exact (hca₁ rfl).elim | exact (hca₂ rfl).elim | exact (ha₁₂ rfl).elim |
          exact (hno12.2 he1).elim | exact (hno12.2 he2).elim
      · rfl
    subst hc2
    rcases fin3_cases a₁ with rfl | rfl | rfl <;> rcases fin3_cases a₂ with rfl | rfl | rfl
    all_goals
      first | exact (hca₁ rfl).elim | exact (hca₂ rfl).elim | exact (ha₁₂ rfl).elim |
          exact he1 | exact he2
  -- Now `{u₀, u₁, u₃}` has both `u₀ → u₁` and `u₃ → u₁`, impossible in `dStarOut b`.
  let T₂ := tripleModel W u₀ u₁ u₃
  have hT₂ : T₂.toD = dStarOut b :=
    (hdeck T₂.toD (vertexCount_finModel 2 _)).1 (tripleModel_subLE W h01 h30.symm h31.symm)
  rcases (model_toD_eq_iff T₂ (mStarOut b)).1 hT₂ with ⟨e, he⟩
  have g01 : (mStarOut b).adj (e 0) (e 1) := (he 0 1).1 ((pairType_eq_one_iff W u₀ u₁).1 hp01).1
  have g21 : (mStarOut b).adj (e 2) (e 1) := (he 2 1).1 he31
  change if e 0 = e 1 then _ else e 0 = 0 at g01
  change if e 2 = e 1 then _ else e 2 = 0 at g21
  rw [if_neg (e.injective.ne (fun h => by cases h))] at g01
  rw [if_neg (e.injective.ne (fun h => by cases h))] at g21
  exact e.injective.ne (by simp : (0 : Fin 3) ≠ 2) (g01.trans g21.symm)

private lemma not_hasUniformHom4Cover_dStarIn (b : Bool) :
    ¬ HasUniformHom4Cover b (dStarIn b) := by
  rintro ⟨w, hcw, _, hdeck⟩
  rcases exists_finModel_of_vertexCount hcw with ⟨adj, rfl⟩
  let W := finModel 3 adj
  have hle : SubLE (dStarIn b) W.toD := (hdeck _ (vertexCount_dStarIn b)).2 rfl
  rcases (subLE_dStarIn_iff b W).1 hle with
    ⟨u₀, u₁, u₂, h01, h02, h12, _, _, _, hp10, _, hp12⟩
  have hex3 : ∃ u₃ : Fin 4, u₃ ≠ u₀ ∧ u₃ ≠ u₁ ∧ u₃ ≠ u₂ := by
    by_contra hall
    have hsub : (Finset.univ : Finset (Fin 4)) ⊆ {u₀, u₁, u₂} := fun x _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Classical.byContradiction fun hx => hall ⟨x,
        fun h => hx (Or.inl h), fun h => hx (Or.inr (Or.inl h)),
        fun h => hx (Or.inr (Or.inr h))⟩
    have hc : 4 ≤ ({u₀, u₁, u₂} : Finset (Fin 4)).card := Finset.card_le_card hsub
    have hle3 : ({u₀, u₁, u₂} : Finset (Fin 4)).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
    omega
  rcases hex3 with ⟨u₃, h30, h31, h32⟩
  let T₁ := tripleModel W u₁ u₂ u₃
  have hT₁ : T₁.toD = dStarIn b :=
    (hdeck T₁.toD (vertexCount_finModel 2 _)).1 (tripleModel_subLE W h12 h31.symm h32.symm)
  rcases (subLE_dStarIn_iff b T₁).1 (hT₁ ▸ subLE_refl T₁.toD) with
    ⟨c, a₁, a₂, hca₁, hca₂, ha₁₂, _, _, _, hpc1, hpc2, _⟩
  have he13 : W.adj u₁ u₃ := by
    have he1 : T₁.adj a₁ c := ((pairType_eq_one_iff T₁ a₁ c).1 hpc1).1
    have he2 : T₁.adj a₂ c := ((pairType_eq_one_iff T₁ a₂ c).1 hpc2).1
    have hno12 : ¬ W.adj u₁ u₂ ∧ ¬ W.adj u₂ u₁ := (pairType_eq_zero_iff W u₁ u₂).1 hp12
    have hc2 : c = 2 := by
      rcases fin3_cases c with rfl | rfl | rfl
      · rcases fin3_cases a₁ with rfl | rfl | rfl <;> rcases fin3_cases a₂ with rfl | rfl | rfl
        all_goals
          first | exact (hca₁ rfl).elim | exact (hca₂ rfl).elim | exact (ha₁₂ rfl).elim |
          exact (hno12.2 he1).elim | exact (hno12.2 he2).elim
      · rcases fin3_cases a₁ with rfl | rfl | rfl <;> rcases fin3_cases a₂ with rfl | rfl | rfl
        all_goals
          first | exact (hca₁ rfl).elim | exact (hca₂ rfl).elim | exact (ha₁₂ rfl).elim |
          exact (hno12.1 he1).elim | exact (hno12.1 he2).elim
      · rfl
    subst hc2
    rcases fin3_cases a₁ with rfl | rfl | rfl <;> rcases fin3_cases a₂ with rfl | rfl | rfl
    all_goals
      first | exact (hca₁ rfl).elim | exact (hca₂ rfl).elim | exact (ha₁₂ rfl).elim |
          exact he1 | exact he2
  let T₂ := tripleModel W u₀ u₁ u₃
  have hT₂ : T₂.toD = dStarIn b :=
    (hdeck T₂.toD (vertexCount_finModel 2 _)).1 (tripleModel_subLE W h01 h30.symm h31.symm)
  rcases (model_toD_eq_iff T₂ (mStarIn b)).1 hT₂ with ⟨e, he⟩
  have g10 : (mStarIn b).adj (e 1) (e 0) := (he 1 0).1 ((pairType_eq_one_iff W u₁ u₀).1 hp10).1
  have g12 : (mStarIn b).adj (e 1) (e 2) := (he 1 2).1 he13
  change if e 1 = e 0 then _ else e 0 = 0 at g10
  change if e 1 = e 2 then _ else e 2 = 0 at g12
  rw [if_neg (e.injective.ne (fun h => by cases h))] at g10
  rw [if_neg (e.injective.ne (fun h => by cases h))] at g12
  exact e.injective.ne (by simp : (0 : Fin 3) ≠ 2) (g10.trans g12.symm)

private lemma exists_actionHom_isNormalized (φ : SubLE ≃r SubLE) :
    ∃ g : N ⋊[alpha] Multiplicative (ZMod 2), IsNormalized (actionHom g * φ) := by
  have inRange_L : ∀ r : Multiplicative (ZMod 2), actLHom r ∈ actionHom.range := fun r =>
    ⟨SemidirectProduct.inr r, by simp [actionHom]⟩
  have inRange_N : ∀ n : N, actNHom n ∈ actionHom.range := fun n =>
    ⟨SemidirectProduct.inl n, by simp [actionHom]⟩
  -- Step 1: fix `dLoop false` and `dLoop true`.
  obtain ⟨φ₁, ⟨g₁, hg₁⟩, hl₁⟩ :
      ∃ φ₁, φ₁ ∈ actionHom.range ∧ ∀ b : Bool, (φ₁ * φ) (dLoop b) = dLoop b := by
    rcases eq_dLoop_of_vertexCount_one
        ((aut_vertexCount φ (dLoop false)).trans (vertexCount_dLoop false)) with hf | hf
    · refine ⟨1, actionHom.range.one_mem, fun b => ?_⟩
      cases b
      · exact hf
      · rcases eq_dLoop_of_vertexCount_one
            ((aut_vertexCount φ (dLoop true)).trans (vertexCount_dLoop true)) with ht | ht
        · exact (dLoop_false_ne_true (φ.injective (hf.trans ht.symm))).elim
        · exact ht
    · refine ⟨actLHom (Multiplicative.ofAdd (1 : ZMod 2)), inRange_L _, fun b => ?_⟩
      have hact : actLHom (Multiplicative.ofAdd (1 : ZMod 2)) = toggleAut := by
        change (if (1 : ZMod 2) = 0 then (1 : SubLE ≃r SubLE) else toggleAut) = toggleAut
        exact if_neg one_ne_zero
      rw [RelIso.mul_apply, hact]
      cases b
      · rw [hf]; exact toggleAut_dLoop true
      · rcases eq_dLoop_of_vertexCount_one
            ((aut_vertexCount φ (dLoop true)).trans (vertexCount_dLoop true)) with ht | ht
        · rw [ht]; exact toggleAut_dLoop false
        · exact (dLoop_false_ne_true (φ.injective (hf.trans ht.symm))).elim
  set ψ₁ := φ₁ * φ
  -- Helper: any `ψ` fixing `dLoop` preserves `HasTwoHom3Covers b`.
  have map_cov3 : ∀ (ψ : SubLE ≃r SubLE), (∀ b, ψ (dLoop b) = dLoop b) →
      ∀ b u, HasTwoHom3Covers b u → HasTwoHom3Covers b (ψ u) := by
    intro ψ hl b u ⟨z₁, z₂, hne, hc₁, hc₂, hh₁, hh₂, hd₁, hd₂⟩
    refine ⟨ψ z₁, ψ z₂, fun h => hne (ψ.injective h),
      (aut_vertexCount ψ z₁).trans hc₁, (aut_vertexCount ψ z₂).trans hc₂,
      (aut_isHom_iff hl b z₁).2 hh₁, (aut_isHom_iff hl b z₂).2 hh₂, ?_, ?_⟩
    · intro y hy
      have hy' : vertexCount (ψ.symm y) = 2 := (aut_vertexCount ψ.symm y).trans hy
      have hiff : SubLE y (ψ z₁) ↔ SubLE (ψ.symm y) z₁ := by
        conv_lhs => rw [← ψ.apply_symm_apply y]
        exact ψ.map_rel_iff
      rw [hiff, hd₁ _ hy']
      exact ⟨fun h => by rw [← h, ψ.apply_symm_apply],
             fun h => by rw [h, ψ.symm_apply_apply]⟩
    · intro y hy
      have hy' : vertexCount (ψ.symm y) = 2 := (aut_vertexCount ψ.symm y).trans hy
      have hiff : SubLE y (ψ z₂) ↔ SubLE (ψ.symm y) z₂ := by
        conv_lhs => rw [← ψ.apply_symm_apply y]
        exact ψ.map_rel_iff
      rw [hiff, hd₂ _ hy']
      exact ⟨fun h => by rw [← h, ψ.apply_symm_apply],
             fun h => by rw [h, ψ.symm_apply_apply]⟩
  -- Step 2: `ψ₁` fixes `dHom2 b 1` and permutes `{dHom2 b 0, dHom2 b 3}`; fix all `dHom2 b t`.
  have h1_fix : ∀ b : Bool, ψ₁ (dHom2 b 1) = dHom2 b 1 := fun b => by
    have hc : vertexCount (ψ₁ (dHom2 b 1)) = 2 :=
      (aut_vertexCount ψ₁ _).trans (vertexCount_dHom2 b 1)
    have hh : IsHom b (ψ₁ (dHom2 b 1)) := (aut_isHom_iff hl₁ b _).2 (isHom_dHom2 b 1)
    have hcov := map_cov3 ψ₁ hl₁ b _ (hasTwoHom3Covers_dHom2_one b)
    rcases eq_dHom2_of_isHom_two hc hh with h0 | h1 | h3
    · rw [h0] at hcov; exact (not_hasTwoHom3Covers_sym b (Or.inl rfl) hcov).elim
    · exact h1
    · rw [h3] at hcov; exact (not_hasTwoHom3Covers_sym b (Or.inr rfl) hcov).elim
  have h0_cases : ∀ b : Bool, ψ₁ (dHom2 b 0) = dHom2 b 0 ∨ ψ₁ (dHom2 b 0) = dHom2 b 3 := fun b => by
    rcases eq_dHom2_of_isHom_two ((aut_vertexCount ψ₁ _).trans (vertexCount_dHom2 b 0))
        ((aut_isHom_iff hl₁ b _).2 (isHom_dHom2 b 0)) with h0 | h1 | h3
    · exact Or.inl h0
    · have := ψ₁.injective (h1.trans (h1_fix b).symm)
      rw [dHom2_eq_iff] at this
      rcases this with h | h <;> cases h
    · exact Or.inr h3
  let _ : DecidableEq D := Classical.decEq D
  let n0 : N := if ψ₁ (dHom2 false 0) = dHom2 false 0 then 1 else elemZ 0
  let n1 : N := if ψ₁ (dHom2 true 0) = dHom2 true 0 then 1 else elemZ 1
  set ψ₂ := actNHom (n1 * n0) * ψ₁
  have hl₂ : ∀ b, ψ₂ (dLoop b) = dLoop b := fun b => by
    change actNHom (n1 * n0) (ψ₁ (dLoop b)) = dLoop b
    rw [hl₁ b, actNHom_dLoop]
  have hhom₂ : ∀ b t, ψ₂ (dHom2 b t) = dHom2 b t := by
    have h03 : ∀ b : Bool, ψ₂ (dHom2 b 0) = dHom2 b 0 ∧ ψ₂ (dHom2 b 1) = dHom2 b 1 := by
      intro b
      have hstep : ∀ z, ψ₂ z = actNHom n1 (actNHom n0 (ψ₁ z)) := fun z => by
        simp only [ψ₂, map_mul, RelIso.mul_apply]
      cases b
      · constructor
        · rw [hstep]
          rcases h0_cases false with h0 | h3
          · have hn0 : n0 = 1 := if_pos h0
            rw [h0, hn0, map_one, RelIso.one_apply]
            by_cases ht : ψ₁ (dHom2 true 0) = dHom2 true 0
            · simp [n1, if_pos ht]
            · simp only [n1, if_neg ht]; exact actNHom_dHom2 (elemZ 1) false 0
          · have hne03 : dHom2 false 3 ≠ dHom2 false 0 := fun h => by
              rcases (dHom2_eq_iff false 3 0).1 h with e | e <;>
                cases e
            have hn0 : n0 = elemZ 0 := if_neg (h3 ▸ hne03)
            rw [h3, hn0, show actNHom (elemZ 0) (dHom2 false 3) = dHom2 false 0 from
              actNHom_dHom2 (elemZ 0) false 3]
            by_cases ht : ψ₁ (dHom2 true 0) = dHom2 true 0
            · simp [n1, if_pos ht]
            · simp only [n1, if_neg ht]; exact actNHom_dHom2 (elemZ 1) false 0
        · rw [hstep, h1_fix false]
          have hn01 : actNHom n0 (dHom2 false 1) = dHom2 false 1 := by
            by_cases hf : ψ₁ (dHom2 false 0) = dHom2 false 0
            · simp [n0, if_pos hf]
            · simp only [n0, if_neg hf]; exact actNHom_dHom2 (elemZ 0) false 1
          rw [hn01]
          by_cases ht : ψ₁ (dHom2 true 0) = dHom2 true 0
          · simp [n1, if_pos ht]
          · simp only [n1, if_neg ht]; exact actNHom_dHom2 (elemZ 1) false 1
      · constructor
        · rw [hstep]
          have hn0t : ∀ s, actNHom n0 (dHom2 true s) = dHom2 true s := fun s => by
            by_cases hf : ψ₁ (dHom2 false 0) = dHom2 false 0
            · simp [n0, if_pos hf]
            · simp only [n0, if_neg hf]; exact actNHom_dHom2 (elemZ 0) true s
          rcases h0_cases true with h0 | h3
          · have hn1 : n1 = 1 := if_pos h0
            rw [h0, hn0t 0, hn1, map_one, RelIso.one_apply]
          · have hne03 : dHom2 true 3 ≠ dHom2 true 0 := fun h => by
              rcases (dHom2_eq_iff true 3 0).1 h with e | e <;>
                cases e
            have hn1 : n1 = elemZ 1 := if_neg (h3 ▸ hne03)
            rw [h3, hn0t 3, hn1]
            exact actNHom_dHom2 (elemZ 1) true 3
        · rw [hstep, h1_fix true]
          have hn01 : actNHom n0 (dHom2 true 1) = dHom2 true 1 := by
            by_cases hf : ψ₁ (dHom2 false 0) = dHom2 false 0
            · simp [n0, if_pos hf]
            · simp only [n0, if_neg hf]; exact actNHom_dHom2 (elemZ 0) true 1
          rw [hn01]
          by_cases ht : ψ₁ (dHom2 true 0) = dHom2 true 0
          · simp [n1, if_pos ht]
          · simp only [n1, if_neg ht]; exact actNHom_dHom2 (elemZ 1) true 1
    intro b t
    rcases fin4_cases t with rfl | rfl | rfl | rfl
    · exact (h03 b).1
    · exact (h03 b).2
    · rw [dHom2_two_eq_one, (h03 b).2]
    · rcases eq_dHom2_of_isHom_two ((aut_vertexCount ψ₂ _).trans (vertexCount_dHom2 b 3))
          ((aut_isHom_iff hl₂ b _).2 (isHom_dHom2 b 3)) with h0 | h1 | h3
      · have := ψ₂.injective (h0.trans (h03 b).1.symm)
        rcases (dHom2_eq_iff b 3 0).1 this with e | e <;>
          cases e
      · have := ψ₂.injective (h1.trans (h03 b).2.symm)
        rcases (dHom2_eq_iff b 3 1).1 this with e | e <;>
          cases e
      · exact h3
  -- Step 3: fix all four mixed `2`-vertex digraphs `dMix2 t`.
  have hmix_ex : ∀ t : Fin 4, ∃ s : Fin 4, ψ₂ (dMix2 t) = dMix2 s := fun t => by
    rcases isMix_dMix2 t with ⟨h0, h1⟩
    exact eq_dMix2_of_mix_two ((aut_vertexCount ψ₂ _).trans (vertexCount_dMix2 t))
      (by rw [← hl₂ false]; exact ψ₂.map_rel_iff.2 h0)
      (by rw [← hl₂ true]; exact ψ₂.map_rel_iff.2 h1)
  let πFun : Fin 4 → Fin 4 := fun t => Classical.choose (hmix_ex t)
  have hπ : ∀ t, ψ₂ (dMix2 t) = dMix2 (πFun t) := fun t => Classical.choose_spec (hmix_ex t)
  have hπ_inj : Function.Injective πFun := fun t₁ t₂ h =>
    dMix2_injective (ψ₂.injective ((hπ t₁).trans ((congr_arg dMix2 h).trans (hπ t₂).symm)))
  let π : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective πFun ((Fintype.bijective_iff_injective_and_card πFun).2 ⟨hπ_inj, rfl⟩)
  let nπ : N := (1, π⁻¹)
  set ψ₃ := actNHom nπ * ψ₂
  have hl₃ : ∀ b, ψ₃ (dLoop b) = dLoop b := fun b => by
    change actNHom nπ (ψ₂ (dLoop b)) = dLoop b; rw [hl₂ b, actNHom_dLoop]
  have hhom₃ : ∀ b t, ψ₃ (dHom2 b t) = dHom2 b t := fun b t => by
    change actNHom nπ (ψ₂ (dHom2 b t)) = dHom2 b t
    rw [hhom₂ b t, actNHom_dHom2]
    have hp : pairPerm nπ b b t = t := by cases b <;> rfl
    rw [hp]
  have hmix₃ : ∀ t, ψ₃ (dMix2 t) = dMix2 t := fun t => by
    change actNHom nπ (ψ₂ (dMix2 t)) = dMix2 t
    rw [hπ t, actNHom_dMix2]
    exact congr_arg dMix2 (π.symm_apply_apply t)
  -- Step 4: `ψ₃` preserves `{dStarOut b, dStarIn b}`; fix both using `elemZ 2` and `elemZ 3`.
  have map_cov4 : ∀ b z, HasUniformHom4Cover b z ↔ HasUniformHom4Cover b (ψ₃ z) := by
    intro b z
    constructor
    · rintro ⟨w, hcw, hhw, hdw⟩
      refine ⟨ψ₃ w, (aut_vertexCount ψ₃ w).trans hcw, (aut_isHom_iff hl₃ b w).2 hhw,
        fun z' hz' => ?_⟩
      have hiff : SubLE z' (ψ₃ w) ↔ SubLE (ψ₃.symm z') w := by
        conv_lhs => rw [← ψ₃.apply_symm_apply z']
        exact ψ₃.map_rel_iff
      rw [hiff, hdw _ ((aut_vertexCount ψ₃.symm z').trans hz')]
      exact ⟨fun h => by rw [← h, ψ₃.apply_symm_apply],
             fun h => by rw [h, ψ₃.symm_apply_apply]⟩
    · rintro ⟨w, hcw, hhw, hdw⟩
      refine ⟨ψ₃.symm w, (aut_vertexCount ψ₃.symm w).trans hcw, ?_, fun z' hz' => ?_⟩
      · rw [← aut_isHom_iff hl₃ b, ψ₃.apply_symm_apply]; exact hhw
      · rw [← ψ₃.map_rel_iff, ψ₃.apply_symm_apply, hdw _ ((aut_vertexCount ψ₃ z').trans hz'),
            ψ₃.injective.eq_iff]
  have hstar_deck : ∀ b, SubLE (dHom2 b 0) (dStarOut b) ∧ SubLE (dHom2 b 1) (dStarOut b) ∧
      ¬ SubLE (dHom2 b 3) (dStarOut b) := fun b =>
    ⟨(subLE_dHom2_iff b 0 (mStarOut b)).2 ⟨1, 2, by simp, loopBit_mStarOut b 1,
        loopBit_mStarOut b 2, (pairType_eq_zero_iff _ _ _).2
          ⟨by simp, by simp⟩⟩,
     (subLE_dHom2_iff b 1 (mStarOut b)).2 ⟨0, 1, by simp, loopBit_mStarOut b 0,
        loopBit_mStarOut b 1, (pairType_eq_one_iff _ _ _).2
          ⟨by simp, by simp⟩⟩,
     fun h => by
       rcases (subLE_dHom2_iff b 3 (mStarOut b)).1 h with ⟨i, j, hij, _, _, hp⟩
       rcases (pairType_eq_three_iff _ _ _).1 hp with ⟨e1, e2⟩
       change if i = j then _ else i = 0 at e1
       change if j = i then _ else j = 0 at e2
       rw [if_neg hij] at e1; rw [if_neg hij.symm] at e2
       exact hij (e1.trans e2.symm)⟩
  have hstarIn_deck : ∀ b, SubLE (dHom2 b 0) (dStarIn b) ∧ SubLE (dHom2 b 1) (dStarIn b) ∧
      ¬ SubLE (dHom2 b 3) (dStarIn b) := fun b =>
    ⟨(subLE_dHom2_iff b 0 (mStarIn b)).2 ⟨1, 2, by simp, loopBit_mStarIn b 1,
        loopBit_mStarIn b 2, (pairType_eq_zero_iff _ _ _).2
          ⟨by simp, by simp⟩⟩,
     (subLE_dHom2_iff b 1 (mStarIn b)).2 ⟨1, 0, by simp, loopBit_mStarIn b 1,
        loopBit_mStarIn b 0, (pairType_eq_one_iff _ _ _).2
          ⟨by simp, by simp⟩⟩,
     fun h => by
       rcases (subLE_dHom2_iff b 3 (mStarIn b)).1 h with ⟨i, j, hij, _, _, hp⟩
       rcases (pairType_eq_three_iff _ _ _).1 hp with ⟨e1, e2⟩
       change if i = j then _ else j = 0 at e1
       change if j = i then _ else i = 0 at e2
       rw [if_neg hij] at e1; rw [if_neg hij.symm] at e2
       exact hij (e2.trans e1.symm)⟩
  have hstar_map : ∀ b z, (z = dStarOut b ∨ z = dStarIn b) →
      ψ₃ z = dStarOut b ∨ ψ₃ z = dStarIn b := by
    intro b z hz
    have hdeck : SubLE (dHom2 b 0) z ∧ SubLE (dHom2 b 1) z ∧ ¬ SubLE (dHom2 b 3) z ∧
        vertexCount z = 3 ∧ IsHom b z ∧ ¬ HasUniformHom4Cover b z := by
      rcases hz with rfl | rfl
      · rcases hstar_deck b with ⟨a, c, d⟩
        exact ⟨a, c, d, vertexCount_dStarOut b, isHom_dStarOut b,
          not_hasUniformHom4Cover_dStarOut b⟩
      · rcases hstarIn_deck b with ⟨a, c, d⟩
        exact ⟨a, c, d, vertexCount_dStarIn b, isHom_dStarIn b,
          not_hasUniformHom4Cover_dStarIn b⟩
    rcases hdeck with ⟨h0, h1, hno3, hcz, hhz, hnocov⟩
    have hnocov' : ¬ HasUniformHom4Cover b (ψ₃ z) := fun hc => hnocov ((map_cov4 b z).2 hc)
    rcases hom3_zero_one_classify b ((aut_vertexCount ψ₃ z).trans hcz)
        ((aut_isHom_iff hl₃ b z).2 hhz)
        (by rw [← hhom₃ b 0]; exact ψ₃.map_rel_iff.2 h0)
        (by rw [← hhom₃ b 1]; exact ψ₃.map_rel_iff.2 h1)
        (by rw [← hhom₃ b 3]; exact fun h => hno3 (ψ₃.map_rel_iff.1 h)) with h | h | h | h
    · exact (hnocov' (h ▸ hasUniformHom4Cover_dArcIso b)).elim
    · exact (hnocov' (h ▸ hasUniformHom4Cover_dDirPath3 b)).elim
    · exact Or.inl h
    · exact Or.inr h
  let n2 : N := if ψ₃ (dStarOut false) = dStarOut false then 1 else elemZ 2
  let n3 : N := if ψ₃ (dStarOut true) = dStarOut true then 1 else elemZ 3
  have h2_inv : actNHom (elemZ 2) (dStarIn false) = dStarOut false := by
    have hsw : actNHom (elemZ 2) (dStarOut false) = dStarIn false :=
      actNHom_starOut_swap false (elemZ 2) rfl rfl
    rw [← hsw, ← RelIso.mul_apply, ← map_mul]
    have hsq : elemZ 2 * elemZ 2 = 1 := Prod.ext
      (funext fun i => match i with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => (rfl : (1 : ZMod 2) + 1 = 0) | ⟨3, _⟩ => rfl)
      rfl
    rw [hsq, map_one, RelIso.one_apply]
  have h3_inv : actNHom (elemZ 3) (dStarIn true) = dStarOut true := by
    have hsw : actNHom (elemZ 3) (dStarOut true) = dStarIn true :=
      actNHom_starOut_swap true (elemZ 3) rfl rfl
    rw [← hsw, ← RelIso.mul_apply, ← map_mul]
    have hsq : elemZ 3 * elemZ 3 = 1 := Prod.ext
      (funext fun i => match i with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => (rfl : (1 : ZMod 2) + 1 = 0))
      rfl
    rw [hsq, map_one, RelIso.one_apply]
  have hn2_le2 : (∀ b, actNHom n2 (dLoop b) = dLoop b) ∧
      (∀ b t, actNHom n2 (dHom2 b t) = dHom2 b t) ∧
      (∀ t, actNHom n2 (dMix2 t) = dMix2 t) := by
    refine ⟨fun b => actNHom_dLoop n2 b, fun b t => ?_, fun t => ?_⟩
    · by_cases h : ψ₃ (dStarOut false) = dStarOut false
      · simp [n2, if_pos h]
      · simp only [n2, if_neg h]
        cases b
        · rcases fin4_cases t with rfl | rfl | rfl | rfl
          · exact actNHom_dHom2 (elemZ 2) false 0
          · exact (actNHom_dHom2 (elemZ 2) false 1).trans (dHom2_two_eq_one false)
          · rw [dHom2_two_eq_one]
            exact (actNHom_dHom2 (elemZ 2) false 1).trans (dHom2_two_eq_one false)
          · exact actNHom_dHom2 (elemZ 2) false 3
        · exact actNHom_dHom2 (elemZ 2) true t
    · by_cases h : ψ₃ (dStarOut false) = dStarOut false
      · simp [n2, if_pos h]
      · simp only [n2, if_neg h]; exact actNHom_dMix2 (elemZ 2) t
  have hn3_le2 : (∀ b, actNHom n3 (dLoop b) = dLoop b) ∧
      (∀ b t, actNHom n3 (dHom2 b t) = dHom2 b t) ∧
      (∀ t, actNHom n3 (dMix2 t) = dMix2 t) := by
    refine ⟨fun b => actNHom_dLoop n3 b, fun b t => ?_, fun t => ?_⟩
    · by_cases h : ψ₃ (dStarOut true) = dStarOut true
      · simp [n3, if_pos h]
      · simp only [n3, if_neg h]
        cases b
        · exact actNHom_dHom2 (elemZ 3) false t
        · rcases fin4_cases t with rfl | rfl | rfl | rfl
          · exact actNHom_dHom2 (elemZ 3) true 0
          · exact (actNHom_dHom2 (elemZ 3) true 1).trans (dHom2_two_eq_one true)
          · rw [dHom2_two_eq_one]
            exact (actNHom_dHom2 (elemZ 3) true 1).trans (dHom2_two_eq_one true)
          · exact actNHom_dHom2 (elemZ 3) true 3
    · by_cases h : ψ₃ (dStarOut true) = dStarOut true
      · simp [n3, if_pos h]
      · simp only [n3, if_neg h]; exact actNHom_dMix2 (elemZ 3) t
  set ψ₄ := actNHom (n3 * n2) * ψ₃
  have hmem : actNHom (n3 * n2) * (actNHom nπ * (actNHom (n1 * n0) * φ₁)) ∈ actionHom.range :=
    Subgroup.mul_mem _ (inRange_N _)
      (Subgroup.mul_mem _ (inRange_N _)
        (Subgroup.mul_mem _ (inRange_N _) ⟨g₁, hg₁⟩))
  rcases hmem with ⟨g, hg⟩
  have hψ₄ : actionHom g * φ = ψ₄ := by
    rw [hg]; simp only [ψ₄, ψ₃, ψ₂, ψ₁, mul_assoc]
  refine ⟨g, ?_⟩
  rw [hψ₄]
  have hstep : ∀ z, ψ₄ z = actNHom n3 (actNHom n2 (ψ₃ z)) := fun z => by
    simp only [ψ₄, map_mul, RelIso.mul_apply]
  have hout : ∀ b, ψ₄ (dStarOut b) = dStarOut b := by
    intro b
    rw [hstep]
    cases b
    · have h2f : actNHom n2 (ψ₃ (dStarOut false)) = dStarOut false := by
        rcases hstar_map false _ (Or.inl rfl) with hf | hf
        · simp [n2, if_pos hf, hf]
        · have hne : ψ₃ (dStarOut false) ≠ dStarOut false := hf ▸ (dStarOut_ne_dStarIn false).symm
          simp only [n2, if_neg hne, hf]; exact h2_inv
      rw [h2f]
      by_cases ht : ψ₃ (dStarOut true) = dStarOut true
      · simp [n3, if_pos ht]
      · simp only [n3, if_neg ht]; exact actNHom_starOut_fix false (elemZ 3) rfl rfl
    · have h2t : ∀ z, (z = dStarOut true ∨ z = dStarIn true) → actNHom n2 z = z := by
        intro z hz
        by_cases hf : ψ₃ (dStarOut false) = dStarOut false
        · simp [n2, if_pos hf]
        · simp only [n2, if_neg hf]
          rcases hz with rfl | rfl
          · exact actNHom_starOut_fix true (elemZ 2) rfl rfl
          · rw [← actNHom_starOut_swap true (elemZ 3) rfl rfl, ← RelIso.mul_apply, ← map_mul,
                show elemZ 2 * elemZ 3 = elemZ 3 * elemZ 2 from Prod.ext
                  (funext fun i => match i with
                    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl) rfl,
                map_mul, RelIso.mul_apply, actNHom_starOut_fix true (elemZ 2) rfl rfl,
                actNHom_starOut_swap true (elemZ 3) rfl rfl]
      rw [h2t _ (hstar_map true _ (Or.inl rfl))]
      rcases hstar_map true _ (Or.inl rfl) with ht | ht
      · simp [n3, if_pos ht, ht]
      · have hne : ψ₃ (dStarOut true) ≠ dStarOut true := ht ▸ (dStarOut_ne_dStarIn true).symm
        simp only [n3, if_neg hne, ht]; exact h3_inv
  refine ⟨fun b => by rw [hstep, hl₃, hn2_le2.1, hn3_le2.1],
    fun b t => by rw [hstep, hhom₃, hn2_le2.2.1, hn3_le2.2.1],
    fun t => by rw [hstep, hmix₃, hn2_le2.2.2, hn3_le2.2.2],
    fun b => ⟨hout b, ?_⟩⟩
  -- Since `ψ₄` preserves `{dStarOut b, dStarIn b}` and fixes `dStarOut b`, it fixes `dStarIn b`.
  have hin : ψ₄ (dStarIn b) = dStarOut b ∨ ψ₄ (dStarIn b) = dStarIn b := by
    rw [hstep]
    have h2s : ∀ z, (z = dStarOut b ∨ z = dStarIn b) →
        actNHom n2 z = dStarOut b ∨ actNHom n2 z = dStarIn b := by
      intro z hz
      by_cases hf : ψ₃ (dStarOut false) = dStarOut false
      · simpa [n2, if_pos hf] using hz
      · simp only [n2, if_neg hf]
        cases b
        · rcases hz with rfl | rfl
          · exact Or.inr (actNHom_starOut_swap false (elemZ 2) rfl rfl)
          · exact Or.inl h2_inv
        · rcases hz with rfl | rfl
          · exact Or.inl (actNHom_starOut_fix true (elemZ 2) rfl rfl)
          · rw [← actNHom_starOut_swap true (elemZ 3) rfl rfl, ← RelIso.mul_apply, ← map_mul,
                show elemZ 2 * elemZ 3 = elemZ 3 * elemZ 2 from Prod.ext
                  (funext fun i => match i with
                    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl) rfl,
                map_mul, RelIso.mul_apply, actNHom_starOut_fix true (elemZ 2) rfl rfl]
            exact Or.inr rfl
    have h3s : ∀ z, (z = dStarOut b ∨ z = dStarIn b) →
        actNHom n3 z = dStarOut b ∨ actNHom n3 z = dStarIn b := by
      intro z hz
      by_cases ht : ψ₃ (dStarOut true) = dStarOut true
      · simpa [n3, if_pos ht] using hz
      · simp only [n3, if_neg ht]
        cases b
        · rcases hz with rfl | rfl
          · exact Or.inl (actNHom_starOut_fix false (elemZ 3) rfl rfl)
          · rw [← actNHom_starOut_swap false (elemZ 2) rfl rfl, ← RelIso.mul_apply, ← map_mul,
                show elemZ 3 * elemZ 2 = elemZ 2 * elemZ 3 from Prod.ext
                  (funext fun i => match i with
                    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl) rfl,
                map_mul, RelIso.mul_apply, actNHom_starOut_fix false (elemZ 3) rfl rfl]
            exact Or.inr rfl
        · rcases hz with rfl | rfl
          · exact Or.inr (actNHom_starOut_swap true (elemZ 3) rfl rfl)
          · exact Or.inl h3_inv
    exact h3s _ (h2s _ (hstar_map b _ (Or.inr rfl)))
  rcases hin with hbad | hok
  · exact (dStarOut_ne_dStarIn b (ψ₄.injective ((hout b).trans hbad.symm))).elim
  · exact hok

/-! ### Section 3: Rigid anchor families fixed by every normalized automorphism -/

private lemma aut_deck_iff (φ : SubLE ≃r SubLE) (k : ℕ) {S : D → Prop}
    (hS : ∀ y : D, vertexCount y = k → (S (φ y) ↔ S y)) (x : D) :
    (∀ y : D, vertexCount y = k → (SubLE y (φ x) ↔ S y)) ↔
      (∀ y : D, vertexCount y = k → (SubLE y x ↔ S y)) := by
  constructor
  · intro h y hy
    rw [← φ.map_rel_iff, h (φ y) ((aut_vertexCount φ y).trans hy), hS y hy]
  · intro h y hy
    have hy' : vertexCount (φ.symm y) = k := (aut_vertexCount φ.symm y).trans hy
    have hle : SubLE y (φ x) ↔ SubLE (φ.symm y) x := by
      conv_lhs => rw [← φ.apply_symm_apply y]
      exact φ.map_rel_iff
    rw [hle, h (φ.symm y) hy', ← hS (φ.symm y) hy', φ.apply_symm_apply]

private lemma aut_subLE_of_fix {φ : SubLE ≃r SubLE} {u : D} (hu : φ u = u) (x : D) :
    SubLE u (φ x) ↔ SubLE u x := by
  conv_lhs => rw [← hu]
  exact φ.map_rel_iff

private lemma fin4_other_of_three (u₀ u₁ u₂ : Fin 4) :
    ∃ u₃ : Fin 4, u₃ ≠ u₀ ∧ u₃ ≠ u₁ ∧ u₃ ≠ u₂ := by
  by_contra hall
  have hsub : (Finset.univ : Finset (Fin 4)) ⊆ {u₀, u₁, u₂} := fun x _ => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact Classical.byContradiction fun hx => hall ⟨x,
      fun h => hx (Or.inl h), fun h => hx (Or.inr (Or.inl h)),
      fun h => hx (Or.inr (Or.inr h))⟩
  have hc : 4 ≤ ({u₀, u₁, u₂} : Finset (Fin 4)).card := Finset.card_le_card hsub
  have hle3 : ({u₀, u₁, u₂} : Finset (Fin 4)).card ≤ 3 :=
    le_trans (Finset.card_insert_le _ _)
      (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
  omega

private lemma fin_succ_omit {n : ℕ} {f : Fin n → Fin (n + 1)} (hf : Function.Injective f) :
    ∃ k : Fin (n + 1), (∀ i, f i ≠ k) ∧ ∀ u : Fin (n + 1), u ≠ k → ∃ i, f i = u := by
  have hex : ∃ k : Fin (n + 1), ∀ i, f i ≠ k := by
    by_contra hall
    have hsurj : Function.Surjective f := fun k =>
      Classical.byContradiction fun hk => hall ⟨k, fun i hi => hk ⟨i, hi⟩⟩
    have := Fintype.card_le_of_surjective f hsurj
    simp only [Fintype.card_fin] at this; omega
  rcases hex with ⟨k, hk⟩
  refine ⟨k, hk, fun u huk => ?_⟩
  by_contra hno
  have hinj : Function.Injective (Option.elim' u f : Option (Fin n) → Fin (n + 1)) := by
    intro a c hac
    cases a <;> cases c
    · rfl
    · exact (hno ⟨_, hac.symm⟩).elim
    · exact (hno ⟨_, hac⟩).elim
    · exact congr_arg some (hf hac)
  have hsurj : Function.Surjective (Option.elim' u f) :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩).2
  rcases hsurj k with (_ | i) <;> rename_i hki
  · exact huk hki
  · exact hk i hki

/-! #### 3.1 Loopless cliques and independent sets -/

private abbrev mClique (m : ℕ) (hm : 0 < m) : Model :=
  ⟨Fin m, inferInstance, ⟨⟨0, hm⟩⟩, fun i j => i ≠ j⟩

private abbrev mIndep (m : ℕ) (hm : 0 < m) : Model :=
  ⟨Fin m, inferInstance, ⟨⟨0, hm⟩⟩, fun _ _ => False⟩

private noncomputable def dClique (m : ℕ) : D :=
  if hm : 0 < m then (mClique m hm).toD else dLoop false

private noncomputable def dIndep (m : ℕ) : D :=
  if hm : 0 < m then (mIndep m hm).toD else dLoop false

private lemma vertexCount_dClique {m : ℕ} (hm : 0 < m) : vertexCount (dClique m) = m := by
  simp [dClique, dif_pos hm, vertexCount_toD, Model.card]

private lemma vertexCount_dIndep {m : ℕ} (hm : 0 < m) : vertexCount (dIndep m) = m := by
  simp [dIndep, dif_pos hm, vertexCount_toD, Model.card]

private lemma subLE_dClique_iff {m : ℕ} (hm : 0 < m) (M : Model) :
    SubLE (dClique m) M.toD ↔ ∃ f : Fin m → M.V, Function.Injective f ∧
      (∀ i, loopBit M (f i) = false) ∧ ∀ i j, i ≠ j → pairType M (f i) (f j) = 3 := by
  simp only [dClique, dif_pos hm, model_subLE_iff]
  constructor
  · rintro ⟨f, hf, hfa⟩
    refine ⟨f, hf, fun i => (loopBit_eq_iff M (f i) false).2 (by simpa using (hfa i i).symm),
      fun i j hij => (pairType_eq_three_iff M _ _).2
        ⟨(hfa i j).1 hij, (hfa j i).1 hij.symm⟩⟩
  · rintro ⟨f, hf, hl, hp⟩
    refine ⟨f, hf, fun i j => ?_⟩
    by_cases h : i = j
    · subst h; simpa using ((loopBit_eq_iff M (f i) false).1 (hl i)).symm
    · simpa [h] using ((pairType_eq_three_iff M _ _).1 (hp i j h)).1

private lemma subLE_dIndep_iff {m : ℕ} (hm : 0 < m) (M : Model) :
    SubLE (dIndep m) M.toD ↔ ∃ f : Fin m → M.V, Function.Injective f ∧
      (∀ i, loopBit M (f i) = false) ∧ ∀ i j, i ≠ j → pairType M (f i) (f j) = 0 := by
  simp only [dIndep, dif_pos hm, model_subLE_iff]
  constructor
  · rintro ⟨f, hf, hfa⟩
    refine ⟨f, hf, fun i => (loopBit_eq_iff M (f i) false).2 (by simpa using (hfa i i).symm),
      fun i j hij => (pairType_eq_zero_iff M _ _).2
        ⟨fun h => (hfa i j).2 h, fun h => (hfa j i).2 h⟩⟩
  · rintro ⟨f, hf, hl, hp⟩
    refine ⟨f, hf, fun i j => ?_⟩
    by_cases h : i = j
    · subst h; simpa using ((loopBit_eq_iff M (f i) false).1 (hl i)).symm
    · simpa using ((pairType_eq_zero_iff M _ _).1 (hp i j h)).1

private lemma eq_dClique_iff {m : ℕ} (hm : 0 < m) (x : D) :
    x = dClique m ↔ vertexCount x = m ∧ IsHom false x ∧
      ¬ SubLE (dHom2 false 0) x ∧ ¬ SubLE (dHom2 false 1) x := by
  constructor
  · rintro rfl
    refine ⟨vertexCount_dClique hm, ?_, ?_, ?_⟩
    · simp only [dClique, dif_pos hm]
      exact (isHom_toD_iff false (mClique m hm)).2 fun i =>
        (loopBit_eq_iff (mClique m hm) i false).2 (by simp)
    · simp only [dClique, dif_pos hm, subLE_dHom2_iff]
      rintro ⟨i, j, hij, _, _, hp⟩
      exact ((pairType_eq_zero_iff (mClique m hm) i j).1 hp).1 hij
    · simp only [dClique, dif_pos hm, subLE_dHom2_iff]
      rintro ⟨i, j, hij, _, _, hp⟩
      exact ((pairType_eq_one_iff (mClique m hm) i j).1 hp).2 hij.symm
  · rintro ⟨hc, hh, h0, h1⟩
    rcases exists_model x with ⟨M, rfl⟩
    have hl := (isHom_toD_iff false M).1 hh
    have hcard : M.card = m := (vertexCount_toD M).symm.trans hc
    let _ : Fintype M.V := M.instFin
    let e : Fin m ≃ M.V := (Fintype.equivFinOfCardEq hcard).symm
    refine (eq_of_subLE_of_vertexCount_eq ?_ ((vertexCount_dClique hm).trans hc.symm)).symm
    refine (subLE_dClique_iff hm M).2 ⟨e, e.injective, fun i => hl (e i), fun i j hij => ?_⟩
    rcases fin4_cases (pairType M (e i) (e j)) with hp | hp | hp | hp
    · exact (h0 ((subLE_dHom2_iff false 0 M).2
        ⟨e i, e j, e.injective.ne hij, hl _, hl _, hp⟩)).elim
    · exact (h1 ((subLE_dHom2_iff false 1 M).2
        ⟨e i, e j, e.injective.ne hij, hl _, hl _, hp⟩)).elim
    · rw [← dHom2_two_eq_one] at h1
      exact (h1 ((subLE_dHom2_iff false 2 M).2
        ⟨e i, e j, e.injective.ne hij, hl _, hl _, hp⟩)).elim
    · exact hp

private lemma eq_dIndep_iff {m : ℕ} (hm : 0 < m) (x : D) :
    x = dIndep m ↔ vertexCount x = m ∧ IsHom false x ∧
      ¬ SubLE (dHom2 false 1) x ∧ ¬ SubLE (dHom2 false 3) x := by
  constructor
  · rintro rfl
    refine ⟨vertexCount_dIndep hm, ?_, ?_, ?_⟩
    · simp only [dIndep, dif_pos hm]
      exact (isHom_toD_iff false (mIndep m hm)).2 fun i =>
        (loopBit_eq_iff (mIndep m hm) i false).2 (by simp)
    · simp only [dIndep, dif_pos hm, subLE_dHom2_iff]
      rintro ⟨i, j, _, _, _, hp⟩
      exact ((pairType_eq_one_iff (mIndep m hm) i j).1 hp).1
    · simp only [dIndep, dif_pos hm, subLE_dHom2_iff]
      rintro ⟨i, j, _, _, _, hp⟩
      exact ((pairType_eq_three_iff (mIndep m hm) i j).1 hp).1
  · rintro ⟨hc, hh, h1, h3⟩
    rcases exists_model x with ⟨M, rfl⟩
    have hl := (isHom_toD_iff false M).1 hh
    have hcard : M.card = m := (vertexCount_toD M).symm.trans hc
    let _ : Fintype M.V := M.instFin
    let e : Fin m ≃ M.V := (Fintype.equivFinOfCardEq hcard).symm
    refine (eq_of_subLE_of_vertexCount_eq ?_ ((vertexCount_dIndep hm).trans hc.symm)).symm
    refine (subLE_dIndep_iff hm M).2 ⟨e, e.injective, fun i => hl (e i), fun i j hij => ?_⟩
    rcases fin4_cases (pairType M (e i) (e j)) with hp | hp | hp | hp
    · exact hp
    · exact (h1 ((subLE_dHom2_iff false 1 M).2
        ⟨e i, e j, e.injective.ne hij, hl _, hl _, hp⟩)).elim
    · rw [← dHom2_two_eq_one] at h1
      exact (h1 ((subLE_dHom2_iff false 2 M).2
        ⟨e i, e j, e.injective.ne hij, hl _, hl _, hp⟩)).elim
    · exact (h3 ((subLE_dHom2_iff false 3 M).2
        ⟨e i, e j, e.injective.ne hij, hl _, hl _, hp⟩)).elim

private lemma fix_dClique {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) {m : ℕ} (hm : 0 < m) :
    φ (dClique m) = dClique m := by
  rcases (eq_dClique_iff hm (dClique m)).1 rfl with ⟨hc, hh, h0, h1⟩
  exact (eq_dClique_iff hm (φ (dClique m))).2
    ⟨(aut_vertexCount φ _).trans hc, (aut_isHom_iff hφ.1 false _).2 hh,
     fun h => h0 ((aut_subLE_of_fix (hφ.2.1 false 0) _).1 h),
     fun h => h1 ((aut_subLE_of_fix (hφ.2.1 false 1) _).1 h)⟩

private lemma fix_dIndep {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) {m : ℕ} (hm : 0 < m) :
    φ (dIndep m) = dIndep m := by
  rcases (eq_dIndep_iff hm (dIndep m)).1 rfl with ⟨hc, hh, h1, h3⟩
  exact (eq_dIndep_iff hm (φ (dIndep m))).2
    ⟨(aut_vertexCount φ _).trans hc, (aut_isHom_iff hφ.1 false _).2 hh,
     fun h => h1 ((aut_subLE_of_fix (hφ.2.1 false 1) _).1 h),
     fun h => h3 ((aut_subLE_of_fix (hφ.2.1 false 3) _).1 h)⟩

/-! #### 3.2 Simple graphs and fixing `K_2 ⊔ K_1` and `P_3` -/

private def IsSimpleG (x : D) : Prop := IsHom false x ∧ ¬ SubLE (dHom2 false 1) x

private lemma aut_isSimpleG_iff {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) (x : D) :
    IsSimpleG (φ x) ↔ IsSimpleG x :=
  and_congr (aut_isHom_iff hφ.1 false x)
    (not_congr (aut_subLE_of_fix (hφ.2.1 false 1) x))

private lemma isSimpleG_toD_iff (M : Model) :
    IsSimpleG M.toD ↔ (∀ v, ¬ M.adj v v) ∧ ∀ u v, M.adj u v ↔ M.adj v u := by
  rw [IsSimpleG, isHom_toD_iff, subLE_dHom2_iff]
  constructor
  · rintro ⟨hl, hno1⟩
    have hirr : ∀ v, ¬ M.adj v v := fun v h =>
      Bool.noConfusion ((hl v).symm.trans ((pbool_eq_true_iff _).2 h))
    refine ⟨hirr, ?_⟩
    suffices ∀ u v, M.adj u v → M.adj v u from fun u v => ⟨this u v, this v u⟩
    intro u v huv
    by_cases heq : u = v
    · subst heq; exact huv
    · by_contra hvu
      exact hno1 ⟨u, v, heq, hl u, hl v, (pairType_eq_one_iff M u v).2 ⟨huv, hvu⟩⟩
  · rintro ⟨hirr, hsym⟩
    refine ⟨fun v => (loopBit_eq_iff M v false).2 (by simp [hirr v]), ?_⟩
    rintro ⟨u, v, _, _, _, hp⟩
    rcases (pairType_eq_one_iff M u v).1 hp with ⟨h1, h2⟩
    exact h2 ((hsym u v).1 h1)

private abbrev mK21 : Model :=
  finModel 2 fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)

private abbrev mP3sym : Model :=
  finModel 2 fun i j => (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)

private noncomputable def dK21 : D := mK21.toD
private noncomputable def dP3sym : D := mP3sym.toD

private lemma subLE_dK21_iff_simple {M : Model} (hs : IsSimpleG M.toD) :
    SubLE dK21 M.toD ↔ ∃ u₀ u₁ u₂ : M.V,
      u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧ M.adj u₀ u₁ ∧ ¬ M.adj u₀ u₂ ∧ ¬ M.adj u₁ u₂ := by
  rcases (isSimpleG_toD_iff M).1 hs with ⟨hirr, hsym⟩
  rw [dK21, model_subLE_iff]
  constructor
  · rintro ⟨f, hf, hfa⟩
    exact ⟨f 0, f 1, f 2, hf.ne (by simp), hf.ne (by simp), hf.ne (by simp),
      (hfa 0 1).1 (Or.inl ⟨rfl, rfl⟩), fun h => by have := (hfa 0 2).2 h; simp at this,
      fun h => by have := (hfa 1 2).2 h; simp at this⟩
  · rintro ⟨u₀, u₁, u₂, h01, h02, h12, e01, ne02, ne12⟩
    refine ⟨tripleFun u₀ u₁ u₂, ?_, ?_⟩
    · intro i j hij
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      all_goals
        first | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim |
          exact (h02 hij).elim | exact (h02 hij.symm).elim |
          exact (h12 hij).elim | exact (h12 hij.symm).elim
    · intro i j
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      all_goals simp [tripleFun, hirr, e01, (hsym u₀ u₁).1 e01, ne02,
        mt (hsym u₀ u₂).2 ne02, ne12, mt (hsym u₁ u₂).2 ne12]

private lemma subLE_dP3sym_iff_simple {M : Model} (hs : IsSimpleG M.toD) :
    SubLE dP3sym M.toD ↔ ∃ u₀ u₁ u₂ : M.V,
      u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧ M.adj u₀ u₁ ∧ M.adj u₀ u₂ ∧ ¬ M.adj u₁ u₂ := by
  rcases (isSimpleG_toD_iff M).1 hs with ⟨hirr, hsym⟩
  rw [dP3sym, model_subLE_iff]
  constructor
  · rintro ⟨f, hf, hfa⟩
    exact ⟨f 0, f 1, f 2, hf.ne (by simp), hf.ne (by simp), hf.ne (by simp),
      (hfa 0 1).1 (by simp), (hfa 0 2).1 (by simp),
      fun h => by have := (hfa 1 2).2 h; simp at this⟩
  · rintro ⟨u₀, u₁, u₂, h01, h02, h12, e01, e02, ne12⟩
    refine ⟨tripleFun u₀ u₁ u₂, ?_, ?_⟩
    · intro i j hij
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      all_goals
        first | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim |
          exact (h02 hij).elim | exact (h02 hij.symm).elim |
          exact (h12 hij).elim | exact (h12 hij.symm).elim
    · intro i j
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      all_goals simp [tripleFun, hirr, e01, (hsym u₀ u₁).1 e01, e02,
        (hsym u₀ u₂).1 e02, ne12, mt (hsym u₁ u₂).2 ne12]

private lemma isSimpleG_dK21 : IsSimpleG dK21 :=
  (isSimpleG_toD_iff mK21).2 ⟨fun i => by rcases fin3_cases i with rfl | rfl | rfl <;> simp,
    fun i j => by tauto⟩

private lemma isSimpleG_dP3sym : IsSimpleG dP3sym :=
  (isSimpleG_toD_iff mP3sym).2 ⟨fun i => by simp, fun i j => by tauto⟩

private lemma simpleG_three_classify {x : D} (hc : vertexCount x = 3) (hs : IsSimpleG x) :
    x = dIndep 3 ∨ x = dClique 3 ∨ x = dK21 ∨ x = dP3sym := by
  rcases exists_finModel_of_vertexCount hc with ⟨adj, rfl⟩
  let M := finModel 2 adj
  rcases (isSimpleG_toD_iff M).1 hs with ⟨hirr, hsym⟩
  have hl : ∀ i : Fin 3, loopBit M i = false := fun i =>
    (loopBit_eq_iff M i false).2 (by simp [hirr i])
  have eq3 : ∀ {y : D}, vertexCount y = 3 → SubLE y M.toD → M.toD = y :=
    fun {y} hy hle => (eq_of_subLE_of_vertexCount_eq hle (hy.trans hc.symm)).symm
  by_cases h01 : M.adj 0 1 <;> by_cases h02 : M.adj 0 2 <;> by_cases h12 : M.adj 1 2
  · refine Or.inr (Or.inl (eq3 (vertexCount_dClique (by omega))
      ((subLE_dClique_iff (by omega) M).2 ⟨id, Function.injective_id, hl, fun i j hij => ?_⟩)))
    refine (pairType_eq_three_iff M i j).2 ?_
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    all_goals first | exact (hij rfl).elim |
      exact ⟨h01, (hsym 0 1).1 h01⟩ | exact ⟨(hsym 0 1).1 h01, h01⟩ |
      exact ⟨h02, (hsym 0 2).1 h02⟩ | exact ⟨(hsym 0 2).1 h02, h02⟩ |
      exact ⟨h12, (hsym 1 2).1 h12⟩ | exact ⟨(hsym 1 2).1 h12, h12⟩
  · exact Or.inr (Or.inr (Or.inr (eq3 (vertexCount_finModel 2 _)
      ((subLE_dP3sym_iff_simple hs).2 ⟨0, 1, 2, by simp, by simp, by simp, h01, h02, h12⟩))))
  · exact Or.inr (Or.inr (Or.inr (eq3 (vertexCount_finModel 2 _)
      ((subLE_dP3sym_iff_simple hs).2
        ⟨1, 0, 2, by simp, by simp, by simp, (hsym 0 1).1 h01, h12, h02⟩))))
  · exact Or.inr (Or.inr (Or.inl (eq3 (vertexCount_finModel 2 _)
      ((subLE_dK21_iff_simple hs).2 ⟨0, 1, 2, by simp, by simp, by simp, h01, h02, h12⟩))))
  · exact Or.inr (Or.inr (Or.inr (eq3 (vertexCount_finModel 2 _)
      ((subLE_dP3sym_iff_simple hs).2
        ⟨2, 0, 1, by simp, by simp, by simp, (hsym 0 2).1 h02, (hsym 1 2).1 h12, h01⟩))))
  · exact Or.inr (Or.inr (Or.inl (eq3 (vertexCount_finModel 2 _)
      ((subLE_dK21_iff_simple hs).2
        ⟨0, 2, 1, by simp, by simp, by simp, h02, h01, mt (hsym 1 2).2 h12⟩))))
  · exact Or.inr (Or.inr (Or.inl (eq3 (vertexCount_finModel 2 _)
      ((subLE_dK21_iff_simple hs).2
        ⟨1, 2, 0, by simp, by simp, by simp, h12, mt (hsym 0 1).2 h01, mt (hsym 0 2).2 h02⟩))))
  · refine Or.inl (eq3 (vertexCount_dIndep (by omega))
      ((subLE_dIndep_iff (by omega) M).2 ⟨id, Function.injective_id, hl, fun i j hij => ?_⟩))
    refine (pairType_eq_zero_iff M i j).2 ?_
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    all_goals first | exact (hij rfl).elim |
      exact ⟨h01, mt (hsym 0 1).2 h01⟩ | exact ⟨mt (hsym 0 1).2 h01, h01⟩ |
      exact ⟨h02, mt (hsym 0 2).2 h02⟩ | exact ⟨mt (hsym 0 2).2 h02, h02⟩ |
      exact ⟨h12, mt (hsym 1 2).2 h12⟩ | exact ⟨mt (hsym 1 2).2 h12, h12⟩

private lemma dK21_ne_dP3sym : dK21 ≠ dP3sym := by
  intro h
  rcases (subLE_dP3sym_iff_simple isSimpleG_dK21).1 (h ▸ subLE_refl dK21) with
    ⟨u₀, u₁, u₂, _, _, h12, e1, e2, _⟩
  rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact h12 hb.symm
  · cases ha
  · cases ha
  · exact h12 hb.symm

private lemma dK21_ne_indep_clique : dK21 ≠ dIndep 3 ∧ dK21 ≠ dClique 3 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h3 : SubLE (dHom2 false 3) dK21 := (subLE_dHom2_iff false 3 mK21).2
      ⟨0, 1, by simp, (loopBit_eq_iff mK21 0 false).2 (by simp),
       (loopBit_eq_iff mK21 1 false).2 (by simp),
       (pairType_eq_three_iff mK21 0 1).2 ⟨by simp, by simp⟩⟩
    exact ((eq_dIndep_iff (by omega) dK21).1 h).2.2.2 h3
  · have h0 : SubLE (dHom2 false 0) dK21 := (subLE_dHom2_iff false 0 mK21).2
      ⟨0, 2, by simp, (loopBit_eq_iff mK21 0 false).2 (by simp),
       (loopBit_eq_iff mK21 2 false).2 (by simp),
       (pairType_eq_zero_iff mK21 0 2).2 ⟨by simp, by simp⟩⟩
    exact ((eq_dClique_iff (by omega) dK21).1 h).2.2.1 h0

private lemma dP3sym_ne_indep_clique : dP3sym ≠ dIndep 3 ∧ dP3sym ≠ dClique 3 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h3 : SubLE (dHom2 false 3) dP3sym := (subLE_dHom2_iff false 3 mP3sym).2
      ⟨0, 1, by simp, (loopBit_eq_iff mP3sym 0 false).2 (by simp),
       (loopBit_eq_iff mP3sym 1 false).2 (by simp),
       (pairType_eq_three_iff mP3sym 0 1).2 ⟨by simp, by simp⟩⟩
    exact ((eq_dIndep_iff (by omega) dP3sym).1 h).2.2.2 h3
  · have h0 : SubLE (dHom2 false 0) dP3sym := (subLE_dHom2_iff false 0 mP3sym).2
      ⟨1, 2, by simp, (loopBit_eq_iff mP3sym 1 false).2 (by simp),
       (loopBit_eq_iff mP3sym 2 false).2 (by simp),
       (pairType_eq_zero_iff mP3sym 1 2).2 ⟨by simp, by simp⟩⟩
    exact ((eq_dClique_iff (by omega) dP3sym).1 h).2.2.1 h0

private lemma swap_dK21_maps_four {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ)
    (hks : φ dK21 = dP3sym) (hps : φ dP3sym = dK21) :
    φ (finModel 3 fun i j => i.val / 2 = j.val / 2 ∧ i ≠ j).toD =
      (finModel 3 fun i j => i.val % 2 ≠ j.val % 2).toD ∧
    φ (finModel 3 fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)).toD =
      (finModel 3 fun i j => (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)).toD := by
    let m2K2 : Model := finModel 3 fun i j => i.val / 2 = j.val / 2 ∧ i ≠ j
    let mC4 : Model := finModel 3 fun i j => i.val % 2 ≠ j.val % 2
    let mK2I2 : Model := finModel 3 fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
    let mClaw : Model := finModel 3 fun i j => (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
    have hs2K2 : IsSimpleG m2K2.toD :=
      (isSimpleG_toD_iff m2K2).2 ⟨fun i => by simp [m2K2], fun i j => by simp [m2K2]; tauto⟩
    have hsClaw : IsSimpleG mClaw.toD :=
      (isSimpleG_toD_iff mClaw).2 ⟨fun i => by simp [mClaw], fun i j => by simp [mClaw]; tauto⟩
    -- 1. `φ (2K_2) = C_4`: `2K_2` avoids `I_3, K_3, P_3`, so `φ (2K_2)` has 3-deck `{P_3}`.
    have h2K2_no : ¬ SubLE (dIndep 3) m2K2.toD ∧ ¬ SubLE (dClique 3) m2K2.toD ∧
        ¬ SubLE dP3sym m2K2.toD := by
      refine ⟨?_, ?_, ?_⟩
      · rintro h
        rcases (subLE_dIndep_iff (by omega) m2K2).1 h with ⟨f, hf, _, hp⟩
        have h01 := ((pairType_eq_zero_iff m2K2 _ _).1 (hp 0 1 (by simp))).1
        have h02 := ((pairType_eq_zero_iff m2K2 _ _).1 (hp 0 2 (by simp))).1
        have h12 := ((pairType_eq_zero_iff m2K2 _ _).1 (hp 1 2 (by simp))).1
        have d01 : (f 0).val / 2 ≠ (f 1).val / 2 := fun e => h01 ⟨e, hf.ne (by simp)⟩
        have d02 : (f 0).val / 2 ≠ (f 2).val / 2 := fun e => h02 ⟨e, hf.ne (by simp)⟩
        have d12 : (f 1).val / 2 ≠ (f 2).val / 2 := fun e => h12 ⟨e, hf.ne (by simp)⟩
        have := (f 0).isLt; have := (f 1).isLt; have := (f 2).isLt; omega
      · rintro h
        rcases (subLE_dClique_iff (by omega) m2K2).1 h with ⟨f, hf, _, hp⟩
        have e01 : (f 0).val / 2 = (f 1).val / 2 :=
          (((pairType_eq_three_iff m2K2 _ _).1 (hp 0 1 (by simp))).1).1
        have e02 : (f 0).val / 2 = (f 2).val / 2 :=
          (((pairType_eq_three_iff m2K2 _ _).1 (hp 0 2 (by simp))).1).1
        have n01 : (f 0).val ≠ (f 1).val := Fin.val_ne_of_ne (hf.ne (fun h => by cases h))
        have n02 : (f 0).val ≠ (f 2).val := Fin.val_ne_of_ne (hf.ne (fun h => by cases h))
        have n12 : (f 1).val ≠ (f 2).val := Fin.val_ne_of_ne (hf.ne (fun h => by cases h))
        have := (f 0).isLt; have := (f 1).isLt; have := (f 2).isLt; omega
      · rintro h
        rcases (subLE_dP3sym_iff_simple hs2K2).1 h with ⟨u₀, u₁, u₂, _, _, h12, e1, e2, n12⟩
        exact n12 ⟨e1.1.symm.trans e2.1, h12⟩
    have hphi_2K2 : φ m2K2.toD = mC4.toD := by
      have hc : vertexCount (φ m2K2.toD) = 4 :=
        (aut_vertexCount φ _).trans (vertexCount_finModel 3 _)
      have hs : IsSimpleG (φ m2K2.toD) := (aut_isSimpleG_iff hφ _).2 hs2K2
      have hnoI : ¬ SubLE (dIndep 3) (φ m2K2.toD) :=
        fun h => h2K2_no.1 ((aut_subLE_of_fix (fix_dIndep hφ (by omega)) _).1 h)
      have hnoC : ¬ SubLE (dClique 3) (φ m2K2.toD) :=
        fun h => h2K2_no.2.1 ((aut_subLE_of_fix (fix_dClique hφ (by omega)) _).1 h)
      have hnoK : ¬ SubLE dK21 (φ m2K2.toD) := fun h => by
        rw [← hps, φ.map_rel_iff] at h; exact h2K2_no.2.2 h
      have hhasP : SubLE dP3sym (φ m2K2.toD) := by
        rw [← hks, φ.map_rel_iff]
        exact (subLE_dK21_iff_simple hs2K2).2
          ⟨(0 : Fin 4), (1 : Fin 4), (2 : Fin 4), fun h => by { cases h },
           fun h => by { cases h }, fun h => by { cases h },
           ⟨rfl, fun h => by { cases h }⟩,
           fun h => by { have : 0 = 1 := h.1; cases this },
           fun h => by { have : 0 = 1 := h.1; cases this }⟩
      rcases exists_finModel_of_vertexCount hc with ⟨adj, heq⟩
      let W := finModel 3 adj
      rw [heq] at hs hnoI hnoC hnoK hhasP ⊢
      rcases (isSimpleG_toD_iff W).1 hs with ⟨hirr, hsym⟩
      rcases (subLE_dP3sym_iff_simple hs).1 hhasP with
        ⟨u₀, u₁, u₂, h01, h02, h12, e01, e02, n12⟩
      rcases fin4_other_of_three u₀ u₁ u₂ with ⟨u₃, h30, h31, h32⟩
      have tri : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
          (W.adj a b ∧ W.adj a c ∧ ¬ W.adj b c) ∨ (W.adj b a ∧ W.adj b c ∧ ¬ W.adj a c) ∨
          (W.adj c a ∧ W.adj c b ∧ ¬ W.adj a b) := by
        intro a b c hab hac hbc
        have hsub := tripleModel_subLE W hab hac hbc
        have hsT : IsSimpleG (tripleModel W a b c).toD :=
          ⟨fun h => hs.1 (subLE_trans h hsub), fun h => hs.2 (subLE_trans h hsub)⟩
        by_cases ab : W.adj a b <;> by_cases ac : W.adj a c <;> by_cases bc : W.adj b c
        · exfalso; apply hnoC
          refine subLE_trans ?_ hsub
          refine (subLE_dClique_iff (by omega) (tripleModel W a b c)).2
            ⟨id, Function.injective_id,
             fun i => (pbool_eq_false_iff _).2 (hirr _), fun i j hij => ?_⟩
          rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
          all_goals first | exact (hij rfl).elim |
            exact (pairType_eq_three_iff _ _ _).2 ⟨ab, (hsym a b).1 ab⟩ |
            exact (pairType_eq_three_iff _ _ _).2 ⟨(hsym a b).1 ab, ab⟩ |
            exact (pairType_eq_three_iff _ _ _).2 ⟨ac, (hsym a c).1 ac⟩ |
            exact (pairType_eq_three_iff _ _ _).2 ⟨(hsym a c).1 ac, ac⟩ |
            exact (pairType_eq_three_iff _ _ _).2 ⟨bc, (hsym b c).1 bc⟩ |
            exact (pairType_eq_three_iff _ _ _).2 ⟨(hsym b c).1 bc, bc⟩
        · exact Or.inl ⟨ab, ac, bc⟩
        · exact Or.inr (Or.inl ⟨(hsym a b).1 ab, bc, ac⟩)
        · exact (hnoK ((subLE_dK21_iff_simple hs).2 ⟨a, b, c, hab, hac, hbc, ab, ac, bc⟩)).elim
        · exact Or.inr (Or.inr ⟨(hsym a c).1 ac, (hsym b c).1 bc, ab⟩)
        · exact (hnoK ((subLE_dK21_iff_simple hs).2 ⟨a, c, b, hac, hab, hbc.symm, ac, ab,
            mt (hsym b c).2 bc⟩)).elim
        · exact (hnoK ((subLE_dK21_iff_simple hs).2 ⟨b, c, a, hbc, hab.symm, hac.symm, bc,
            mt (hsym a b).2 ab, mt (hsym a c).2 ac⟩)).elim
        · exfalso; apply hnoI
          refine subLE_trans ?_ hsub
          refine (subLE_dIndep_iff (by omega) (tripleModel W a b c)).2
            ⟨id, Function.injective_id,
             fun i => (pbool_eq_false_iff _).2 (hirr _), fun i j hij => ?_⟩
          rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
          all_goals first | exact (hij rfl).elim |
            exact (pairType_eq_zero_iff _ _ _).2 ⟨ab, mt (hsym a b).2 ab⟩ |
            exact (pairType_eq_zero_iff _ _ _).2 ⟨mt (hsym a b).2 ab, ab⟩ |
            exact (pairType_eq_zero_iff _ _ _).2 ⟨ac, mt (hsym a c).2 ac⟩ |
            exact (pairType_eq_zero_iff _ _ _).2 ⟨mt (hsym a c).2 ac, ac⟩ |
            exact (pairType_eq_zero_iff _ _ _).2 ⟨bc, mt (hsym b c).2 bc⟩ |
            exact (pairType_eq_zero_iff _ _ _).2 ⟨mt (hsym b c).2 bc, bc⟩
      have ⟨e31, e32⟩ : W.adj u₃ u₁ ∧ W.adj u₃ u₂ := by
        rcases tri u₁ u₂ u₃ h12 h31.symm h32.symm with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h1, h2, _⟩
        · exact (n12 h).elim
        · exact (n12 ((hsym u₁ u₂).2 h)).elim
        · exact ⟨h1, h2⟩
      have n03 : ¬ W.adj u₀ u₃ := by
        rcases tri u₀ u₁ u₃ h01 h30.symm h31.symm with ⟨_, h, n⟩ | ⟨_, _, n⟩ | ⟨h, _, n⟩
        · exact (n ((hsym u₃ u₁).1 e31)).elim
        · exact n
        · exact (n e01).elim
      let g : Fin 4 → Fin 4 := quadFun u₀ u₁ u₃ u₂
      refine (eq_of_subLE_of_vertexCount_eq
        ((model_subLE_iff mC4 W).2 ⟨g, ?_, ?_⟩)
        (by simp [W, mC4, vertexCount_finModel])).symm
      · intro i j hij
        rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases j with rfl | rfl | rfl | rfl
        all_goals
          first | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim |
            exact (h02 hij).elim | exact (h02 hij.symm).elim |
            exact (h12 hij).elim | exact (h12 hij.symm).elim |
            exact (h30 hij).elim | exact (h30 hij.symm).elim |
            exact (h31 hij).elim | exact (h31 hij.symm).elim |
            exact (h32 hij).elim | exact (h32 hij.symm).elim
      · intro i j
        change i.val % 2 ≠ j.val % 2 ↔ W.adj (g i) (g j)
        rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases j with rfl | rfl | rfl | rfl
        all_goals dsimp only [g, quadFun]
        all_goals
          refine ⟨fun h => ?_, fun h => ?_⟩
        all_goals
          first | exact e01 | exact (hsym u₀ u₁).1 e01 | exact e02 |
            exact (hsym u₀ u₂).1 e02 | exact e31 | exact (hsym u₃ u₁).1 e31 |
            exact e32 | exact (hsym u₃ u₂).1 e32 | exact (hirr _ h).elim |
            exact (n12 h).elim | exact (n12 ((hsym _ _).2 h)).elim |
            exact (n03 h).elim | exact (n03 ((hsym _ _).2 h)).elim |
            exact (h rfl).elim | exact fun c => by cases c
    -- 2. `φ (K_2 ⊔ I_2) = K_{1,3}`: `φ.symm K_{1,3}` is the unique 4-vertex simple graph with
    -- 3-deck `{I_3, K_2 ⊔ K_1}`.
    have hClaw_no : ¬ SubLE (dClique 3) mClaw.toD ∧ ¬ SubLE dK21 mClaw.toD := by
      refine ⟨?_, ?_⟩
      · intro h
        rcases (subLE_dClique_iff (by omega) mClaw).1 h with ⟨f, hf, _, hp⟩
        have e01 := ((pairType_eq_three_iff mClaw _ _).1 (hp 0 1 (by simp))).1
        have e02 := ((pairType_eq_three_iff mClaw _ _).1 (hp 0 2 (by simp))).1
        have e12 := ((pairType_eq_three_iff mClaw _ _).1 (hp 1 2 (by simp))).1
        simp only [mClaw] at e01 e02 e12
        rcases e01 with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · rcases e12 with ⟨a, _⟩ | ⟨a, _⟩
          · exact h1 a
          · exact hf.ne (show (0 : Fin 3) ≠ 2 by simp) (h0.trans a.symm)
        · rcases e02 with ⟨a, _⟩ | ⟨a, _⟩
          · exact h0 a
          · exact hf.ne (show (1 : Fin 3) ≠ 2 by intro h; cases h) (h1.trans a.symm)
      · intro h
        rcases (subLE_dK21_iff_simple hsClaw).1 h with ⟨u₀, u₁, u₂, _, h02, h12, e01, n02, n12⟩
        rcases e01 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact n02 (Or.inl ⟨rfl, h02.symm⟩)
        · exact n12 (Or.inl ⟨rfl, h12.symm⟩)
    clear h2K2_no
    have hphi_K2I2 : φ mK2I2.toD = mClaw.toD := by
      suffices hsym_eq : φ.symm mClaw.toD = mK2I2.toD by
        rw [← hsym_eq, φ.apply_symm_apply]
      have hc : vertexCount (φ.symm mClaw.toD) = 4 :=
        (aut_vertexCount φ.symm _).trans (vertexCount_finModel 3 _)
      have hs : IsSimpleG (φ.symm mClaw.toD) := by
        rw [← aut_isSimpleG_iff hφ, φ.apply_symm_apply]; exact hsClaw
      have hhasI : SubLE (dIndep 3) (φ.symm mClaw.toD) := by
        rw [← φ.map_rel_iff, φ.apply_symm_apply, fix_dIndep hφ (by omega)]
        refine (subLE_dIndep_iff (by omega) mClaw).2
          ⟨fun i => ⟨i.val + 1, by omega⟩,
           fun i j h => Fin.ext (by simpa using congr_arg Fin.val h),
           fun i => (loopBit_eq_iff mClaw _ false).2 (by simp [mClaw]),
           fun i j _ => (pairType_eq_zero_iff mClaw _ _).2
             ⟨fun h => h.elim (fun p => by cases p.1) (fun p => by cases p.1),
              fun h => h.elim (fun p => by cases p.1) (fun p => by cases p.1)⟩⟩
      have hhasK : SubLE dK21 (φ.symm mClaw.toD) := by
        rw [← φ.map_rel_iff, φ.apply_symm_apply, hks]
        exact (subLE_dP3sym_iff_simple hsClaw).2
          ⟨(0 : Fin 4), (1 : Fin 4), (2 : Fin 4), fun h => by { cases h },
           fun h => by { cases h }, fun h => by { cases h },
           Or.inl ⟨rfl, fun h => by { cases h }⟩, Or.inl ⟨rfl, fun h => by { cases h }⟩,
           fun h => h.elim (fun p => by cases p.1) (fun p => by cases p.1)⟩
      have hnoC : ¬ SubLE (dClique 3) (φ.symm mClaw.toD) := fun h => by
        rw [← φ.map_rel_iff, φ.apply_symm_apply, fix_dClique hφ (by omega)] at h
        exact hClaw_no.1 h
      have hnoP : ¬ SubLE dP3sym (φ.symm mClaw.toD) := fun h => by
        rw [← φ.map_rel_iff, φ.apply_symm_apply, hps] at h
        exact hClaw_no.2 h
      rcases exists_finModel_of_vertexCount hc with ⟨adj, heq⟩
      let W := finModel 3 adj
      rw [heq] at hs hhasI hhasK hnoC hnoP ⊢
      rcases (isSimpleG_toD_iff W).1 hs with ⟨hirr, hsym⟩
      rcases (subLE_dK21_iff_simple hs).1 hhasK with
        ⟨u₀, u₁, u₂, h01, h02, h12, e01, n02, n12⟩
      rcases fin4_other_of_three u₀ u₁ u₂ with ⟨u₃, h30, h31, h32⟩
      have n03 : ¬ W.adj u₀ u₃ := fun e03 => by
        by_cases e13 : W.adj u₁ u₃
        · apply hnoC
          refine subLE_trans ?_ (tripleModel_subLE W h01 h30.symm h31.symm)
          refine (subLE_dClique_iff (by omega) _).2
            ⟨id, Function.injective_id, fun i => (pbool_eq_false_iff _).2 (hirr _),
             fun i j hij => ?_⟩
          rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
          all_goals first | exact (hij rfl).elim |
            exact (pairType_eq_three_iff _ _ _).2 ⟨e01, (hsym u₀ u₁).1 e01⟩ |
            exact (pairType_eq_three_iff _ _ _).2 ⟨(hsym u₀ u₁).1 e01, e01⟩ |
            exact (pairType_eq_three_iff _ _ _).2 ⟨e03, (hsym u₀ u₃).1 e03⟩ |
            exact (pairType_eq_three_iff _ _ _).2 ⟨(hsym u₀ u₃).1 e03, e03⟩ |
            exact (pairType_eq_three_iff _ _ _).2 ⟨e13, (hsym u₁ u₃).1 e13⟩ |
            exact (pairType_eq_three_iff _ _ _).2 ⟨(hsym u₁ u₃).1 e13, e13⟩
        · exact hnoP ((subLE_dP3sym_iff_simple hs).2
            ⟨u₀, u₁, u₃, h01, h30.symm, h31.symm, e01, e03, e13⟩)
      have n13 : ¬ W.adj u₁ u₃ := fun e13 =>
        hnoP ((subLE_dP3sym_iff_simple hs).2
          ⟨u₁, u₀, u₃, h01.symm, h31.symm, h30.symm, (hsym u₀ u₁).1 e01, e13, n03⟩)
      have n23 : ¬ W.adj u₂ u₃ := fun e23 => by
        rcases (subLE_dIndep_iff (by omega) W).1 hhasI with ⟨f, hf, _, hp⟩
        rcases fin_succ_omit hf with ⟨k, _, hmem⟩
        have hmem4 : k = u₀ ∨ k = u₁ ∨ k = u₂ ∨ k = u₃ := by
          by_contra hk
          rcases fin4_other_of_three u₀ u₁ u₂ with _
          have hsub : ({u₀, u₁, u₂, u₃, k} : Finset (Fin 4)).card ≤ 4 :=
            Finset.card_le_univ _
          have nk0 : u₀ ≠ k := fun h => hk (Or.inl h.symm)
          have nk1 : u₁ ≠ k := fun h => hk (Or.inr (Or.inl h.symm))
          have nk2 : u₂ ≠ k := fun h => hk (Or.inr (Or.inr (Or.inl h.symm)))
          have nk3 : u₃ ≠ k := fun h => hk (Or.inr (Or.inr (Or.inr h.symm)))
          have n0 : u₀ ∉ ({u₁, u₂, u₃, k} : Finset (Fin 4)) := by
            simp [h01, h02, h30.symm, nk0]
          have n1 : u₁ ∉ ({u₂, u₃, k} : Finset (Fin 4)) := by simp [h12, h31.symm, nk1]
          have n2 : u₂ ∉ ({u₃, k} : Finset (Fin 4)) := by simp [h32.symm, nk2]
          have n3 : u₃ ∉ ({k} : Finset (Fin 4)) := by simp [nk3]
          rw [Finset.card_insert_of_notMem n0, Finset.card_insert_of_notMem n1,
              Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n3,
              Finset.card_singleton] at hsub
          omega
        have noEdge : ∀ a b : Fin 4, a ≠ k → b ≠ k → ¬ W.adj a b := by
          intro a b ha hb hab
          rcases hmem a ha with ⟨i, rfl⟩
          rcases hmem b hb with ⟨j, rfl⟩
          have hij : i ≠ j := fun h => by subst h; exact hirr (f i) hab
          exact ((pairType_eq_zero_iff W _ _).1 (hp i j hij)).1 hab
        rcases hmem4 with rfl | rfl | rfl | rfl
        · exact noEdge u₂ u₃ h02.symm h30 e23
        · exact noEdge u₂ u₃ h12.symm h31 e23
        · exact noEdge u₀ u₁ h02 h12 e01
        · exact noEdge u₀ u₁ h30.symm h31.symm e01
      let g : Fin 4 → Fin 4 := quadFun u₀ u₁ u₂ u₃
      refine (eq_of_subLE_of_vertexCount_eq ((model_subLE_iff mK2I2 W).2 ⟨g, ?_, ?_⟩)
        (by simp [W, mK2I2, vertexCount_finModel])).symm
      · intro i j hij
        rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases j with rfl | rfl | rfl | rfl
        all_goals
          first | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim |
            exact (h02 hij).elim | exact (h02 hij.symm).elim |
            exact (h12 hij).elim | exact (h12 hij.symm).elim |
            exact (h30 hij).elim | exact (h30 hij.symm).elim |
            exact (h31 hij).elim | exact (h31 hij.symm).elim |
            exact (h32 hij).elim | exact (h32 hij.symm).elim
      · intro i j
        change (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ↔ W.adj (g i) (g j)
        rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases j with rfl | rfl | rfl | rfl
        all_goals dsimp only [g, quadFun]
        all_goals
          refine ⟨fun h => ?_, fun h => ?_⟩
        all_goals
          first | exact e01 | exact (hsym u₀ u₁).1 e01 |
            exact (hirr _ h).elim | exact (n02 h).elim | exact (n02 ((hsym _ _).2 h)).elim |
            exact (n12 h).elim | exact (n12 ((hsym _ _).2 h)).elim |
            exact (n03 h).elim | exact (n03 ((hsym _ _).2 h)).elim |
            exact (n13 h).elim | exact (n13 ((hsym _ _).2 h)).elim |
            exact (n23 h).elim | exact (n23 ((hsym _ _).2 h)).elim | exact Or.inl ⟨rfl,
            rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ |
            (rcases h with ⟨c, d⟩ | ⟨c, d⟩ <;> (try cases c) <;> cases d)
    exact ⟨hphi_2K2, hphi_K2I2⟩

private lemma fix_dK21_dP3sym {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) :
    φ dK21 = dK21 ∧ φ dP3sym = dP3sym := by
  have hk_cases : φ dK21 = dK21 ∨ φ dK21 = dP3sym := by
    rcases simpleG_three_classify ((aut_vertexCount φ dK21).trans (vertexCount_finModel 2 _))
        ((aut_isSimpleG_iff hφ dK21).2 isSimpleG_dK21) with h | h | h | h
    · exact (dK21_ne_indep_clique.1 (φ.injective
        (h.trans (fix_dIndep hφ (by omega)).symm))).elim
    · exact (dK21_ne_indep_clique.2 (φ.injective
        (h.trans (fix_dClique hφ (by omega)).symm))).elim
    · exact Or.inl h
    · exact Or.inr h
  have hp_cases : φ dP3sym = dK21 ∨ φ dP3sym = dP3sym := by
    rcases simpleG_three_classify ((aut_vertexCount φ dP3sym).trans (vertexCount_finModel 2 _))
        ((aut_isSimpleG_iff hφ dP3sym).2 isSimpleG_dP3sym) with h | h | h | h
    · exact (dP3sym_ne_indep_clique.1 (φ.injective
        (h.trans (fix_dIndep hφ (by omega)).symm))).elim
    · exact (dP3sym_ne_indep_clique.2 (φ.injective
        (h.trans (fix_dClique hφ (by omega)).symm))).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hk_cases with hkf | hks
  · refine ⟨hkf, ?_⟩
    rcases hp_cases with hps | hpf
    · exact (dK21_ne_dP3sym (φ.injective (hkf.trans hps.symm))).elim
    · exact hpf
  · exfalso
    have hps : φ dP3sym = dK21 := by
      rcases hp_cases with hps | hpf
      · exact hps
      · exact (dK21_ne_dP3sym (φ.injective (hks.trans hpf.symm))).elim
    -- Auxiliary 4-vertex simple graphs `2K_2`, `C_4`, `K_2 ⊔ I_2`, `K_{1,3}`, and 5-vertex `P_5`.
    let m2K2 : Model := finModel 3 fun i j => i.val / 2 = j.val / 2 ∧ i ≠ j
    let mC4 : Model := finModel 3 fun i j => i.val % 2 ≠ j.val % 2
    let mK2I2 : Model := finModel 3 fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
    let mClaw : Model := finModel 3 fun i j => (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
    let mP5 : Model := finModel 4 fun i j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    have hsP5 : IsSimpleG mP5.toD :=
      (isSimpleG_toD_iff mP5).2 ⟨fun i => by simp [mP5], fun i j => by simp [mP5]; omega⟩
    rcases swap_dK21_maps_four hφ hks hps with ⟨hphi_2K2, hphi_K2I2⟩
    -- 3. Apply `φ` to `P_5`: its image is a 5-vertex triangle-free claw-free simple graph
    -- containing `C_4` and a 4-vertex subgraph covering `K_2 ⊔ K_1` while avoiding `I_3`.
    have hP5_2K2 : SubLE m2K2.toD mP5.toD := (model_subLE_iff m2K2 mP5).2
      ⟨quadFun (0 : Fin 5) 1 3 4,
       by { intro i j h
            rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
              rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
              first | rfl | cases h },
       by { intro i j
            rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
              rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
              simp [quadFun, m2K2, mP5] }⟩
    have hP5_noC : ¬ SubLE (dClique 3) mP5.toD := fun h => by
      rcases (subLE_dClique_iff (by omega) mP5).1 h with ⟨f, _, _, hp⟩
      have e01 := ((pairType_eq_three_iff mP5 _ _).1 (hp 0 1 (by simp))).1
      have e02 := ((pairType_eq_three_iff mP5 _ _).1 (hp 0 2 (by simp))).1
      have e12 := ((pairType_eq_three_iff mP5 _ _).1 (hp 1 2 (by simp))).1
      simp only [mP5] at e01 e02 e12; omega
    have hP5_noK2I2 : ¬ SubLE mK2I2.toD mP5.toD := fun h => by
      rcases (model_subLE_iff mK2I2 mP5).1 h with ⟨f, hf, hfa⟩
      have e01 : (f 0).val + 1 = (f 1).val ∨ (f 1).val + 1 = (f 0).val :=
        (hfa 0 1).1 (Or.inl ⟨rfl, rfl⟩)
      have n02 : ¬ ((f 0).val + 1 = (f 2).val ∨ (f 2).val + 1 = (f 0).val) :=
        fun e => by have := (hfa 0 2).2 e; simp [mK2I2] at this
      have n12 : ¬ ((f 1).val + 1 = (f 2).val ∨ (f 2).val + 1 = (f 1).val) :=
        fun e => by have := (hfa 1 2).2 e; simp [mK2I2] at this
      have n03 : ¬ ((f 0).val + 1 = (f 3).val ∨ (f 3).val + 1 = (f 0).val) :=
        fun e => by have := (hfa 0 3).2 e; simp [mK2I2] at this
      have n13 : ¬ ((f 1).val + 1 = (f 3).val ∨ (f 3).val + 1 = (f 1).val) :=
        fun e => by have := (hfa 1 3).2 e; simp [mK2I2] at this
      have n23 : ¬ ((f 2).val + 1 = (f 3).val ∨ (f 3).val + 1 = (f 2).val) :=
        fun e => by have := (hfa 2 3).2 e; simp [mK2I2] at this
      have d23 : (f 2).val ≠ (f 3).val := Fin.val_ne_of_ne (hf.ne (fun h => by cases h))
      have d02 : (f 0).val ≠ (f 2).val := Fin.val_ne_of_ne (hf.ne (fun h => by cases h))
      have d12 : (f 1).val ≠ (f 2).val := Fin.val_ne_of_ne (hf.ne (fun h => by cases h))
      have d03 : (f 0).val ≠ (f 3).val := Fin.val_ne_of_ne (hf.ne (fun h => by cases h))
      have d13 : (f 1).val ≠ (f 3).val := Fin.val_ne_of_ne (hf.ne (fun h => by cases h))
      have := (f 0).isLt; have := (f 1).isLt; have := (f 2).isLt; have := (f 3).isLt
      omega
    let mP4 : Model := finModel 3 fun i j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    have hP4_P5 : SubLE mP4.toD mP5.toD := (model_subLE_iff mP4 mP5).2
      ⟨Fin.castSucc, Fin.castSucc_injective 4, fun _ _ => Iff.rfl⟩
    have hP4_P3 : SubLE dP3sym mP4.toD :=
      (subLE_dP3sym_iff_simple ((isSimpleG_toD_iff mP4).2
        ⟨fun i => by simp [mP4], fun i j => by simp [mP4]; omega⟩)).2
        ⟨(1 : Fin 4), (0 : Fin 4), (2 : Fin 4), fun h => by { cases h },
          fun h => by { cases h }, fun h => by { cases h },
          Or.inr rfl, Or.inl rfl, fun h => by { rcases h with h | h <;> cases h }⟩
    have hP4_noI : ¬ SubLE (dIndep 3) mP4.toD := fun h => by
      rcases (subLE_dIndep_iff (by omega) mP4).1 h with ⟨f, hf, _, hp⟩
      have n01 := ((pairType_eq_zero_iff mP4 _ _).1 (hp 0 1 (by simp))).1
      have n02 := ((pairType_eq_zero_iff mP4 _ _).1 (hp 0 2 (by simp))).1
      have n12 := ((pairType_eq_zero_iff mP4 _ _).1 (hp 1 2 (by simp))).1
      have d01 := Fin.val_ne_of_ne (hf.ne (show (0 : Fin 3) ≠ 1 by simp))
      have d02 := Fin.val_ne_of_ne (hf.ne (show (0 : Fin 3) ≠ 2 by simp))
      have d12 := Fin.val_ne_of_ne (hf.ne (show (1 : Fin 3) ≠ 2 by intro h; cases h))
      simp only [mP4] at n01 n02 n12
      have := (f 0).isLt; have := (f 1).isLt; have := (f 2).isLt; omega
    -- Inspect `Z` representing `φ P_5`.
    rcases exists_finModel_of_vertexCount
      ((aut_vertexCount φ mP5.toD).trans (vertexCount_finModel 4 _)) with ⟨adjZ, hZeq⟩
    let Z := finModel 4 adjZ
    have hsZ : IsSimpleG Z.toD := hZeq ▸ (aut_isSimpleG_iff hφ _).2 hsP5
    rcases (isSimpleG_toD_iff Z).1 hsZ with ⟨hirrZ, hsymZ⟩
    have hC4Z : SubLE mC4.toD Z.toD := by
      rw [← hZeq, ← hphi_2K2]; exact φ.map_rel_iff.2 hP5_2K2
    have hnoCZ : ¬ SubLE (dClique 3) Z.toD := fun h => by
      rw [← hZeq, ← fix_dClique hφ (by omega), φ.map_rel_iff] at h; exact hP5_noC h
    have hnoClawZ : ¬ SubLE mClaw.toD Z.toD := fun h => by
      rw [← hZeq, ← hphi_K2I2, φ.map_rel_iff] at h; exact hP5_noK2I2 h
    rcases (model_subLE_iff mC4 Z).1 hC4Z with ⟨f, hf, hfa⟩
    rcases fin_succ_omit hf with ⟨v, hv, hmem⟩
    have noTri : ∀ i j : Fin 4, mC4.adj i j → ¬ (Z.adj v (f i) ∧ Z.adj v (f j)) := by
      intro i j hij ⟨ei, ej⟩
      have hne : i ≠ j := fun h => by subst h; simp [mC4] at hij
      apply hnoCZ
      refine subLE_trans ?_ (tripleModel_subLE Z (hv i).symm (hv j).symm (hf.ne hne))
      refine (subLE_dClique_iff (by omega) _).2
        ⟨id, Function.injective_id, fun k => (pbool_eq_false_iff _).2 (hirrZ _),
         fun a b hab => ?_⟩
      have eij : Z.adj (f i) (f j) := (hfa i j).1 hij
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
      all_goals first | exact (hab rfl).elim |
        exact (pairType_eq_three_iff _ _ _).2 ⟨ei, (hsymZ _ _).1 ei⟩ |
        exact (pairType_eq_three_iff _ _ _).2 ⟨(hsymZ _ _).1 ei, ei⟩ |
        exact (pairType_eq_three_iff _ _ _).2 ⟨ej, (hsymZ _ _).1 ej⟩ |
        exact (pairType_eq_three_iff _ _ _).2 ⟨(hsymZ _ _).1 ej, ej⟩ |
        exact (pairType_eq_three_iff _ _ _).2 ⟨eij, (hsymZ _ _).1 eij⟩ |
        exact (pairType_eq_three_iff _ _ _).2 ⟨(hsymZ _ _).1 eij, eij⟩
    have noClaw : ∀ i a b : Fin 4, a ≠ b → mC4.adj i a → mC4.adj i b → ¬ mC4.adj a b →
        Z.adj v (f i) → False := by
      intro i a b hab hia hib hnab evi
      have nva : ¬ Z.adj v (f a) := fun eva => noTri i a hia ⟨evi, eva⟩
      have nvb : ¬ Z.adj v (f b) := fun evb => noTri i b hib ⟨evi, evb⟩
      have hia' : i ≠ a := fun h => by subst h; simp [mC4] at hia
      have hib' : i ≠ b := fun h => by subst h; simp [mC4] at hib
      apply hnoClawZ
      let g : Fin 4 → Fin 5 := quadFun (f i) (f a) (f b) v
      refine (model_subLE_iff mClaw Z).2 ⟨g, ?_, ?_⟩
      · intro x y hxy
        rcases fin4_cases x with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases y with rfl | rfl | rfl | rfl
        all_goals
          first | rfl | exact (hia' (hf hxy)).elim | exact (hia' (hf hxy.symm)).elim |
            exact (hib' (hf hxy)).elim | exact (hib' (hf hxy.symm)).elim |
            exact (hab (hf hxy)).elim | exact (hab (hf hxy.symm)).elim |
            exact (hv _ hxy).elim | exact (hv _ hxy.symm).elim
      · intro x y
        have eia : Z.adj (f i) (f a) := (hfa i a).1 hia
        have eib : Z.adj (f i) (f b) := (hfa i b).1 hib
        have nab : ¬ Z.adj (f a) (f b) := mt (hfa a b).2 hnab
        change (x = 0 ∧ y ≠ 0) ∨ (y = 0 ∧ x ≠ 0) ↔ Z.adj (g x) (g y)
        rcases fin4_cases x with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases y with rfl | rfl | rfl | rfl
        all_goals dsimp only [g, quadFun]
        all_goals
          refine ⟨fun h => ?_, fun h => ?_⟩
        all_goals
          first | exact eia | exact (hsymZ _ _).1 eia | exact eib |
            exact (hsymZ _ _).1 eib | exact evi | exact (hsymZ _ _).1 evi |
            exact (hirrZ _ h).elim | exact (nab h).elim | exact (nab ((hsymZ _ _).2 h)).elim |
            exact (nva h).elim | exact (nva ((hsymZ _ _).2 h)).elim |
            exact (nvb h).elim | exact (nvb ((hsymZ _ _).2 h)).elim |
            (left; exact ⟨rfl, fun c => by cases c⟩) |
            (right; exact ⟨rfl, fun c => by cases c⟩) |
            (rcases h with ⟨c, d⟩ | ⟨c, d⟩ <;> (try cases c) <;> exact (d rfl).elim)
    have hiso_v : ∀ i : Fin 4, ¬ Z.adj v (f i) := by
      intro i evi
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · exact noClaw 0 1 3 (by simp) (by simp [mC4]) (by simp [mC4]) (by simp [mC4]) evi
      · exact noClaw 1 0 2 (by simp) (by simp [mC4]) (by simp [mC4]) (by simp [mC4]) evi
      · exact noClaw 2 1 3 (by simp) (by simp [mC4]) (by simp [mC4]) (by simp [mC4]) evi
      · exact noClaw 3 0 2 (by simp) (by simp [mC4]) (by simp [mC4]) (by simp [mC4]) evi
    -- Thus `v` is isolated (`Z ≅ C_4 ⊔ K_1`), contradicting `φ P_4 ≤ Z`.
    have hY_le : SubLE (φ mP4.toD) Z.toD := hZeq ▸ φ.map_rel_iff.2 hP4_P5
    have hY_K : SubLE dK21 (φ mP4.toD) := by rw [← hps]; exact φ.map_rel_iff.2 hP4_P3
    have hY_noI : ¬ SubLE (dIndep 3) (φ mP4.toD) := fun h => by
      rw [← fix_dIndep hφ (by omega), φ.map_rel_iff] at h; exact hP4_noI h
    rcases exists_finModel_of_vertexCount
      ((aut_vertexCount φ mP4.toD).trans (vertexCount_finModel 3 _)) with ⟨adjY, hYeq⟩
    let Y := finModel 3 adjY
    rw [hYeq] at hY_le hY_K hY_noI
    rcases (model_subLE_iff Y Z).1 hY_le with ⟨q, hq, hqa⟩
    rcases fin_succ_omit hq with ⟨om, hom, hqmem⟩
    by_cases homv : om = v
    · -- `Y` embeds onto `C_4`, contradicting `dK21 ≤ Y`.
      have hYC4 : SubLE Y.toD mC4.toD := by
        have hex : ∀ j : Fin 4, ∃ i : Fin 4, f i = q j := fun j =>
          hmem (q j) (homv ▸ hom j)
        let r : Fin 4 → Fin 4 := fun j => Classical.choose (hex j)
        have hr : ∀ j, q j = f (r j) := fun j => (Classical.choose_spec (hex j)).symm
        refine (model_subLE_iff Y mC4).2 ⟨r, fun a b h => hq ((hr a).trans
          ((congr_arg f h).trans (hr b).symm)),
          fun a b => (hqa a b).trans (by rw [hr a, hr b]; exact (hfa _ _).symm)⟩
      have hKC4 : SubLE dK21 mC4.toD := subLE_trans hY_K hYC4
      rcases (subLE_dK21_iff_simple ((isSimpleG_toD_iff mC4).2
        ⟨fun i => by simp [mC4], fun i j => by simp [mC4]; tauto⟩)).1 hKC4 with
        ⟨a, b, c, _, _, _, eab, nac, nbc⟩
      simp only [mC4] at eab nac nbc; omega
    · -- `v` is in `q`'s image and at least one nonadjacent pair `{f 0, f 2}` or `{f 1, f 3}` too.
      rcases hmem om homv with ⟨iom, hiom⟩
      obtain ⟨a, b, hab, hnab, ha, hb⟩ :
          ∃ a b : Fin 4, a ≠ b ∧ ¬ mC4.adj a b ∧ f a ≠ om ∧ f b ≠ om := by
        rcases fin4_cases iom with rfl | rfl | rfl | rfl
        · exact ⟨1, 3, by simp, by simp [mC4], fun h => by { cases hf (h.trans hiom.symm) },
            fun h => by { cases hf (h.trans hiom.symm) }⟩
        · exact ⟨0, 2, by simp, by simp [mC4], fun h => by { cases hf (h.trans hiom.symm) },
            fun h => by { cases hf (h.trans hiom.symm) }⟩
        · exact ⟨1, 3, by simp, by simp [mC4], fun h => by { cases hf (h.trans hiom.symm) },
            fun h => by { cases hf (h.trans hiom.symm) }⟩
        · exact ⟨0, 2, by simp, by simp [mC4], fun h => by { cases hf (h.trans hiom.symm) },
            fun h => by { cases hf (h.trans hiom.symm) }⟩
      rcases hqmem v (Ne.symm homv) with ⟨jv, hjv⟩
      rcases hqmem (f a) ha with ⟨ja, hja⟩
      rcases hqmem (f b) hb with ⟨jb, hjb⟩
      apply hY_noI
      refine (subLE_dIndep_iff (by omega) Y).2 ⟨tripleFun jv ja jb, ?_, ?_, ?_⟩
      · intro x y hxy
        have hqxy := congr_arg q hxy
        rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl
        all_goals simp only [tripleFun, hjv, hja, hjb] at hqxy
        all_goals first | rfl | exact (hv a hqxy.symm).elim | exact (hv a hqxy).elim |
          exact (hv b hqxy.symm).elim | exact (hv b hqxy).elim |
          exact (hab (hf hqxy)).elim | exact (hab (hf hqxy.symm)).elim
      · intro x
        exact (loopBit_eq_iff Y _ false).2 (by simp [mt (hqa _ _).1 (hirrZ _)])
      · intro x y hxy
        have nabZ : ¬ Z.adj (f a) (f b) := mt (hfa a b).2 hnab
        refine (pairType_eq_zero_iff Y _ _).2 ⟨mt (hqa _ _).1 ?_, mt (hqa _ _).1 ?_⟩
        · rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl
          all_goals first | exact (hxy rfl).elim |
            simpa [tripleFun, hjv, hja, hjb] using hiso_v a |
            simpa [tripleFun, hjv, hja, hjb] using mt (hsymZ _ _).2 (hiso_v a) |
            simpa [tripleFun, hjv, hja, hjb] using hiso_v b |
            simpa [tripleFun, hjv, hja, hjb] using mt (hsymZ _ _).2 (hiso_v b) |
            simpa [tripleFun, hjv, hja, hjb] using nabZ |
            simpa [tripleFun, hjv, hja, hjb] using mt (hsymZ _ _).2 nabZ
        · rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl
          all_goals first | exact (hxy rfl).elim |
            simpa [tripleFun, hjv, hja, hjb] using hiso_v a |
            simpa [tripleFun, hjv, hja, hjb] using mt (hsymZ _ _).2 (hiso_v a) |
            simpa [tripleFun, hjv, hja, hjb] using hiso_v b |
            simpa [tripleFun, hjv, hja, hjb] using mt (hsymZ _ _).2 (hiso_v b) |
            simpa [tripleFun, hjv, hja, hjb] using nabZ |
            simpa [tripleFun, hjv, hja, hjb] using mt (hsymZ _ _).2 nabZ

/-! #### 3.3 All loopless cluster graphs are fixed -/

private def IsCluster (x : D) : Prop := IsSimpleG x ∧ ¬ SubLE dP3sym x

private lemma aut_isCluster_iff {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) (x : D) :
    IsCluster (φ x) ↔ IsCluster x :=
  and_congr (aut_isSimpleG_iff hφ x)
    (not_congr (aut_subLE_of_fix (fix_dK21_dP3sym hφ).2 x))

private abbrev mCluster {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i) : Model :=
  ⟨Σ i : Fin (k + 1), Fin (a i), inferInstance, ⟨⟨0, ⟨0, ha 0⟩⟩⟩,
   fun p q => p.1 = q.1 ∧ p.2.val ≠ q.2.val⟩

private noncomputable def dCluster {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i) : D :=
  (mCluster a ha).toD

private lemma vertexCount_dCluster {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i) :
    vertexCount (dCluster a ha) = ∑ i : Fin (k + 1), a i := by
  simp [dCluster, vertexCount_toD, Model.card]

private lemma isCluster_dCluster {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i) :
    IsCluster (dCluster a ha) := by
  have hs : IsSimpleG (dCluster a ha) := (isSimpleG_toD_iff (mCluster a ha)).2
    ⟨fun p => by simp, fun p q => by
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩⟩
  refine ⟨hs, fun h => ?_⟩
  rcases (subLE_dP3sym_iff_simple hs).1 h with ⟨u₀, u₁, u₂, _, _, h12, e01, e02, n12⟩
  rcases u₀ with ⟨i₀, x₀⟩; rcases u₁ with ⟨i₁, x₁⟩; rcases u₂ with ⟨i₂, x₂⟩
  dsimp only at e01 e02 n12
  rcases e01 with ⟨rfl, _⟩; rcases e02 with ⟨h, _⟩; cases h
  exact n12 ⟨rfl, fun hx => h12 (Sigma.ext rfl (heq_of_eq (Fin.ext hx)))⟩

private lemma exists_dCluster_of_isCluster {x : D} (hx : IsCluster x) :
    ∃ (k : ℕ) (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i), x = dCluster a ha := by
  rcases exists_model x with ⟨M, rfl⟩
  rcases (isSimpleG_toD_iff M).1 hx.1 with ⟨hirr, hsym⟩
  let _ : Fintype M.V := M.instFin
  let _ : DecidableEq M.V := Classical.decEq M.V
  let rel : M.V → M.V → Prop := fun u v => u = v ∨ M.adj u v
  have heqv : Equivalence rel :=
    ⟨fun u => Or.inl rfl,
     fun {u v} h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr ((hsym u v).1 e)),
     fun {u v w} h1 h2 => by
       rcases h1 with rfl | e1
       · exact h2
       · rcases h2 with rfl | e2
         · exact Or.inr e1
         · by_cases huw : u = w
           · exact Or.inl huw
           · refine Or.inr (Classical.byContradiction fun nuw => hx.2 ?_)
             have huv : u ≠ v := fun h => by subst h; exact hirr u e1
             have hvw : v ≠ w := fun h => by subst h; exact hirr v e2
             exact (subLE_dP3sym_iff_simple hx.1).2
               ⟨v, u, w, huv.symm, hvw, huw, (hsym u v).1 e1, e2, nuw⟩⟩
  let s : Setoid M.V := ⟨rel, heqv⟩
  let _ : DecidableRel s.r := fun u v => Classical.propDecidable (rel u v)
  let Q := Quotient s
  have hQne : Nonempty Q := let ⟨v⟩ := M.instNe; ⟨Quotient.mk s v⟩
  have hQpos : 0 < Fintype.card Q := @Fintype.card_pos Q inferInstance hQne
  let k := Fintype.card Q - 1
  let eQ : Fin (k + 1) ≃ Q :=
    (Fintype.equivFinOfCardEq (Nat.sub_add_cancel hQpos).symm).symm
  let fib : Fin (k + 1) → Type := fun i => {v : M.V // Quotient.mk s v = eQ i}
  let a : Fin (k + 1) → ℕ := fun i => Fintype.card (fib i)
  have ha : ∀ i, 0 < a i := fun i => by
    rcases Quotient.exists_rep (eQ i) with ⟨v, hv⟩
    exact @Fintype.card_pos (fib i) inferInstance ⟨⟨v, hv⟩⟩
  let efib : ∀ i, Fin (a i) ≃ fib i := fun i => (Fintype.equivFin (fib i)).symm
  let eTot : (Σ i : Fin (k + 1), Fin (a i)) ≃ M.V :=
    { toFun := fun p => (efib p.1 p.2).1
      invFun := fun v =>
        let i := eQ.symm (Quotient.mk s v)
        ⟨i, (efib i).symm ⟨v, (eQ.apply_symm_apply _).symm⟩⟩
      left_inv := fun ⟨i, j⟩ => by
        have hq : Quotient.mk s (efib i j).1 = eQ i := (efib i j).2
        have hi : eQ.symm (Quotient.mk s (efib i j).1) = i := by
          rw [hq, eQ.symm_apply_apply]
        refine Sigma.ext hi ((Fin.heq_ext_iff (congr_arg a hi)).2 ?_)
        have hval : ∀ (i' : Fin (k + 1)) (h : eQ i' = Quotient.mk s (efib i j).1)
            (hii : i' = i),
            ((efib i').symm ⟨(efib i j).1, h.symm⟩).val = j.val := by
          rintro i' _ rfl; simp
        exact hval _ (eQ.apply_symm_apply _) hi
      right_inv := fun v => by simp }
  refine ⟨k, a, ha, (model_toD_eq_iff M (mCluster a ha)).2 (modelIso_symm ⟨eTot, ?_⟩)⟩
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  change (i₁ = i₂ ∧ j₁.val ≠ j₂.val) ↔ M.adj (efib i₁ j₁).1 (efib i₂ j₂).1
  constructor
  · rintro ⟨rfl, hj⟩
    have hq : Quotient.mk s (efib i₁ j₁).1 = Quotient.mk s (efib i₁ j₂).1 :=
      (efib i₁ j₁).2.trans (efib i₁ j₂).2.symm
    rcases Quotient.exact hq with heq | hadj
    · exact (hj (congr_arg Fin.val ((efib i₁).injective (Subtype.ext heq)))).elim
    · exact hadj
  · intro hadj
    have hq : Quotient.mk s (efib i₁ j₁).1 = Quotient.mk s (efib i₂ j₂).1 :=
      Quotient.sound (Or.inr hadj)
    have hi : i₁ = i₂ := eQ.injective ((efib i₁ j₁).2.symm.trans (hq.trans (efib i₂ j₂).2))
    subst hi
    exact ⟨rfl, fun hj => by cases Fin.ext hj; exact hirr _ hadj⟩

private lemma subLE_dCluster_iff {k l : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin (l + 1) → ℕ) (hb : ∀ j, 0 < b j) :
    SubLE (dCluster a ha) (dCluster b hb) ↔
      ∃ g : Fin (k + 1) → Fin (l + 1), Function.Injective g ∧ ∀ i, a i ≤ b (g i) := by
  rw [dCluster, dCluster, model_subLE_iff]
  constructor
  · rintro ⟨f, hf, hfa⟩
    let g : Fin (k + 1) → Fin (l + 1) := fun i => (f ⟨i, ⟨0, ha i⟩⟩).1
    have hcomp : ∀ i (x : Fin (a i)), (f ⟨i, x⟩).1 = g i := fun i x => by
      by_cases hx : x = ⟨0, ha i⟩
      · subst hx; rfl
      · exact ((hfa ⟨i, x⟩ ⟨i, ⟨0, ha i⟩⟩).1 ⟨rfl, Fin.val_ne_of_ne hx⟩).1
    refine ⟨g, fun i₁ i₂ hg => ?_, fun i => ?_⟩
    · by_contra hne
      have hne2 : (f ⟨i₁, ⟨0, ha i₁⟩⟩).2.val ≠ (f ⟨i₂, ⟨0, ha i₂⟩⟩).2.val := fun h2 =>
        hne (congr_arg Sigma.fst (hf (Sigma.ext hg ((Fin.heq_ext_iff (congr_arg b hg)).2 h2))))
      exact hne ((hfa ⟨i₁, ⟨0, ha i₁⟩⟩ ⟨i₂, ⟨0, ha i₂⟩⟩).2 ⟨hg, hne2⟩).1
    · let fi : Fin (a i) → Fin (b (g i)) := fun x =>
        Fin.cast (congr_arg b (hcomp i x)) (f ⟨i, x⟩).2
      have hfi : Function.Injective fi := fun x y hxy => by
        have hv : ((f ⟨i, x⟩).2 : ℕ) = ((f ⟨i, y⟩).2 : ℕ) := congr_arg Fin.val hxy
        have h1 : (f ⟨i, x⟩).1 = (f ⟨i, y⟩).1 := (hcomp i x).trans (hcomp i y).symm
        have heq : f ⟨i, x⟩ = f ⟨i, y⟩ := by
          rcases hx : f ⟨i, x⟩ with ⟨c₁, z₁⟩
          rcases hy : f ⟨i, y⟩ with ⟨c₂, z₂⟩
          rw [hx, hy] at h1 hv; dsimp only at h1 hv; subst h1
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
        exact eq_of_heq (Sigma.mk.inj (hf heq)).2
      simpa using Fintype.card_le_of_injective fi hfi
  · rintro ⟨g, hg, hle⟩
    refine ⟨fun p => ⟨g p.1, ⟨p.2.val, lt_of_lt_of_le p.2.isLt (hle p.1)⟩⟩, ?_, ?_⟩
    · rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
      have hi : i₁ = i₂ := hg (congr_arg Sigma.fst h)
      subst hi
      have hx : x₁.val = x₂.val := by
        simpa using (Sigma.mk.inj_iff.1 h).2
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hx))
    · rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
      exact ⟨fun ⟨h1, h2⟩ => ⟨congr_arg g h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hg h1, h2⟩⟩

private def cfreq {n : ℕ} (a : Fin n → ℕ) (c : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => a i = c).card

private lemma cfreq_sum_card {n : ℕ} (a : Fin n → ℕ) {M : ℕ} (hM : ∀ i, a i < M) :
    ∑ c ∈ Finset.range M, cfreq a c = n := by
  unfold cfreq
  rw [← Finset.card_biUnion]
  · convert Finset.card_univ (α := Fin n)
    · ext i; simp [hM i]
    · exact (Fintype.card_fin n).symm
  · intro c₁ _ c₂ _ hne
    exact Finset.disjoint_left.2 fun i h1 h2 =>
      hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)

private lemma dCluster_eq_iff_cfreq {k l : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin (l + 1) → ℕ) (hb : ∀ j, 0 < b j) :
    dCluster a ha = dCluster b hb ↔ ∀ c : ℕ, cfreq a c = cfreq b c := by
  constructor
  · intro h
    have hge : ∀ {k' l'} (u : Fin (k' + 1) → ℕ) (hu : ∀ i, 0 < u i)
        (v : Fin (l' + 1) → ℕ) (hv : ∀ j, 0 < v j),
        SubLE (dCluster u hu) (dCluster v hv) → ∀ m,
          (Finset.univ.filter fun i => m ≤ u i).card ≤
            (Finset.univ.filter fun j => m ≤ v j).card := by
      intro k' l' u hu v hv hle m
      rcases (subLE_dCluster_iff u hu v hv).1 hle with ⟨g, hg, huv⟩
      calc (Finset.univ.filter fun i => m ≤ u i).card
          = ((Finset.univ.filter fun i => m ≤ u i).image g).card :=
            (Finset.card_image_of_injective _ hg).symm
        _ ≤ (Finset.univ.filter fun j => m ≤ v j).card := Finset.card_le_card fun j hj => by
            rcases Finset.mem_image.1 hj with ⟨i, hi, rfl⟩
            exact Finset.mem_filter.2
              ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.1 hi).2 (huv i)⟩
    have heq_ge : ∀ m, (Finset.univ.filter fun i => m ≤ a i).card =
        (Finset.univ.filter fun j => m ≤ b j).card := fun m =>
      Nat.le_antisymm (hge a ha b hb (h ▸ subLE_refl _) m)
        (hge b hb a ha (h ▸ subLE_refl _) m)
    have hsplit : ∀ {n} (u : Fin n → ℕ) (c : ℕ),
        cfreq u c + (Finset.univ.filter fun i => c + 1 ≤ u i).card =
          (Finset.univ.filter fun i => c ≤ u i).card := fun {n} u c => by
      unfold cfreq
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]; omega
      · exact Finset.disjoint_left.2 fun i h1 h2 => by
          have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
    intro c
    have ha' := hsplit a c
    have hb' := hsplit b c
    rw [heq_ge c, heq_ge (c + 1)] at ha'
    omega
  · intro hcf
    have hkl : k = l := by
      let M := (∑ i, a i) + (∑ j, b j) + 1
      have haM : ∀ i, a i < M := fun i => by
        have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hbM : ∀ j, b j < M := fun j => by
        have := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      have h1 := cfreq_sum_card a haM
      have h2 := cfreq_sum_card b hbM
      have hs : ∑ c ∈ Finset.range M, cfreq a c = ∑ c ∈ Finset.range M, cfreq b c :=
        Finset.sum_congr rfl fun c _ => hcf c
      omega
    subst hkl
    have heqv_c : ∀ c : ℕ, {i : Fin (k + 1) // a i = c} ≃ {j : Fin (k + 1) // b j = c} :=
      fun c => Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype, Fintype.card_subtype]; exact hcf c)
    let g : Fin (k + 1) → Fin (k + 1) := fun i => (heqv_c (a i) ⟨i, rfl⟩).1
    have hbg : ∀ i, b (g i) = a i := fun i => (heqv_c (a i) ⟨i, rfl⟩).2
    have hginj : Function.Injective g := fun i₁ i₂ h => by
      have hac : a i₁ = a i₂ := (hbg i₁).symm.trans ((congr_arg b h).trans (hbg i₂))
      have hval2 : ∀ (c₁ c₂ : ℕ) (hc : c₁ = c₂) (h2 : a i₂ = c₂),
          (heqv_c c₂ ⟨i₂, h2⟩).1 = (heqv_c c₁ ⟨i₂, h2.trans hc.symm⟩).1 := by
        rintro c₁ _ rfl _; rfl
      have heq : heqv_c (a i₁) ⟨i₁, rfl⟩ = heqv_c (a i₁) ⟨i₂, hac.symm⟩ :=
        Subtype.ext (h.trans (hval2 (a i₁) (a i₂) hac rfl))
      have : (⟨i₁, rfl⟩ : {i // a i = a i₁}) = ⟨i₂, hac.symm⟩ :=
        (heqv_c (a i₁)).injective heq
      exact congr_arg Subtype.val this
    exact subLE_antisymm
      ((subLE_dCluster_iff a ha b hb).2 ⟨g, hginj, fun i => le_of_eq (hbg i).symm⟩)
      ((subLE_dCluster_iff b hb a ha).2
        (let e := Equiv.ofBijective g
          ((Fintype.bijective_iff_injective_and_card g).2 ⟨hginj, rfl⟩)
         ⟨e.symm, e.symm.injective, fun j => by
           have := hbg (e.symm j); change b (e (e.symm j)) = a (e.symm j) at this
           rw [e.apply_symm_apply] at this; exact le_of_eq this⟩))

private def decFreq {k : ℕ} (a : Fin (k + 1) → ℕ) (i : Fin (k + 1)) (c : ℕ) : ℕ :=
  if c = 0 then 0
  else (if a i = c then cfreq a c - 1 else cfreq a c) + (if a i = c + 1 then 1 else 0)

private lemma cfreq_pos_iff {k : ℕ} (a : Fin (k + 1) → ℕ) (c : ℕ) :
    0 < cfreq a c ↔ ∃ i, a i = c := by
  simp [cfreq, Finset.card_pos, Finset.Nonempty]

private lemma cfreq_zero_of_pos {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : ∀ i, 0 < a i) :
    cfreq a 0 = 0 := by
  rw [cfreq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; have := ha i; omega

private lemma lowerCover_dCluster_iff {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i)
    (hN : 2 ≤ ∑ i, a i) (y : D) :
    (SubLE y (dCluster a ha) ∧ vertexCount y + 1 = ∑ i, a i) ↔
      ∃ (l : ℕ) (b : Fin (l + 1) → ℕ) (hb : ∀ j, 0 < b j),
        y = dCluster b hb ∧ ∃ i : Fin (k + 1), ∀ c, cfreq b c = decFreq a i c := by
  constructor
  · rintro ⟨hle, hcy⟩
    have hcy_cl : IsCluster y :=
      ⟨⟨fun h => (isCluster_dCluster a ha).1.1 (subLE_trans h hle),
        fun h => (isCluster_dCluster a ha).1.2 (subLE_trans h hle)⟩,
       fun h => (isCluster_dCluster a ha).2 (subLE_trans h hle)⟩
    rcases exists_dCluster_of_isCluster hcy_cl with ⟨l, b, hb, rfl⟩
    rw [vertexCount_dCluster] at hcy
    rcases (model_subLE_iff (mCluster b hb) (mCluster a ha)).1 hle with ⟨f, hf, hfa⟩
    -- `f`'s image misses a single vertex `p = ⟨i, x⟩` of `mCluster a ha`.
    have hexp : ∃ p : (mCluster a ha).V, ∀ q, f q ≠ p := by
      by_contra hall
      have hsurj : Function.Surjective f := fun p =>
        Classical.byContradiction fun hp => hall ⟨p, fun q hq => hp ⟨q, hq⟩⟩
      have := Fintype.card_le_of_surjective f hsurj
      simp only [Fintype.card_sigma, Fintype.card_fin] at this; omega
    rcases hexp with ⟨⟨i₀, x₀⟩, hp⟩
    -- Deleting `⟨i₀, x₀⟩` from `mCluster a ha` gives a cluster graph with profile `decFreq a i₀`.
    refine ⟨l, b, hb, rfl, i₀, ?_⟩
    by_cases hai : a i₀ = 1
    · have hkpos : 0 < k := by
        by_contra hk0
        have hk : k = 0 := by omega
        subst hk
        have hsum1 : ∑ i : Fin 1, a i = 1 := by
          have h0 : i₀ = 0 := Subsingleton.elim (α := Fin 1) i₀ 0
          change a 0 = 1; rwa [← h0]
        exact absurd (hsum1 ▸ hN) (by omega)
      let k' := k - 1
      have hkk : k' + 1 = k := Nat.sub_add_cancel hkpos
      let emb : Fin (k' + 1) → Fin (k + 1) := fun j => i₀.succAbove (Fin.cast hkk j)
      let a' : Fin (k' + 1) → ℕ := fun j => a (emb j)
      have ha' : ∀ j, 0 < a' j := fun j => ha (emb j)
      have hsum' : ∑ j, a' j + 1 = ∑ i, a i := by
        have h1 : ∑ j : Fin (k' + 1), a' j = ∑ j : Fin k, a (i₀.succAbove j) :=
          Fintype.sum_equiv (Fin.castOrderIso hkk).toEquiv _ _ fun _ => rfl
        have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)
        have h3 : ∑ j : Fin k, a (i₀.succAbove j) = ∑ i ∈ Finset.univ.erase i₀, a i := by
          rw [← Finset.sum_image (f := a) (g := i₀.succAbove)
            (fun x _ y _ e => Fin.succAbove_right_injective e)]
          congr 1; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_erase, ne_eq]
          simp only [and_true]
          exact ⟨fun ⟨j, e⟩ => e ▸ Fin.succAbove_ne i₀ j, Fin.exists_succAbove_eq⟩
        omega
      have hle' : SubLE (dCluster b hb) (dCluster a' ha') := by
        refine (model_subLE_iff _ _).2 ?_
        have hne_i : ∀ q, (f q).1 ≠ i₀ := fun q h => by
          rcases hfq : f q with ⟨ci, cx⟩
          rw [hfq] at h; dsimp only at h; subst h
          have hxx : cx = x₀ := Fin.ext (by have := cx.isLt; have := x₀.isLt; omega)
          exact hp q (hfq.trans (by rw [hxx]))
        have hexj : ∀ q, ∃ j : Fin (k' + 1), emb j = (f q).1 := fun q => by
          rcases Fin.exists_succAbove_eq (hne_i q) with ⟨j, hj⟩
          exact ⟨Fin.cast hkk.symm j, by simp [emb, hj]⟩
        let r : (mCluster b hb).V → (mCluster a' ha').V := fun q =>
          let j := Classical.choose (hexj q)
          ⟨j, Fin.cast (congr_arg a (Classical.choose_spec (hexj q))).symm (f q).2⟩
        have hr1 : ∀ q, emb (r q).1 = (f q).1 := fun q => Classical.choose_spec (hexj q)
        have hemb_inj : Function.Injective emb :=
          (Fin.succAbove_right_injective).comp (Fin.castOrderIso hkk).injective
        refine ⟨r, fun q₁ q₂ h => ?_, fun q₁ q₂ => ?_⟩
        · have hf1 : (f q₁).1 = (f q₂).1 :=
            (hr1 q₁).symm.trans ((congr_arg emb (congr_arg Sigma.fst h)).trans (hr1 q₂))
          have hf2 : ((f q₁).2 : ℕ) = ((f q₂).2 : ℕ) := by
            have h1 := congr_arg (fun p : (mCluster a' ha').V => (p.2 : ℕ)) h
            simpa [r] using h1
          apply hf
          rcases e1 : f q₁ with ⟨c₁, z₁⟩; rcases e2 : f q₂ with ⟨c₂, z₂⟩
          rw [e1, e2] at hf1 hf2; dsimp only at hf1 hf2; subst hf1
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hf2))
        · refine (hfa q₁ q₂).trans ?_
          change ((f q₁).1 = (f q₂).1 ∧ (f q₁).2.val ≠ (f q₂).2.val) ↔
            ((r q₁).1 = (r q₂).1 ∧ (r q₁).2.val ≠ (r q₂).2.val)
          constructor
          · rintro ⟨h1, h2⟩
            have hj : (r q₁).1 = (r q₂).1 :=
              hemb_inj ((hr1 q₁).trans (h1.trans (hr1 q₂).symm))
            refine ⟨hj, fun h2' => h2 ?_⟩
            have hv : ((f q₁).2 : ℕ) = ((f q₂).2 : ℕ) := by
              simpa [r] using h2'
            exact hv
          · rintro ⟨h1, h2⟩
            have hf1 : (f q₁).1 = (f q₂).1 :=
              (hr1 q₁).symm.trans ((congr_arg emb h1).trans (hr1 q₂))
            refine ⟨hf1, fun h2' => h2 ?_⟩
            have hv : ((r q₁).2 : ℕ) = ((r q₂).2 : ℕ) := by
              simpa [r] using h2'
            exact hv
      have heq' : dCluster b hb = dCluster a' ha' :=
        eq_of_subLE_of_vertexCount_eq hle'
          (by rw [vertexCount_dCluster, vertexCount_dCluster]; omega)
      intro c
      rw [(dCluster_eq_iff_cfreq b hb a' ha').1 heq' c]
      by_cases hc0 : c = 0
      · subst hc0; simp [decFreq, cfreq_zero_of_pos ha']
      · have hemb_inj : Function.Injective emb :=
          (Fin.succAbove_right_injective).comp (Fin.castOrderIso hkk).injective
        have hmap : (Finset.univ.filter fun j => a' j = c).image emb =
            (Finset.univ.filter fun i => a i = c).erase i₀ := by
          ext i
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, a']
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨Fin.succAbove_ne i₀ _, hj⟩
          · rintro ⟨hne, hi⟩
            rcases Fin.exists_succAbove_eq hne with ⟨j, rfl⟩
            exact ⟨Fin.cast hkk.symm j, by simpa [emb] using hi, by simp [emb]⟩
        have hcf' : cfreq a' c = ((Finset.univ.filter fun i => a i = c).erase i₀).card := by
          rw [← hmap, Finset.card_image_of_injective _ hemb_inj]; rfl
        rw [hcf', decFreq, if_neg hc0, hai]
        by_cases hc1 : 1 = c
        · subst hc1
          simp only [↓reduceIte, show ¬ (1 = 1 + 1) by omega, add_zero]
          exact Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hai⟩)
        · simp only [if_neg hc1, show ¬ (1 = c + 1) by omega, ↓reduceIte, add_zero]
          rw [Finset.erase_eq_of_notMem]
          · rfl
          · simp [hai, hc1]
    · -- `a i₀ ≥ 2`: replace `a i₀` with `a i₀ - 1`.
      have hge2 : 2 ≤ a i₀ := by have := ha i₀; omega
      let a' : Fin (k + 1) → ℕ := Function.update a i₀ (a i₀ - 1)
      have ha' : ∀ i, 0 < a' i := fun i => by
        by_cases h : i = i₀
        · subst h; simp only [a', Function.update_self]; omega
        · simp only [a', Function.update_of_ne h]; exact ha i
      have hsum' : ∑ i, a' i + 1 = ∑ i, a i := by
        have h1 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)
        have h2 := Finset.add_sum_erase Finset.univ a' (Finset.mem_univ i₀)
        have heq_er : ∑ i ∈ Finset.univ.erase i₀, a' i = ∑ i ∈ Finset.univ.erase i₀, a i :=
          Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ a
        have h20 : a' i₀ = a i₀ - 1 := Function.update_self i₀ _ a
        rw [heq_er, h20] at h2; omega
      let x₀' : Fin (a i₀ - 1 + 1) := ⟨x₀.val, by have := x₀.isLt; omega⟩
      have hle' : SubLE (dCluster b hb) (dCluster a' ha') := by
        refine (model_subLE_iff _ _).2 ?_
        let r : (mCluster b hb).V → (mCluster a' ha').V := fun q =>
          if h : (f q).1 = i₀ then
            have hne : (⟨(f q).2.val, by
                have : (f q).2.val < a i₀ := h ▸ (f q).2.isLt
                omega⟩ : Fin (a i₀ - 1 + 1)) ≠ x₀' := by
              intro he
              apply hp q
              have hxv : (f q).2.val = x₀.val := congr_arg Fin.val he
              rcases hfq : f q with ⟨ci, cx⟩
              rw [hfq] at h hxv; dsimp only at h hxv; subst h
              exact Sigma.ext rfl (heq_of_eq (Fin.ext hxv))
            ⟨i₀, Fin.cast (by simp [a']) (Classical.choose (Fin.exists_succAbove_eq hne))⟩
          else
            ⟨(f q).1, Fin.cast (by simp [a', Function.update_of_ne h]) (f q).2⟩
        have hr1 : ∀ q, (r q).1 = (f q).1 := fun q => by
          by_cases h : (f q).1 = i₀ <;> simp [r, h]
        have hr_inj_same : ∀ q₁ q₂, (f q₁).1 = (f q₂).1 →
            ((r q₁).2.val = (r q₂).2.val ↔ (f q₁).2.val = (f q₂).2.val) := by
          intro q₁ q₂ h1
          by_cases h : (f q₁).1 = i₀
          · have h' : (f q₂).1 = i₀ := h1.symm.trans h
            have hne1 : (⟨(f q₁).2.val, by
                have : (f q₁).2.val < a i₀ := h ▸ (f q₁).2.isLt
                omega⟩ : Fin (a i₀ - 1 + 1)) ≠ x₀' := by
              intro he; apply hp q₁
              have hxv : (f q₁).2.val = x₀.val := congr_arg Fin.val he
              rcases hfq : f q₁ with ⟨ci, cx⟩; rw [hfq] at h hxv; dsimp only at h hxv
              subst h; exact Sigma.ext rfl (heq_of_eq (Fin.ext hxv))
            have hne2 : (⟨(f q₂).2.val, by
                have : (f q₂).2.val < a i₀ := h' ▸ (f q₂).2.isLt
                omega⟩ : Fin (a i₀ - 1 + 1)) ≠ x₀' := by
              intro he; apply hp q₂
              have hxv : (f q₂).2.val = x₀.val := congr_arg Fin.val he
              rcases hfq : f q₂ with ⟨ci, cx⟩; rw [hfq] at h' hxv; dsimp only at h' hxv
              subst h'; exact Sigma.ext rfl (heq_of_eq (Fin.ext hxv))
            have hs1 := Classical.choose_spec (Fin.exists_succAbove_eq hne1)
            have hs2 := Classical.choose_spec (Fin.exists_succAbove_eq hne2)
            dsimp only [r]; rw [dif_pos h, dif_pos h']; dsimp only [Fin.val_cast]
            constructor
            · intro hv
              have hj := Fin.ext hv
              have := congr_arg (fun z => (x₀'.succAbove z).val) hj
              rw [hs1, hs2] at this; exact this
            · intro hv
              have := Fin.succAbove_right_injective (hs1.trans ((Fin.ext hv).trans hs2.symm))
              exact congr_arg Fin.val this
          · have h' : (f q₂).1 ≠ i₀ := h1 ▸ h
            dsimp only [r]; rw [dif_neg h, dif_neg h']; simp only [Fin.val_cast]
        refine ⟨r, fun q₁ q₂ h => ?_, fun q₁ q₂ => ?_⟩
        · have hf1 : (f q₁).1 = (f q₂).1 :=
            (hr1 q₁).symm.trans ((congr_arg Sigma.fst h).trans (hr1 q₂))
          have hrv : (r q₁).2.val = (r q₂).2.val :=
            congr_arg (fun p : (mCluster a' ha').V => p.2.val) h
          have hfv := (hr_inj_same q₁ q₂ hf1).1 hrv
          apply hf
          rcases e1 : f q₁ with ⟨c₁, z₁⟩; rcases e2 : f q₂ with ⟨c₂, z₂⟩
          rw [e1, e2] at hf1 hfv; dsimp only at hf1 hfv; subst hf1
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hfv))
        · refine (hfa q₁ q₂).trans ?_
          change ((f q₁).1 = (f q₂).1 ∧ (f q₁).2.val ≠ (f q₂).2.val) ↔
            ((r q₁).1 = (r q₂).1 ∧ (r q₁).2.val ≠ (r q₂).2.val)
          exact ⟨fun ⟨h1, h2⟩ => ⟨(hr1 q₁).trans (h1.trans (hr1 q₂).symm),
              mt (hr_inj_same q₁ q₂ h1).1 h2⟩,
            fun ⟨h1, h2⟩ =>
              have hf1 := (hr1 q₁).symm.trans (h1.trans (hr1 q₂))
              ⟨hf1, mt (hr_inj_same q₁ q₂ hf1).2 h2⟩⟩
      have heq' : dCluster b hb = dCluster a' ha' :=
        eq_of_subLE_of_vertexCount_eq hle'
          (by rw [vertexCount_dCluster, vertexCount_dCluster]; omega)
      intro c
      rw [(dCluster_eq_iff_cfreq b hb a' ha').1 heq' c]
      by_cases hc0 : c = 0
      · subst hc0; simp [decFreq, cfreq_zero_of_pos ha']
      · rw [decFreq, if_neg hc0]
        have her : (Finset.univ.filter fun i => a' i = c).erase i₀ =
            (Finset.univ.filter fun i => a i = c).erase i₀ := by
          ext i; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, a']
          exact and_congr_right fun h => by rw [Function.update_of_ne h]
        by_cases h1 : a i₀ = c
        · have hnot : i₀ ∉ Finset.univ.filter fun i => a' i = c := by
            simp [a', h1]; omega
          have hmem : i₀ ∈ Finset.univ.filter fun i => a i = c := by simp [h1]
          have hcf' : cfreq a' c = cfreq a c - 1 := by
            unfold cfreq
            rw [← Finset.erase_eq_of_notMem hnot, her, Finset.card_erase_of_mem hmem]
          simp [hcf', h1]
        · by_cases h2 : a i₀ = c + 1
          · have hmem' : i₀ ∈ Finset.univ.filter fun i => a' i = c := by simp [a', h2]
            have hnot : i₀ ∉ Finset.univ.filter fun i => a i = c := by simp [h1]
            have hcf' : cfreq a' c = cfreq a c + 1 := by
              unfold cfreq
              have := Finset.card_erase_add_one hmem'
              rw [her, Finset.erase_eq_of_notMem hnot] at this
              exact this.symm
            simp only [if_neg h1, if_pos h2, hcf']
          · have hnot' : i₀ ∉ Finset.univ.filter fun i => a' i = c := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, a', Function.update_self]
              omega
            have hnot : i₀ ∉ Finset.univ.filter fun i => a i = c := by simp [h1]
            simp only [if_neg h1, if_neg h2, add_zero]; unfold cfreq
            rw [← Finset.erase_eq_of_notMem hnot', her, Finset.erase_eq_of_notMem hnot]
  · rintro ⟨l, b, hb, rfl, i₀, hcf⟩
    by_cases hai : a i₀ = 1
    · have hkpos : 0 < k := by
        by_contra hk0
        have hk : k = 0 := by omega
        subst hk
        have hsum1 : ∑ i : Fin 1, a i = 1 := by
          have h0 : i₀ = 0 := Subsingleton.elim (α := Fin 1) i₀ 0
          change a 0 = 1; rwa [← h0]
        exact absurd (hsum1 ▸ hN) (by omega)
      let k' := k - 1
      have hkk : k' + 1 = k := Nat.sub_add_cancel hkpos
      let emb : Fin (k' + 1) → Fin (k + 1) := fun j => i₀.succAbove (Fin.cast hkk j)
      let a' : Fin (k' + 1) → ℕ := fun j => a (emb j)
      have ha' : ∀ j, 0 < a' j := fun j => ha (emb j)
      have hemb_inj : Function.Injective emb :=
        (Fin.succAbove_right_injective).comp (Fin.castOrderIso hkk).injective
      have heq : dCluster b hb = dCluster a' ha' :=
        (dCluster_eq_iff_cfreq b hb a' ha').2 fun c => by
        rw [hcf c]
        by_cases hc0 : c = 0
        · subst hc0; simp [decFreq, cfreq_zero_of_pos ha']
        · have hmap : (Finset.univ.filter fun j => a' j = c).image emb =
              (Finset.univ.filter fun i => a i = c).erase i₀ := by
            ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase, a']
            exact ⟨fun ⟨j, hj, he⟩ => ⟨he ▸ Fin.succAbove_ne i₀ _, he ▸ hj⟩,
              fun ⟨hne, hi⟩ => let ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
                ⟨Fin.cast hkk.symm j, by simpa [emb, hj] using hi, by simp [emb, hj]⟩⟩
          have hcf' : cfreq a' c = ((Finset.univ.filter fun i => a i = c).erase i₀).card := by
            rw [← hmap, Finset.card_image_of_injective _ hemb_inj]; rfl
          rw [hcf', decFreq, if_neg hc0, hai]
          by_cases hc1 : 1 = c
          · subst hc1; simp only [↓reduceIte, show ¬ (1 = 1 + 1) by omega, add_zero]
            exact (Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hai⟩)).symm
          · simp only [if_neg hc1, show ¬ (1 = c + 1) by omega, ↓reduceIte, add_zero]
            rw [Finset.erase_eq_of_notMem (by simp [hai, hc1])]; rfl
      rw [heq, vertexCount_dCluster]
      refine ⟨(subLE_dCluster_iff a' ha' a ha).2 ⟨emb, hemb_inj, fun _ => le_rfl⟩, ?_⟩
      have h1 : ∑ j : Fin (k' + 1), a' j = ∑ j : Fin k, a (i₀.succAbove j) :=
        Fintype.sum_equiv (Fin.castOrderIso hkk).toEquiv _ _ fun _ => rfl
      have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)
      have h3 : ∑ j : Fin k, a (i₀.succAbove j) = ∑ i ∈ Finset.univ.erase i₀, a i := by
          rw [← Finset.sum_image (f := a) (g := i₀.succAbove)
            (fun x _ y _ e => Fin.succAbove_right_injective e)]
          congr 1; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_erase, ne_eq]
          simp only [and_true]
          exact ⟨fun ⟨j, e⟩ => e ▸ Fin.succAbove_ne i₀ j, Fin.exists_succAbove_eq⟩
      omega
    · let a' : Fin (k + 1) → ℕ := Function.update a i₀ (a i₀ - 1)
      have ha' : ∀ i, 0 < a' i := fun i => by
        by_cases h : i = i₀
        · subst h; simp only [a', Function.update_self]; have := ha i; omega
        · simp only [a', Function.update_of_ne h]; exact ha i
      have heq : dCluster b hb = dCluster a' ha' :=
        (dCluster_eq_iff_cfreq b hb a' ha').2 fun c => by
        rw [hcf c]
        by_cases hc0 : c = 0
        · subst hc0; simp [decFreq, cfreq_zero_of_pos ha']
        · rw [decFreq, if_neg hc0]
          have her : (Finset.univ.filter fun i => a' i = c).erase i₀ =
              (Finset.univ.filter fun i => a i = c).erase i₀ := by
            ext i; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, a']
            exact and_congr_right fun h => by rw [Function.update_of_ne h]
          by_cases h1 : a i₀ = c
          · have hnot : i₀ ∉ Finset.univ.filter fun i => a' i = c := by
              simp [a', h1]; omega
            have hmem : i₀ ∈ Finset.univ.filter fun i => a i = c := by simp [h1]
            unfold cfreq
            rw [← Finset.erase_eq_of_notMem hnot, her, Finset.card_erase_of_mem hmem]
            simp [h1]
          · by_cases h2 : a i₀ = c + 1
            · have hmem' : i₀ ∈ Finset.univ.filter fun i => a' i = c := by simp [a', h2]
              have hnot : i₀ ∉ Finset.univ.filter fun i => a i = c := by simp [h1]
              have := Finset.card_erase_add_one hmem'
              rw [her, Finset.erase_eq_of_notMem hnot] at this
              unfold cfreq; rw [if_neg h1, if_pos h2, ← this]
            · have hnot' : i₀ ∉ Finset.univ.filter fun i => a' i = c := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, a', Function.update_self]
                omega
              have hnot : i₀ ∉ Finset.univ.filter fun i => a i = c := by simp [h1]
              simp only [if_neg h1, if_neg h2, add_zero]
              unfold cfreq
              rw [← Finset.erase_eq_of_notMem hnot', her, Finset.erase_eq_of_notMem hnot]
      rw [heq, vertexCount_dCluster]
      refine ⟨(subLE_dCluster_iff a' ha' a ha).2 ⟨id, Function.injective_id, fun i => by
        by_cases h : i = i₀
        · subst h; simp only [a', id, Function.update_self]; omega
        · simp [a', Function.update_of_ne h]⟩, ?_⟩
      have h1 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase Finset.univ a' (Finset.mem_univ i₀)
      have her : ∑ i ∈ Finset.univ.erase i₀, a' i = ∑ i ∈ Finset.univ.erase i₀, a i :=
        Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ a
      have h20 : a' i₀ = a i₀ - 1 := Function.update_self i₀ _ a
      rw [her, h20] at h2; have := ha i₀; omega

private lemma cfreq_eq_of_decFreq_eq {k l : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin (l + 1) → ℕ) (hb : ∀ j, 0 < b j)
    (hsum : ∑ i, a i = ∑ j, b j) (hN : 3 ≤ ∑ i, a i)
    (hab : ∀ i, ∃ j, ∀ c, decFreq a i c = decFreq b j c)
    (hba : ∀ j, ∃ i, ∀ c, decFreq b j c = decFreq a i c) :
    ∀ c, cfreq a c = cfreq b c := by
  let M := ∑ i, a i + 2
  have hcard_dec : ∀ {n} (u : Fin (n + 1) → ℕ) (hu : ∀ i, 0 < u i)
      (hM : ∀ i, u i < M) (i : Fin (n + 1)),
      ∑ c ∈ Finset.range M, decFreq u i c = if u i = 1 then n else n + 1 := by
    intro n u hu hM i
    have htot := cfreq_sum_card u hM
    have hpos_i : 1 ≤ cfreq u (u i) :=
      Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩
    have h1 : ∑ c ∈ Finset.range M, decFreq u i c =
        (∑ c ∈ Finset.range M, if c = 0 then 0 else
          if u i = c then cfreq u c - 1 else cfreq u c) +
        (∑ c ∈ Finset.range M, if c ≠ 0 ∧ u i = c + 1 then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c = 0 <;> simp [decFreq, hc]
    have hs1 : (∑ c ∈ Finset.range M, if c = 0 then 0 else
        if u i = c then cfreq u c - 1 else cfreq u c) = n := by
      have hsub := Finset.add_sum_erase (Finset.range M) (cfreq u) (Finset.mem_range.2 (hM i))
      have hsub' := Finset.add_sum_erase (Finset.range M)
        (fun c => if c = 0 then 0 else if u i = c then cfreq u c - 1 else cfreq u c)
        (Finset.mem_range.2 (hM i))
      have her : ∑ c ∈ (Finset.range M).erase (u i),
          (if c = 0 then 0 else if u i = c then cfreq u c - 1 else cfreq u c) =
          ∑ c ∈ (Finset.range M).erase (u i), cfreq u c :=
        Finset.sum_congr rfl fun c hc => by
          have hne : u i ≠ c := (Finset.ne_of_mem_erase hc).symm
          by_cases hc0 : c = 0
          · subst hc0; simp [cfreq_zero_of_pos hu]
          · simp [hc0, hne]
      have hui0 : u i ≠ 0 := by have := hu i; omega
      simp only [if_neg hui0, ↓reduceIte] at hsub'
      omega
    have hs2 : (∑ c ∈ Finset.range M, if c ≠ 0 ∧ u i = c + 1 then 1 else 0) =
        if u i = 1 then 0 else 1 := by
      by_cases hui1 : u i = 1
      · rw [if_pos hui1]; apply Finset.sum_eq_zero; intro c _; simp; omega
      · rw [if_neg hui1]
        have hmem : u i - 1 ∈ Finset.range M := Finset.mem_range.2 (by have := hM i; omega)
        rw [Finset.sum_eq_single (u i - 1)]
        · exact if_pos ⟨by have := hu i; omega, by have := hu i; omega⟩
        · intro c _ hne; simp only [ite_eq_right_iff, and_imp]; intro _ e; omega
        · intro h; exact (h hmem).elim
    rw [h1, hs1, hs2]; split_ifs <;> omega
  have haM : ∀ i, a i < M := fun i => by
    have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
  have hbM : ∀ j, b j < M := fun j => by
    have := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j); omega
  -- Helper: all-ones characterization.
  have allOnes : ∀ {k' l'} (u : Fin (k' + 1) → ℕ) (hu : ∀ i, 0 < u i)
      (v : Fin (l' + 1) → ℕ) (hv : ∀ j, 0 < v j),
      (∀ i, u i = 1) → (∀ j, ∃ i, ∀ c, decFreq v j c = decFreq u i c) →
      3 ≤ ∑ j, v j → ∀ j, v j = 1 := by
    intro k' l' u hu v hv hu1 hvu hN' j
    by_contra hne
    have hge2 : 2 ≤ v j := by have := hv j; omega
    by_cases hge3 : 3 ≤ v j
    · rcases hvu j with ⟨i, hi⟩
      have hpos : 0 < decFreq v j (v j - 1) := by
        rw [decFreq, if_neg (by omega)]; split_ifs <;> omega
      rw [hi (v j - 1), decFreq, if_neg (by omega)] at hpos
      have hno : cfreq u (v j - 1) = 0 := by
        by_contra h
        rcases (cfreq_pos_iff u _).1 (Nat.pos_of_ne_zero h) with ⟨i', hi'⟩
        have := hu1 i'; omega
      have := hu1 i; simp only [hno] at hpos; split_ifs at hpos <;> omega
    · have hvj2 : v j = 2 := by omega
      have hex_other : ∃ j', j' ≠ j := by
        by_contra hall
        have hsub : l' = 0 := by
          by_contra hl
          have h01 : (0 : Fin (l' + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
          by_cases hj0 : j = 0
          · exact hall ⟨⟨1, by omega⟩, fun e => h01 (hj0.symm.trans e.symm)⟩
          · exact hall ⟨0, Ne.symm hj0⟩
        subst hsub
        have hsum1 : ∑ x : Fin 1, v x = 2 := by
          have h0 : j = 0 := Subsingleton.elim (α := Fin 1) j 0
          change v 0 = 2; rwa [← h0]
        exact absurd (hsum1 ▸ hN') (by omega)
      rcases hex_other with ⟨j', hj'⟩
      rcases hvu j' with ⟨i, hi⟩
      have hpos : 0 < decFreq v j' 2 := by
        rw [decFreq, if_neg (by omega)]
        by_cases h2 : v j' = 2
        · have hge : 2 ≤ cfreq v 2 := by
            have hsub : ({j, j'} : Finset (Fin (l' + 1))) ⊆
                Finset.univ.filter fun x => v x = 2 := fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp [hvj2, h2]
            have := Finset.card_le_card hsub
            rw [Finset.card_pair hj'.symm] at this; exact this
          simp only [if_pos h2]; omega
        · have hge : 1 ≤ cfreq v 2 :=
            Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hvj2⟩⟩
          simp only [if_neg h2]; omega
      rw [hi 2, decFreq, if_neg (by omega)] at hpos
      have hno : cfreq u 2 = 0 := by
        by_contra h
        rcases (cfreq_pos_iff u 2).1 (Nat.pos_of_ne_zero h) with ⟨i', hi'⟩
        have := hu1 i'; omega
      have := hu1 i; simp only [hno] at hpos; split_ifs at hpos <;> omega
  by_cases ha1 : ∀ i, a i = 1
  · have hb1 : ∀ j, b j = 1 := allOnes a ha b hb ha1 hba (hsum ▸ hN)
    have hsum_a : ∑ i : Fin (k + 1), a i = k + 1 := by simp [ha1]
    have hsum_b : ∑ j : Fin (l + 1), b j = l + 1 := by simp [hb1]
    have hkl : k = l := by omega
    subst hkl
    intro c; simp [cfreq, ha1, hb1]
  · obtain ⟨i₂, hi₂⟩ : ∃ i, 2 ≤ a i := by
      by_contra h; exact ha1 fun i => by have := ha i; have : ¬ 2 ≤ a i := fun g => h ⟨i, g⟩; omega
    have hnb1 : ¬ ∀ j, b j = 1 := fun hb1 =>
      hi₂.not_gt (by rw [allOnes b hb a ha hb1 hab hN i₂]; omega)
    obtain ⟨j₂, hj₂⟩ : ∃ j, 2 ≤ b j := by
      by_contra h; exact hnb1 fun j => by have := hb j; have : ¬ 2 ≤ b j := fun g => h ⟨j, g⟩; omega
    have hkl : k = l := by
      have hle1 : k + 1 ≤ l + 1 := by
        rcases hab i₂ with ⟨j, hj⟩
        have hs : ∑ c ∈ Finset.range M, decFreq a i₂ c = ∑ c ∈ Finset.range M, decFreq b j c :=
          Finset.sum_congr rfl fun c _ => hj c
        rw [hcard_dec a ha haM i₂, hcard_dec b hb hbM j, if_neg (by omega)] at hs
        split_ifs at hs <;> omega
      have hle2 : l + 1 ≤ k + 1 := by
        rcases hba j₂ with ⟨i, hi⟩
        have hs : ∑ c ∈ Finset.range M, decFreq b j₂ c = ∑ c ∈ Finset.range M, decFreq a i c :=
          Finset.sum_congr rfl fun c _ => hi c
        rw [hcard_dec b hb hbM j₂, hcard_dec a ha haM i, if_neg (by omega)] at hs
        split_ifs at hs <;> omega
      omega
    subst hkl
    -- Subcase A: some `a i₁ = 1`.
    by_cases hex1 : ∃ i, a i = 1
    · rcases hex1 with ⟨i₁, hi₁⟩
      rcases hab i₁ with ⟨j₁, hj₁⟩
      have hbj1 : b j₁ = 1 := by
        have hs : ∑ c ∈ Finset.range M, decFreq a i₁ c = ∑ c ∈ Finset.range M, decFreq b j₁ c :=
          Finset.sum_congr rfl fun c _ => hj₁ c
        rw [hcard_dec a ha haM i₁, hcard_dec b hb hbM j₁, if_pos hi₁] at hs
        split_ifs at hs with h
        · exact h
        · omega
      intro c
      by_cases hc0 : c = 0
      · subst hc0; rw [cfreq_zero_of_pos ha, cfreq_zero_of_pos hb]
      · have he := hj₁ c
        rw [decFreq, decFreq, if_neg hc0, if_neg hc0, hi₁, hbj1] at he
        by_cases hc1 : 1 = c
        · subst hc1
          have hpa : 1 ≤ cfreq a 1 := (cfreq_pos_iff a 1).2 ⟨i₁, hi₁⟩
          have hpb : 1 ≤ cfreq b 1 := (cfreq_pos_iff b 1).2 ⟨j₁, hbj1⟩
          simp only [↓reduceIte, show ¬ (1 = 1 + 1) by omega, add_zero] at he; omega
        · simp only [if_neg hc1, show ¬ (1 = c + 1) by omega, ↓reduceIte, add_zero] at he
          exact he
    · -- Subcase B: all parts of `a` (and hence of `b`) are at least `2`.
      have hage2 : ∀ i, 2 ≤ a i := fun i => by
        have := ha i; have : a i ≠ 1 := fun h => hex1 ⟨i, h⟩; omega
      have hbge2 : ∀ j, 2 ≤ b j := fun j => by
        have := hb j
        by_contra hlt
        have hbj1 : b j = 1 := by omega
        rcases hba j with ⟨i, hi⟩
        have hs : ∑ c ∈ Finset.range M, decFreq b j c = ∑ c ∈ Finset.range M, decFreq a i c :=
          Finset.sum_congr rfl fun c _ => hi c
        rw [hcard_dec b hb hbM j, hcard_dec a ha haM i, if_pos hbj1,
            if_neg (by have := hage2 i; omega)] at hs
        omega
      -- Let `m` be the minimum value of `a`; every `b j ≥ m`.
      let vals := Finset.univ.image a
      let m := vals.min' ⟨a 0, Finset.mem_image_of_mem a (Finset.mem_univ 0)⟩
      have hm_mem : m ∈ vals := Finset.min'_mem vals _
      rcases Finset.mem_image.1 hm_mem with ⟨im, _, him⟩
      have hm_le_a : ∀ i, m ≤ a i := fun i =>
        Finset.min'_le vals (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))
      have hm_ge2 : 2 ≤ m := him ▸ hage2 im
      have hm_le_b : ∀ j, m ≤ b j := fun j => by
        by_contra hlt
        rcases hba j with ⟨i, hi⟩
        have hpos : 0 < decFreq b j (b j - 1) := by
          have := hbge2 j
          rw [decFreq, if_neg (by omega)]; split_ifs <;> omega
        rw [hi (b j - 1), decFreq, if_neg (by have := hbge2 j; omega)] at hpos
        have hcf0 : cfreq a (b j - 1) = 0 := by
          by_contra h
          rcases (cfreq_pos_iff a _).1 (Nat.pos_of_ne_zero h) with ⟨i', hi'⟩
          have := hm_le_a i'; omega
        have := hm_le_a i
        simp only [hcf0] at hpos; split_ifs at hpos <;> omega
      rcases hab im with ⟨jm, hjm⟩
      have hbjm : b jm = m := by
        have he := hjm (m - 1)
        rw [decFreq, decFreq, if_neg (by omega), if_neg (by omega), him] at he
        have hcfa : cfreq a (m - 1) = 0 := by
          by_contra h
          rcases (cfreq_pos_iff a _).1 (Nat.pos_of_ne_zero h) with ⟨i', hi'⟩
          have := hm_le_a i'; omega
        have hcfb : cfreq b (m - 1) = 0 := by
          by_contra h
          rcases (cfreq_pos_iff b _).1 (Nat.pos_of_ne_zero h) with ⟨j', hj'⟩
          have := hm_le_b j'; omega
        have hne1 : m ≠ m - 1 := by omega
        have heq1 : m = m - 1 + 1 := by omega
        rw [hcfa, hcfb] at he
        split_ifs at he <;> omega
      intro c
      by_cases hlt : c < m
      · have hcfa : cfreq a c = 0 := by
          by_contra h
          rcases (cfreq_pos_iff a c).1 (Nat.pos_of_ne_zero h) with ⟨i', hi'⟩
          have := hm_le_a i'; omega
        have hcfb : cfreq b c = 0 := by
          by_contra h
          rcases (cfreq_pos_iff b c).1 (Nat.pos_of_ne_zero h) with ⟨j', hj'⟩
          have := hm_le_b j'; omega
        rw [hcfa, hcfb]
      · have he := hjm c
        have hc0 : c ≠ 0 := by omega
        rw [decFreq, decFreq, if_neg hc0, if_neg hc0, him, hbjm] at he
        by_cases hcm : m = c
        · subst hcm
          have hpa : 1 ≤ cfreq a m := (cfreq_pos_iff a m).2 ⟨im, him⟩
          have hpb : 1 ≤ cfreq b m := (cfreq_pos_iff b m).2 ⟨jm, hbjm⟩
          split_ifs at he <;> omega
        · split_ifs at he <;> omega

private lemma fix_dCluster {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) :
    ∀ {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i), φ (dCluster a ha) = dCluster a ha := by
  suffices ∀ N : ℕ, ∀ {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i),
      ∑ i, a i = N → φ (dCluster a ha) = dCluster a ha from
    fun {k} a ha => this (∑ i, a i) a ha rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro k a ha hN
    have hpos : 1 ≤ N := by
      rw [← hN]
      exact le_trans (ha (0 : Fin (k + 1)))
        (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
    by_cases hN1 : N = 1
    · have heq : dCluster a ha = dLoop false := by
        rcases eq_dLoop_of_vertexCount_one ((vertexCount_dCluster a ha).trans (hN.trans hN1)) with
          h | h
        · exact h
        · exfalso; exact (isCluster_dCluster a ha).1.1 (h ▸ subLE_refl _)
      rw [heq, hφ.1 false]
    · by_cases hN2 : N = 2
      · have hhom : IsHom false (dCluster a ha) := (isCluster_dCluster a ha).1.1
        rcases eq_dHom2_of_isHom_two ((vertexCount_dCluster a ha).trans (hN.trans hN2)) hhom with
          h | h | h <;> rw [h, hφ.2.1 false _]
      · have hN3 : 3 ≤ N := by omega
        have hcl' : IsCluster (φ (dCluster a ha)) :=
          (aut_isCluster_iff hφ _).2 (isCluster_dCluster a ha)
        rcases exists_dCluster_of_isCluster hcl' with ⟨l, b, hb, hbeq⟩
        have hsum_b : ∑ j, b j = N := by
          rw [← vertexCount_dCluster b hb, ← hbeq, aut_vertexCount, vertexCount_dCluster, hN]
        rw [hbeq]
        suffices hcf : ∀ c, cfreq a c = cfreq b c from
          (dCluster_eq_iff_cfreq b hb a ha).2 fun c => (hcf c).symm
        refine cfreq_eq_of_decFreq_eq a ha b hb (hN.trans hsum_b.symm) (hN.symm ▸ hN3) ?_ ?_
        · intro i
          have hex : ∃ (k' : ℕ) (u : Fin (k' + 1) → ℕ) (hu : ∀ r, 0 < u r),
              (SubLE (dCluster u hu) (dCluster a ha) ∧
                vertexCount (dCluster u hu) + 1 = ∑ r, a r) ∧
              ∀ c, cfreq u c = decFreq a i c := by
            by_cases hai : a i = 1
            · have hkpos : 0 < k := by
                by_contra hk0
                have hk : k = 0 := by omega
                subst hk
                have hsum1 : ∑ r : Fin 1, a r = 1 := by
                  have h0 : i = 0 := Subsingleton.elim (α := Fin 1) i 0
                  change a 0 = 1; rwa [← h0]
                rw [hsum1] at hN; omega
              let u : Fin (k - 1 + 1) → ℕ :=
                fun r => a (i.succAbove (Fin.cast (Nat.sub_add_cancel hkpos) r))
              have hu : ∀ r, 0 < u r := fun r => ha _
              have hcf : ∀ c, cfreq u c = decFreq a i c := by
                intro c
                by_cases hc0 : c = 0
                · subst hc0; simp [decFreq, cfreq_zero_of_pos hu]
                · let emb : Fin (k - 1 + 1) → Fin (k + 1) :=
                    fun r => i.succAbove (Fin.cast (Nat.sub_add_cancel hkpos) r)
                  have hinj : Function.Injective emb :=
                    Fin.succAbove_right_injective.comp
                      (Fin.castOrderIso (Nat.sub_add_cancel hkpos)).injective
                  have hmap : (Finset.univ.filter fun r => u r = c).image emb =
                      (Finset.univ.filter fun r => a r = c).erase i := by
                    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                      true_and, Finset.mem_erase, u, emb]
                    exact ⟨fun ⟨r, hr, he⟩ => ⟨he ▸ Fin.succAbove_ne i _, he ▸ hr⟩,
                      fun ⟨hne, hx⟩ => let ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
                        ⟨Fin.cast (Nat.sub_add_cancel hkpos).symm r, by simpa [hr] using hx,
                         by simp [hr]⟩⟩
                  have hcfu : cfreq u c = ((Finset.univ.filter fun r => a r = c).erase i).card := by
                    rw [← hmap, Finset.card_image_of_injective _ hinj]; rfl
                  rw [hcfu, decFreq, if_neg hc0, hai]
                  by_cases hc1 : 1 = c
                  · subst hc1; simp only [↓reduceIte, show ¬ (1 = 1 + 1) by omega, add_zero]
                    exact Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ i, hai⟩)
                  · simp only [if_neg hc1, show ¬ (1 = c + 1) by omega, ↓reduceIte, add_zero]
                    rw [Finset.erase_eq_of_notMem (by simp [hai, hc1])]; rfl
              exact ⟨k - 1, u, hu, (lowerCover_dCluster_iff a ha (by omega) _).2
                ⟨k - 1, u, hu, rfl, i, hcf⟩, hcf⟩
            · let u : Fin (k + 1) → ℕ := Function.update a i (a i - 1)
              have hu : ∀ r, 0 < u r := fun r => by
                by_cases h : r = i
                · subst h; have := ha r; simp only [u, Function.update_self]; omega
                · simp only [u, Function.update_of_ne h]; exact ha r
              have hcf : ∀ c, cfreq u c = decFreq a i c := by
                intro c
                by_cases hc0 : c = 0
                · subst hc0; simp [decFreq, cfreq_zero_of_pos hu]
                · rw [decFreq, if_neg hc0]
                  have her : (Finset.univ.filter fun r => u r = c).erase i =
                      (Finset.univ.filter fun r => a r = c).erase i := by
                    ext r; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
                      true_and, u]
                    exact and_congr_right fun h => by rw [Function.update_of_ne h]
                  by_cases h1 : a i = c
                  · have hnot : i ∉ Finset.univ.filter fun r => u r = c := by simp [u, h1]; omega
                    have hmem : i ∈ Finset.univ.filter fun r => a r = c := by simp [h1]
                    unfold cfreq
                    rw [← Finset.erase_eq_of_notMem hnot, her, Finset.card_erase_of_mem hmem]
                    simp [h1]
                  · by_cases h2 : a i = c + 1
                    · have hmem' : i ∈ Finset.univ.filter fun r => u r = c := by simp [u, h2]
                      have hnot : i ∉ Finset.univ.filter fun r => a r = c := by simp [h1]
                      have := Finset.card_erase_add_one hmem'
                      rw [her, Finset.erase_eq_of_notMem hnot] at this
                      unfold cfreq; rw [if_neg h1, if_pos h2, ← this]
                    · have hnot' : i ∉ Finset.univ.filter fun r => u r = c := by
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and, u,
                          Function.update_self]; omega
                      have hnot : i ∉ Finset.univ.filter fun r => a r = c := by simp [h1]
                      simp only [if_neg h1, if_neg h2, add_zero]; unfold cfreq
                      rw [← Finset.erase_eq_of_notMem hnot', her, Finset.erase_eq_of_notMem hnot]
              exact ⟨k, u, hu, (lowerCover_dCluster_iff a ha (by omega) _).2
                ⟨k, u, hu, rfl, i, hcf⟩, hcf⟩
          rcases hex with ⟨k', u, hu, ⟨hle, hcu⟩, hcfu⟩
          have hfixu : φ (dCluster u hu) = dCluster u hu :=
            ih (N - 1) (by omega) u hu (by rw [← vertexCount_dCluster u hu]; omega)
          have hleb : SubLE (dCluster u hu) (dCluster b hb) := by
            rw [← hbeq, ← hfixu]; exact φ.map_rel_iff.2 hle
          rcases (lowerCover_dCluster_iff b hb (by omega) (dCluster u hu)).1
            ⟨hleb, by omega⟩ with ⟨l', v, hv, hveq, j, hcfv⟩
          refine ⟨j, fun c => ?_⟩
          rw [← hcfu c, (dCluster_eq_iff_cfreq u hu v hv).1 hveq c, hcfv c]
        · intro j
          have hex : ∃ (l' : ℕ) (v : Fin (l' + 1) → ℕ) (hv : ∀ r, 0 < v r),
              ∀ c, cfreq v c = decFreq b j c := by
            by_cases hbj : b j = 1
            · have hlpos : 0 < l := by
                by_contra hl0
                have hl : l = 0 := by omega
                subst hl
                have hsum1 : ∑ r : Fin 1, b r = 1 := by
                  have h0 : j = 0 := Subsingleton.elim (α := Fin 1) j 0
                  change b 0 = 1; rwa [← h0]
                rw [hsum1] at hsum_b; omega
              let emb : Fin (l - 1 + 1) → Fin (l + 1) :=
                fun r => j.succAbove (Fin.cast (Nat.sub_add_cancel hlpos) r)
              let v : Fin (l - 1 + 1) → ℕ := fun r => b (emb r)
              have hv : ∀ r, 0 < v r := fun r => hb _
              have hinj : Function.Injective emb :=
                Fin.succAbove_right_injective.comp
                  (Fin.castOrderIso (Nat.sub_add_cancel hlpos)).injective
              refine ⟨l - 1, v, hv, fun c => ?_⟩
              by_cases hc0 : c = 0
              · subst hc0; simp [decFreq, cfreq_zero_of_pos hv]
              · have hmap : (Finset.univ.filter fun r => v r = c).image emb =
                    (Finset.univ.filter fun r => b r = c).erase j := by
                  ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                    true_and, Finset.mem_erase, v, emb]
                  exact ⟨fun ⟨r, hr, he⟩ => ⟨he ▸ Fin.succAbove_ne j _, he ▸ hr⟩,
                    fun ⟨hne, hx⟩ => let ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
                      ⟨Fin.cast (Nat.sub_add_cancel hlpos).symm r, by simpa [hr] using hx,
                       by simp [hr]⟩⟩
                have hcfv : cfreq v c = ((Finset.univ.filter fun r => b r = c).erase j).card := by
                  rw [← hmap, Finset.card_image_of_injective _ hinj]; rfl
                rw [hcfv, decFreq, if_neg hc0, hbj]
                by_cases hc1 : 1 = c
                · subst hc1; simp only [↓reduceIte, show ¬ (1 = 1 + 1) by omega, add_zero]
                  exact Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ j, hbj⟩)
                · simp only [if_neg hc1, show ¬ (1 = c + 1) by omega, ↓reduceIte, add_zero]
                  rw [Finset.erase_eq_of_notMem (by simp [hbj, hc1])]; rfl
            · let v : Fin (l + 1) → ℕ := Function.update b j (b j - 1)
              have hv : ∀ r, 0 < v r := fun r => by
                by_cases h : r = j
                · subst h; have := hb r; simp only [v, Function.update_self]; omega
                · simp only [v, Function.update_of_ne h]; exact hb r
              refine ⟨l, v, hv, fun c => ?_⟩
              by_cases hc0 : c = 0
              · subst hc0; simp [decFreq, cfreq_zero_of_pos hv]
              · rw [decFreq, if_neg hc0]
                have her : (Finset.univ.filter fun r => v r = c).erase j =
                    (Finset.univ.filter fun r => b r = c).erase j := by
                  ext r; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
                    true_and, v]
                  exact and_congr_right fun h => by rw [Function.update_of_ne h]
                by_cases h1 : b j = c
                · have hnot : j ∉ Finset.univ.filter fun r => v r = c := by simp [v, h1]; omega
                  have hmem : j ∈ Finset.univ.filter fun r => b r = c := by simp [h1]
                  unfold cfreq
                  rw [← Finset.erase_eq_of_notMem hnot, her, Finset.card_erase_of_mem hmem]
                  simp [h1]
                · by_cases h2 : b j = c + 1
                  · have hmem' : j ∈ Finset.univ.filter fun r => v r = c := by simp [v, h2]
                    have hnot : j ∉ Finset.univ.filter fun r => b r = c := by simp [h1]
                    have := Finset.card_erase_add_one hmem'
                    rw [her, Finset.erase_eq_of_notMem hnot] at this
                    unfold cfreq; rw [if_neg h1, if_pos h2, ← this]
                  · have hnot' : j ∉ Finset.univ.filter fun r => v r = c := by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, v,
                        Function.update_self]; omega
                    have hnot : j ∉ Finset.univ.filter fun r => b r = c := by simp [h1]
                    simp only [if_neg h1, if_neg h2, add_zero]; unfold cfreq
                    rw [← Finset.erase_eq_of_notMem hnot', her, Finset.erase_eq_of_notMem hnot]
          rcases hex with ⟨l', v, hv, hcfv⟩
          rcases (lowerCover_dCluster_iff b hb (by omega) (dCluster v hv)).2
            ⟨l', v, hv, rfl, j, hcfv⟩ with ⟨hleb, hcv⟩
          have hfixv : φ (dCluster v hv) = dCluster v hv :=
            ih (N - 1) (by omega) v hv (by rw [← vertexCount_dCluster v hv]; omega)
          have hlea : SubLE (dCluster v hv) (dCluster a ha) := by
            apply φ.map_rel_iff.1; rw [hfixv, hbeq]; exact hleb
          rcases (lowerCover_dCluster_iff a ha (by omega) (dCluster v hv)).1
            ⟨hlea, by omega⟩ with ⟨k', u, hu, hueq, i, hcfu⟩
          refine ⟨i, fun c => ?_⟩
          rw [← hcfv c, (dCluster_eq_iff_cfreq v hv u hu).1 hueq c, hcfu c]

/-! #### 3.4 Pointed cliques -/

private def pairNat (a₀ a₁ : ℕ) : Fin 2 → ℕ
  | ⟨0, _⟩ => a₀
  | ⟨1, _⟩ => a₁

private lemma pairNat_pos {a₀ a₁ : ℕ} (h0 : 0 < a₀) (h1 : 0 < a₁) :
    ∀ i : Fin 2, 0 < pairNat a₀ a₁ i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private abbrev mPointed (m : ℕ) (b : Bool) (t : Fin 4) : Model :=
  ⟨Option (Fin m), inferInstance, ⟨none⟩, fun u v =>
    match u, v with
    | some i, some j => i ≠ j
    | none, none => b = true
    | some _, none => fstBit t = true
    | none, some _ => sndBit t = true⟩

private noncomputable def dPointed (m : ℕ) (b : Bool) (t : Fin 4) : D :=
  (mPointed m b t).toD

private lemma vertexCount_dPointed (m : ℕ) (b : Bool) (t : Fin 4) :
    vertexCount (dPointed m b t) = m + 1 := by
  simp [dPointed, vertexCount_toD, Model.card]

private lemma loopBit_mPointed_some (m : ℕ) (b : Bool) (t : Fin 4) (i : Fin m) :
    loopBit (mPointed m b t) (some i) = false :=
  (loopBit_eq_iff (mPointed m b t) (some i) false).2 (by simp)

private lemma loopBit_mPointed_none (m : ℕ) (b : Bool) (t : Fin 4) :
    loopBit (mPointed m b t) none = b :=
  (loopBit_eq_iff (mPointed m b t) none b).2 Iff.rfl

private lemma pairType_mPointed_some_some (m : ℕ) (b : Bool) (t : Fin 4) {i j : Fin m}
    (h : i ≠ j) : pairType (mPointed m b t) (some i) (some j) = 3 :=
  (pairType_eq_three_iff (mPointed m b t) (some i) (some j)).2 ⟨h, h.symm⟩

private lemma pairType_mPointed_some_none (m : ℕ) (b : Bool) (t : Fin 4) (i : Fin m) :
    pairType (mPointed m b t) (some i) none = t :=
  (pairType_eq_iff (mPointed m b t) (some i) none t).2 ⟨Iff.rfl, Iff.rfl⟩

private lemma subLE_dPointed_iff (m : ℕ) (b : Bool) (t : Fin 4) (M : Model) :
    SubLE (dPointed m b t) M.toD ↔ ∃ (f : Fin m → M.V) (v : M.V),
      Function.Injective f ∧ (∀ i, f i ≠ v) ∧
      (∀ i, loopBit M (f i) = false) ∧ (∀ i j, i ≠ j → pairType M (f i) (f j) = 3) ∧
      loopBit M v = b ∧ ∀ i, pairType M (f i) v = t := by
  rw [dPointed, model_subLE_iff, modelEmbed_iff_loop_pair]
  constructor
  · rintro ⟨g, hg, hl, hp⟩
    refine ⟨fun i => g (some i), g none, fun i j h => Option.some.inj (hg h),
      fun i h => by { cases hg h },
      fun i => (hl (some i)).symm.trans (loopBit_mPointed_some m b t i),
      fun i j h => (hp (some i) (some j) (by simp [h])).symm.trans
        (pairType_mPointed_some_some m b t h),
      (hl none).symm.trans (loopBit_mPointed_none m b t),
      fun i => (hp (some i) none (by simp)).symm.trans (pairType_mPointed_some_none m b t i)⟩
  · rintro ⟨f, v, hf, hfv, hlf, hpf, hlv, hpv⟩
    refine ⟨Option.elim' v f, ?_, ?_, ?_⟩
    · intro x y h
      cases x <;> cases y
      · rfl
      · exact (hfv _ h.symm).elim
      · exact (hfv _ h).elim
      · exact congr_arg some (hf h)
    · rintro (_ | i)
      · exact (loopBit_mPointed_none m b t).trans hlv.symm
      · exact (loopBit_mPointed_some m b t i).trans (hlf i).symm
    · rintro (_ | i) (_ | j) h
      · exact (h rfl).elim
      · exact (pairType_symm (mPointed m b t) (some j) none).trans
          ((congr_arg swapBC ((pairType_mPointed_some_none m b t j).trans (hpv j).symm)).trans
            (pairType_symm M (f j) v).symm)
      · exact (pairType_mPointed_some_none m b t i).trans (hpv i).symm
      · have hij : i ≠ j := fun e => h (congr_arg some e)
        exact (pairType_mPointed_some_some m b t hij).trans (hpf i j hij).symm

private lemma omit_of_card_succ {V : Type*} [Fintype V] {m : ℕ} (hc : Fintype.card V = m + 1)
    {f : Fin m → V} (hf : Function.Injective f) :
    ∃ v : V, (∀ i, f i ≠ v) ∧ ∀ w : V, w ≠ v → ∃ i, f i = w := by
  let e : V ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hc
  rcases fin_succ_omit (e.injective.comp hf) with ⟨k, hk, hmem⟩
  refine ⟨e.symm k, fun i h => hk i (by simpa using congr_arg e h), fun w hw => ?_⟩
  rcases hmem (e w) (fun h => hw (by simpa using congr_arg e.symm h)) with ⟨i, hi⟩
  exact ⟨i, e.injective hi⟩

private lemma fix_dPointed_true {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) {m : ℕ} (hm : 0 < m)
    (t : Fin 4) : φ (dPointed m true t) = dPointed m true t := by
  have char : ∀ x : D, x = dPointed m true t ↔
      vertexCount x = m + 1 ∧ SubLE (dClique m) x ∧ SubLE (dLoop true) x ∧
      (∀ s : Fin 4, ¬ SubLE (dHom2 true s) x) ∧
      (∀ t' : Fin 4, t' ≠ t → ¬ SubLE (dMix2 t') x) := by
    intro x
    constructor
    · rintro rfl
      refine ⟨vertexCount_dPointed m true t, ?_, ?_, ?_, ?_⟩
      · exact (subLE_dClique_iff hm (mPointed m true t)).2
          ⟨some, Option.some_injective _, loopBit_mPointed_some m true t,
           fun i j h => pairType_mPointed_some_some m true t h⟩
      · exact (subLE_dLoop_iff true (mPointed m true t)).2
          ⟨none, loopBit_mPointed_none m true t⟩
      · rintro s h
        rcases (subLE_dHom2_iff true s (mPointed m true t)).1 h with ⟨u, v, huv, hu, hv, _⟩
        cases u <;> cases v
        · exact huv rfl
        · exact Bool.noConfusion ((loopBit_mPointed_some m true t _).symm.trans hv)
        · exact Bool.noConfusion ((loopBit_mPointed_some m true t _).symm.trans hu)
        · exact Bool.noConfusion ((loopBit_mPointed_some m true t _).symm.trans hu)
      · rintro t' ht' h
        rcases (subLE_dMix2_iff t' (mPointed m true t)).1 h with ⟨u, v, hu, hv, hp⟩
        cases u <;> cases v
        · exact Bool.noConfusion ((loopBit_mPointed_none m true t).symm.trans hu)
        · exact Bool.noConfusion ((loopBit_mPointed_none m true t).symm.trans hu)
        · exact ht' (hp.symm.trans (pairType_mPointed_some_none m true t _))
        · exact Bool.noConfusion ((loopBit_mPointed_some m true t _).symm.trans hv)
    · rintro ⟨hc, hcl, hlt, hnoH, hnoM⟩
      rcases exists_model x with ⟨M, rfl⟩
      let _ : Fintype M.V := M.instFin
      rcases (subLE_dClique_iff hm M).1 hcl with ⟨f, hf, hlf, hpf⟩
      rcases omit_of_card_succ ((vertexCount_toD M).symm.trans hc) hf with ⟨v, hfv, hmem⟩
      have hlv : loopBit M v = true := by
        rcases (subLE_dLoop_iff true M).1 hlt with ⟨w, hw⟩
        by_cases hwv : w = v
        · exact hwv ▸ hw
        · rcases hmem w hwv with ⟨i, rfl⟩
          exact Bool.noConfusion ((hlf i).symm.trans hw)
      have hpv : ∀ i, pairType M (f i) v = t := fun i =>
        Classical.byContradiction fun hne =>
          hnoM _ hne ((subLE_dMix2_iff _ M).2 ⟨f i, v, hlf i, hlv, rfl⟩)
      exact (eq_of_subLE_of_vertexCount_eq
        ((subLE_dPointed_iff m true t M).2 ⟨f, v, hf, hfv, hlf, hpf, hlv, hpv⟩)
        ((vertexCount_dPointed m true t).trans hc.symm)).symm
  rcases (char (dPointed m true t)).1 rfl with ⟨hc, hcl, hlt, hnoH, hnoM⟩
  exact (char (φ (dPointed m true t))).2
    ⟨(aut_vertexCount φ _).trans hc,
     (aut_subLE_of_fix (fix_dClique hφ hm) _).2 hcl,
     (aut_subLE_of_fix (hφ.1 true) _).2 hlt,
     fun s h => hnoH s ((aut_subLE_of_fix (hφ.2.1 true s) _).1 h),
     fun t' ht' h => hnoM t' ht' ((aut_subLE_of_fix (hφ.2.2.1 t') _).1 h)⟩

private lemma fix_dPointed_two_false {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) :
    φ (dPointed 2 false 1) = dPointed 2 false 1 ∧
      φ (dPointed 2 false 2) = dPointed 2 false 2 := by
  -- Use `elemZ 0` (loopless `0 ↔ 3` complement) to transport from `{dStarIn false, dStarOut
  -- false}`!
  have h1_eq : actNHom (elemZ 0) (dStarIn false) = dPointed 2 false 1 := by
    change actNFun (elemZ 0) (mStarIn false).toD = dPointed 2 false 1
    rw [actNFun_toD]
    refine (eq_of_subLE_of_vertexCount_eq ?_
      (by rw [vertexCount_dPointed, vertexCount_toD]; rfl)).symm
    refine (subLE_dPointed_iff 2 false 1 (actNModel (elemZ 0) (mStarIn false))).2
      ⟨(fun i : Fin 2 => if i = 0 then (1 : Fin 3) else (2 : Fin 3)), (0 : Fin 3),
       by { intro i j h
            rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
              first | rfl | cases h },
       by { intro i h; rcases fin2_cases i with rfl | rfl <;> cases h },
       fun i => (loopBit_actN _ _ _).trans (loopBit_mStarIn false _),
       fun i j hij => ?_,
       (loopBit_actN _ _ _).trans (loopBit_mStarIn false 0),
       fun i => ?_⟩
    · have hp0 : ∀ a b : Fin 3, (a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1) →
          pairType (actNModel (elemZ 0) (mStarIn false)) a b = 3 := by
        rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · refine (pairType_actN (elemZ 0) (mStarIn false) (u := (1 : Fin 3)) (v := (2 : Fin 3))
            (fun h => by cases h)).trans ?_
          have h0 : pairType (mStarIn false) 1 2 = 0 :=
            (pairType_eq_zero_iff _ _ _).2 ⟨by simp, by simp⟩
          rw [loopBit_mStarIn, loopBit_mStarIn, h0]; rfl
        · refine (pairType_actN (elemZ 0) (mStarIn false) (u := (2 : Fin 3)) (v := (1 : Fin 3))
            (fun h => by cases h)).trans ?_
          have h0 : pairType (mStarIn false) 2 1 = 0 :=
            (pairType_eq_zero_iff _ _ _).2 ⟨by simp, by simp⟩
          rw [loopBit_mStarIn, loopBit_mStarIn, h0]; rfl
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · exact (hij rfl).elim
      · exact hp0 1 2 (Or.inl ⟨rfl, rfl⟩)
      · exact hp0 2 1 (Or.inr ⟨rfl, rfl⟩)
      · exact (hij rfl).elim
    · rcases fin2_cases i with rfl | rfl
      · refine (pairType_actN (elemZ 0) (mStarIn false) (u := (1 : Fin 3)) (v := (0 : Fin 3))
          (fun h => by cases h)).trans ?_
        have h1 : pairType (mStarIn false) 1 0 = 1 :=
          (pairType_eq_one_iff _ _ _).2 ⟨by simp, by simp⟩
        rw [loopBit_mStarIn, loopBit_mStarIn, h1]; rfl
      · refine (pairType_actN (elemZ 0) (mStarIn false) (u := (2 : Fin 3)) (v := (0 : Fin 3))
          (fun h => by cases h)).trans ?_
        have h1 : pairType (mStarIn false) 2 0 = 1 :=
          (pairType_eq_one_iff _ _ _).2 ⟨by simp, by simp⟩
        rw [loopBit_mStarIn, loopBit_mStarIn, h1]; rfl
  have h2_eq : actNHom (elemZ 0) (dStarOut false) = dPointed 2 false 2 := by
    change actNFun (elemZ 0) (mStarOut false).toD = dPointed 2 false 2
    rw [actNFun_toD]
    refine (eq_of_subLE_of_vertexCount_eq ?_
      (by rw [vertexCount_dPointed, vertexCount_toD]; rfl)).symm
    refine (subLE_dPointed_iff 2 false 2 (actNModel (elemZ 0) (mStarOut false))).2
      ⟨(fun i : Fin 2 => if i = 0 then (1 : Fin 3) else (2 : Fin 3)), (0 : Fin 3),
       by { intro i j h
            rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
              first | rfl | cases h },
       by { intro i h; rcases fin2_cases i with rfl | rfl <;> cases h },
       fun i => (loopBit_actN _ _ _).trans (loopBit_mStarOut false _),
       fun i j hij => ?_,
       (loopBit_actN _ _ _).trans (loopBit_mStarOut false 0),
       fun i => ?_⟩
    · rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · exact (hij rfl).elim
      · refine (pairType_actN (elemZ 0) (mStarOut false) (u := (1 : Fin 3)) (v := (2 : Fin 3))
          (fun h => by cases h)).trans ?_
        have h0 : pairType (mStarOut false) 1 2 = 0 :=
          (pairType_eq_zero_iff _ _ _).2 ⟨by simp, by simp⟩
        rw [loopBit_mStarOut, loopBit_mStarOut, h0]; rfl
      · refine (pairType_actN (elemZ 0) (mStarOut false) (u := (2 : Fin 3)) (v := (1 : Fin 3))
          (fun h => by cases h)).trans ?_
        have h0 : pairType (mStarOut false) 2 1 = 0 :=
          (pairType_eq_zero_iff _ _ _).2 ⟨by simp, by simp⟩
        rw [loopBit_mStarOut, loopBit_mStarOut, h0]; rfl
      · exact (hij rfl).elim
    · rcases fin2_cases i with rfl | rfl
      · refine (pairType_actN (elemZ 0) (mStarOut false) (u := (1 : Fin 3)) (v := (0 : Fin 3))
          (fun h => by cases h)).trans ?_
        have h2 : pairType (mStarOut false) 1 0 = 2 :=
          (pairType_eq_two_iff _ _ _).2 ⟨by simp, by simp⟩
        rw [loopBit_mStarOut, loopBit_mStarOut, h2]; rfl
      · refine (pairType_actN (elemZ 0) (mStarOut false) (u := (2 : Fin 3)) (v := (0 : Fin 3))
          (fun h => by cases h)).trans ?_
        have h2 : pairType (mStarOut false) 2 0 = 2 :=
          (pairType_eq_two_iff _ _ _).2 ⟨by simp, by simp⟩
        rw [loopBit_mStarOut, loopBit_mStarOut, h2]; rfl
  -- Conjugate `φ` by the involution `α₀ := actNHom (elemZ 0)`: it preserves `{dStarOut, dStarIn}`!
  set α₀ := actNHom (elemZ 0)
  have hα₀_inv : ∀ z, α₀ (α₀ z) = z := fun z => by
    rw [← RelIso.mul_apply, ← map_mul]
    have hsq : elemZ 0 * elemZ 0 = 1 := Prod.ext
      (funext fun i => match i with
        | ⟨0, _⟩ => (rfl : (1 : ZMod 2) + 1 = 0) | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl)
      rfl
    rw [hsq, map_one, RelIso.one_apply]
  set ψ := α₀ * φ * α₀
  have hψ_loop : ∀ b, ψ (dLoop b) = dLoop b := fun b => by
    change α₀ (φ (α₀ (dLoop b))) = dLoop b
    rw [actNHom_dLoop, hφ.1 b, actNHom_dLoop]
  have hψ_f0 : ψ (dHom2 false 0) = dHom2 false 0 := by
    change α₀ (φ (α₀ (dHom2 false 0))) = dHom2 false 0
    rw [show α₀ (dHom2 false 0) = dHom2 false 3 from actNHom_dHom2 (elemZ 0) false 0,
        hφ.2.1 false 3, actNHom_dHom2 (elemZ 0) false 3]; rfl
  have hψ_f1 : ψ (dHom2 false 1) = dHom2 false 1 := by
    change α₀ (φ (α₀ (dHom2 false 1))) = dHom2 false 1
    rw [show α₀ (dHom2 false 1) = dHom2 false 1 from actNHom_dHom2 (elemZ 0) false 1,
        hφ.2.1 false 1, actNHom_dHom2 (elemZ 0) false 1]; rfl
  have hψ_f3 : ψ (dHom2 false 3) = dHom2 false 3 := by
    change α₀ (φ (α₀ (dHom2 false 3))) = dHom2 false 3
    rw [show α₀ (dHom2 false 3) = dHom2 false 0 from actNHom_dHom2 (elemZ 0) false 3,
        hφ.2.1 false 0, actNHom_dHom2 (elemZ 0) false 0]; rfl
  have hψ_cov : ∀ z, HasUniformHom4Cover false z → HasUniformHom4Cover false (ψ.symm z) := by
    rintro z ⟨w, hcw, hhw, hdw⟩
    refine ⟨ψ.symm w, (aut_vertexCount ψ.symm w).trans hcw, ?_, fun z' hz' => ?_⟩
    · rw [← aut_isHom_iff hψ_loop false, ψ.apply_symm_apply]; exact hhw
    · rw [← ψ.map_rel_iff, ψ.apply_symm_apply, hdw _ ((aut_vertexCount ψ z').trans hz')]
      exact ⟨fun e => ψ.symm_apply_apply z' ▸ congr_arg ψ.symm e,
             fun e => by rw [e, ψ.apply_symm_apply]⟩
  have hψ_in : ψ (dStarIn false) = dStarOut false ∨ ψ (dStarIn false) = dStarIn false := by
    rcases hom3_zero_one_classify false
      ((aut_vertexCount ψ _).trans (vertexCount_dStarIn false))
      ((aut_isHom_iff hψ_loop false _).2 (isHom_dStarIn false))
      ((aut_subLE_of_fix hψ_f0 _).2 ((subLE_dHom2_iff false 0 (mStarIn false)).2
        ⟨1, 2, by simp, loopBit_mStarIn false 1, loopBit_mStarIn false 2,
         (pairType_eq_zero_iff _ _ _).2 ⟨by simp, by simp⟩⟩))
      ((aut_subLE_of_fix hψ_f1 _).2 ((subLE_dHom2_iff false 1 (mStarIn false)).2
        ⟨1, 0, by simp, loopBit_mStarIn false 1, loopBit_mStarIn false 0,
         (pairType_eq_one_iff _ _ _).2 ⟨by simp, by simp⟩⟩))
      (fun h => by
        rcases (subLE_dHom2_iff false 3 (mStarIn false)).1 ((aut_subLE_of_fix hψ_f3 _).1 h) with
          ⟨i, j, hij, _, _, hp⟩
        rcases (pairType_eq_three_iff _ _ _).1 hp with ⟨e1, e2⟩
        simp [hij, hij.symm] at e1 e2; exact hij (e2.trans e1.symm)) with h | h | h | h
    · exact (not_hasUniformHom4Cover_dStarIn false (by
        simpa [← h] using hψ_cov _ (hasUniformHom4Cover_dArcIso false))).elim
    · exact (not_hasUniformHom4Cover_dStarIn false (by
        simpa [← h] using hψ_cov _ (hasUniformHom4Cover_dDirPath3 false))).elim
    · exact Or.inl h
    · exact Or.inr h
  have hψ_out : ψ (dStarOut false) = dStarOut false ∨ ψ (dStarOut false) = dStarIn false := by
    rcases hom3_zero_one_classify false
      ((aut_vertexCount ψ _).trans (vertexCount_dStarOut false))
      ((aut_isHom_iff hψ_loop false _).2 (isHom_dStarOut false))
      ((aut_subLE_of_fix hψ_f0 _).2 ((subLE_dHom2_iff false 0 (mStarOut false)).2
        ⟨1, 2, by simp, loopBit_mStarOut false 1, loopBit_mStarOut false 2,
         (pairType_eq_zero_iff _ _ _).2 ⟨by simp, by simp⟩⟩))
      ((aut_subLE_of_fix hψ_f1 _).2 ((subLE_dHom2_iff false 1 (mStarOut false)).2
        ⟨0, 1, by simp, loopBit_mStarOut false 0, loopBit_mStarOut false 1,
         (pairType_eq_one_iff _ _ _).2 ⟨by simp, by simp⟩⟩))
      (fun h => by
        rcases (subLE_dHom2_iff false 3 (mStarOut false)).1 ((aut_subLE_of_fix hψ_f3 _).1 h) with
          ⟨i, j, hij, _, _, hp⟩
        rcases (pairType_eq_three_iff _ _ _).1 hp with ⟨e1, e2⟩
        simp [hij, hij.symm] at e1 e2; exact hij (e1.trans e2.symm)) with h | h | h | h
    · exact (not_hasUniformHom4Cover_dStarOut false (by
        simpa [← h] using hψ_cov _ (hasUniformHom4Cover_dArcIso false))).elim
    · exact (not_hasUniformHom4Cover_dStarOut false (by
        simpa [← h] using hψ_cov _ (hasUniformHom4Cover_dDirPath3 false))).elim
    · exact Or.inl h
    · exact Or.inr h
  have h1_cases : φ (dPointed 2 false 1) = dPointed 2 false 1 ∨
      φ (dPointed 2 false 1) = dPointed 2 false 2 := by
    rw [← h1_eq, ← h2_eq]
    rcases hψ_in with h | h
    · right; have := congr_arg α₀ h; simpa [ψ, hα₀_inv] using this
    · left; have := congr_arg α₀ h; simpa [ψ, hα₀_inv] using this
  have h2_cases : φ (dPointed 2 false 2) = dPointed 2 false 1 ∨
      φ (dPointed 2 false 2) = dPointed 2 false 2 := by
    rw [← h1_eq, ← h2_eq]
    rcases hψ_out with h | h
    · right; have := congr_arg α₀ h; simpa [ψ, hα₀_inv] using this
    · left; have := congr_arg α₀ h; simpa [ψ, hα₀_inv] using this
  have hne12 : dPointed 2 false 1 ≠ dPointed 2 false 2 := fun h =>
    dStarOut_ne_dStarIn false (α₀.injective (h2_eq.trans (h.symm.trans h1_eq.symm)))
  -- Separate `dPointed 2 false 1` from `dPointed 2 false 2` via `W = K_2 ⇒ I_2` (size 4),
  -- whose 3-deck is `{dPointed 2 false 1, dStarOut false}`.
  have hsep : φ (dPointed 2 false 1) = dPointed 2 false 1 := by
    rcases h1_cases with hok | hswap
    · exact hok
    · exfalso
      let W : Model := finModel 3 fun i j => i.val / 2 = 0 ∧ i ≠ j
      have hWhom : IsHom false W.toD := (isHom_toD_iff false W).2 fun i =>
        (loopBit_eq_iff W i false).2 (by simp [W])
      have hWdeck : ∀ z' : D, vertexCount z' = 3 →
          SubLE z' W.toD → z' = dPointed 2 false 1 ∨ z' = dStarOut false := by
        intro z' hz' hle
        rcases exists_finModel_of_vertexCount hz' with ⟨adj, rfl⟩
        let Z := finModel 2 adj
        rcases (model_subLE_iff Z W).1 hle with ⟨f, hf, hfa⟩
        rcases fin_succ_omit hf with ⟨k, _, hmem⟩
        have hlp : ∀ i, loopBit Z i = false := fun i =>
          (loopBit_eq_iff Z i false).2 (by simp [mt (hfa i i).1 (by simp [W])])
        have hpt : ∀ i j, pairType Z i j = pairType W (f i) (f j) := fun i j => by
          simp only [pairType, pbool_congr (hfa i j), pbool_congr (hfa j i)]
        by_cases hk : k.val / 2 = 0
        · -- `k ∈ {0, 1}`: remaining is `{other of 0/1, 2, 3} ≅ dStarOut false`.
          let s : Fin 4 := if k = 0 then 1 else 0
          have hsk : s ≠ k := by
            rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [s] at hk ⊢
          rcases hmem s hsk with ⟨is, hs⟩
          rcases hmem 2 (fun h => by subst h; simp at hk) with ⟨i2, h2⟩
          rcases hmem 3 (fun h => by subst h; simp at hk) with ⟨i3, h3⟩
          have hs0 : s.val / 2 = 0 := by
            rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [s] at hk ⊢
          right
          refine (eq_of_subLE_of_vertexCount_eq ?_
            ((vertexCount_dStarOut false).trans hz'.symm)).symm
          refine (subLE_dStarOut_iff false Z).2
            ⟨is, i2, i3,
             fun e => by { have := hs.symm.trans ((congr_arg f e).trans h2)
                           have : s.val = 2 := congr_arg Fin.val this; omega },
             fun e => by { have := hs.symm.trans ((congr_arg f e).trans h3)
                           have : s.val = 3 := congr_arg Fin.val this; omega },
             fun e => by { cases h2.symm.trans ((congr_arg f e).trans h3) },
             hlp _, hlp _, hlp _, ?_, ?_, ?_⟩
          · rw [hpt is i2, show f is = s from hs, show f i2 = 2 from h2]
            exact (pairType_eq_one_iff W s 2).2
              ⟨⟨hs0, fun e => by { rw [e] at hs0; simp at hs0 }⟩, by simp [W]⟩
          · rw [hpt is i3, show f is = s from hs, show f i3 = 3 from h3]
            exact (pairType_eq_one_iff W s 3).2
              ⟨⟨hs0, fun e => by { rw [e] at hs0; simp at hs0 }⟩, by simp [W]⟩
          · rw [hpt i2 i3, show f i2 = 2 from h2, show f i3 = 3 from h3]
            exact (pairType_eq_zero_iff W 2 3).2 ⟨by simp [W], by simp [W]⟩
        · -- `k ∈ {2, 3}`: remaining is `{0, 1, other of 2/3} ≅ dPointed 2 false 1`.
          let t : Fin 4 := if k = 2 then 3 else 2
          have htk : t ≠ k := by
            rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [t] at hk ⊢
          have ht1 : t.val / 2 ≠ 0 := by
            rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [t] at hk ⊢
          rcases hmem 0 (fun h => by subst h; simp at hk) with ⟨i0, h0⟩
          rcases hmem 1 (fun h => by subst h; simp at hk) with ⟨i1, h1⟩
          rcases hmem t htk with ⟨it, ht⟩
          left
          refine (eq_of_subLE_of_vertexCount_eq ?_
            ((vertexCount_dPointed 2 false 1).trans hz'.symm)).symm
          refine (subLE_dPointed_iff 2 false 1 Z).2
            ⟨fun r => if r = 0 then i0 else i1, it,
             fun a b e => by
               rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
               · rfl
               · cases h0.symm.trans ((congr_arg f e).trans h1)
               · cases h1.symm.trans ((congr_arg f e).trans h0)
               · rfl,
             fun r e => by
               rcases fin2_cases r with rfl | rfl
               · exact ht1 (by
                   have e0 : 0 = t := h0.symm.trans ((congr_arg f e).trans ht); rw [← e0]; rfl)
               · exact ht1 (by
                   have e1 : 1 = t := h1.symm.trans ((congr_arg f e).trans ht); rw [← e1]; rfl),
             fun _ => hlp _,
             fun a b hab => by
               rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
               · exact (hab rfl).elim
               · exact (hpt i0 i1).trans (by
                 rw [show f i0 = 0 from h0, show f i1 = 1 from h1]
                 exact (pairType_eq_three_iff W 0 1).2 ⟨by simp [W], by simp [W]⟩)
               · exact (hpt i1 i0).trans (by
                 rw [show f i1 = 1 from h1, show f i0 = 0 from h0]
                 exact (pairType_eq_three_iff W 1 0).2 ⟨by simp [W], by simp [W]⟩)
               · exact (hab rfl).elim,
             hlp _,
             fun r => by
               rcases fin2_cases r with rfl | rfl
               · exact (hpt i0 it).trans (by
                 rw [show f i0 = 0 from h0, show f it = t from ht]
                 exact (pairType_eq_one_iff W 0 t).2
                   ⟨⟨by simp, fun e => ht1 (by rw [← e]; simp)⟩, fun e => ht1 e.1⟩)
               · exact (hpt i1 it).trans (by
                 rw [show f i1 = 1 from h1, show f it = t from ht]
                 exact (pairType_eq_one_iff W 1 t).2
                   ⟨⟨by simp, fun e => ht1 (by rw [← e]; simp)⟩, fun e => ht1 e.1⟩)⟩
      -- Map `W` by `φ`: every 3-vertex subdigraph of `W' = φ W` is `dPointed 2 false 2` or
      -- `dStarOut false`, and both occur.
      rcases exists_finModel_of_vertexCount
        ((aut_vertexCount φ W.toD).trans (vertexCount_finModel 3 _)) with ⟨adj', hW'⟩
      let W' := finModel 3 adj'
      have hP2 : SubLE (dPointed 2 false 2) W'.toD := by
        rw [← hW', ← hswap, φ.map_rel_iff]
        refine (subLE_dPointed_iff 2 false 1 W).2
          ⟨(fun r : Fin 2 => if r = 0 then (0 : Fin 4) else (1 : Fin 4)), (2 : Fin 4),
           by { intro a b e
                rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
                  first | rfl | cases e },
           by { intro r e; rcases fin2_cases r with rfl | rfl <;> cases e },
           fun r => (loopBit_eq_iff W _ false).2 (by simp [W]),
           by { intro a b hab
                rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
                · exact (hab rfl).elim
                · exact (pairType_eq_three_iff W 0 1).2 ⟨by simp [W], by simp [W]⟩
                · exact (pairType_eq_three_iff W 1 0).2 ⟨by simp [W], by simp [W]⟩
                · exact (hab rfl).elim },
           (loopBit_eq_iff W 2 false).2 (by simp [W]),
           by { intro r; rcases fin2_cases r with rfl | rfl
                · exact (pairType_eq_one_iff W 0 2).2 ⟨by simp [W], by simp [W]⟩
                · exact (pairType_eq_one_iff W 1 2).2 ⟨by simp [W], by simp [W]⟩ }⟩
      have hS0 : SubLE (dHom2 false 0) W'.toD := by
        rw [← hW', ← hφ.2.1 false 0, φ.map_rel_iff]
        exact (subLE_dHom2_iff false 0 W).2 ⟨(2 : Fin 4), (3 : Fin 4), fun e => by { cases e },
          (loopBit_eq_iff W 2 false).2 (by simp [W]),
          (loopBit_eq_iff W 3 false).2 (by simp [W]),
          (pairType_eq_zero_iff W 2 3).2 ⟨by simp [W], by simp [W]⟩⟩
      have htri' : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
          (tripleModel W' a b c).toD = dPointed 2 false 2 ∨
            (tripleModel W' a b c).toD = dStarOut false := by
        intro a b c hab hac hbc
        have hle : SubLE (φ.symm (tripleModel W' a b c).toD) W.toD := by
          rw [← φ.map_rel_iff, φ.apply_symm_apply, hW']
          exact tripleModel_subLE W' hab hac hbc
        rcases hWdeck _ ((aut_vertexCount φ.symm _).trans (vertexCount_finModel 2 _)) hle with
          h | h
        · left; have := congr_arg φ h; rwa [φ.apply_symm_apply, hswap] at this
        · right; have := congr_arg φ h; rwa [φ.apply_symm_apply, (hφ.2.2.2 false).1] at this
      have no0_P2 : ¬ SubLE (dHom2 false 0) (dPointed 2 false 2) := fun h => by
        rcases (subLE_dHom2_iff false 0 (mPointed 2 false 2)).1 h with ⟨u, v, huv, _, _, hp⟩
        cases u <;> cases v
        · exact huv rfl
        · have := (pairType_symm (mPointed 2 false 2) (some _) none).symm.trans hp
          rw [pairType_mPointed_some_none] at this; cases this
        · have := (pairType_mPointed_some_none 2 false 2 _).symm.trans hp; cases this
        · have :=
          (pairType_mPointed_some_some 2 false 2 (fun e => huv (congr_arg some e))).symm.trans hp
          cases this
      have no3_SO : ¬ SubLE (dHom2 false 3) (dStarOut false) := fun h => by
        rcases (subLE_dHom2_iff false 3 (mStarOut false)).1 h with ⟨i, j, hij, _, _, hp⟩
        rcases (pairType_eq_three_iff _ _ _).1 hp with ⟨e1, e2⟩
        simp [hij, hij.symm] at e1 e2; exact hij (e1.trans e2.symm)
      rcases (subLE_dPointed_iff 2 false 2 W').1 hP2 with
        ⟨g, u₀, hg, hgu, hlg, hpg, hlu, hpgu⟩
      have h12 : g 0 ≠ g 1 := hg.ne (by simp)
      have hp12 : pairType W' (g 0) (g 1) = 3 := hpg 0 1 (by simp)
      have hp01 : pairType W' u₀ (g 0) = 1 :=
        (pairType_symm W' (g 0) u₀).trans (by rw [hpgu 0]; rfl)
      have hp02 : pairType W' u₀ (g 1) = 1 :=
        (pairType_symm W' (g 1) u₀).trans (by rw [hpgu 1]; rfl)
      rcases fin4_other_of_three u₀ (g 0) (g 1) with ⟨u₃, h30, h31, h32⟩
      have hl3 : loopBit W' u₃ = false :=
        (isHom_toD_iff false W').1 (hW' ▸ (aut_isHom_iff hφ.1 false W.toD).2 hWhom) u₃
      have hnot0_g : ∀ r : Fin 2, pairType W' (g r) u₃ ≠ 0 := fun r hp0 => by
        let T := tripleModel W' (g 0) (g 1) u₃
        have h0T : SubLE (dHom2 false 0) T.toD := by
          rcases fin2_cases r with rfl | rfl
          · exact (subLE_dHom2_iff false 0 T).2 ⟨(0 : Fin 3), 2, fun e => by { cases e },
              hlg 0,
              hl3, hp0⟩
          · exact (subLE_dHom2_iff false 0 T).2 ⟨(1 : Fin 3), 2, fun e => by { cases e },
              hlg 1,
              hl3, hp0⟩
        have h3T : SubLE (dHom2 false 3) T.toD := (subLE_dHom2_iff false 3 T).2
          ⟨0, 1, by simp,
           hlg 0,
           hlg 1, hp12⟩
        rcases htri' (g 0) (g 1) u₃ h12 h31.symm h32.symm with h | h
        · exact no0_P2 (h ▸ h0T)
        · exact no3_SO (h ▸ h3T)
      have hp03 : pairType W' u₀ u₃ = 0 := by
        rcases (subLE_dHom2_iff false 0 W').1 hS0 with ⟨a, b, hab, _, _, hpab⟩
        have mem4 : ∀ x : Fin 4, x = u₀ ∨ x = g 0 ∨ x = g 1 ∨ x = u₃ := fun x => by
          by_contra hx
          have hle4 : ({u₀, g 0, g 1, u₃, x} : Finset (Fin 4)).card ≤ 4 := Finset.card_le_univ _
          have nx0 : u₀ ≠ x := fun e => hx (Or.inl e.symm)
          have nx1 : g 0 ≠ x := fun e => hx (Or.inr (Or.inl e.symm))
          have nx2 : g 1 ≠ x := fun e => hx (Or.inr (Or.inr (Or.inl e.symm)))
          have nx3 : u₃ ≠ x := fun e => hx (Or.inr (Or.inr (Or.inr e.symm)))
          have n0 : u₀ ∉ ({g 0, g 1, u₃, x} : Finset (Fin 4)) :=
            by simp [(hgu 0).symm, (hgu 1).symm, h30.symm, nx0]
          have n1 : g 0 ∉ ({g 1, u₃, x} : Finset (Fin 4)) := by simp [h12, h31.symm, nx1]
          have n2 : g 1 ∉ ({u₃, x} : Finset (Fin 4)) := by simp [h32.symm, nx2]
          have n3 : u₃ ∉ ({x} : Finset (Fin 4)) := by simp [nx3]
          rw [Finset.card_insert_of_notMem n0, Finset.card_insert_of_notMem n1,
              Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n3,
              Finset.card_singleton] at hle4; omega
        have sym0 : ∀ {x y}, pairType W' x y = 0 → pairType W' y x = 0 := fun h =>
          (pairType_symm W' _ _).trans (by rw [h]; rfl)
        rcases mem4 a with rfl | rfl | rfl | rfl <;> rcases mem4 b with rfl | rfl | rfl | rfl
        all_goals first | exact (hab rfl).elim | exact hpab | exact sym0 hpab |
          cases hp01.symm.trans hpab | cases hp01.symm.trans (sym0 hpab) |
          cases hp02.symm.trans hpab | cases hp02.symm.trans (sym0 hpab) |
          cases hp12.symm.trans hpab | cases hp12.symm.trans (sym0 hpab) |
          exact (hnot0_g 0 hpab).elim | exact (hnot0_g 0 (sym0 hpab)).elim |
          exact (hnot0_g 1 hpab).elim | exact (hnot0_g 1 (sym0 hpab)).elim
      -- Now `{u₀, g 0, u₃}` has `(u₀, u₃) = 0` and `(u₀, g 0) = 1`, so must be `dStarOut false`,
      -- forcing `g 0` to be the out-star source, contradicting `u₀ → g 0`!
      let T₀ := tripleModel W' u₀ (g 0) u₃
      have h0T : SubLE (dHom2 false 0) T₀.toD := (subLE_dHom2_iff false 0 T₀).2
        ⟨(0 : Fin 3), 2, fun e => by { cases e }, hlu, hl3, hp03⟩
      have hT₀ : T₀.toD = dStarOut false := by
        rcases htri' u₀ (g 0) u₃ (hgu 0).symm h30.symm h31.symm with h | h
        · exact (no0_P2 (h ▸ h0T)).elim
        · exact h
      rcases (subLE_dStarOut_iff false T₀).1 (hT₀ ▸ subLE_refl T₀.toD) with
        ⟨s, a, b, hsa, hsb, hab, _, _, _, hs1, hs2, _⟩
      have es1 : T₀.adj s a := ((pairType_eq_one_iff T₀ s a).1 hs1).1
      have es2 : T₀.adj s b := ((pairType_eq_one_iff T₀ s b).1 hs2).1
      rcases (pairType_eq_zero_iff W' u₀ u₃).1 hp03 with ⟨n03, n30⟩
      have n10 : ¬ W'.adj (g 0) u₀ := ((pairType_eq_one_iff W' u₀ (g 0)).1 hp01).2
      rcases fin3_cases s with rfl | rfl | rfl <;>
        rcases fin3_cases a with rfl | rfl | rfl <;>
        rcases fin3_cases b with rfl | rfl | rfl
      all_goals dsimp only [T₀, tripleFun] at es1 es2
      all_goals
        first | exact (hsa rfl).elim | exact (hsb rfl).elim | exact (hab rfl).elim |
          exact n03 es1 | exact n03 es2 | exact n10 es1 | exact n10 es2 |
          exact n30 es1 | exact n30 es2
  refine ⟨hsep, ?_⟩
  rcases h2_cases with hbad | hok
  · exact (hne12 (φ.injective (hsep.trans hbad.symm))).elim
  · exact hok

private lemma dPointed_apex_no3 {m : ℕ} (b : Bool) {t : Fin 4} (ht : t ≠ 3) (i : Fin m) :
    pairType (mPointed m b t) (some i) none ≠ 3 := by
  rw [pairType_mPointed_some_none]; exact ht

private lemma fix_dPointed {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) {m : ℕ} (hm : 0 < m)
    (b : Bool) (t : Fin 4) : φ (dPointed m b t) = dPointed m b t := by
  cases b
  · have fix_12 : ∀ (s : Fin 4), (s = 1 ∨ s = 2) → ∀ n : ℕ, 1 ≤ n →
        φ (dPointed n false s) = dPointed n false s := by
      intro s hs n
      induction n with
      | zero => intro h; omega
      | succ k ih =>
        intro _
        by_cases hk0 : k = 0
        · subst hk0
          have heq : dPointed 1 false s = dHom2 false s :=
            eq_of_subLE_of_vertexCount_eq
              ((subLE_dPointed_iff 1 false s (mHom2 false s)).2
                ⟨fun _ => 0, 1, fun i j _ => Subsingleton.elim i j, fun _ => by simp,
                 fun _ => loopBit_mHom2 false s 0,
                 fun i j h => (h (Subsingleton.elim i j)).elim,
                 loopBit_mHom2 false s 1, fun _ => pairType_mHom2_01 false s⟩)
              (by rw [vertexCount_dPointed, vertexCount_dHom2])
          rw [heq]; exact hφ.2.1 false s
        · by_cases hk1 : k = 1
          · subst hk1
            rcases hs with rfl | rfl
            · exact (fix_dPointed_two_false hφ).1
            · exact (fix_dPointed_two_false hφ).2
          · -- `k ≥ 2` (so `n = k + 1 ≥ 3`): unique loopless `(k + 2)`-digraph with `(k + 1)`-deck
            -- `{dClique (k + 1), dPointed k false s}`.
            have hk2 : 2 ≤ k := by omega
            have ihk : φ (dPointed k false s) = dPointed k false s := ih (by omega)
            have hs3 : s ≠ 3 := by rcases hs with rfl | rfl <;> simp
            have char : ∀ x : D, x = dPointed (k + 1) false s ↔
                vertexCount x = k + 2 ∧ IsHom false x ∧
                ∀ y : D, vertexCount y = k + 1 →
                  (SubLE y x ↔ y = dClique (k + 1) ∨ y = dPointed k false s) := by
              intro x
              constructor
              · rintro rfl
                refine ⟨vertexCount_dPointed (k + 1) false s,
                  (isHom_toD_iff false _).2 fun o => by
                    cases o
                    · exact loopBit_mPointed_none _ false s
                    · exact loopBit_mPointed_some _ false s _,
                  fun y hy => ⟨fun hle => ?_, fun hor => ?_⟩⟩
                · rcases exists_model y with ⟨Y, rfl⟩
                  let _ : Fintype Y.V := Y.instFin
                  rcases (model_subLE_iff Y (mPointed (k + 1) false s)).1 hle with ⟨f, hf, hfa⟩
                  have hcardY : Fintype.card Y.V = k + 1 := (vertexCount_toD Y).symm.trans hy
                  have hex_om : ∃ o : Option (Fin (k + 1)), ∀ u, f u ≠ o := by
                    by_contra hall
                    have hsurj : Function.Surjective f := fun o =>
                      Classical.byContradiction fun ho => hall ⟨o, fun u hu => ho ⟨u, hu⟩⟩
                    have := Fintype.card_le_of_surjective f hsurj
                    simp only [Fintype.card_option, Fintype.card_fin, hcardY] at this; omega
                  have hmem_o : ∀ o, (∀ u, f u ≠ o) → ∀ p ≠ o, ∃ u, f u = p := by
                    intro o ho p hpo; by_contra hno
                    have hinj : Function.Injective (Option.elim' p f) := by
                      rintro (_ | a) (_ | b) e
                      · rfl
                      · exact (hno ⟨b, e.symm⟩).elim
                      · exact (hno ⟨a, e⟩).elim
                      · exact congr_arg some (hf e)
                    have hsurj : Function.Surjective (Option.elim' p f) :=
                      ((Fintype.bijective_iff_injective_and_card _).2
                        ⟨hinj, by simp [hcardY]⟩).2
                    rcases hsurj o with (_ | u) <;> rename_i hu
                    · exact hpo hu
                    · exact ho u hu
                  have hptY : ∀ u v,
                    pairType Y u v = pairType (mPointed (k + 1) false s) (f u) (f v) :=
                    fun u v => by simp only [pairType, pbool_congr (hfa u v), pbool_congr (hfa v u)]
                  have hlY : ∀ u, loopBit Y u = false := fun u =>
                    (pbool_congr (hfa u u)).trans (match f u with
                      | none => loopBit_mPointed_none _ false s
                      | some j => loopBit_mPointed_some _ false s j)
                  rcases hex_om with ⟨_ | i₀, ho⟩
                  · left
                    refine (eq_of_subLE_of_vertexCount_eq ?_
                      ((vertexCount_dClique (by omega)).trans hy.symm)).symm
                    have hex : ∀ i : Fin (k + 1), ∃ u, f u = some i :=
                      fun i => hmem_o none ho (some i) (by simp)
                    let g : Fin (k + 1) → Y.V := fun i => Classical.choose (hex i)
                    have hg : ∀ i, f (g i) = some i := fun i => Classical.choose_spec (hex i)
                    exact (subLE_dClique_iff (by omega) Y).2
                      ⟨g, fun a b e => Option.some.inj ((hg a).symm.trans
                          ((congr_arg f e).trans (hg b))),
                       fun i => hlY _, fun a b hab => by
                         rw [hptY, hg a, hg b]; exact pairType_mPointed_some_some _ false s hab⟩
                  · right
                    refine (eq_of_subLE_of_vertexCount_eq ?_
                      ((vertexCount_dPointed k false s).trans hy.symm)).symm
                    have hex : ∀ j : Fin k, ∃ u, f u = some (i₀.succAbove j) :=
                      fun j => hmem_o (some i₀) ho _ (by simp [Fin.succAbove_ne])
                    rcases hmem_o (some i₀) ho none (by simp) with ⟨v, hv⟩
                    let g : Fin k → Y.V := fun j => Classical.choose (hex j)
                    have hg : ∀ j, f (g j) = some (i₀.succAbove j) :=
                      fun j => Classical.choose_spec (hex j)
                    exact (subLE_dPointed_iff k false s Y).2
                      ⟨g, v, fun a b e => Fin.succAbove_right_injective (Option.some.inj
                          ((hg a).symm.trans ((congr_arg f e).trans (hg b)))),
                       fun j e => by
                         { cases (hg j).symm.trans ((congr_arg f e).trans hv) },
                       fun _ => hlY _,
                       fun a b hab => by
                         rw [hptY, hg a, hg b]
                         exact pairType_mPointed_some_some _ false s
                           (Fin.succAbove_right_injective.ne hab),
                       hlY v, fun j => by
                         rw [hptY, hg j, hv]; exact pairType_mPointed_some_none _ false s _⟩
                · rcases hor with rfl | rfl
                  · exact (subLE_dClique_iff (by omega) _).2
                      ⟨some, Option.some_injective _, loopBit_mPointed_some _ false s,
                       fun a b h => pairType_mPointed_some_some _ false s h⟩
                  · exact (subLE_dPointed_iff k false s _).2
                      ⟨fun j => some j.castSucc, none,
                       (Option.some_injective _).comp (Fin.castSucc_injective k),
                       fun _ => by simp, fun _ => loopBit_mPointed_some _ false s _,
                       fun a b h => pairType_mPointed_some_some _ false s
                         ((Fin.castSucc_injective k).ne h),
                       loopBit_mPointed_none _ false s,
                       fun _ => pairType_mPointed_some_none _ false s _⟩
              · rintro ⟨hc, hh, hdeck⟩
                rcases exists_model x with ⟨M, rfl⟩
                let _ : Fintype M.V := M.instFin
                have hl := (isHom_toD_iff false M).1 hh
                rcases (subLE_dClique_iff (by omega) M).1
                  ((hdeck _ (vertexCount_dClique (by omega))).2 (Or.inl rfl)) with
                  ⟨f, hf, _, hpf⟩
                rcases omit_of_card_succ ((vertexCount_toD M).symm.trans hc) hf with
                  ⟨v, hfv, hmem⟩
                -- For every omitted `i₀ : Fin (k + 1)`, the remaining `k` clique vertices plus `v`
                -- induce either `dClique (k + 1)` (all `3` to `v`) or `dPointed k false s`
                -- (all `s` to `v`, since `k ≥ 2`).
                have hsub_unif : ∀ i₀ : Fin (k + 1),
                    (∀ j : Fin k, pairType M (f (i₀.succAbove j)) v = 3) ∨
                    (∀ j : Fin k, pairType M (f (i₀.succAbove j)) v = s) := by
                  intro i₀
                  let emb : Option (Fin k) → M.V := Option.elim' v (fun j => f (i₀.succAbove j))
                  have hemb : Function.Injective emb := by
                    rintro (_ | a) (_ | b) e
                    · rfl
                    · exact (hfv _ e.symm).elim
                    · exact (hfv _ e).elim
                    · exact congr_arg some (Fin.succAbove_right_injective (hf e))
                  let Y : Model := ⟨Option (Fin k), inferInstance, ⟨none⟩,
                    fun a b => M.adj (emb a) (emb b)⟩
                  have hYM : SubLE Y.toD M.toD :=
                    (model_subLE_iff Y M).2 ⟨emb, hemb, fun _ _ => Iff.rfl⟩
                  have hcY : vertexCount Y.toD = k + 1 := by simp [Y, vertexCount_toD, Model.card]
                  have hptY : ∀ a b, pairType Y a b = pairType M (emb a) (emb b) := fun _ _ => rfl
                  rcases (hdeck Y.toD hcY).1 hYM with hcl | hpt
                  · left; intro j
                    have hclY : SubLE (dClique (k + 1)) Y.toD := hcl ▸ subLE_refl Y.toD
                    rcases (subLE_dClique_iff (by omega) Y).1 hclY with
                      ⟨q, hq, _, hpq⟩
                    have hsurj : Function.Surjective q :=
                      ((Fintype.bijective_iff_injective_and_card q).2 ⟨hq, by simp [Y]⟩).2
                    rcases hsurj (some j) with ⟨a, ha⟩
                    rcases hsurj none with ⟨b, hb⟩
                    have := hpq a b (fun e => by subst e; cases ha.symm.trans hb)
                    rwa [ha, hb, hptY] at this
                  · right
                    rcases (model_toD_eq_iff Y (mPointed k false s)).1 hpt with ⟨e, he⟩
                    have hpte : ∀ a b, pairType Y a b = pairType (mPointed k false s) (e a) (e b) :=
                      fun a b => by simp only [pairType, pbool_congr (he a b), pbool_congr (he b a)]
                    have henone : e none = none := by
                      cases hn : e none with
                      | none => rfl
                      | some r₀ =>
                        -- Pick `r₁ ≠ r₀` (since `k ≥ 2`) and examine `e.symm none` = `some j₁`.
                        obtain ⟨j₁, hj₁⟩ : ∃ j₁, e (some j₁) = none := by
                          cases hm' : e.symm none with
                          | none =>
                            have := congr_arg e hm'; rw [e.apply_symm_apply, hn] at this; cases this
                          | some j₁ => exact ⟨j₁, by rw [← hm', e.apply_symm_apply]⟩
                        obtain ⟨j₂, hj₂⟩ : ∃ j₂ : Fin k, j₂ ≠ j₁ :=
                          if h0 : j₁ = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, by simp [h0, Fin.ext_iff]⟩
                          else ⟨⟨0, by omega⟩, Ne.symm h0⟩
                        cases h2 : e (some j₂) with
                        | none =>
                          exact (hj₂ (Option.some.inj (e.injective (h2.trans hj₁.symm)))).elim
                        | some r₂ =>
                          have h3 : pairType Y (some j₂) (some j₁) = 3 :=
                            hpf _ _ (Fin.succAbove_right_injective.ne hj₂)
                          rw [hpte, h2, hj₁, pairType_mPointed_some_none] at h3
                          exact (hs3 h3).elim
                    intro j
                    cases hj : e (some j) with
                    | none => cases e.injective (hj.trans henone.symm)
                    | some r =>
                      exact (hpte (some j) none).trans
                        (by rw [hj, henone, pairType_mPointed_some_none])
                -- Any `i : Fin (k + 1)` shares a `k`-subset with `0`, so `pairType M (f i) v` is
                -- constant (either all `3` or all `s`).
                have hconst : ∀ i : Fin (k + 1), pairType M (f i) v = pairType M (f 0) v := by
                  intro i
                  by_cases hi0 : i = 0
                  · subst hi0; rfl
                  · obtain ⟨i₀, hi₀0, hi₀i⟩ : ∃ i₀ : Fin (k + 1), i₀ ≠ 0 ∧ i₀ ≠ i := by
                      by_cases h1 : i = ⟨1, by omega⟩
                      · exact ⟨⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [h1, Fin.ext_iff]⟩
                      · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff], Ne.symm h1⟩
                    rcases Fin.exists_succAbove_eq hi₀0.symm with ⟨j₀, hj₀⟩
                    rcases Fin.exists_succAbove_eq hi₀i.symm with ⟨ji, hji⟩
                    rcases hsub_unif i₀ with h3 | hss
                    · rw [← hji, ← hj₀, h3 ji, h3 j₀]
                    · rw [← hji, ← hj₀, hss ji, hss j₀]
                have h0s : pairType M (f 0) v = s := by
                  rcases hsub_unif ⟨1, by omega⟩ with h3 | hss
                  · -- All pairs are `3`, contradicting `dPointed k false s ≤ M`.
                    exfalso
                    have hcl_all : ∀ i, pairType M (f i) v = 3 := fun i => by
                      rw [hconst i]
                      rcases Fin.exists_succAbove_eq (show (0 : Fin (k + 1)) ≠ ⟨1, by omega⟩ by
                        simp [Fin.ext_iff]) with ⟨j₀, hj₀⟩
                      rw [← hj₀]; exact h3 j₀
                    rcases (subLE_dPointed_iff k false s M).1
                      ((hdeck _ (vertexCount_dPointed k false s)).2 (Or.inr rfl)) with
                      ⟨q, w, _, hqw, _, _, _, hqws⟩
                    have hq0w : pairType M (q ⟨0, by omega⟩) w = s := hqws ⟨0, by omega⟩
                    have hne_qw := hqw ⟨0, by omega⟩
                    have h3_any : ∀ a b : M.V, a ≠ b → pairType M a b = 3 := by
                      intro a b hab
                      by_cases hav : a = v
                      · rcases hmem b (hav ▸ hab.symm) with ⟨j, rfl⟩
                        rw [hav]
                        exact (pairType_symm M (f j) v).trans (by rw [hcl_all j]; rfl)
                      · rcases hmem a hav with ⟨i, rfl⟩
                        by_cases hbv : b = v
                        · subst hbv; exact hcl_all i
                        · rcases hmem b hbv with ⟨j, rfl⟩
                          exact hpf i j (fun e => hab (congr_arg f e))
                    exact hs3 (hq0w.symm.trans (h3_any _ _ hne_qw))
                  · rcases Fin.exists_succAbove_eq (show (0 : Fin (k + 1)) ≠ ⟨1, by omega⟩ by
                      simp [Fin.ext_iff]) with ⟨j₀, hj₀⟩
                    rw [← hj₀]; exact hss j₀
                exact (eq_of_subLE_of_vertexCount_eq
                  ((subLE_dPointed_iff (k + 1) false s M).2
                    ⟨f, v, hf, hfv, fun i => hl (f i), hpf, hl v,
                     fun i => (hconst i).trans h0s⟩)
                  ((vertexCount_dPointed (k + 1) false s).trans hc.symm)).symm
            rcases (char (dPointed (k + 1) false s)).1 rfl with ⟨hc, hh, hdeck⟩
            have hS : ∀ y : D, vertexCount y = k + 1 →
                (φ y = dClique (k + 1) ∨ φ y = dPointed k false s ↔
                  y = dClique (k + 1) ∨ y = dPointed k false s) := fun y _ => by
              refine or_congr ?_ ?_
              · conv_lhs => rw [← fix_dClique hφ (by omega)]
                exact φ.injective.eq_iff
              · conv_lhs => rw [← ihk]
                exact φ.injective.eq_iff
            exact (char (φ (dPointed (k + 1) false s))).2
              ⟨(aut_vertexCount φ _).trans hc, (aut_isHom_iff hφ.1 false _).2 hh,
               (aut_deck_iff φ (k + 1) hS _).2 hdeck⟩
    rcases fin4_cases t with rfl | rfl | rfl | rfl
    · -- `b = false, t = 0`: isomorphic to `dCluster (pairNat m 1)`.
      have hpos := pairNat_pos (a₀ := m) (a₁ := 1) hm (by omega)
      have heq : dPointed m false 0 = dCluster (pairNat m 1) hpos := by
        have hvc : vertexCount (dPointed m false 0) =
            vertexCount (dCluster (pairNat m 1) hpos) := by
          rw [vertexCount_dPointed, vertexCount_dCluster]
          have h2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
            ext i; rcases fin2_cases i with rfl | rfl <;> simp
          rw [h2, Finset.sum_pair (by simp)]; rfl
        refine eq_of_subLE_of_vertexCount_eq ?_ hvc
        refine (subLE_dPointed_iff m false 0 (mCluster (pairNat m 1) hpos)).2
          ⟨fun i => ⟨0, i⟩, ⟨1, ⟨0, Nat.zero_lt_one⟩⟩,
           fun i j h => eq_of_heq (Sigma.mk.inj_iff.1 h).2,
           fun i h => by { cases congr_arg Sigma.fst h },
           fun i => (pbool_eq_false_iff _).2 (fun e => e.2 rfl),
           fun i j hij => (pairType_eq_three_iff _ _ _).2
             ⟨⟨rfl, Fin.val_ne_of_ne hij⟩, ⟨rfl, Fin.val_ne_of_ne hij.symm⟩⟩,
           (pbool_eq_false_iff _).2 (fun e => e.2 rfl),
           fun i => (pairType_eq_zero_iff _ _ _).2
             ⟨fun e => by { cases e.1 }, fun e => by { cases e.1 }⟩⟩
      rw [heq]; exact fix_dCluster hφ _ hpos
    · exact fix_12 1 (Or.inl rfl) m hm
    · exact fix_12 2 (Or.inr rfl) m hm
    · -- `b = false, t = 3`: equals `dClique (m + 1)`.
      have heq : dPointed m false 3 = dClique (m + 1) := by
        refine (eq_dClique_iff (by omega) _).2 ⟨vertexCount_dPointed m false 3,
          (isHom_toD_iff false _).2 fun o => by
            cases o <;> simp [loopBit_mPointed_none, loopBit_mPointed_some], ?_, ?_⟩
        · rintro h
          rcases (subLE_dHom2_iff false 0 _).1 h with ⟨u, v, huv, _, _, hp⟩
          cases u <;> cases v
          · exact huv rfl
          · have := (pairType_symm (mPointed m false 3) (some _) none).symm.trans hp
            rw [pairType_mPointed_some_none] at this; cases this
          · have := (pairType_mPointed_some_none m false 3 _).symm.trans hp; cases this
          · have := (pairType_mPointed_some_some m false 3
              (fun e => huv (congr_arg some e))).symm.trans hp; cases this
        · rintro h
          rcases (subLE_dHom2_iff false 1 _).1 h with ⟨u, v, huv, _, _, hp⟩
          cases u <;> cases v
          · exact huv rfl
          · have := (pairType_symm (mPointed m false 3) (some _) none).symm.trans hp
            rw [pairType_mPointed_some_none] at this; cases this
          · have := (pairType_mPointed_some_none m false 3 _).symm.trans hp; cases this
          · have := (pairType_mPointed_some_some m false 3
              (fun e => huv (congr_arg some e))).symm.trans hp; cases this
      rw [heq]; exact fix_dClique hφ (by omega)
  · exact fix_dPointed_true hφ hm t

/-! #### 3.5 Strictly-increasing cluster extensions and one-apex cluster markers -/

private abbrev mClusterExt {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i)
    (U : Model) (conn : Fin (k + 1) → U.V → Bool) : Model :=
  ⟨(Σ i : Fin (k + 1), Fin (a i)) ⊕ U.V,
   @instFintypeSum _ _ inferInstance U.instFin,
   ⟨Sum.inl ⟨0, ⟨0, ha 0⟩⟩⟩,
   fun p q => match p, q with
     | Sum.inl x, Sum.inl y => x.1 = y.1 ∧ x.2.val ≠ y.2.val
     | Sum.inr u, Sum.inr v => U.adj u v
     | Sum.inl x, Sum.inr u => conn x.1 u = true
     | Sum.inr _, Sum.inl _ => False⟩

private lemma mClusterExt_card {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i)
    (U : Model) (conn : Fin (k + 1) → U.V → Bool) :
    (mClusterExt a ha U conn).card = (∑ i, a i) + U.card := by
  let _ : Fintype U.V := U.instFin
  change Fintype.card ((Σ i : Fin (k + 1), Fin (a i)) ⊕ U.V) = (∑ i, a i) + Fintype.card U.V
  simp

private lemma pairType_clusterExt_inl_inr {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i)
    (U : Model) (conn : Fin (k + 1) → U.V → Bool) (x : Σ i, Fin (a i)) (u : U.V) :
    pairType (mClusterExt a ha U conn) (Sum.inl x) (Sum.inr u) =
      if conn x.1 u then 1 else 0 := by
  cases hc : conn x.1 u
  · exact (pairType_eq_zero_iff (mClusterExt a ha U conn) _ _).2 ⟨by simp [hc], by simp⟩
  · exact (pairType_eq_one_iff (mClusterExt a ha U conn) _ _).2 ⟨hc, by simp⟩

private lemma clique_in_clusterExt {k m : ℕ} {a : Fin (k + 1) → ℕ} {ha : ∀ i, 0 < a i}
    {U : Model} {conn : Fin (k + 1) → U.V → Bool} (hm : U.card < m)
    {f : Fin m → (mClusterExt a ha U conn).V} (hf : Function.Injective f)
    (hpf : ∀ r s, r ≠ s → pairType (mClusterExt a ha U conn) (f r) (f s) = 3) :
    ∃ (i : Fin (k + 1)) (g : Fin m → Fin (a i)),
      Function.Injective g ∧ ∀ r, f r = Sum.inl ⟨i, g r⟩ := by
  let _ : Fintype U.V := U.instFin
  -- At least one `r₀` maps into `Sum.inl` since `m > U.card`.
  obtain ⟨r₀, x₀, hr₀⟩ : ∃ r₀ x₀, f r₀ = Sum.inl x₀ := by
    by_contra hall
    have hinr : ∀ r, ∃ u : U.V, f r = Sum.inr u := fun r => by
      cases hfr : f r with
      | inl x => exact (hall ⟨r, x, hfr⟩).elim
      | inr u => exact ⟨u, rfl⟩
    let q : Fin m → U.V := fun r => Classical.choose (hinr r)
    have hq : Function.Injective q := fun r s e =>
      hf ((Classical.choose_spec (hinr r)).trans
        ((congr_arg Sum.inr e).trans (Classical.choose_spec (hinr s)).symm))
    have := Fintype.card_le_of_injective q hq
    rw [Fintype.card_fin] at this
    exact hm.not_ge this
  -- Every `r` must map into `Sum.inl ⟨x₀.1, _⟩` (since `(inl, inr) ∈ {0, 1}` and `(C_i, C_j) = 0`).
  have hall_i : ∀ r, ∃ y : Fin (a x₀.1), f r = Sum.inl ⟨x₀.1, y⟩ := by
    intro r
    by_cases hrr : r = r₀
    · subst hrr; exact ⟨x₀.2, hr₀⟩
    · have hp := hpf r₀ r (Ne.symm hrr)
      rw [hr₀] at hp
      cases hfr : f r with
      | inr u =>
        rw [hfr, pairType_clusterExt_inl_inr] at hp
        cases hc : conn x₀.1 u <;> rw [hc] at hp <;> cases hp
      | inl y =>
        rw [hfr] at hp
        have hi : x₀.1 = y.1 := (((pairType_eq_three_iff (mClusterExt a ha U conn)
          (Sum.inl x₀) (Sum.inl y)).1 hp).1).1
        rcases y with ⟨iy, vy⟩; dsimp only at hi; subst hi
        exact ⟨vy, rfl⟩
  refine ⟨x₀.1, fun r => Classical.choose (hall_i r), fun r s e => hf ?_,
    fun r => Classical.choose_spec (hall_i r)⟩
  exact (Classical.choose_spec (hall_i r)).trans
    ((congr_arg (fun z : Fin (a x₀.1) => (Sum.inl ⟨x₀.1, z⟩ : (mClusterExt a ha U conn).V)) e).trans
      (Classical.choose_spec (hall_i s)).symm)

private def AllowedExt (m : ℕ) (x : D) : Prop :=
  ∀ z : D, vertexCount z = m + 1 → SubLE (dClique m) z → SubLE z x →
    z = dClique (m + 1) ∨ z = dPointed m false 0 ∨ z = dPointed m false 1 ∨
      z = dPointed m true 0 ∨ z = dPointed m true 1

private lemma aut_allowedExt_iff {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) {m : ℕ} (hm : 0 < m)
    (x : D) : AllowedExt m (φ x) ↔ AllowedExt m x := by
  have fix_list : ∀ z : D,
      (φ z = dClique (m + 1) ∨ φ z = dPointed m false 0 ∨ φ z = dPointed m false 1 ∨
        φ z = dPointed m true 0 ∨ φ z = dPointed m true 1) ↔
      (z = dClique (m + 1) ∨ z = dPointed m false 0 ∨ z = dPointed m false 1 ∨
        z = dPointed m true 0 ∨ z = dPointed m true 1) := by
    intro z
    have e1 : φ z = dClique (m + 1) ↔ z = dClique (m + 1) := by
      conv_lhs => rw [← fix_dClique hφ (by omega)]
      exact φ.injective.eq_iff
    have e2 : ∀ b t, φ z = dPointed m b t ↔ z = dPointed m b t := fun b t => by
      conv_lhs => rw [← fix_dPointed hφ hm b t]
      exact φ.injective.eq_iff
    rw [e1, e2, e2, e2, e2]
  constructor
  · intro h z hz hcl hzx
    exact (fix_list z).1 (h (φ z) ((aut_vertexCount φ z).trans hz)
      ((aut_subLE_of_fix (fix_dClique hφ hm) z).2 hcl) (φ.map_rel_iff.2 hzx))
  · intro h z hz hcl hzx
    have := h (φ.symm z) ((aut_vertexCount φ.symm z).trans hz)
      (by rw [← φ.map_rel_iff, φ.apply_symm_apply, fix_dClique hφ hm]; exact hcl)
      (by rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact hzx)
    simpa only [φ.apply_symm_apply] using (fix_list (φ.symm z)).2 this

private lemma allowedExt_clusterExt {k m : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i)
    (U : Model) (conn : Fin (k + 1) → U.V → Bool) (hmU : U.card < m) (hm0 : 0 < m) :
    AllowedExt m (mClusterExt a ha U conn).toD := by
  intro z hz hcl hzx
  rcases exists_model z with ⟨Z, rfl⟩
  let _ : Fintype Z.V := Z.instFin
  let E := mClusterExt a ha U conn
  rcases (subLE_dClique_iff hm0 Z).1 hcl with ⟨f, hf, hlf, hpf⟩
  rcases omit_of_card_succ ((vertexCount_toD Z).symm.trans hz) hf with ⟨v, hfv, _⟩
  rcases (model_subLE_iff Z E).1 hzx with ⟨q, hq, hqa⟩
  have hpt : ∀ u w, pairType Z u w = pairType E (q u) (q w) := fun u w => by
    simp only [pairType, pbool_congr (hqa u w), pbool_congr (hqa w u)]
  have hl : ∀ u, loopBit Z u = loopBit E (q u) := fun u => pbool_congr (hqa u u)
  rcases clique_in_clusterExt hmU (hq.comp hf)
    (fun r s hrs => (hpt _ _).symm.trans (hpf r s hrs)) with ⟨i, g, _, hg'⟩
  have hg : ∀ r, q (f r) = Sum.inl ⟨i, g r⟩ := hg'
  have eqP : ∀ b t, loopBit Z v = b → (∀ r, pairType Z (f r) v = t) →
      Z.toD = dPointed m b t := fun b t hlv hpv =>
    (eq_of_subLE_of_vertexCount_eq
      ((subLE_dPointed_iff m b t Z).2 ⟨f, v, hf, hfv, hlf, hpf, hlv, hpv⟩)
      ((vertexCount_dPointed m b t).trans hz.symm)).symm
  cases hqv : q v with
  | inl y =>
    have hlv : loopBit Z v = false :=
      (hl v).trans (by rw [hqv]; exact (pbool_eq_false_iff _).2 (fun e => e.2 rfl))
    by_cases hyi : y.1 = i
    · left
      refine (eq_of_subLE_of_vertexCount_eq ?_
        ((vertexCount_dClique (by omega)).trans hz.symm)).symm
      refine (subLE_dClique_iff (by omega) Z).2
        ⟨Fin.lastCases v f, ?_, ?_, ?_⟩
      · intro r; refine Fin.lastCases ?_ (fun r' => ?_) r <;>
          intro s <;> refine Fin.lastCases ?_ (fun s' => ?_) s <;> intro e
        · rfl
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at e
          exact (hfv s' e.symm).elim
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at e
          exact (hfv r' e).elim
        · simp only [Fin.lastCases_castSucc] at e
          exact congr_arg Fin.castSucc (hf e)
      · intro r; refine Fin.lastCases ?_ (fun r' => ?_) r
        · simpa only [Fin.lastCases_last] using hlv
        · simpa only [Fin.lastCases_castSucc] using hlf r'
      · have hp3 : ∀ r, pairType Z (f r) v = 3 := fun r => by
          rw [hpt, hg r, hqv]
          have hne : (g r).val ≠ y.2.val := fun ev => by
            apply hfv r; apply hq; rw [hg r, hqv]
            rcases y with ⟨iy, vy⟩; dsimp only at hyi ev; subst hyi
            exact congr_arg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext ev)))
          exact (pairType_eq_three_iff E _ _).2 ⟨⟨hyi.symm, hne⟩, ⟨hyi, hne.symm⟩⟩
        intro r; refine Fin.lastCases ?_ (fun r' => ?_) r <;>
          intro s <;> refine Fin.lastCases ?_ (fun s' => ?_) s <;> intro hrs
        · exact (hrs rfl).elim
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          exact (pairType_symm Z (f s') v).trans (by rw [hp3 s']; rfl)
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; exact hp3 r'
        · simp only [Fin.lastCases_castSucc]
          exact hpf r' s' (fun e => hrs (congr_arg Fin.castSucc e))
    · right; left
      refine eqP false 0 hlv fun r => ?_
      rw [hpt, hg r, hqv]
      exact (pairType_eq_zero_iff E _ _).2
        ⟨fun e => hyi e.1.symm, fun e => hyi e.1⟩
  | inr u =>
    cases hlu : loopBit Z v <;> cases hcu : conn i u
    · right; left; refine eqP false 0 hlu fun r => ?_
      rw [hpt, hg r, hqv, pairType_clusterExt_inl_inr, hcu]; rfl
    · right; right; left; refine eqP false 1 hlu fun r => ?_
      rw [hpt, hg r, hqv, pairType_clusterExt_inl_inr, hcu]; rfl
    · right; right; right; left; refine eqP true 0 hlu fun r => ?_
      rw [hpt, hg r, hqv, pairType_clusterExt_inl_inr, hcu]; rfl
    · right; right; right; right; refine eqP true 1 hlu fun r => ?_
      rw [hpt, hg r, hqv, pairType_clusterExt_inl_inr, hcu]; rfl

private lemma uniform_of_allowedExt {m a : ℕ} (hm : 2 ≤ m) (hma : m ≤ a) {M : Model}
    (hal : AllowedExt m M.toD) {C : Fin a → M.V} (hC : Function.Injective C)
    (hlC : ∀ x, loopBit M (C x) = false) (hpC : ∀ x y, x ≠ y → pairType M (C x) (C y) = 3)
    {v : M.V} (hv : ∀ x, C x ≠ v) :
    (loopBit M v = false ∧ ∀ x, pairType M (C x) v = 3) ∨
      (∀ x, pairType M (C x) v = 0) ∨ (∀ x, pairType M (C x) v = 1) := by
  -- Every `m`-subset `ι : Fin m → Fin a` (injective) gives uniform `3` (with `loopBit v = false`),
  -- uniform `0`, or uniform `1` to `v`.
  have hsub : ∀ ι : Fin m → Fin a, Function.Injective ι →
      (loopBit M v = false ∧ ∀ r, pairType M (C (ι r)) v = 3) ∨
        (∀ r, pairType M (C (ι r)) v = 0) ∨ (∀ r, pairType M (C (ι r)) v = 1) := by
    intro ι hι
    let emb : Option (Fin m) → M.V := Option.elim' v (fun r => C (ι r))
    have hemb : Function.Injective emb := by
      rintro (_ | r) (_ | s) e
      · rfl
      · exact (hv _ e.symm).elim
      · exact (hv _ e).elim
      · exact congr_arg some (hι (hC e))
    let Z : Model := ⟨Option (Fin m), inferInstance, ⟨none⟩, fun p q => M.adj (emb p) (emb q)⟩
    have hclZ : SubLE (dClique m) Z.toD := (subLE_dClique_iff (by omega) Z).2
      ⟨some, Option.some_injective _, fun r => hlC (ι r),
       fun r s hrs => hpC _ _ (hι.ne hrs)⟩
    have hZM : SubLE Z.toD M.toD := (model_subLE_iff Z M).2 ⟨emb, hemb, fun _ _ => Iff.rfl⟩
    have hpt : ∀ (b : Bool) (t : Fin 4), t ≠ 3 → Z.toD = dPointed m b t →
        ∀ r, pairType M (C (ι r)) v = t := by
      intro b t ht hZ
      rcases (model_toD_eq_iff Z (mPointed m b t)).1 hZ with ⟨e, he⟩
      have hpte : ∀ p q, pairType Z p q = pairType (mPointed m b t) (e p) (e q) := fun p q => by
        simp only [pairType, pbool_congr (he p q), pbool_congr (he q p)]
      have henone : e none = none := by
        cases hn : e none with
        | none => rfl
        | some s₀ =>
          obtain ⟨r₁, hr₁⟩ : ∃ r₁, e (some r₁) = none := by
            cases hs : e.symm none with
            | none => have := congr_arg e hs; rw [e.apply_symm_apply, hn] at this; cases this
            | some r₁ => exact ⟨r₁, by rw [← hs, e.apply_symm_apply]⟩
          obtain ⟨r₂, hr₂⟩ : ∃ r₂ : Fin m, r₂ ≠ r₁ :=
            if h0 : r₁ = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, by simp [h0, Fin.ext_iff]⟩
            else ⟨⟨0, by omega⟩, Ne.symm h0⟩
          cases h2 : e (some r₂) with
          | none => exact (hr₂ (Option.some.inj (e.injective (h2.trans hr₁.symm)))).elim
          | some s₂ =>
            have h3 : pairType Z (some r₂) (some r₁) = 3 := hpC _ _ (hι.ne hr₂)
            rw [hpte, h2, hr₁, pairType_mPointed_some_none] at h3
            exact (ht h3).elim
      intro r
      cases hr : e (some r) with
      | none => cases e.injective (hr.trans henone.symm)
      | some s =>
        exact (hpte (some r) none).trans (by rw [hr, henone, pairType_mPointed_some_none])
    rcases hal Z.toD (by simp [Z, vertexCount_toD, Model.card]) hclZ hZM with
      h3 | h0 | h1 | h0' | h1'
    · left
      have hcl3 : SubLE (dClique (m + 1)) Z.toD := h3 ▸ subLE_refl Z.toD
      rcases (subLE_dClique_iff (by omega) Z).1 hcl3 with ⟨q, hq, hlq, hpq⟩
      have hsurj : Function.Surjective q :=
        ((Fintype.bijective_iff_injective_and_card q).2 ⟨hq, by simp [Z]⟩).2
      rcases hsurj none with ⟨bn, hbn⟩
      refine ⟨by have := hlq bn; rwa [hbn] at this, fun r => ?_⟩
      rcases hsurj (some r) with ⟨br, hbr⟩
      have := hpq br bn (fun e => by subst e; cases hbr.symm.trans hbn)
      rwa [hbr, hbn] at this
    · exact Or.inr (Or.inl (hpt false 0 (by simp) h0))
    · exact Or.inr (Or.inr (hpt false 1 (by simp) h1))
    · exact Or.inr (Or.inl (hpt true 0 (by simp) h0'))
    · exact Or.inr (Or.inr (hpt true 1 (by simp) h1'))
  -- Compare any `x : Fin a` with `x₀ := ⟨0, _⟩` via an `m`-subset containing both.
  let x₀ : Fin a := ⟨0, by omega⟩
  have hconst : ∀ x : Fin a, pairType M (C x) v = pairType M (C x₀) v := by
    intro x
    by_cases hxx : x = x₀
    · subst hxx; rfl
    · let x₁ : Fin a := ⟨1, by omega⟩
      let σ : Equiv.Perm (Fin a) := Equiv.swap x₁ x
      let ι : Fin m → Fin a := fun r => σ ⟨r.val, by omega⟩
      have hι : Function.Injective ι := fun r s e =>
        Fin.ext (by simpa using congr_arg Fin.val (σ.injective e))
      have hι0 : ι ⟨0, by omega⟩ = x₀ := Equiv.swap_apply_of_ne_of_ne
        (by simp [x₁, Fin.ext_iff]) (Ne.symm hxx)
      have hι1 : ι ⟨1, by omega⟩ = x := Equiv.swap_apply_left x₁ x
      rcases hsub ι hι with ⟨_, h3⟩ | h0 | h1
      · rw [← hι1, ← hι0, h3 _, h3 _]
      · rw [← hι1, ← hι0, h0 _, h0 _]
      · rw [← hι1, ← hι0, h1 _, h1 _]
  rcases hsub (fun r => ⟨r.val,
    by omega⟩) (fun r s e => Fin.ext (by simpa using congr_arg Fin.val e)) with
    ⟨hlv, h3⟩ | h0 | h1
  · exact Or.inl ⟨hlv, fun x => (hconst x).trans (h3 ⟨0, by omega⟩)⟩
  · exact Or.inr (Or.inl fun x => (hconst x).trans (h0 ⟨0, by omega⟩))
  · exact Or.inr (Or.inr fun x => (hconst x).trans (h1 ⟨0, by omega⟩))

private def bumpTail {k : ℕ} (a : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    Fin (k - i.val + 1) → ℕ :=
  fun r => if r.val = 0 then a i + 1 else a ⟨i.val + r.val, by omega⟩

private lemma bumpTail_pos {k : ℕ} {a : Fin (k + 1) → ℕ} (ha : ∀ j, 0 < a j) (i : Fin (k + 1)) :
    ∀ r, 0 < bumpTail a i r := fun r => by
  unfold bumpTail; split_ifs
  · omega
  · exact ha _

private lemma clusterExt_phi_decomp {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ)
    {k m : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i) (hmono : StrictMono a)
    (hm3 : 3 ≤ m) (ha0 : m + 1 ≤ a 0) (U : Model) (hmU : U.card < m)
    (conn : Fin (k + 1) → U.V → Bool) :
    ∃ (U' : Model) (conn' : Fin (k + 1) → U'.V → Bool),
      U'.card = U.card ∧
        φ (mClusterExt a ha U conn).toD = (mClusterExt a ha U' conn').toD := by
  let E := mClusterExt a ha U conn
  have hai_ge : ∀ i : Fin (k + 1), m + 1 ≤ a i := fun i =>
    le_trans ha0 (if h : (0 : Fin (k + 1)) = i then by rw [h]
      else le_of_lt (hmono (Nat.pos_of_ne_zero fun e => h (Fin.ext e).symm)))
  -- 1. `E` avoids `dCluster (bumpTail a i)` for every `i`.
  have hno_bump : ∀ i : Fin (k + 1),
    ¬ SubLE (dCluster (bumpTail a i) (bumpTail_pos ha i)) E.toD := by
    intro i hle
    rcases (model_subLE_iff _ E).1 hle with ⟨f, hf, hfa⟩
    have hpt : ∀ p q, pairType (mCluster (bumpTail a i) (bumpTail_pos ha i)) p q =
        pairType E (f p) (f q) := fun p q => by
      simp only [pairType, pbool_congr (hfa p q), pbool_congr (hfa q p)]
    have hcomp : ∀ r : Fin (k - i.val + 1), ∃ j : Fin (k + 1),
        i < j ∧ ∀ x, (∃ y, f ⟨r, x⟩ = Sum.inl ⟨j, y⟩) := by
      intro r
      have hbr : U.card < bumpTail a i r := by
        unfold bumpTail; split_ifs
        · have := hai_ge i; omega
        · have := hai_ge ⟨i.val + r.val, by omega⟩; omega
      rcases clique_in_clusterExt hbr (f := fun x => f ⟨r, x⟩)
        (fun x y e => eq_of_heq (Sigma.mk.inj_iff.1 (hf e)).2)
        (fun x y hxy => (hpt _ _).symm.trans ((pairType_eq_three_iff _ _ _).2
          ⟨⟨rfl, Fin.val_ne_of_ne hxy⟩, ⟨rfl, Fin.val_ne_of_ne hxy.symm⟩⟩)) with ⟨j, g, hg, hfg⟩
      have hcard_le : bumpTail a i r ≤ a j := by
        simpa using Fintype.card_le_of_injective g hg
      have hij : i < j := by
        by_contra hle_ji
        have hji : j ≤ i := le_of_not_gt hle_ji
        have haj : a j ≤ a i := hmono.monotone hji
        unfold bumpTail at hcard_le; split_ifs at hcard_le with hr0
        · omega
        · have : a i < a ⟨i.val + r.val, by omega⟩ := hmono (show i < ⟨_, _⟩ by
            change i.val < i.val + r.val; omega)
          omega
      exact ⟨j, hij, fun x => ⟨g x, hfg x⟩⟩
    let jOf : Fin (k - i.val + 1) → {j : Fin (k + 1) // i < j} := fun r =>
      ⟨Classical.choose (hcomp r), (Classical.choose_spec (hcomp r)).1⟩
    have hj_inj : Function.Injective jOf := by
      intro r₁ r₂ e
      by_contra hne
      have hj12 : (jOf r₁).1 = (jOf r₂).1 := congr_arg Subtype.val e
      rcases (Classical.choose_spec (hcomp r₁)).2 ⟨0, bumpTail_pos ha i r₁⟩ with ⟨y₁, hy₁⟩
      rcases (Classical.choose_spec (hcomp r₂)).2 ⟨0, bumpTail_pos ha i r₂⟩ with ⟨y₂, hy₂⟩
      change f _ = Sum.inl ⟨(jOf r₁).1, y₁⟩ at hy₁
      change f _ = Sum.inl ⟨(jOf r₂).1, y₂⟩ at hy₂
      let p₁ : (mCluster (bumpTail a i) (bumpTail_pos ha i)).V :=
        ⟨r₁, ⟨0, bumpTail_pos ha i r₁⟩⟩
      let p₂ : (mCluster (bumpTail a i) (bumpTail_pos ha i)).V :=
        ⟨r₂, ⟨0, bumpTail_pos ha i r₂⟩⟩
      have hp0 : pairType E (f p₁) (f p₂) = 0 :=
        (hpt p₁ p₂).symm.trans ((pairType_eq_zero_iff _ _ _).2
          ⟨fun h => hne h.1, fun h => hne h.1.symm⟩)
      by_cases hy : y₁.val = y₂.val
      · have hfeq : f p₁ = f p₂ := by
          rw [hy₁, hy₂]
          exact congr_arg Sum.inl (Sigma.ext hj12 ((Fin.heq_ext_iff (congr_arg a hj12)).2 hy))
        exact hne (congr_arg Sigma.fst (hf hfeq))
      · rw [show f p₁ = _ from hy₁, show f p₂ = _ from hy₂] at hp0
        exact ((pairType_eq_zero_iff E _ _).1 hp0).1 ⟨hj12, hy⟩
    -- `{j : Fin (k + 1) // i < j}` has card `k - i.val < k - i.val + 1`.
    let toFin : {j : Fin (k + 1) // i < j} → Fin (k - i.val) := fun ⟨j, hj⟩ =>
      ⟨j.val - (i.val + 1), by have := j.isLt; have : i.val < j.val := hj; omega⟩
    have hto : Function.Injective toFin := fun ⟨j₁, h1⟩ ⟨j₂, h2⟩ e => by
      have hv : j₁.val - (i.val + 1) = j₂.val - (i.val + 1) := congr_arg Fin.val e
      have g1 : i.val < j₁.val := h1
      have g2 : i.val < j₂.val := h2
      exact Subtype.ext (Fin.ext (show j₁.val = j₂.val by omega))
    have := Fintype.card_le_of_injective (toFin ∘ jOf)
      (hto.comp hj_inj)
    simp only [Fintype.card_fin] at this; omega
  -- 2. Transfer `SubLE (dCluster a ha)`, `AllowedExt m`, and `¬ SubLE (dCluster (bumpTail a i))`
  -- to `M'` representing `φ E.toD`.
  rcases exists_model (φ E.toD) with ⟨M', hM'⟩
  let _ : Fintype M'.V := M'.instFin
  let _ : DecidableEq M'.V := Classical.decEq M'.V
  have hclE : SubLE (dCluster a ha) E.toD := (model_subLE_iff _ E).2
    ⟨Sum.inl, Sum.inl_injective, fun _ _ => Iff.rfl⟩
  have hclM' : SubLE (dCluster a ha) M'.toD := by
    rw [hM']; exact (aut_subLE_of_fix (fix_dCluster hφ a ha) E.toD).2 hclE
  have halM' : AllowedExt m M'.toD := by
    rw [hM']; exact (aut_allowedExt_iff hφ (by omega) E.toD).2
      (allowedExt_clusterExt a ha U conn hmU (by omega))
  have hnoM' : ∀ i, ¬ SubLE (dCluster (bumpTail a i) (bumpTail_pos ha i)) M'.toD := fun i h => by
    rw [hM'] at h
    exact hno_bump i ((aut_subLE_of_fix (fix_dCluster hφ _ _) E.toD).1 h)
  rcases (model_subLE_iff (mCluster a ha) M').1 hclM' with ⟨f, hf, hfa⟩
  have hcardM' : M'.card = (∑ i, a i) + U.card := by
    rw [← vertexCount_toD, hM', aut_vertexCount, vertexCount_toD, mClusterExt_card]
  -- Define `U'` as the induced submodel on `S := {v : M'.V | ∀ p, f p ≠ v}`.
  let S : Set M'.V := {v | ∀ p, f p ≠ v}
  let im : Finset M'.V := Finset.univ.image f
  have him : im.card = ∑ i, a i := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_sigma]; simp
  have hScard : (Finset.univ \ im).card = U.card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ im)
    rw [him, Finset.card_univ] at this
    change Fintype.card M'.V = _ at hcardM'; omega
  have hSne : S.Nonempty := by
    rcases Finset.card_pos.1 (hScard.symm ▸ U.card_pos) with ⟨v, hv⟩
    exact ⟨v, fun p hp =>
      (Finset.mem_sdiff.1 hv).2 (hp ▸ Finset.mem_image_of_mem f (Finset.mem_univ p))⟩
  let U' := M'.induce S hSne
  have hU'card : U'.card = U.card := by
    let _ : Fintype U'.V := U'.instFin
    rw [← hScard, ← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun ⟨v, hv⟩ => ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ v, ?_⟩⟩,
      fun ⟨v, hv⟩ => ⟨v, fun p hp => (Finset.mem_sdiff.1 hv).2
        (hp ▸ Finset.mem_image_of_mem f (Finset.mem_univ p))⟩,
      fun _ => rfl, fun _ => rfl⟩
    intro hmem; rcases Finset.mem_image.1 hmem with ⟨p, _, hp⟩; exact hv p hp
  -- For every `v ∈ S` and `i : Fin (k + 1)`, `pairType M' (f ⟨i, x⟩) v` is uniformly `0` or `1`.
  have hlf : ∀ i x, loopBit M' (f ⟨i, x⟩) = false := fun i x =>
    (pbool_eq_false_iff _).2 (mt (hfa _ _).2 fun e => e.2 rfl)
  have hpf3 : ∀ i (x y : Fin (a i)), x ≠ y → pairType M' (f ⟨i, x⟩) (f ⟨i, y⟩) = 3 :=
    fun i x y hxy => (pairType_eq_three_iff M' _ _).2
      ⟨(hfa _ _).1 ⟨rfl, Fin.val_ne_of_ne hxy⟩, (hfa _ _).1 ⟨rfl, Fin.val_ne_of_ne hxy.symm⟩⟩
  have hpf0 : ∀ {i j} (hij : i ≠ j) x y, pairType M' (f ⟨i, x⟩) (f ⟨j, y⟩) = 0 :=
    fun {i j} hij x y => (pairType_eq_zero_iff M' _ _).2
      ⟨fun e => hij ((hfa _ _).2 e).1, fun e => hij.symm ((hfa _ _).2 e).1⟩
  have hunif : ∀ (u : U'.V) (i : Fin (k + 1)),
      (∀ x, pairType M' (f ⟨i, x⟩) u.1 = 0) ∨ (∀ x, pairType M' (f ⟨i, x⟩) u.1 = 1) := by
    intro ⟨v, hv⟩
    -- Prove no `i` has `loopBit v = false ∧ ∀ x, pairType (f ⟨i, x⟩) v = 3`, by descending
    -- induction on `k - i.val`.
    have hno3 : ∀ d : ℕ, ∀ i : Fin (k + 1), k - i.val = d →
        ¬ (loopBit M' v = false ∧ ∀ x, pairType M' (f ⟨i, x⟩) v = 3) := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro i hd ⟨hlv, h3i⟩
        -- For every `j > i`, by IH `v` does not extend `C_j` to a clique, so `(C_j, v)` is
        -- uniformly `0` or `1`; and `1` is ruled out by `AllowedExt m` on `(m - 1)` of `C_i` + `v`
        -- plus one vertex of `C_j`!
        have h0_gt : ∀ j : Fin (k + 1), i < j → ∀ y : Fin (a j), pairType M' (f ⟨j, y⟩) v = 0 := by
          intro j hij
          have hj_unif := uniform_of_allowedExt (by omega)
            (le_trans (by omega) (hai_ge j)) halM'
            (C := fun y => f ⟨j, y⟩) (fun x y e => eq_of_heq (Sigma.mk.inj_iff.1 (hf e)).2)
            (hlf j) (hpf3 j) (fun y => hv ⟨j, y⟩)
          rcases hj_unif with h3j | h0j | h1j
          · exact (ih (k - j.val) (by have : i.val < j.val := hij; omega) j rfl h3j).elim
          · exact h0j
          · exfalso
            -- Build an `m`-clique `K` from `m - 1` vertices of `C_i` plus `v`, and test `w = f
            -- ⟨j, 0⟩`.
            let K : Fin (m - 1 + 1) → M'.V := Fin.lastCases v
              (fun r : Fin (m - 1) => f ⟨i, ⟨r.val, by have := hai_ge i; omega⟩⟩)
            have hK : Function.Injective K := by
              intro r; refine Fin.lastCases ?_ (fun r' => ?_) r <;>
                intro s <;> refine Fin.lastCases ?_ (fun s' => ?_) s <;> intro e
              · rfl
              · simp only [K, Fin.lastCases_last, Fin.lastCases_castSucc] at e
                exact (hv _ e.symm).elim
              · simp only [K, Fin.lastCases_last, Fin.lastCases_castSucc] at e
                exact (hv _ e).elim
              · simp only [K, Fin.lastCases_castSucc] at e
                have := congr_arg Fin.val (eq_of_heq (Sigma.mk.inj_iff.1 (hf e)).2)
                exact congr_arg Fin.castSucc (Fin.ext this)
            have hlK : ∀ r, loopBit M' (K r) = false := fun r =>
              Fin.lastCases (by simpa [K] using hlv) (fun r' => by simpa [K] using hlf i _) r
            have hpK : ∀ r s, r ≠ s → pairType M' (K r) (K s) = 3 := by
              intro r; refine Fin.lastCases ?_ (fun r' => ?_) r <;>
                intro s <;> refine Fin.lastCases ?_ (fun s' => ?_) s <;> intro hrs
              · exact (hrs rfl).elim
              · simp only [K, Fin.lastCases_last, Fin.lastCases_castSucc]
                exact (pairType_symm M' _ v).trans (by rw [h3i _]; rfl)
              · simp only [K, Fin.lastCases_last, Fin.lastCases_castSucc]; exact h3i _
              · simp only [K, Fin.lastCases_castSucc]
                exact hpf3 i _ _ fun e => hrs (congr_arg Fin.castSucc
                  (Fin.ext (by simpa using congr_arg Fin.val e)))
            let w := f ⟨j, ⟨0, ha j⟩⟩
            have hKw : ∀ r, K r ≠ w := fun r => Fin.lastCases
              (by simp only [K, Fin.lastCases_last]; exact fun e => hv _ e.symm)
              (fun r' => by simp only [K, Fin.lastCases_castSucc]
                            exact fun e => (ne_of_lt hij) (congr_arg Sigma.fst (hf e))) r
            have hvw2 : pairType M' (K (Fin.last (m - 1))) w = 2 := by
              have hlast : K (Fin.last (m - 1)) = v := Fin.lastCases_last
              rw [hlast]
              exact (pairType_symm M' w v).trans (by rw [h1j _]; rfl)
            have hmm : m = m - 1 + 1 := by omega
            have hK' : Function.Injective (fun r : Fin m => K (Fin.cast hmm r)) :=
              hK.comp (Fin.castOrderIso hmm).injective
            rcases uniform_of_allowedExt (m := m) (a := m) (by omega) le_rfl halM'
              (C := fun r : Fin m => K (Fin.cast hmm r)) hK'
              (fun r => hlK _) (fun r s hrs => hpK _ _ ((Fin.castOrderIso hmm).injective.ne hrs))
              (fun r => hKw _) with ⟨_, h3⟩ | h0 | h1
            · have := h3 ⟨m - 1, by omega⟩
              change pairType M' (K (Fin.last (m - 1))) w = 3 at this
              cases hvw2.symm.trans this
            · have := h0 ⟨m - 1, by omega⟩
              change pairType M' (K (Fin.last (m - 1))) w = 0 at this
              cases hvw2.symm.trans this
            · have := h1 ⟨m - 1, by omega⟩
              change pairType M' (K (Fin.last (m - 1))) w = 1 at this
              cases hvw2.symm.trans this
        -- Now `(C_i ∪ {v}, C_{i+1}, ..., C_k)` embeds `dCluster (bumpTail a i)` into `M'`!
        apply hnoM' i
        let g : (mCluster (bumpTail a i) (bumpTail_pos ha i)).V → M'.V := fun ⟨r, x⟩ =>
          if hr : r.val = 0 then
            if hx : x.val < a i then f ⟨i, ⟨x.val, hx⟩⟩ else v
          else f ⟨⟨i.val + r.val, by omega⟩,
            ⟨x.val, by have := x.isLt; simp only [bumpTail, if_neg hr] at this; exact this⟩⟩
        have hg_cases : ∀ p, (p.1.val = 0 ∧ p.2.val = a i ∧ g p = v) ∨
            (p.1.val = 0 ∧ ∃ y : Fin (a i), y.val = p.2.val ∧ g p = f ⟨i, y⟩) ∨
            (p.1.val ≠ 0 ∧ ∃ y : Fin (a ⟨i.val + p.1.val, by omega⟩),
              y.val = p.2.val ∧ g p = f ⟨⟨i.val + p.1.val, by omega⟩, y⟩) := by
          rintro ⟨r, x⟩
          by_cases hr : r.val = 0
          · by_cases hx : x.val < a i
            · exact Or.inr (Or.inl ⟨hr, ⟨x.val, hx⟩, rfl,
                by { dsimp only [g]; rw [dif_pos hr, dif_pos hx] }⟩)
            · have hxa : x.val = a i := by
                have := x.isLt; simp only [bumpTail, if_pos hr] at this; omega
              exact Or.inl ⟨hr, hxa, by { dsimp only [g]; rw [dif_pos hr, dif_neg hx] }⟩
          · exact Or.inr (Or.inr ⟨hr, ⟨x.val, by
              have := x.isLt; simp only [bumpTail, if_neg hr] at this; exact this⟩,
              rfl, by { dsimp only [g]; rw [dif_neg hr] }⟩)
        refine (model_subLE_iff _ M').2 ⟨g, ?_, ?_⟩
        · intro p₁ p₂ he
          rcases hg_cases p₁ with ⟨r1, x1, g1⟩ | ⟨r1, y1, hy1, g1⟩ | ⟨r1, y1, hy1, g1⟩ <;>
            rcases hg_cases p₂ with ⟨r2, x2, g2⟩ | ⟨r2, y2, hy2, g2⟩ | ⟨r2, y2, hy2, g2⟩
          · have hr : p₁.1 = p₂.1 := Fin.ext (r1.trans r2.symm)
            rcases p₁ with ⟨a1, b1⟩; rcases p₂ with ⟨a2, b2⟩
            dsimp only at hr x1 x2; subst hr
            exact Sigma.ext rfl (heq_of_eq (Fin.ext (x1.trans x2.symm)))
          · exact (hv _ (g2.symm.trans (he.symm.trans g1))).elim
          · exact (hv _ (g2.symm.trans (he.symm.trans g1))).elim
          · exact (hv _ (g1.symm.trans (he.trans g2))).elim
          · have hr : p₁.1 = p₂.1 := Fin.ext (r1.trans r2.symm)
            have hy : y1.val = y2.val :=
              congr_arg Fin.val (eq_of_heq (Sigma.mk.inj_iff.1 (hf (g1.symm.trans (he.trans
                g2)))).2)
            rcases p₁ with ⟨a1, b1⟩; rcases p₂ with ⟨a2, b2⟩
            dsimp only at hr hy1 hy2; subst hr
            exact Sigma.ext rfl (heq_of_eq (Fin.ext (hy1.symm.trans (hy.trans hy2))))
          · have := congr_arg (fun z => z.1.val) (hf (g1.symm.trans (he.trans g2)))
            dsimp only at this; omega
          · exact (hv _ (g1.symm.trans (he.trans g2))).elim
          · have := congr_arg (fun z => z.1.val) (hf (g1.symm.trans (he.trans g2)))
            dsimp only at this; omega
          · have hfst := congr_arg (fun z => z.1.val) (hf (g1.symm.trans (he.trans g2)))
            dsimp only at hfst
            have hr : p₁.1 = p₂.1 := Fin.ext (by omega)
            rcases p₁ with ⟨a1, b1⟩; rcases p₂ with ⟨a2, b2⟩
            dsimp only at hr hy1 hy2; subst hr
            have hy : y1.val = y2.val :=
              congr_arg Fin.val (eq_of_heq (Sigma.mk.inj_iff.1 (hf (g1.symm.trans (he.trans
                g2)))).2)
            exact Sigma.ext rfl (heq_of_eq (Fin.ext (hy1.symm.trans (hy.trans hy2))))
        · intro p₁ p₂
          change (p₁.1 = p₂.1 ∧ p₁.2.val ≠ p₂.2.val) ↔ M'.adj (g p₁) (g p₂)
          rcases hg_cases p₁ with ⟨r1, x1, g1⟩ | ⟨r1, y1, hy1, g1⟩ | ⟨r1, y1, hy1, g1⟩ <;>
            rcases hg_cases p₂ with ⟨r2, x2, g2⟩ | ⟨r2, y2, hy2, g2⟩ | ⟨r2, y2, hy2, g2⟩
          · rw [g1, g2, x1, x2]
            have : ¬ M'.adj v v := by simpa using (loopBit_eq_iff M' v false).1 hlv
            simp [this]
          · rw [g1, g2, Fin.ext_iff, r1, r2, x1, ← hy2]
            simp [y2.isLt.ne', ((pairType_eq_three_iff M' _ v).1 (h3i y2)).2]
          · rw [g1, g2, Fin.ext_iff, r1]
            have hlt2 : i < ⟨i.val + p₂.1.val, by omega⟩ := by
              change i.val < i.val + p₂.1.val; omega
            have h0 := ((pairType_eq_zero_iff M' _ v).1 (h0_gt _ hlt2 y2)).2
            exact ⟨fun h => (r2 h.1.symm).elim, fun h => (h0 h).elim⟩
          · rw [g1, g2, Fin.ext_iff, r1, r2, x2, ← hy1]
            simp [y1.isLt.ne, ((pairType_eq_three_iff M' _ v).1 (h3i y1)).1]
          · rw [g1, g2, ← hfa, Fin.ext_iff, r1, r2, ← hy1, ← hy2]; simp
          · rw [g1, g2, ← hfa, Fin.ext_iff, r1]
            have hne : i ≠ ⟨i.val + p₂.1.val, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
            exact ⟨fun h => (r2 h.1.symm).elim, fun h => (hne h.1).elim⟩
          · rw [g1, g2, Fin.ext_iff, r2]
            have hlt1 : i < ⟨i.val + p₁.1.val, by omega⟩ := by
              change i.val < i.val + p₁.1.val; omega
            have h0 := ((pairType_eq_zero_iff M' _ v).1 (h0_gt _ hlt1 y1)).1
            exact ⟨fun h => (r1 h.1).elim, fun h => (h0 h).elim⟩
          · rw [g1, g2, ← hfa, Fin.ext_iff, r2]
            have hne : (⟨i.val + p₁.1.val, by omega⟩ : Fin (k + 1)) ≠ i :=
              Fin.ne_of_val_ne (by dsimp; omega)
            exact ⟨fun h => (r1 h.1).elim, fun h => (hne h.1).elim⟩
          · rw [g1, g2, ← hfa, Fin.ext_iff, ← hy1, ← hy2]
            exact and_congr_left' (by simp [Fin.ext_iff])
    intro i
    rcases uniform_of_allowedExt (by omega) (le_trans (by omega) (hai_ge i)) halM'
      (C := fun x => f ⟨i, x⟩) (fun x y e => eq_of_heq (Sigma.mk.inj_iff.1 (hf e)).2)
      (hlf i) (hpf3 i) (fun x => hv ⟨i, x⟩) with h3 | h0 | h1
    · exact (hno3 (k - i.val) i rfl h3).elim
    · exact Or.inl h0
    · exact Or.inr h1
  let conn' : Fin (k + 1) → U'.V → Bool := fun i u =>
    pbool (M'.adj (f ⟨i, ⟨0, ha i⟩⟩) u.1)
  refine ⟨U', conn', hU'card, hM'.symm.trans ((eq_of_subLE_of_vertexCount_eq ?_ ?_).symm)⟩
  · refine (model_subLE_iff (mClusterExt a ha U' conn') M').2
      ⟨Sum.elim f Subtype.val, ?_, ?_⟩
    · rintro (p | u) (q | v) e
      · exact congr_arg Sum.inl (hf e)
      · exact (v.2 p e).elim
      · exact (u.2 q e.symm).elim
      · exact congr_arg Sum.inr (Subtype.ext e)
    · rintro (⟨i, x⟩ | u) (⟨j, y⟩ | v)
      · exact hfa ⟨i, x⟩ ⟨j, y⟩
      · change conn' i v = true ↔ M'.adj (f ⟨i, x⟩) v.1
        rcases hunif v i with h0 | h1
        · have n0 := ((pairType_eq_zero_iff M' _ _).1 (h0 ⟨0, ha i⟩)).1
          have nx := ((pairType_eq_zero_iff M' _ _).1 (h0 x)).1
          simp [conn', (pbool_eq_false_iff _).2 n0, nx]
        · have e0 := ((pairType_eq_one_iff M' _ _).1 (h1 ⟨0, ha i⟩)).1
          have ex := ((pairType_eq_one_iff M' _ _).1 (h1 x)).1
          simp [conn', (pbool_eq_true_iff _).2 e0, ex]
      · change False ↔ M'.adj u.1 (f ⟨j, y⟩)
        rcases hunif u j with h0 | h1
        · simp [((pairType_eq_zero_iff M' _ _).1 (h0 y)).2]
        · simp [((pairType_eq_one_iff M' _ _).1 (h1 y)).2]
      · exact Iff.rfl
  · rw [vertexCount_toD, vertexCount_toD, mClusterExt_card, hU'card, hcardM']

private noncomputable def dF1 {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i)
    (S : Fin (k + 1) → Bool) (b : Bool) : D :=
  (mClusterExt a ha (mLoop b) fun i _ => S i).toD

private lemma subLE_dF1_clusterExt_iff {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i)
    (hmono : StrictMono a) (S : Fin (k + 1) → Bool) (b : Bool)
    (U : Model) (ha0 : U.card < a 0) (conn : Fin (k + 1) → U.V → Bool) :
    SubLE (dF1 a ha S b) (mClusterExt a ha U conn).toD ↔
      ∃ u : U.V, loopBit U u = b ∧ ∀ i, conn i u = S i := by
  let E := mClusterExt a ha U conn
  constructor
  · intro hle
    rcases (model_subLE_iff _ E).1 hle with ⟨f, hf, hfa⟩
    have hpt : ∀ p q, pairType (mClusterExt a ha (mLoop b) fun i _ => S i) p q =
        pairType E (f p) (f q) := fun p q => by
      simp only [pairType, pbool_congr (hfa p q), pbool_congr (hfa q p)]
    -- Each component `i` maps into some component `g i` with `a i ≤ a (g i)`, so `i ≤ g i`,
    -- forcing `g = id` on `Fin (k + 1)`!
    have hcomp : ∀ i : Fin (k + 1), ∃ (j : Fin (k + 1)) (h : Fin (a i) → Fin (a j)),
        Function.Injective h ∧ ∀ x, f (Sum.inl ⟨i, x⟩) = Sum.inl ⟨j, h x⟩ := fun i =>
      clique_in_clusterExt (lt_of_lt_of_le ha0 (hmono.monotone (Fin.zero_le i)))
        (fun x y e => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj (hf e))).2)
        (fun x y hxy => (hpt _ _).symm.trans ((pairType_eq_three_iff _ _ _).2
          ⟨⟨rfl, Fin.val_ne_of_ne hxy⟩, ⟨rfl, Fin.val_ne_of_ne hxy.symm⟩⟩))
    let g : Fin (k + 1) → Fin (k + 1) := fun i => Classical.choose (hcomp i)
    have hgle : ∀ i, i ≤ g i := fun i => by
      rcases Classical.choose_spec (hcomp i) with ⟨h, hh, _⟩
      have : a i ≤ a (g i) := by simpa using Fintype.card_le_of_injective h hh
      exact hmono.le_iff_le.1 this
    have hginj : Function.Injective g := by
      intro i₁ i₂ e
      by_contra hne
      rcases Classical.choose_spec (hcomp i₁) with ⟨h₁, _, hf₁⟩
      rcases Classical.choose_spec (hcomp i₂) with ⟨h₂, _, hf₂⟩
      have h1 := hf₁ ⟨0, ha i₁⟩; have h2 := hf₂ ⟨0, ha i₂⟩
      change f _ = Sum.inl ⟨g i₁, _⟩ at h1; change f _ = Sum.inl ⟨g i₂, _⟩ at h2
      by_cases hv : (h₁ ⟨0, ha i₁⟩).val = (h₂ ⟨0, ha i₂⟩).val
      · have : f (Sum.inl ⟨i₁, ⟨0, ha i₁⟩⟩) = f (Sum.inl ⟨i₂, ⟨0, ha i₂⟩⟩) :=
          h1.trans ((congr_arg Sum.inl (Sigma.ext e
            ((Fin.heq_ext_iff (congr_arg a e)).2 hv))).trans h2.symm)
        exact hne (congr_arg Sigma.fst (Sum.inl.inj (hf this)))
      · have hp0 : pairType E (f (Sum.inl ⟨i₁, ⟨0, ha i₁⟩⟩)) (f (Sum.inl ⟨i₂, ⟨0, ha i₂⟩⟩)) = 0 :=
          (hpt _ _).symm.trans ((pairType_eq_zero_iff _ _ _).2
            ⟨fun c => hne c.1, fun c => hne c.1.symm⟩)
        rw [h1, h2] at hp0
        exact ((pairType_eq_zero_iff E _ _).1 hp0).1 ⟨e, hv⟩
    have hgid : ∀ i, g i = i := by
      -- Since `∑ i, i.val = ∑ i, (g i).val` and `i.val ≤ (g i).val` for all `i`, equality holds.
      let gEq : Equiv.Perm (Fin (k + 1)) :=
        Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hginj, rfl⟩)
      have hsum : ∑ i : Fin (k + 1), (g i).val = ∑ i : Fin (k + 1), i.val :=
        Fintype.sum_equiv gEq _ _ fun _ => rfl
      intro i
      by_contra hne
      have hlt : i.val < (g i).val := lt_of_le_of_ne (hgle i) (Fin.val_ne_of_ne (Ne.symm hne))
      exact (ne_of_lt (Finset.sum_lt_sum (f := fun j : Fin (k + 1) => j.val)
        (g := fun j : Fin (k + 1) => (g j).val) (fun j _ => hgle j)
        ⟨i, Finset.mem_univ i, hlt⟩)) hsum.symm
    -- Hence `Sum.inl` exhausts `Σ i, Fin (a i)`, so `f (Sum.inr 0) = Sum.inr u`!
    cases hfr : f (Sum.inr 0) with
    | inl y =>
      rcases Classical.choose_spec (hcomp y.1) with ⟨h, hh, hfh⟩
      have hgy : g y.1 = y.1 := hgid y.1
      let h' : Fin (a y.1) → Fin (a y.1) := fun x => Fin.cast (congr_arg a hgy) (h x)
      have hsurj : Function.Surjective h' :=
        ((Fintype.bijective_iff_injective_and_card h').2
          ⟨fun x z e => hh (Fin.ext (by simpa [h'] using congr_arg Fin.val e)), rfl⟩).2
      rcases hsurj y.2 with ⟨x, hx⟩
      have hfx : f (Sum.inl ⟨y.1, x⟩) = Sum.inl y := by
        have := hfh x; change f _ = Sum.inl ⟨g y.1, h x⟩ at this
        rw [this]; rcases y with ⟨iy, vy⟩; dsimp only at hgy hx ⊢
        refine congr_arg Sum.inl (Sigma.ext hgy ((Fin.heq_ext_iff (congr_arg a hgy)).2 ?_))
        exact congr_arg Fin.val hx
      cases hf (hfx.trans hfr.symm)
    | inr u =>
      refine ⟨u, ?_, fun i => ?_⟩
      · have hl := (pbool_congr (hfa (Sum.inr 0) (Sum.inr 0))).symm.trans (loopBit_mLoop b 0)
        rwa [hfr] at hl
      · rcases Classical.choose_spec (hcomp i) with ⟨h, _, hfh⟩
        have h1 := hfh ⟨0, ha i⟩; change f _ = Sum.inl ⟨g i, _⟩ at h1
        have hp := hpt (Sum.inl ⟨i, ⟨0, ha i⟩⟩) (Sum.inr 0)
        rw [pairType_clusterExt_inl_inr, h1, hfr, pairType_clusterExt_inl_inr] at hp
        change (if S i = true then (1 : Fin 4) else 0) = if conn (g i) u = true then 1 else 0 at hp
        rw [hgid i] at hp
        cases hs : S i <;> cases hc : conn i u <;> rw [hs, hc] at hp <;> first | rfl | cases hp
  · rintro ⟨u, hlu, hcu⟩
    refine (model_subLE_iff _ E).2 ⟨Sum.map id fun _ => u, ?_, ?_⟩
    · rintro (p | i) (q | j) e
      · exact congr_arg Sum.inl (Sum.inl.inj e)
      · cases e
      · cases e
      · exact congr_arg Sum.inr (Subsingleton.elim (α := Fin 1) i j)
    · rintro (x | i) (y | j)
      · exact Iff.rfl
      · change S x.1 = true ↔ conn x.1 u = true; rw [hcu x.1]
      · exact Iff.rfl
      · simpa using ((loopBit_eq_iff U u b).1 hlu).symm

private abbrev mInStar (r : ℕ) : Model :=
  ⟨Option (Fin r), inferInstance, ⟨none⟩, fun u v =>
    match u, v with | some _, none => True | _, _ => False⟩

private noncomputable def dInStar (r : ℕ) : D := (mInStar r).toD

private lemma fix_dInStar {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) :
    ∀ r : ℕ, 1 ≤ r → φ (dInStar r) = dInStar r := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    by_cases hk0 : k = 0
    · subst hk0
      have heq : dInStar 1 = dHom2 false 1 := eq_of_subLE_of_vertexCount_eq
        ((model_subLE_iff (mInStar 1) (mHom2 false 1)).2
          ⟨Option.elim' (1 : Fin 2) fun _ => (0 : Fin 2), by
            rintro (_ | a) (_ | b) e
            · rfl
            · cases e
            · cases e
            · exact congr_arg some (Subsingleton.elim (α := Fin 1) a b),
           fun a b => by cases a <;> cases b <;> simp [fstBit, sndBit]⟩)
        (by simp [dInStar, vertexCount_toD, Model.card, vertexCount_dHom2])
      rw [heq]; exact hφ.2.1 false 1
    · by_cases hk1 : k = 1
      · subst hk1
        have heq : dInStar 2 = dStarIn false := (eq_of_subLE_of_vertexCount_eq
          ((subLE_dStarIn_iff false (mInStar 2)).2
            ⟨none, some 0, some 1, by simp, by simp, fun e => by { cases e },
             (loopBit_eq_iff _ _ false).2 (by simp), (loopBit_eq_iff _ _ false).2 (by simp),
             (loopBit_eq_iff _ _ false).2 (by simp),
             (pairType_eq_one_iff _ _ _).2 ⟨trivial, by simp⟩,
             (pairType_eq_one_iff _ _ _).2 ⟨trivial, by simp⟩,
             (pairType_eq_zero_iff _ _ _).2 ⟨by simp, by simp⟩⟩)
          (by simp [vertexCount_toD, Model.card, vertexCount_dStarIn])).symm
        rw [heq]; exact (hφ.2.2.2 false).2
      · -- `k ≥ 2`: conjugate `φ` by `α₀ = actNHom (elemZ 0)` sends `dInStar r` to `dPointed r
        -- false 1`!
        have ihk : φ (dInStar k) = dInStar k := ih (by omega)
        have char : ∀ x : D, x = dInStar (k + 1) ↔
            vertexCount x = k + 2 ∧ IsHom false x ∧
            ∀ y : D, vertexCount y = k + 1 →
              (SubLE y x ↔ y = dIndep (k + 1) ∨ y = dInStar k) := by
          intro x; constructor
          · rintro rfl
            refine ⟨by simp [dInStar, vertexCount_toD, Model.card],
              (isHom_toD_iff false _).2 fun o => (loopBit_eq_iff _ o false).2 (by cases o <;> simp),
              fun y hy => ⟨fun hle => ?_, fun hor => ?_⟩⟩
            · rcases exists_model y with ⟨Y, rfl⟩
              let _ : Fintype Y.V := Y.instFin
              have hcY : Fintype.card Y.V = k + 1 := (vertexCount_toD Y).symm.trans hy
              rcases (model_subLE_iff Y (mInStar (k + 1))).1 hle with ⟨f, hf, hfa⟩
              have hex_o : ∃ o : Option (Fin (k + 1)), ∀ u, f u ≠ o := by
                by_contra hall
                have := Fintype.card_le_of_surjective f fun o =>
                  Classical.byContradiction fun ho => hall ⟨o, fun u hu => ho ⟨u, hu⟩⟩
                simp only [Fintype.card_option, Fintype.card_fin, hcY] at this; omega
              rcases hex_o with ⟨_ | i₀, ho⟩
              · left
                refine (eq_dIndep_iff (by omega) Y.toD).2 ⟨hy,
                  (isHom_toD_iff false Y).2 fun u => (loopBit_eq_iff Y u false).2
                    (by simp [mt (hfa u u).1 (by cases f u <;> simp)]), ?_, ?_⟩
                · rintro h1; rcases (subLE_dHom2_iff false 1 Y).1 h1 with ⟨u, v, _, _, _, hp⟩
                  have e := (hfa u v).1 ((pairType_eq_one_iff Y u v).1 hp).1
                  cases hfu : f u <;> cases hfv : f v <;> rw [hfu, hfv] at e
                  all_goals first | exact (ho v hfv).elim | cases e
                · rintro h3; rcases (subLE_dHom2_iff false 3 Y).1 h3 with ⟨u, v, _, _, _, hp⟩
                  have e := (hfa u v).1 ((pairType_eq_three_iff Y u v).1 hp).1
                  have e' := (hfa v u).1 ((pairType_eq_three_iff Y u v).1 hp).2
                  cases hfu : f u <;> cases hfv : f v <;> rw [hfu, hfv] at e e'
                  · exact e
                  · exact e
                  · exact e'
                  · exact e
              · right
                have hmem : ∀ p : Option (Fin (k + 1)), p ≠ some i₀ → ∃ u, f u = p := by
                  intro p hp; by_contra hno
                  have hinj : Function.Injective (Option.elim' p f) := by
                    rintro (_ | a) (_ | b) e
                    · rfl
                    · exact (hno ⟨b, e.symm⟩).elim
                    · exact (hno ⟨a, e⟩).elim
                    · exact congr_arg some (hf e)
                  rcases ((Fintype.bijective_iff_injective_and_card _).2
                    ⟨hinj, by simp [hcY]⟩).2 (some i₀) with ⟨o, hu⟩
                  cases o with
                  | none => exact hp hu
                  | some u => exact ho u hu
                let emb : Option (Fin k) → Option (Fin (k + 1)) :=
                  Option.map i₀.succAbove
                have hemb_ne : ∀ o, emb o ≠ some i₀ := by
                  rintro (_ | j) <;> simp [emb, Fin.succAbove_ne]
                let g : Option (Fin k) → Y.V := fun o => Classical.choose (hmem (emb o) (hemb_ne o))
                have hg : ∀ o, f (g o) = emb o := fun o =>
                  Classical.choose_spec (hmem (emb o) (hemb_ne o))
                refine (eq_of_subLE_of_vertexCount_eq ((model_subLE_iff (mInStar k) Y).2
                  ⟨g, fun a b e => ?_, fun a b => ?_⟩)
                  (by simp [vertexCount_toD, Model.card, hy])).symm
                · have := (hg a).symm.trans ((congr_arg f e).trans (hg b))
                  cases a <;> cases b
                  · rfl
                  · cases this
                  · cases this
                  · exact congr_arg some (Fin.succAbove_right_injective (Option.some.inj this))
                · refine (Iff.trans ?_ (hfa (g a) (g b)).symm)
                  rw [hg a, hg b]; cases a <;> cases b <;> simp [emb]
            · rcases hor with rfl | rfl
              · exact (subLE_dIndep_iff (by omega) _).2
                  ⟨some, Option.some_injective _, fun _ => (loopBit_eq_iff _ _ false).2 (by simp),
                   fun _ _ _ => (pairType_eq_zero_iff _ _ _).2 ⟨by simp, by simp⟩⟩
              · exact (model_subLE_iff (mInStar k) (mInStar (k + 1))).2
                  ⟨Option.map Fin.castSucc, Option.map_injective (Fin.castSucc_injective k),
                   fun a b => by cases a <;> cases b <;> simp⟩
          · rintro ⟨hc, hh, hdeck⟩
            rcases exists_model x with ⟨M, rfl⟩
            let _ : Fintype M.V := M.instFin
            have hl := (isHom_toD_iff false M).1 hh
            rcases (subLE_dIndep_iff (by omega) M).1
              ((hdeck _ (vertexCount_dIndep (by omega))).2 (Or.inl rfl)) with ⟨f, hf, _, hpf⟩
            rcases omit_of_card_succ ((vertexCount_toD M).symm.trans hc) hf with ⟨v, hfv, hmem⟩
            have hsub : ∀ i₀ : Fin (k + 1),
                (∀ j : Fin k, pairType M (f (i₀.succAbove j)) v = 0) ∨
                (∀ j : Fin k, pairType M (f (i₀.succAbove j)) v = 1) := by
              intro i₀
              let emb : Option (Fin k) → M.V := Option.elim' v fun j => f (i₀.succAbove j)
              have hemb : Function.Injective emb := by
                rintro (_ | a) (_ | b) e
                · rfl
                · exact (hfv _ e.symm).elim
                · exact (hfv _ e).elim
                · exact congr_arg some (Fin.succAbove_right_injective (hf e))
              let Y : Model := ⟨Option (Fin k), inferInstance, ⟨none⟩,
                fun a b => M.adj (emb a) (emb b)⟩
              rcases (hdeck Y.toD (by simp [Y, vertexCount_toD, Model.card])).1
                ((model_subLE_iff Y M).2 ⟨emb, hemb, fun _ _ => Iff.rfl⟩) with hind | hst
              · left; intro j
                rcases (eq_dIndep_iff (by omega) Y.toD).1 hind with ⟨_, _, hno1, hno3⟩
                have hlY : ∀ o, loopBit Y o = false := fun o => hl (emb o)
                rcases fin4_cases (pairType Y (some j) none) with h | h | h | h
                · exact h
                · exact (hno1 ((subLE_dHom2_iff false 1 Y).2
                    ⟨some j, none, by simp, hlY _, hlY _, h⟩)).elim
                · rw [← dHom2_two_eq_one] at hno1
                  exact (hno1 ((subLE_dHom2_iff false 2 Y).2
                    ⟨some j, none, by simp, hlY _, hlY _, h⟩)).elim
                · exact (hno3 ((subLE_dHom2_iff false 3 Y).2
                    ⟨some j, none, by simp, hlY _, hlY _, h⟩)).elim
              · right
                rcases (model_toD_eq_iff Y (mInStar k)).1 hst with ⟨e, he⟩
                have henone : e none = none := by
                  cases hn : e none with
                  | none => rfl
                  | some r₀ =>
                    obtain ⟨j₁, hj₁⟩ : ∃ j₁, e (some j₁) = none := by
                      cases hs : e.symm none with
                      | none => have :=
                        congr_arg e hs; rw [e.apply_symm_apply, hn] at this; cases this
                      | some j₁ => exact ⟨j₁, by rw [← hs, e.apply_symm_apply]⟩
                    obtain ⟨j₂, hj₂⟩ : ∃ j₂ : Fin k, j₂ ≠ j₁ :=
                      if h0 : j₁ = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, by simp [h0, Fin.ext_iff]⟩
                      else ⟨⟨0, by omega⟩, Ne.symm h0⟩
                    cases h2 : e (some j₂) with
                    | none => exact (hj₂ (Option.some.inj (e.injective (h2.trans hj₁.symm)))).elim
                    | some r₂ =>
                      have hadj : Y.adj (some j₂) (some j₁) := (he _ _).2 (by rw [h2, hj₁]; trivial)
                      exact (((pairType_eq_zero_iff M _ _).1
                        (hpf _ _ (Fin.succAbove_right_injective.ne hj₂))).1 hadj).elim
                intro j
                cases hj : e (some j) with
                | none => cases e.injective (hj.trans henone.symm)
                | some r =>
                  exact (pairType_eq_one_iff M _ _).2
                    ⟨(he (some j) none).2 (by rw [hj, henone]; trivial),
                     mt (he none (some j)).1 (by rw [hj, henone]; simp)⟩
            have hconst : ∀ i, pairType M (f i) v = pairType M (f 0) v := fun i => by
              by_cases hi0 : i = 0
              · subst hi0; rfl
              · obtain ⟨i₀, h0, hi⟩ : ∃ i₀ : Fin (k + 1), i₀ ≠ 0 ∧ i₀ ≠ i :=
                  if h1 : i = ⟨1, by omega⟩ then
                    ⟨⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [h1, Fin.ext_iff]⟩
                  else ⟨⟨1, by omega⟩, by simp [Fin.ext_iff], Ne.symm h1⟩
                rcases Fin.exists_succAbove_eq h0.symm with ⟨j₀, hj₀⟩
                rcases Fin.exists_succAbove_eq hi.symm with ⟨ji, hji⟩
                rcases hsub i₀ with h | h <;> rw [← hji, ← hj₀, h ji, h j₀]
            have h01 : pairType M (f 0) v = 1 := by
              rcases Fin.exists_succAbove_eq (show (0 : Fin (k + 1)) ≠ ⟨1, by omega⟩ by
                simp [Fin.ext_iff]) with ⟨j₀, hj₀⟩
              rcases hsub ⟨1, by omega⟩ with h0 | h1
              · exfalso
                have hall0 : ∀ i, pairType M (f i) v = 0 := fun i =>
                  (hconst i).trans (by rw [← hj₀]; exact h0 j₀)
                rcases (model_subLE_iff (mInStar k) M).1
                  ((hdeck _ (by simp [vertexCount_toD, Model.card])).2 (Or.inr rfl)) with
                  ⟨q, hq, hqa⟩
                have hadj : M.adj (q (some ⟨0, by omega⟩)) (q none) := (hqa _ _).1 trivial
                have hne : q (some ⟨0, by omega⟩) ≠ q none := hq.ne (by simp)
                by_cases ha : q (some ⟨0, by omega⟩) = v
                · rcases hmem (q none) (ha ▸ hne.symm) with ⟨j, hj⟩
                  rw [ha, ← hj] at hadj; exact ((pairType_eq_zero_iff M _ _).1 (hall0 j)).2 hadj
                · rcases hmem _ ha with ⟨i, hi⟩
                  by_cases hb : q none = v
                  · rw [← hi, hb] at hadj; exact ((pairType_eq_zero_iff M _ _).1 (hall0 i)).1 hadj
                  · rcases hmem _ hb with ⟨j, hj⟩
                    rw [← hi, ← hj] at hadj
                    exact ((pairType_eq_zero_iff M _ _).1
                      (hpf i j fun e => hne (hi.symm.trans ((congr_arg f e).trans hj)))).1 hadj
              · rw [← hj₀]; exact h1 j₀
            refine (eq_of_subLE_of_vertexCount_eq ((model_subLE_iff (mInStar (k + 1)) M).2
              ⟨Option.elim' v f, ?_, ?_⟩)
              (by simp [vertexCount_toD, Model.card, hc])).symm
            · rintro (_ | a) (_ | b) e
              · rfl
              · exact (hfv b e.symm).elim
              · exact (hfv a e).elim
              · exact congr_arg some (hf e)
            · rintro (_ | a) (_ | b)
              · simpa using ((loopBit_eq_iff M v false).1 (hl v)).symm
              · simpa using ((pairType_eq_one_iff M (f b) v).1 ((hconst b).trans h01)).2
              · simpa using ((pairType_eq_one_iff M (f a) v).1 ((hconst a).trans h01)).1
              · by_cases hab : a = b
                · subst hab; simpa using ((loopBit_eq_iff M _ false).1 (hl (f a))).symm
                · simpa using ((pairType_eq_zero_iff M _ _).1 (hpf a b hab)).1
        rcases (char (dInStar (k + 1))).1 rfl with ⟨hc, hh, hdeck⟩
        have hS : ∀ y : D, vertexCount y = k + 1 →
            (φ y = dIndep (k + 1) ∨ φ y = dInStar k ↔
              y = dIndep (k + 1) ∨ y = dInStar k) := fun y _ => by
          refine or_congr ?_ ?_
          · conv_lhs => rw [← fix_dIndep hφ (by omega)]
            exact φ.injective.eq_iff
          · conv_lhs => rw [← ihk]
            exact φ.injective.eq_iff
        exact (char (φ (dInStar (k + 1)))).2
          ⟨(aut_vertexCount φ (dInStar (k + 1))).trans hc,
           (aut_isHom_iff hφ.1 false (dInStar (k + 1))).2 hh,
           (aut_deck_iff φ (k + 1) hS (dInStar (k + 1))).2 hdeck⟩

private lemma fix_dF1 {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) {k : ℕ}
    (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i) (hmono : StrictMono a) (ha0 : 4 ≤ a 0)
    (S : Fin (k + 1) → Bool) (b : Bool) :
    φ (dF1 a ha S b) = dF1 a ha S b := by
  -- Helper: extract `S'` with `φ (dF1 a ha S b) = dF1 a ha S' b`.
  have decomp : ∀ {k'} (a' : Fin (k' + 1) → ℕ) (ha' : ∀ i, 0 < a' i), StrictMono a' →
      4 ≤ a' 0 → ∀ S₀ : Fin (k' + 1) → Bool,
      ∃ S' : Fin (k' + 1) → Bool, φ (dF1 a' ha' S₀ b) = dF1 a' ha' S' b := by
    intro k' a' ha' hm' h0' S₀
    rcases clusterExt_phi_decomp hφ a' ha' hm' (m := 3) (by omega) h0' (mLoop b)
      (by change 1 < 3; omega) (fun i _ => S₀ i) with ⟨U', conn', hU', heq⟩
    let _ : Fintype U'.V := U'.instFin
    let eU : Fin 1 ≃ U'.V := (Fintype.equivFinOfCardEq hU').symm
    have hlb : loopBit U' (eU 0) = b := by
      cases b
      · have hhom : IsHom false (mClusterExt a' ha' U' conn').toD := by
          rw [← heq]; refine (aut_isHom_iff hφ.1 false _).2 ((isHom_toD_iff false _).2 ?_)
          rintro (x | i)
          · exact (loopBit_eq_iff _ _ false).2 (by simp)
          · exact (pbool_eq_false_iff _).2 fun e => Bool.noConfusion e
        exact (isHom_toD_iff false _).1 hhom (Sum.inr (eU 0))
      · have hlt : SubLE (dLoop true) (mClusterExt a' ha' U' conn').toD := by
          rw [← heq]; refine (aut_subLE_of_fix (hφ.1 true) _).2 ((subLE_dLoop_iff true _).2 ?_)
          exact ⟨Sum.inr (0 : Fin 1), (pbool_eq_true_iff _).2 rfl⟩
        rcases (subLE_dLoop_iff true _).1 hlt with ⟨x | u, hlu⟩
        · have hf0 : loopBit (mClusterExt a' ha' U' conn') (Sum.inl x) = false :=
            (pbool_eq_false_iff _).2 fun e => e.2 rfl
          exact Bool.noConfusion (hf0.symm.trans hlu)
        · have : u = eU 0 := by
            simpa using congr_arg eU (Subsingleton.elim (eU.symm u) 0)
          rwa [← this]
    refine ⟨fun i => conn' i (eU 0), heq.trans ((model_toD_eq_iff _ _).2 ⟨Equiv.sumCongr
      (Equiv.refl _) eU.symm, ?_⟩)⟩
    rintro (x | u) (y | v)
    · exact Iff.rfl
    · have : v = eU 0 := by simpa using congr_arg eU (Subsingleton.elim (eU.symm v) 0)
      subst this; exact Iff.rfl
    · exact Iff.rfl
    · have hu : u = eU 0 := by simpa using congr_arg eU (Subsingleton.elim (eU.symm u) 0)
      have hv : v = eU 0 := by simpa using congr_arg eU (Subsingleton.elim (eU.symm v) 0)
      subst hu; subst hv; exact (loopBit_eq_iff U' (eU 0) b).1 hlb
  -- Step 1: fix the all-`true` marker `dF1 a' ha' (fun _ => true) b` by induction on `k'`.
  have fix_allTrue : ∀ (k' : ℕ) (a' : Fin (k' + 1) → ℕ) (ha' : ∀ i, 0 < a' i),
      StrictMono a' → 4 ≤ a' 0 →
      φ (dF1 a' ha' (fun _ => true) b) = dF1 a' ha' (fun _ => true) b := by
    intro k'
    induction k' with
    | zero =>
      intro a' ha' _ _
      let E0 := mClusterExt a' ha' (mLoop b) fun _ _ => true
      have heq : dF1 a' ha' (fun _ => true) b = dPointed (a' 0) b 1 :=
        (eq_of_subLE_of_vertexCount_eq
          ((subLE_dPointed_iff (a' 0) b 1 E0).2
            ⟨fun x => Sum.inl ⟨0, x⟩, Sum.inr 0,
             fun x y e => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj e)).2,
             fun _ => by simp, fun _ => (pbool_eq_false_iff _).2 (fun e => e.2 rfl),
             fun x y hxy => (pairType_eq_three_iff E0 _ _).2
               ⟨⟨rfl, Fin.val_ne_of_ne hxy⟩, ⟨rfl, Fin.val_ne_of_ne hxy.symm⟩⟩,
             (loopBit_eq_iff E0 (Sum.inr 0) b).2 Iff.rfl,
             fun _ => by rw [pairType_clusterExt_inl_inr]; rfl⟩)
          (by rw [vertexCount_dPointed, vertexCount_toD, mClusterExt_card]; rfl)).symm
      rw [heq]; exact fix_dPointed hφ (ha' 0) b 1
    | succ l ihl =>
      intro a' ha' hm' h0'
      rcases decomp a' ha' hm' h0' (fun _ => true) with ⟨S', hS'⟩
      have hS'all : ∀ i : Fin (l + 2), S' i = true := by
        cases b
        · -- `b = false`: `dInStar (l + 2)` embeds into `dF1 a' ha' S' false` iff all `S' i = true`!
          have hst : SubLE (dInStar (l + 2)) (dF1 a' ha' S' false) := by
            rw [← hS']; refine (aut_subLE_of_fix (fix_dInStar hφ (l + 2) (by omega)) _).2 ?_
            refine (model_subLE_iff (mInStar (l + 2)) _).2
              ⟨Option.elim' (Sum.inr 0) fun i => Sum.inl ⟨i, ⟨0, ha' i⟩⟩, ?_, ?_⟩
            · rintro (_ | i) (_ | j) e
              · rfl
              · cases e
              · cases e
              · exact congr_arg some (congr_arg Sigma.fst (Sum.inl.inj e))
            · rintro (_ | i) (_ | j) <;> simp [Fin.ext_iff]
          rcases (model_subLE_iff (mInStar (l + 2)) _).1 hst with ⟨f, hf, hfa⟩
          -- `f none` must be `Sum.inr 0` since `f (some 0) → f none` asymmetrically.
          have hfn : f none = Sum.inr 0 := by
            have e1 : (mClusterExt a' ha' (mLoop false) fun i _ => S' i).adj
                (f (some 0)) (f none) := (hfa (some 0) none).1 trivial
            have n2 : ¬ (mClusterExt a' ha' (mLoop false) fun i _ => S' i).adj
                (f none) (f (some 0)) := mt (hfa none (some 0)).2 (by simp)
            cases h1 : f (some 0) <;> cases h2 : f none <;> rw [h1, h2] at e1 n2
            · exact (n2 ⟨e1.1.symm, e1.2.symm⟩).elim
            · exact congr_arg Sum.inr (Subsingleton.elim (α := Fin 1) _ 0)
            · cases e1
            · cases e1
          -- Each `f (some r)` is `Sum.inl ⟨g r, _⟩` with `g` injective and `S' (g r) = true`.
          have hfs : ∀ r : Fin (l + 2), ∃ x, f (some r) = Sum.inl x ∧ S' x.1 = true := fun r => by
            have e1 := (hfa (some r) none).1 trivial; rw [hfn] at e1
            cases hr : f (some r) with
            | inl x => rw [hr] at e1; exact ⟨x, rfl, e1⟩
            | inr u =>
              cases hf (hr.trans ((congr_arg Sum.inr (Subsingleton.elim (α :=
                Fin 1) u 0)).trans hfn.symm))
          let g : Fin (l + 2) → Fin (l + 2) := fun r => (Classical.choose (hfs r)).1
          have hginj : Function.Injective g := fun r₁ r₂ e => by
            by_contra hne
            rcases Classical.choose_spec (hfs r₁) with ⟨h1, _⟩
            rcases Classical.choose_spec (hfs r₂) with ⟨h2, _⟩
            set x₁ := Classical.choose (hfs r₁); set x₂ := Classical.choose (hfs r₂)
            by_cases hv : x₁.2.val = x₂.2.val
            · exact hne (Option.some.inj (hf (h1.trans
                ((congr_arg Sum.inl (Sigma.ext e
                  ((Fin.heq_ext_iff (congr_arg a' e)).2 hv))).trans h2.symm))))
            · have nadj : ¬ (mClusterExt a' ha' (mLoop false) fun i _ => S' i).adj
                  (f (some r₁)) (f (some r₂)) := mt (hfa _ _).2 (by simp)
              rw [h1, h2] at nadj; exact nadj ⟨e, hv⟩
          intro i
          rcases ((Fintype.bijective_iff_injective_and_card g).2 ⟨hginj, rfl⟩).2 i with ⟨r, rfl⟩
          exact (Classical.choose_spec (hfs r)).2
        · -- `b = true`: `S' i = true` for `i ≥ 1` by IH on `tail a'`, and `S' 0 = true` because
          -- `¬ SubLE (dPointed (a' 0) true 0) (dF1 a' ha' (fun _ => true) true)`!
          let at' : Fin (l + 1) → ℕ := fun r => a' r.succ
          have htail_le : SubLE (dF1 at' (fun r => ha' r.succ) (fun _ => true) true)
              (dF1 a' ha' S' true) := by
            rw [← hS']
            refine (aut_subLE_of_fix (ihl at' (fun r => ha' r.succ)
              (fun r s h => hm' (Fin.succ_lt_succ_iff.2 h))
              (le_trans h0' (hm'.monotone (Fin.zero_le _)))) _).2 ?_
            exact (model_subLE_iff _ _).2
              ⟨Sum.map (fun ⟨r, x⟩ => ⟨r.succ, x⟩) id, by
                 rintro (⟨r₁, x₁⟩ | u) (⟨r₂, x₂⟩ | v) e
                 · have hr := Fin.succ_injective _ (congr_arg Sigma.fst (Sum.inl.inj e))
                   subst hr
                   exact congr_arg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext
                     (congr_arg (fun z : Σ i, Fin (a' i) => z.2.val) (Sum.inl.inj e)))))
                 · cases e
                 · cases e
                 · exact congr_arg Sum.inr (Sum.inr.inj e),
               by { rintro (⟨r₁, x₁⟩ | u) (⟨r₂, x₂⟩ | v)
                    · exact ⟨fun ⟨h1, h2⟩ => ⟨congr_arg Fin.succ h1, h2⟩,
                        fun ⟨h1, h2⟩ => ⟨Fin.succ_injective _ h1, h2⟩⟩
                    · exact Iff.rfl
                    · exact Iff.rfl
                    · exact Iff.rfl }⟩
          have hpos_true : ∀ r : Fin (l + 1), S' r.succ = true := by
            rcases (model_subLE_iff _ _).1 htail_le with ⟨f, hf, hfa⟩
            have hpt : ∀ p q, pairType (mClusterExt at' (fun r => ha' r.succ) (mLoop true)
                fun _ _ => true) p q = pairType _ (f p) (f q) := fun p q => by
              unfold pairType
              rw [pbool_congr (hfa p q), pbool_congr (hfa q p)]
            have hcomp : ∀ r : Fin (l + 1), ∃ (j : Fin (l + 2)) (g : Fin (at' r) → Fin (a' j)),
                Function.Injective g ∧ r.succ ≤ j ∧
                  ∀ x, f (Sum.inl ⟨r, x⟩) = Sum.inl ⟨j, g x⟩ := fun r => by
              have hgt : (mLoop true).card < at' r := by
                have : a' 0 ≤ a' r.succ := hm'.monotone (Fin.zero_le r.succ)
                change 1 < a' r.succ; omega
              rcases clique_in_clusterExt hgt (fun x y e => eq_of_heq
                (Sigma.mk.inj_iff.1 (Sum.inl.inj (hf e))).2)
                (fun x y hxy => (hpt _ _).symm.trans ((pairType_eq_three_iff _ _ _).2
                  ⟨⟨rfl, Fin.val_ne_of_ne hxy⟩, ⟨rfl, Fin.val_ne_of_ne hxy.symm⟩⟩)) with
                ⟨j, g, hg, hfg⟩
              exact ⟨j, g, hg, hm'.le_iff_le.1 (by simpa using Fintype.card_le_of_injective g hg),
                hfg⟩
            let jOf : Fin (l + 1) → Fin (l + 1) := fun r =>
              (Classical.choose (hcomp r)).pred fun e => by
                rcases Classical.choose_spec (hcomp r) with ⟨_, _, this, _⟩; rw [e] at this
                exact (Fin.succ_ne_zero r) (le_antisymm this (Fin.zero_le _))
            have hj_succ : ∀ r, (jOf r).succ = Classical.choose (hcomp r) := fun r =>
              Fin.succ_pred _ _
            have hjin : Function.Injective jOf := fun r₁ r₂ e => by
              by_contra hne
              have he' : Classical.choose (hcomp r₁) = Classical.choose (hcomp r₂) := by
                rw [← hj_succ, ← hj_succ, e]
              rcases Classical.choose_spec (hcomp r₁) with ⟨g₁, _, _, hf₁⟩
              rcases Classical.choose_spec (hcomp r₂) with ⟨g₂, _, _, hf₂⟩
              by_cases hv : (g₁ ⟨0, ha' _⟩).val = (g₂ ⟨0, ha' _⟩).val
              · exact hne (congr_arg Sigma.fst (Sum.inl.inj (hf ((hf₁ _).trans
                  ((congr_arg Sum.inl (Sigma.ext he'
                    ((Fin.heq_ext_iff (congr_arg a' he')).2 hv))).trans (hf₂ _).symm)))))
              · have hp0 := (hpt (Sum.inl ⟨r₁, ⟨0, ha' _⟩⟩) (Sum.inl ⟨r₂, ⟨0, ha' _⟩⟩)).symm.trans
                  ((pairType_eq_zero_iff _ _ _).2 ⟨fun c => hne c.1, fun c => hne c.1.symm⟩)
                rw [hf₁, hf₂] at hp0
                exact ((pairType_eq_zero_iff (mClusterExt a' ha' (mLoop true) fun i _ => S' i)
                  _ _).1 hp0).1 ⟨he', hv⟩
            have hfr : ∃ u, f (Sum.inr 0) = Sum.inr u := by
              cases h : f (Sum.inr 0) with
              | inr u => exact ⟨u, rfl⟩
              | inl x =>
                have e := (hfa (Sum.inr 0) (Sum.inr 0)).1 rfl
                rw [h] at e; exact (e.2 rfl).elim
            rcases hfr with ⟨u, hu⟩
            intro q
            rcases ((Fintype.bijective_iff_injective_and_card jOf).2 ⟨hjin, rfl⟩).2 q with ⟨r, rfl⟩
            rw [hj_succ]
            rcases Classical.choose_spec (hcomp r) with ⟨gr, _, _, hfr'⟩
            have e1 := (hfa (Sum.inl ⟨r, ⟨0, ha' _⟩⟩) (Sum.inr 0)).1 rfl
            rwa [hfr', hu] at e1
          intro i
          refine Fin.cases ?_ hpos_true i
          cases hs0 : S' 0
          · exfalso
            let ES := mClusterExt a' ha' (mLoop true) fun i _ => S' i
            have hpt0 : SubLE (dPointed (a' 0) true 0) (dF1 a' ha' S' true) :=
              (subLE_dPointed_iff (a' 0) true 0 ES).2
                ⟨fun x => Sum.inl ⟨0, x⟩, Sum.inr 0,
                 fun x y e => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj e)).2,
                 fun _ => by simp, fun _ => (pbool_eq_false_iff _).2 (fun e => e.2 rfl),
                 fun x y hxy => (pairType_eq_three_iff ES _ _).2
                   ⟨⟨rfl, Fin.val_ne_of_ne hxy⟩, ⟨rfl, Fin.val_ne_of_ne hxy.symm⟩⟩,
                 (pbool_eq_true_iff _).2 rfl,
                 fun _ => by rw [pairType_clusterExt_inl_inr, hs0]; rfl⟩
            rw [← hS', aut_subLE_of_fix (fix_dPointed hφ (ha' 0) true 0)] at hpt0
            rcases (subLE_dPointed_iff (a' 0) true 0 _).1 hpt0 with
              ⟨f, v, hf, _, _, hpf, hlv, hpv⟩
            rcases clique_in_clusterExt (show (mLoop true).card < a' 0 by change 1 < a' 0; omega)
              hf hpf with ⟨j, g, _, hfg⟩
            cases hv : v with
            | inl y =>
              rw [hv] at hlv
              have hf0 : loopBit (mClusterExt a' ha' (mLoop true) fun _ _ => true)
                  (Sum.inl y) = false := (pbool_eq_false_iff _).2 fun e => e.2 rfl
              exact Bool.noConfusion (hf0.symm.trans hlv)
            | inr u =>
              have := hpv ⟨0, ha' 0⟩
              rw [hfg, hv, pairType_clusterExt_inl_inr] at this; cases this
          · rfl
      rw [hS', show S' = fun _ => true from funext hS'all]
  -- Step 2: deduce `S' = S` for arbitrary `S` by descending induction on `i : Fin (k + 1)` using
  -- the sub-cluster `keepTrue i = {q | q = i ∨ (i < q ∧ S q = true)}` with all-`true` apex!
  rcases decomp a ha hmono ha0 S with ⟨S', hS'⟩
  have hSeq : S' = S := by
    suffices ∀ d : ℕ, ∀ i : Fin (k + 1), k - i.val = d → S' i = S i from
      funext fun i => this (k - i.val) i rfl
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hd
      have htail : ∀ q : Fin (k + 1), i < q → S' q = S q := fun q hq =>
        ih (k - q.val) (by have : i.val < q.val := hq; omega) q rfl
      let keep : Finset (Fin (k + 1)) :=
        Finset.univ.filter fun q => q = i ∨ (i < q ∧ S q = true)
      have hi_k : i ∈ keep := Finset.mem_filter.2 ⟨Finset.mem_univ i, Or.inl rfl⟩
      have hkpos : 0 < keep.card := Finset.card_pos.2 ⟨i, hi_k⟩
      let m' := keep.card - 1
      have hm' : m' + 1 = keep.card := Nat.sub_add_cancel hkpos
      have mkIso : ∀ (c : ℕ) (F : Finset (Fin (k + 1))), F.card = c →
          ∃ e : Fin c → F, StrictMono (fun r => (e r).1) := by
        intro c; induction c with
        | zero => intro F _; exact ⟨fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
        | succ c ihc =>
          intro F hF
          have hne : F.Nonempty := Finset.card_pos.1 (by omega)
          let μ := F.min' hne
          have hμ : μ ∈ F := Finset.min'_mem F hne
          rcases ihc (F.erase μ) (by rw [Finset.card_erase_of_mem hμ]; omega) with ⟨e0, he0⟩
          refine ⟨Fin.cases ⟨μ, hμ⟩ fun r =>
            ⟨(e0 r).1, Finset.mem_of_mem_erase (e0 r).2⟩, ?_⟩
          intro r; refine Fin.cases ?_ (fun r' => ?_) r <;>
            intro s <;> refine Fin.cases ?_ (fun s' => ?_) s <;> intro hrs
          · exact (lt_irrefl _ hrs).elim
          · have hm_er := Finset.mem_erase.1 (e0 s').2
            exact lt_of_le_of_ne (Finset.min'_le F _ hm_er.2) hm_er.1.symm
          · exact (not_lt_of_ge (Fin.zero_le _) hrs).elim
          · exact he0 (Fin.succ_lt_succ_iff.1 hrs)
      rcases mkIso (m' + 1) keep hm'.symm with ⟨eK, eK_mono⟩
      have eK_inj : Function.Injective (fun r => (eK r).1) := eK_mono.injective
      let ak : Fin (m' + 1) → ℕ := fun r => a (eK r).1
      have hak : ∀ r, 0 < ak r := fun r => ha _
      have hak_m : StrictMono ak := fun r s h => hmono (eK_mono h)
      have hak0 : 4 ≤ ak 0 := le_trans ha0 (hmono.monotone (Fin.zero_le _))
      have sub_iff : ∀ T : Fin (k + 1) → Bool, (∀ q, i < q → T q = S q) →
          (SubLE (dF1 ak hak (fun _ => true) b) (dF1 a ha T b) ↔ T i = true) := by
        intro T hT; constructor
        · intro hle
          rcases (model_subLE_iff _ _).1 hle with ⟨f, hf, hfa⟩
          have hpt : ∀ p q, pairType (mClusterExt ak hak (mLoop b) fun _ _ => true) p q =
              pairType _ (f p) (f q) := fun p q => by
            unfold pairType; rw [pbool_congr (hfa p q), pbool_congr (hfa q p)]
          have hcomp : ∀ r : Fin (m' + 1), ∃ (q : Fin (k + 1)) (g : Fin (ak r) → Fin (a q)),
              Function.Injective g ∧ i ≤ q ∧
                ∀ x, f (Sum.inl ⟨r, x⟩) = Sum.inl ⟨q, g x⟩ := fun r => by
            have hgt : (mLoop b).card < ak r := by
              have : ak 0 ≤ ak r := hak_m.monotone (Fin.zero_le r); change 1 < ak r; omega
            rcases clique_in_clusterExt hgt (fun x y e => eq_of_heq
              (Sigma.mk.inj_iff.1 (Sum.inl.inj (hf e))).2)
              (fun x y hxy => (hpt _ _).symm.trans ((pairType_eq_three_iff _ _ _).2
                ⟨⟨rfl, Fin.val_ne_of_ne hxy⟩, ⟨rfl, Fin.val_ne_of_ne hxy.symm⟩⟩)) with
              ⟨q, g, hg, hfg⟩
            have hle_q : (eK r).1 ≤ q :=
              hmono.le_iff_le.1 (by simpa using Fintype.card_le_of_injective g hg)
            have hi_le : i ≤ (eK r).1 := by
              rcases (Finset.mem_filter.1 (eK r).2).2 with he | ⟨h, _⟩
              · exact le_of_eq he.symm
              · exact le_of_lt h
            exact ⟨q, g, hg, le_trans hi_le hle_q, hfg⟩
          let qOf : Fin (m' + 1) → Fin (k + 1) := fun r => Classical.choose (hcomp r)
          have hq_inj : Function.Injective qOf := fun r₁ r₂ e => by
            by_contra hne
            rcases Classical.choose_spec (hcomp r₁) with ⟨g₁, _, _, hf₁⟩
            rcases Classical.choose_spec (hcomp r₂) with ⟨g₂, _, _, hf₂⟩
            by_cases hv : (g₁ ⟨0, hak r₁⟩).val = (g₂ ⟨0, hak r₂⟩).val
            · exact hne (congr_arg Sigma.fst (Sum.inl.inj (hf ((hf₁ _).trans
                ((congr_arg Sum.inl (Sigma.ext e
                  ((Fin.heq_ext_iff (congr_arg a e)).2 hv))).trans (hf₂ _).symm)))))
            · have hp0 := (hpt (Sum.inl ⟨r₁, ⟨0, hak r₁⟩⟩) (Sum.inl ⟨r₂, ⟨0, hak r₂⟩⟩)).symm.trans
                ((pairType_eq_zero_iff _ _ _).2 ⟨fun c => hne c.1, fun c => hne c.1.symm⟩)
              rw [hf₁, hf₂] at hp0
              exact ((pairType_eq_zero_iff (mClusterExt a ha (mLoop b) fun q _ => T q)
                _ _).1 hp0).1 ⟨e, hv⟩
          have hapex : ∃ u, f (Sum.inr 0) = Sum.inr u := by
            cases hfr : f (Sum.inr 0) with
            | inr u => exact ⟨u, rfl⟩
            | inl y =>
              rcases Classical.choose_spec (hcomp 0) with ⟨_, _, _, hf₀⟩
              have e1 := (hfa (Sum.inl ⟨0, ⟨0, hak 0⟩⟩) (Sum.inr 0)).1 rfl
              have n2 := mt (hfa (Sum.inr 0) (Sum.inl ⟨0, ⟨0, hak 0⟩⟩)).2 (by simp)
              rw [hf₀, hfr] at e1 n2; exact (n2 ⟨e1.1.symm, e1.2.symm⟩).elim
          rcases hapex with ⟨u, hu⟩
          have hTq : ∀ r, T (qOf r) = true := fun r => by
            rcases Classical.choose_spec (hcomp r) with ⟨_, _, _, hfr⟩
            have e1 := (hfa (Sum.inl ⟨r, ⟨0, hak r⟩⟩) (Sum.inr 0)).1 rfl
            rwa [hfr, hu] at e1
          by_contra hTi
          have hsub : Finset.univ.image qOf ⊆ keep.erase i := fun q hq => by
            rcases Finset.mem_image.1 hq with ⟨r, _, rfl⟩
            have hne : qOf r ≠ i := fun e => hTi (e ▸ hTq r)
            have hge_r : i ≤ qOf r := by
              rcases Classical.choose_spec (hcomp r) with ⟨_, _, h, _⟩; exact h
            have hlt : i < qOf r := lt_of_le_of_ne hge_r hne.symm
            exact Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2
              ⟨Finset.mem_univ _, Or.inr ⟨hlt, (hT _ hlt).symm.trans (hTq r)⟩⟩⟩
          have hle_c := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin,
              Finset.card_erase_of_mem hi_k, ← hm'] at hle_c
          omega
        · intro hTi
          refine (model_subLE_iff _ _).2
            ⟨Sum.map (fun ⟨r, x⟩ => ⟨(eK r).1, x⟩) id, ?_, ?_⟩
          · rintro (⟨r₁, x₁⟩ | u) (⟨r₂, x₂⟩ | v) e
            · have hr := eK_inj (congr_arg Sigma.fst (Sum.inl.inj e))
              subst hr
              exact congr_arg Sum.inl (Sigma.ext rfl (heq_of_eq
                (Fin.ext (congr_arg (fun z : Σ i, Fin (a i) => z.2.val) (Sum.inl.inj e)))))
            · cases e
            · cases e
            · exact congr_arg Sum.inr (Sum.inr.inj e)
          · rintro (⟨r, x⟩ | u) (⟨s, y⟩ | v)
            · exact ⟨fun ⟨h1, h2⟩ => ⟨congr_arg (fun z => (eK z).1) h1, h2⟩,
                fun ⟨h1, h2⟩ => ⟨eK_inj h1, h2⟩⟩
            · change true = true ↔ T (eK r).1 = true
              rcases (Finset.mem_filter.1 (eK r).2).2 with he | ⟨hlt, hSt⟩
              · simp [he, hTi]
              · simp [hT _ hlt, hSt]
            · exact Iff.rfl
            · exact Iff.rfl
      have hiff : S' i = true ↔ S i = true := by
        rw [← sub_iff S' htail, ← sub_iff S (fun _ _ => rfl), ← hS']
        exact aut_subLE_of_fix (fix_allTrue m' ak hak hak_m hak0) _
      cases hs' : S' i <;> cases hs : S i
      · rfl
      · exact Bool.noConfusion (hs'.symm.trans (hiff.2 hs))
      · exact Bool.noConfusion (hs.symm.trans (hiff.1 hs'))
      · rfl
  rw [hS', hSeq]

/-! #### 3.6 Two-apex cluster markers -/

private lemma sum_pairNat (a₀ a₁ : ℕ) : ∑ i : Fin 2, pairNat a₀ a₁ i = a₀ + a₁ := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext i; rcases fin2_cases i with rfl | rfl <;> simp
  rw [huniv, Finset.sum_pair (by simp)]; rfl

private lemma pairNat_strictMono {a₀ a₁ : ℕ} (h : a₀ < a₁) : StrictMono (pairNat a₀ a₁) := by
  intro i j hij
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · exact (lt_irrefl _ hij).elim
  · exact h
  · exact (not_lt_of_ge (by simp) hij).elim
  · exact (lt_irrefl _ hij).elim

private abbrev mPair (b₁ b₂ : Bool) (t : Fin 4) : Model :=
  finModel 1 fun i j =>
    if i = j then (if i = 0 then b₁ else b₂) = true
    else if i = 0 then fstBit t = true else sndBit t = true

private lemma adj_iff_sndBit_pairType (M : Model) (u v : M.V) :
    M.adj v u ↔ sndBit (pairType M u v) = true := by
  rw [pairType, sndBit_encPair, pbool_eq_true_iff]

private lemma loopBit_mPair_zero (b₁ b₂ : Bool) (t : Fin 4) :
    loopBit (mPair b₁ b₂ t) 0 = b₁ :=
  (loopBit_eq_iff (mPair b₁ b₂ t) 0 b₁).2 (by simp)

private lemma loopBit_mPair_one (b₁ b₂ : Bool) (t : Fin 4) :
    loopBit (mPair b₁ b₂ t) 1 = b₂ :=
  (loopBit_eq_iff (mPair b₁ b₂ t) 1 b₂).2 (by simp)

private lemma pairType_mPair (b₁ b₂ : Bool) (t : Fin 4) :
    pairType (mPair b₁ b₂ t) 0 1 = t :=
  (pairType_eq_iff (mPair b₁ b₂ t) 0 1 t).2 ⟨by simp, by simp⟩

private abbrev mJ1 (a : ℕ) (ha : 0 < a) : Model :=
  mClusterExt (pairNat a 1) (pairNat_pos ha Nat.one_pos) (mLoop true) fun _ _ => true

private noncomputable def dJ1 (a : ℕ) (ha : 0 < a) : D := (mJ1 a ha).toD

private lemma fix_dJ1 {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) {a : ℕ} (ha : 0 < a) :
    φ (dJ1 a ha) = dJ1 a ha := by
  let hp := pairNat_pos ha Nat.one_pos
  have char : ∀ x : D, x = dJ1 a ha ↔
      vertexCount x = a + 2 ∧ SubLE (dCluster (pairNat a 1) hp) x ∧
      SubLE (dLoop true) x ∧ ∀ t : Fin 4, t ≠ 1 → ¬ SubLE (dMix2 t) x := by
    intro x; constructor
    · rintro rfl
      refine ⟨by rw [dJ1, vertexCount_toD, mClusterExt_card, sum_pairNat]; change (a + 1) + 1 = _
                 omega,
        (model_subLE_iff (mCluster (pairNat a 1) hp) (mJ1 a ha)).2
          ⟨Sum.inl, Sum.inl_injective, fun _ _ => Iff.rfl⟩,
        (subLE_dLoop_iff true (mJ1 a ha)).2 ⟨Sum.inr 0, (pbool_eq_true_iff _).2 rfl⟩,
        fun t ht h => ?_⟩
      rcases (subLE_dMix2_iff t (mJ1 a ha)).1 h with ⟨p | u, q | v, hlp, hlq, hpt⟩
      · have : loopBit (mJ1 a ha) (Sum.inl q) = false := (pbool_eq_false_iff _).2 fun e => e.2 rfl
        exact Bool.noConfusion (this.symm.trans hlq)
      · rw [pairType_clusterExt_inl_inr] at hpt; exact ht hpt.symm
      · have : loopBit (mJ1 a ha) (Sum.inr u) = true := (pbool_eq_true_iff _).2 rfl
        exact Bool.noConfusion (this.symm.trans hlp)
      · have : loopBit (mJ1 a ha) (Sum.inr u) = true := (pbool_eq_true_iff _).2 rfl
        exact Bool.noConfusion (this.symm.trans hlp)
    · rintro ⟨hc, hcl, hlt, hno⟩
      rcases exists_model x with ⟨M, rfl⟩
      rcases (model_subLE_iff (mCluster (pairNat a 1) hp) M).1 hcl with ⟨f, hf, hfa⟩
      rcases (subLE_dLoop_iff true M).1 hlt with ⟨w, hlw⟩
      have hlf : ∀ p, loopBit M (f p) = false := fun p =>
        (pbool_eq_false_iff _).2 fun h => ((hfa p p).2 h).2 rfl
      have hfw : ∀ p, f p ≠ w := fun p e =>
        Bool.noConfusion ((hlf p).symm.trans (e ▸ hlw))
      have hpw : ∀ p, pairType M (f p) w = 1 := fun p => by
        by_contra hne
        exact hno _ hne ((subLE_dMix2_iff _ M).2 ⟨f p, w, hlf p, hlw, rfl⟩)
      refine (eq_of_subLE_of_vertexCount_eq ((model_subLE_iff (mJ1 a ha) M).2
        ⟨Sum.elim f fun _ => w, ?_, ?_⟩) ?_).symm
      · rintro (p | u) (q | v) e
        · exact congr_arg Sum.inl (hf e)
        · exact (hfw p e).elim
        · exact (hfw q e.symm).elim
        · exact congr_arg Sum.inr (Subsingleton.elim (α := Fin 1) u v)
      · rintro (p | u) (q | v)
        · exact hfa p q
        · simpa using ((pairType_eq_one_iff M (f p) w).1 (hpw p)).1
        · simpa using ((pairType_eq_one_iff M (f q) w).1 (hpw q)).2
        · simpa using ((loopBit_eq_iff M w true).1 hlw).symm
      · rw [vertexCount_toD, mClusterExt_card, sum_pairNat, hc]; change (a + 1) + 1 = _; omega
  rcases (char (dJ1 a ha)).1 rfl with ⟨hc, hcl, hlt, hno⟩
  exact (char (φ (dJ1 a ha))).2
    ⟨(aut_vertexCount φ _).trans hc,
     (aut_subLE_of_fix (fix_dCluster hφ (pairNat a 1) hp) _).2 hcl,
     (aut_subLE_of_fix (hφ.1 true) _).2 hlt,
     fun t ht h => hno t ht ((aut_subLE_of_fix (hφ.2.2.1 t) _).1 h)⟩

private abbrev mJ0 (a : ℕ) (ha : 0 < a) : Model :=
  mClusterExt (pairNat a 1) (pairNat_pos ha Nat.one_pos) (mLoop false) fun _ _ => true

private noncomputable def dJ0 (a : ℕ) (ha : 0 < a) : D := (mJ0 a ha).toD

private lemma fix_dJ0 {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) {a : ℕ} (ha3 : 3 ≤ a) :
    φ (dJ0 a (by omega)) = dJ0 a (by omega) := by
  have ha : 0 < a := by omega
  let hp := pairNat_pos ha Nat.one_pos
  have char : ∀ x : D, x = dJ0 a ha ↔
      vertexCount x = a + 2 ∧ IsHom false x ∧
      SubLE (dCluster (pairNat a 1) hp) x ∧
      SubLE (dPointed a false 1) x ∧
      SubLE (dStarIn false) x := by
    intro x; constructor
    · rintro rfl
      refine ⟨by rw [dJ0, vertexCount_toD, mClusterExt_card, sum_pairNat]; change (a + 1) + 1 = _
                 omega,
        (isHom_toD_iff false (mJ0 a ha)).2 fun v => by
          cases v with
          | inl p => exact (pbool_eq_false_iff _).2 fun e => e.2 rfl
          | inr u => exact (pbool_eq_false_iff _).2 fun e => Bool.noConfusion e,
        (model_subLE_iff (mCluster (pairNat a 1) hp) (mJ0 a ha)).2
          ⟨Sum.inl, Sum.inl_injective, fun _ _ => Iff.rfl⟩,
        (subLE_dPointed_iff a false 1 (mJ0 a ha)).2
          ⟨fun i => Sum.inl ⟨0, i⟩, Sum.inr 0,
           fun i j e => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj e)).2,
           fun _ => by simp,
           fun _ => (pbool_eq_false_iff _).2 fun e => e.2 rfl,
           fun i j hij => (pairType_eq_three_iff (mJ0 a ha) _ _).2
             ⟨⟨rfl, Fin.val_ne_of_ne hij⟩, ⟨rfl, Fin.val_ne_of_ne hij.symm⟩⟩,
           (pbool_eq_false_iff _).2 fun e => Bool.noConfusion e,
           fun _ => by rw [pairType_clusterExt_inl_inr]; rfl⟩,
        (model_subLE_iff (mStarIn false) (mJ0 a ha)).2
          ⟨fun i => match i with
            | ⟨0, _⟩ => Sum.inr 0
            | ⟨1, _⟩ => Sum.inl ⟨0, ⟨0, ha⟩⟩
            | ⟨2, _⟩ => Sum.inl ⟨1, ⟨0, Nat.one_pos⟩⟩,
           by { intro i j e
                rcases fin3_cases i with rfl | rfl | rfl <;>
                  rcases fin3_cases j with rfl | rfl | rfl <;> first | rfl | cases e },
           by { intro i j
                rcases fin3_cases i with rfl | rfl | rfl <;>
                  rcases fin3_cases j with rfl | rfl | rfl <;> simp }⟩⟩
    · rintro ⟨hc, hhom, hcl, hpt, hst⟩
      rcases exists_model x with ⟨M, rfl⟩
      let _ : Fintype M.V := M.instFin
      have hl : ∀ z : M.V, loopBit M z = false := (isHom_toD_iff false M).1 hhom
      rcases (model_subLE_iff (mCluster (pairNat a 1) hp) M).1 hcl with ⟨fc, hfc, hfca⟩
      let eCl : Fin (a + 1) ≃ (Σ i : Fin 2, Fin (pairNat a 1 i)) :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_sigma]; simp only [Fintype.card_fin, sum_pairNat])).symm
      rcases omit_of_card_succ ((vertexCount_toD M).symm.trans hc)
        (hfc.comp eCl.injective) with ⟨w, hfw', hmem'⟩
      have hfw : ∀ p, fc p ≠ w := fun p => by simpa using hfw' (eCl.symm p)
      have hmem : ∀ z, z ≠ w → ∃ p, fc p = z := fun z hz =>
        let ⟨idx, hidx⟩ := hmem' z hz; ⟨eCl idx, hidx⟩
      let f : Fin a → M.V := fun i => fc ⟨0, i⟩
      let u : M.V := fc ⟨1, ⟨0, Nat.one_pos⟩⟩
      have hff : ∀ i j : Fin a, i ≠ j → pairType M (f i) (f j) = 3 := fun i j hij =>
        (pairType_eq_three_iff M _ _).2
          ⟨(hfca _ _).1 ⟨rfl, Fin.val_ne_of_ne hij⟩,
           (hfca _ _).1 ⟨rfl, Fin.val_ne_of_ne hij.symm⟩⟩
      have hfu : ∀ i : Fin a, pairType M (f i) u = 0 := fun i =>
        (pairType_eq_zero_iff M (f i) u).2
          ⟨mt (hfca _ _).2 (fun ⟨e, _⟩ => by cases e),
           mt (hfca _ _).2 (fun ⟨e, _⟩ => by cases e)⟩
      have htri : ∀ z : M.V, (∃ i, z = f i) ∨ z = u ∨ z = w := fun z => by
        by_cases hzw : z = w
        · exact Or.inr (Or.inr hzw)
        · rcases hmem z hzw with ⟨⟨r, idx⟩, rfl⟩
          rcases fin2_cases r with rfl | rfl
          · exact Or.inl ⟨idx, rfl⟩
          · exact Or.inr (Or.inl (congr_arg (fun t => fc ⟨1, t⟩)
              (Subsingleton.elim (α := Fin 1) idx ⟨0, Nat.one_pos⟩)))
      -- From `dPointed a false 1 ≤ M` (`a ≥ 3`), recover `∀ i, pairType M (f i) w = 1`.
      rcases (subLE_dPointed_iff a false 1 M).1 hpt with ⟨g, v, hg, hgv, _, hpg, _, hgv1⟩
      have hg_hit_f : ∃ j : Fin a, ∃ i : Fin a, g j = f i := by
        let _ : DecidableEq M.V := Classical.decEq M.V
        by_contra hno
        have hsub : Finset.univ.image g ⊆ {u, w} := fun z hz => by
          rcases Finset.mem_image.1 hz with ⟨j, _, rfl⟩
          rcases htri (g j) with ⟨i, hi⟩ | hu | hw
          · exact (hno ⟨j, i, hi⟩).elim
          · simp [hu]
          · simp [hw]
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le u {w})
        rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin,
            Finset.card_singleton] at hle
        omega
      rcases hg_hit_f with ⟨j₀, i₀, hji₀⟩
      have hgu : ∀ j, g j ≠ u := fun j e => by
        have hne : j ≠ j₀ := fun ej => by
          have := hfc ((ej ▸ e).symm.trans hji₀); cases congr_arg Sigma.fst this
        have h3 := hpg j₀ j hne.symm
        rw [hji₀, e, hfu i₀] at h3; cases h3
      have hvw : v = w := by
        rcases htri v with ⟨i₁, hv⟩ | hv | hv
        · have h1 := hgv1 j₀
          have hne : i₀ ≠ i₁ := fun e => hgv j₀ (hji₀.trans ((congr_arg f e).trans hv.symm))
          rw [hji₀, hv, hff i₀ i₁ hne] at h1; cases h1
        · have h1 := hgv1 j₀; rw [hji₀, hv, hfu i₀] at h1; cases h1
        · exact hv
      rw [hvw] at hgv hgv1
      have hgf : ∀ j : Fin a, ∃ i : Fin a, g j = f i := fun j => by
        rcases htri (g j) with h | hu | hw
        · exact h
        · exact (hgu j hu).elim
        · exact (hgv j hw).elim
      let π : Fin a → Fin a := fun j => Classical.choose (hgf j)
      have hπ : ∀ j, g j = f (π j) := fun j => Classical.choose_spec (hgf j)
      have hπ_inj : Function.Injective π := fun j₁ j₂ e =>
        hg ((hπ j₁).trans ((congr_arg f e).trans (hπ j₂).symm))
      have hfw1 : ∀ i : Fin a, pairType M (f i) w = 1 := fun i => by
        rcases ((Fintype.bijective_iff_injective_and_card π).2 ⟨hπ_inj, rfl⟩).2 i with ⟨j, rfl⟩
        rw [← hπ j]; exact hgv1 j
      -- From `dStarIn false ≤ M`, recover `pairType M u w = 1`.
      rcases (model_subLE_iff (mStarIn false) M).1 hst with ⟨s, hs, hsa⟩
      have hs0 : pairType M (s 1) (s 2) = 0 :=
        (pairType_eq_zero_iff M _ _).2 ⟨mt (hsa 1 2).2 (by simp), mt (hsa 2 1).2 (by simp)⟩
      have hs1 : pairType M (s 1) (s 0) = 1 :=
        (pairType_eq_one_iff M _ _).2 ⟨(hsa 1 0).1 (by simp), mt (hsa 0 1).2 (by simp)⟩
      have hs2 : pairType M (s 2) (s 0) = 1 :=
        (pairType_eq_one_iff M _ _).2 ⟨(hsa 2 0).1 (by simp), mt (hsa 0 2).2 (by simp)⟩
      have hne12 : s 1 ≠ s 2 := hs.ne (by simp)
      have hne10 : s 1 ≠ s 0 := hs.ne (by simp)
      have hne20 : s 2 ≠ s 0 := hs.ne (by simp)
      have hwf2 : ∀ i, pairType M w (f i) = 2 := fun i =>
        (pairType_symm M (f i) w).trans (by rw [hfw1 i]; rfl)
      have huw : pairType M u w = 1 := by
        rcases htri (s 1) with ⟨i₁, hi₁⟩ | hu1 | hw1 <;>
          rcases htri (s 2) with ⟨i₂, hi₂⟩ | hu2 | hw2
        · have hij : i₁ ≠ i₂ := fun e => hne12 (hi₁.trans ((congr_arg f e).trans hi₂.symm))
          rw [hi₁, hi₂, hff i₁ i₂ hij] at hs0; cases hs0
        · rcases htri (s 0) with ⟨i₃, hi₃⟩ | hu0 | hw0
          · have hij : i₁ ≠ i₃ := fun e => hne10 (hi₁.trans ((congr_arg f e).trans hi₃.symm))
            rw [hi₁, hi₃, hff i₁ i₃ hij] at hs1; cases hs1
          · exact (hne20 (hu2.trans hu0.symm)).elim
          · rwa [← hu2, ← hw0]
        · rw [hi₁, hw2, hfw1 i₁] at hs0; cases hs0
        · rcases htri (s 0) with ⟨i₃, hi₃⟩ | hu0 | hw0
          · have hij : i₂ ≠ i₃ := fun e => hne20 (hi₂.trans ((congr_arg f e).trans hi₃.symm))
            rw [hi₂, hi₃, hff i₂ i₃ hij] at hs2; cases hs2
          · exact (hne10 (hu1.trans hu0.symm)).elim
          · rwa [← hu1, ← hw0]
        · exact (hne12 (hu1.trans hu2.symm)).elim
        · rcases htri (s 0) with ⟨i₃, hi₃⟩ | hu0 | hw0
          · rw [hw2, hi₃, hwf2 i₃] at hs2; cases hs2
          · exact (hne10 (hu1.trans hu0.symm)).elim
          · exact (hne20 (hw2.trans hw0.symm)).elim
        · rw [hw1, hi₂, hwf2 i₂] at hs0; cases hs0
        · rcases htri (s 0) with ⟨i₃, hi₃⟩ | hu0 | hw0
          · rw [hw1, hi₃, hwf2 i₃] at hs1; cases hs1
          · exact (hne20 (hu2.trans hu0.symm)).elim
          · exact (hne10 (hw1.trans hw0.symm)).elim
        · exact (hne12 (hw1.trans hw2.symm)).elim
      have hfcw : ∀ p, pairType M (fc p) w = 1 := fun ⟨r, idx⟩ => by
        rcases fin2_cases r with rfl | rfl
        · exact hfw1 idx
        · have : idx = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
          subst this; exact huw
      refine (eq_of_subLE_of_vertexCount_eq ((model_subLE_iff (mJ0 a ha) M).2
        ⟨Sum.elim fc fun _ => w, ?_, ?_⟩) ?_).symm
      · rintro (p | r₁) (q | r₂) e
        · exact congr_arg Sum.inl (hfc e)
        · exact (hfw p e).elim
        · exact (hfw q e.symm).elim
        · exact congr_arg Sum.inr (Subsingleton.elim (α := Fin 1) r₁ r₂)
      · rintro (p | r₁) (q | r₂)
        · exact hfca p q
        · simpa using ((pairType_eq_one_iff M (fc p) w).1 (hfcw p)).1
        · simpa using ((pairType_eq_one_iff M (fc q) w).1 (hfcw q)).2
        · simpa using ((loopBit_eq_iff M w false).1 (hl w)).symm
      · rw [vertexCount_toD, mClusterExt_card, sum_pairNat, hc]; change (a + 1) + 1 = _; omega
  rcases (char (dJ0 a ha)).1 rfl with ⟨hc, hhom, hcl, hpt, hst⟩
  exact (char (φ (dJ0 a ha))).2
    ⟨(aut_vertexCount φ _).trans hc,
     (aut_isHom_iff hφ.1 false _).2 hhom,
     (aut_subLE_of_fix (fix_dCluster hφ (pairNat a 1) hp) _).2 hcl,
     (aut_subLE_of_fix (fix_dPointed hφ ha false 1) _).2 hpt,
     (aut_subLE_of_fix (hφ.2.2.2 false).2 _).2 hst⟩

private abbrev mJ11 (a : ℕ) (ha : 0 < a) : Model :=
  mClusterExt (fun _ : Fin 1 => a) (fun _ => ha) (mPair true true 1)
    fun _ j => if j = 1 then true else false

private noncomputable def dJ11 (a : ℕ) (ha : 0 < a) : D := (mJ11 a ha).toD

private abbrev mJ11Neg : Model :=
  finModel 2 fun i j => if i = j then i ≠ 0 else (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

private noncomputable def dJ11Neg : D := mJ11Neg.toD

private lemma fix_dJ11Neg {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) :
    φ dJ11Neg = dJ11Neg := by
  -- Step 1: `mQ00` (one loopless + two looped, no off-diagonal edges) is fixed.
  let mQ00 : Model := finModel 2 fun i j => i = j ∧ i ≠ 0
  have fixQ : φ mQ00.toD = mQ00.toD := by
    have chQ : ∀ x : D, x = mQ00.toD ↔
        vertexCount x = 3 ∧ SubLE (dLoop false) x ∧ SubLE (dHom2 true 0) x ∧
        ∀ t : Fin 4, t ≠ 0 → ¬ SubLE (dMix2 t) x := by
      intro x; constructor
      · rintro rfl
        refine ⟨rfl,
          (subLE_dLoop_iff false mQ00).2 ⟨0, (loopBit_eq_iff mQ00 0 false).2 (by simp [mQ00])⟩,
          (subLE_dHom2_iff true 0 mQ00).2 ⟨1, 2, (by intro h; cases h),
            (loopBit_eq_iff mQ00 1 true).2 (by simp [mQ00]),
            (loopBit_eq_iff mQ00 2 true).2 (by simp [mQ00]),
            (pairType_eq_zero_iff mQ00 1 2).2 (by simp [mQ00])⟩,
          fun t ht h => ?_⟩
        rcases (subLE_dMix2_iff t mQ00).1 h with ⟨u, v, hlu, hlv, rfl⟩
        have hne : u ≠ v := fun e => Bool.noConfusion (hlu.symm.trans (e ▸ hlv))
        exact ht ((pairType_eq_zero_iff mQ00 u v).2 ⟨fun e => hne e.1, fun e => hne e.1.symm⟩)
      · rintro ⟨hc, hl0, hh0, hno⟩
        rcases exists_model x with ⟨M, rfl⟩
        rcases (subLE_dLoop_iff false M).1 hl0 with ⟨u, hlu⟩
        rcases (subLE_dHom2_iff true 0 M).1 hh0 with ⟨v₁, v₂, hv12, hlv1, hlv2, hp12⟩
        have hp0 : ∀ v, loopBit M v = true → pairType M u v = 0 := fun v hlv => by
          by_contra hne; exact hno _ hne ((subLE_dMix2_iff _ M).2 ⟨u, v, hlu, hlv, rfl⟩)
        have hu1 : u ≠ v₁ := fun e => Bool.noConfusion (hlu.symm.trans (e ▸ hlv1))
        have hu2 : u ≠ v₂ := fun e => Bool.noConfusion (hlu.symm.trans (e ▸ hlv2))
        refine (eq_of_subLE_of_vertexCount_eq ((model_subLE_iff mQ00 M).2
          ⟨fun i => match i with | ⟨0, _⟩ => u | ⟨1, _⟩ => v₁ | ⟨2, _⟩ => v₂,
           by { intro i j e
                rcases fin3_cases i with rfl | rfl | rfl <;>
                  rcases fin3_cases j with rfl | rfl | rfl <;>
                  first | rfl | exact (hu1 e).elim | exact (hu1 e.symm).elim |
                    exact (hu2 e).elim | exact (hu2 e.symm).elim |
                    exact (hv12 e).elim | exact (hv12 e.symm).elim },
           by { intro i j
                rcases fin3_cases i with rfl | rfl | rfl <;>
                  rcases fin3_cases j with rfl | rfl | rfl
                · simpa [mQ00] using ((loopBit_eq_iff M u false).1 hlu).symm
                · simpa [mQ00] using ((pairType_eq_zero_iff M u v₁).1 (hp0 v₁ hlv1)).1
                · simpa [mQ00] using ((pairType_eq_zero_iff M u v₂).1 (hp0 v₂ hlv2)).1
                · simpa [mQ00] using ((pairType_eq_zero_iff M u v₁).1 (hp0 v₁ hlv1)).2
                · simpa [mQ00] using ((loopBit_eq_iff M v₁ true).1 hlv1).symm
                · simpa [mQ00] using ((pairType_eq_zero_iff M v₁ v₂).1 hp12).1
                · simpa [mQ00] using ((pairType_eq_zero_iff M u v₂).1 (hp0 v₂ hlv2)).2
                · simpa [mQ00] using ((pairType_eq_zero_iff M v₁ v₂).1 hp12).2
                · simpa [mQ00] using ((loopBit_eq_iff M v₂ true).1 hlv2).symm }⟩)
          hc.symm).symm
    rcases (chQ mQ00.toD).1 rfl with ⟨hc, hl0, hh0, hno⟩
    exact (chQ (φ mQ00.toD)).2
      ⟨(aut_vertexCount φ _).trans hc, (aut_subLE_of_fix (hφ.1 false) _).2 hl0,
       (aut_subLE_of_fix (hφ.2.1 true 0) _).2 hh0,
       fun t ht h => hno t ht ((aut_subLE_of_fix (hφ.2.2.1 t) _).1 h)⟩
  -- Step 2: `mW4` (`0` loopless, `1, 2, 3` looped, arcs `0, 1, 2 → 3`) is fixed.
  let mW4 : Model := finModel 3 fun i j => if i = j then i ≠ 0 else j = 3
  have fixW : φ mW4.toD = mW4.toD := by
    have chW : ∀ x : D, x = mW4.toD ↔
        vertexCount x = 4 ∧ SubLE (dStarIn true) x ∧ SubLE mQ00.toD x ∧ SubLE (dMix2 1) x := by
      intro x; constructor
      · rintro rfl
        refine ⟨rfl,
          (model_subLE_iff (mStarIn true) mW4).2
            ⟨fun i => match i with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2,
             by { intro i j e
                  rcases fin3_cases i with rfl | rfl | rfl <;>
                    rcases fin3_cases j with rfl | rfl | rfl <;> first | rfl | cases e },
             by { intro i j
                  rcases fin3_cases i with rfl | rfl | rfl <;>
                    rcases fin3_cases j with rfl | rfl | rfl <;> simp [mW4] }⟩,
          (model_subLE_iff mQ00 mW4).2
            ⟨Fin.castSucc, Fin.castSucc_injective 3, fun i j => by
              rcases fin3_cases i with rfl | rfl | rfl <;>
                rcases fin3_cases j with rfl | rfl | rfl <;> simp [mQ00, mW4]⟩,
          (subLE_dMix2_iff 1 mW4).2 ⟨0, 3,
            (loopBit_eq_iff mW4 0 false).2 (by simp [mW4]),
            (loopBit_eq_iff mW4 3 true).2 (by simp [mW4]),
            (pairType_eq_one_iff mW4 0 3).2 (by simp [mW4])⟩⟩
      · rintro ⟨hc, hst, hq, hm1⟩
        rcases exists_model x with ⟨M, rfl⟩
        let _ : Fintype M.V := M.instFin
        have hcM : Fintype.card M.V = 3 + 1 := (vertexCount_toD M).symm.trans hc
        rcases (model_subLE_iff (mStarIn true) M).1 hst with ⟨s, hs, hsa⟩
        rcases omit_of_card_succ hcM hs with ⟨u, hsu, hmem⟩
        have hls : ∀ i, loopBit M (s i) = true := fun i =>
          (loopBit_eq_iff M _ true).2 ⟨fun _ => rfl, fun _ => (hsa i i).1 (by simp)⟩
        have hs12 : pairType M (s 1) (s 2) = 0 :=
          (pairType_eq_zero_iff M _ _).2 ⟨mt (hsa 1 2).2 (by simp), mt (hsa 2 1).2 (by simp)⟩
        have hs10 : pairType M (s 1) (s 0) = 1 :=
          (pairType_eq_one_iff M _ _).2 ⟨(hsa 1 0).1 (by simp), mt (hsa 0 1).2 (by simp)⟩
        have hs20 : pairType M (s 2) (s 0) = 1 :=
          (pairType_eq_one_iff M _ _).2 ⟨(hsa 2 0).1 (by simp), mt (hsa 0 2).2 (by simp)⟩
        rcases (model_subLE_iff mQ00 M).1 hq with ⟨q, hq_inj, hqa⟩
        have hq0 : q 0 = u := by
          by_contra hne
          rcases hmem (q 0) hne with ⟨i, hi⟩
          have : M.adj (q 0) (q 0) := hi ▸ ((loopBit_eq_iff M (s i) true).1 (hls i)).2 rfl
          exact ((hqa 0 0).2 this).2 rfl
        have hlu : loopBit M u = false :=
          hq0 ▸ (loopBit_eq_iff M (q 0) false).2 (by simp [← hqa 0 0, mQ00])
        have hqi : ∀ r : Fin 3, r ≠ 0 → q r = s 1 ∨ q r = s 2 := fun r hr => by
          obtain ⟨r', hr', hrr'⟩ : ∃ r' : Fin 3, r' ≠ 0 ∧ r' ≠ r :=
            if h1 : r = 1 then ⟨2, by simp, by simp [h1]⟩ else ⟨1, by simp, Ne.symm h1⟩
          rcases hmem (q r) (fun e => hq_inj.ne hr (e.trans hq0.symm)) with ⟨i, hi⟩
          rcases hmem (q r') (fun e => hq_inj.ne hr' (e.trans hq0.symm)) with ⟨j, hj⟩
          rcases fin3_cases i with rfl | rfl | rfl
          · exfalso
            have hij : j ≠ 0 := fun e => hq_inj.ne hrr' (hj.symm.trans (e.symm ▸ hi))
            have hadj : M.adj (s j) (s 0) := (hsa j 0).1 (by simp [hij])
            rw [hi, hj] at hadj
            exact hrr' ((hqa r' r).2 hadj).1
          · exact Or.inl hi.symm
          · exact Or.inr hi.symm
        have hqu : ∀ r : Fin 3, r ≠ 0 → pairType M u (q r) = 0 := fun r hr => by
          rw [← hq0]
          exact (pairType_eq_zero_iff M _ _).2
            ⟨mt (hqa 0 r).2 (by simp [mQ00, hr.symm]), mt (hqa r 0).2 (by simp [mQ00, hr])⟩
        have hus12 : pairType M u (s 1) = 0 ∧ pairType M u (s 2) = 0 := by
          rcases hqi 1 (by simp) with h1 | h1 <;> rcases hqi 2 (by simp) with h2 | h2
          · exact (hq_inj.ne (show (1 : Fin 3) ≠ 2 by intro h; cases h) (h1.trans h2.symm)).elim
          · exact ⟨h1 ▸ hqu 1 (by simp), h2 ▸ hqu 2 (by simp)⟩
          · exact ⟨h2 ▸ hqu 2 (by simp), h1 ▸ hqu 1 (by simp)⟩
          · exact (hq_inj.ne (show (1 : Fin 3) ≠ 2 by intro h; cases h) (h1.trans h2.symm)).elim
        rcases (subLE_dMix2_iff 1 M).1 hm1 with ⟨u', v', hlu', hlv', hpuv'⟩
        have hu' : u' = u := by
          by_contra hne; rcases hmem u' hne with ⟨i, rfl⟩
          exact Bool.noConfusion ((hls i).symm.trans hlu')
        rw [hu'] at hpuv'
        rcases hmem v' (fun e => Bool.noConfusion (hlu.symm.trans (e ▸ hlv'))) with ⟨i₀, rfl⟩
        have hus0 : pairType M u (s 0) = 1 := by
          rcases fin3_cases i₀ with rfl | rfl | rfl
          · exact hpuv'
          · rw [hus12.1] at hpuv'; cases hpuv'
          · rw [hus12.2] at hpuv'; cases hpuv'
        let emb : Fin 4 → M.V
          | ⟨0, _⟩ => u
          | ⟨1, _⟩ => s 1
          | ⟨2, _⟩ => s 2
          | ⟨3, _⟩ => s 0
        refine (eq_of_subLE_of_vertexCount_eq ((model_subLE_iff mW4 M).2
          ⟨emb, ?_, ?_⟩) hc.symm).symm
        · intro a b e
          rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
            rcases fin4_cases b with rfl | rfl | rfl | rfl <;>
            first | rfl | exact (hsu _ e.symm).elim | exact (hsu _ e).elim |
              exact (hs.ne (by intro h; cases h) e).elim
        · intro a b
          rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
            rcases fin4_cases b with rfl | rfl | rfl | rfl
          · simpa [mW4, emb] using ((loopBit_eq_iff M u false).1 hlu).symm
          · simpa [mW4, emb] using ((pairType_eq_zero_iff M u (s 1)).1 hus12.1).1
          · simpa [mW4, emb] using ((pairType_eq_zero_iff M u (s 2)).1 hus12.2).1
          · simp [mW4, emb, ((pairType_eq_one_iff M u (s 0)).1 hus0).1]
          · simpa [mW4, emb] using ((pairType_eq_zero_iff M u (s 1)).1 hus12.1).2
          · simpa [mW4, emb] using ((loopBit_eq_iff M (s 1) true).1 (hls 1)).symm
          · simpa [mW4, emb] using ((pairType_eq_zero_iff M (s 1) (s 2)).1 hs12).1
          · simp [mW4, emb, ((pairType_eq_one_iff M (s 1) (s 0)).1 hs10).1]
          · simpa [mW4, emb] using ((pairType_eq_zero_iff M u (s 2)).1 hus12.2).2
          · simpa [mW4, emb] using ((pairType_eq_zero_iff M (s 1) (s 2)).1 hs12).2
          · simpa [mW4, emb] using ((loopBit_eq_iff M (s 2) true).1 (hls 2)).symm
          · simp [mW4, emb, ((pairType_eq_one_iff M (s 2) (s 0)).1 hs20).1]
          · simpa [mW4, emb] using ((pairType_eq_one_iff M u (s 0)).1 hus0).2
          · simpa [mW4, emb] using ((pairType_eq_one_iff M (s 1) (s 0)).1 hs10).2
          · simpa [mW4, emb] using ((pairType_eq_one_iff M (s 2) (s 0)).1 hs20).2
          · simpa [mW4, emb] using ((loopBit_eq_iff M (s 0) true).1 (hls 0)).symm
    rcases (chW mW4.toD).1 rfl with ⟨hc, hst, hq, hm1⟩
    exact (chW (φ mW4.toD)).2
      ⟨(aut_vertexCount φ _).trans hc, (aut_subLE_of_fix (hφ.2.2.2 true).2 _).2 hst,
       (aut_subLE_of_fix fixQ _).2 hq, (aut_subLE_of_fix (hφ.2.2.1 1) _).2 hm1⟩
  -- Step 3: `φ dJ11Neg ∈ {dJ11 1, dJ11Neg}`, and `dJ11 1 ≤ mW4` while `¬ dJ11Neg ≤ mW4`.
  have hphi : φ dJ11Neg = dJ11 1 Nat.one_pos ∨ φ dJ11Neg = dJ11Neg := by
    rcases exists_model (φ dJ11Neg) with ⟨M, hM⟩
    have hc : vertexCount M.toD = 3 := hM ▸ aut_vertexCount φ dJ11Neg
    have hh1 : SubLE (dHom2 true 1) M.toD := hM ▸ (aut_subLE_of_fix (hφ.2.1 true 1) dJ11Neg).2
      ((subLE_dHom2_iff true 1 mJ11Neg).2 ⟨1, 2, (by intro h; cases h),
        (loopBit_eq_iff mJ11Neg 1 true).2 (by simp),
        (loopBit_eq_iff mJ11Neg 2 true).2 (by simp),
        (pairType_eq_one_iff mJ11Neg 1 2).2 (by simp)⟩)
    have hm0 : SubLE (dMix2 0) M.toD := hM ▸ (aut_subLE_of_fix (hφ.2.2.1 0) dJ11Neg).2
      ((subLE_dMix2_iff 0 mJ11Neg).2 ⟨0, 2,
        (loopBit_eq_iff mJ11Neg 0 false).2 (by simp),
        (loopBit_eq_iff mJ11Neg 2 true).2 (by simp),
        (pairType_eq_zero_iff mJ11Neg 0 2).2 (by simp)⟩)
    have hm1 : SubLE (dMix2 1) M.toD := hM ▸ (aut_subLE_of_fix (hφ.2.2.1 1) dJ11Neg).2
      ((subLE_dMix2_iff 1 mJ11Neg).2 ⟨0, 1,
        (loopBit_eq_iff mJ11Neg 0 false).2 (by simp),
        (loopBit_eq_iff mJ11Neg 1 true).2 (by simp),
        (pairType_eq_one_iff mJ11Neg 0 1).2 (by simp)⟩)
    have hno : ∀ t : Fin 4, t = 2 ∨ t = 3 → ¬ SubLE (dMix2 t) M.toD := fun t ht h => by
      have h' : SubLE (dMix2 t) dJ11Neg :=
        (aut_subLE_of_fix (hφ.2.2.1 t) dJ11Neg).1 (hM.symm ▸ h)
      rcases (subLE_dMix2_iff t mJ11Neg).1 h' with ⟨u, v, hlu, hlv, hpt⟩
      rcases fin3_cases u with rfl | rfl | rfl
      · rcases fin3_cases v with rfl | rfl | rfl
        · exact Bool.noConfusion (hlu.symm.trans hlv)
        · have : pairType mJ11Neg 0 1 = 1 := (pairType_eq_one_iff mJ11Neg 0 1).2 (by simp)
          rw [this] at hpt; rcases ht with rfl | rfl <;> cases hpt
        · have : pairType mJ11Neg 0 2 = 0 := (pairType_eq_zero_iff mJ11Neg 0 2).2 (by simp)
          rw [this] at hpt; rcases ht with rfl | rfl <;> cases hpt
      · exact Bool.noConfusion (((loopBit_eq_iff mJ11Neg 1 true).2 (by simp)).symm.trans hlu)
      · exact Bool.noConfusion (((loopBit_eq_iff mJ11Neg 2 true).2 (by simp)).symm.trans hlu)
    rw [← hM]
    let _ : Fintype M.V := M.instFin
    rcases (subLE_dHom2_iff true 1 M).1 hh1 with ⟨w₁, w₂, hw12, hlw1, hlw2, hpw⟩
    rcases (subLE_dMix2_iff 0 M).1 hm0 with ⟨u, v₀, hlu, hlv0, hp0⟩
    rcases (subLE_dMix2_iff 1 M).1 hm1 with ⟨u', v₁, hlu', hlv1, hp1⟩
    have hu1 : u ≠ w₁ := fun e => Bool.noConfusion (hlu.symm.trans (e ▸ hlw1))
    have hu2 : u ≠ w₂ := fun e => Bool.noConfusion (hlu.symm.trans (e ▸ hlw2))
    have hcover : ∀ z : M.V, z = u ∨ z = w₁ ∨ z = w₂ := fun z => by
      let g : Fin 3 → M.V | ⟨0, _⟩ => u | ⟨1, _⟩ => w₁ | ⟨2, _⟩ => w₂
      have hg : Function.Injective g := fun a b e => by
        rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
          first | rfl | exact (hu1 e).elim | exact (hu1 e.symm).elim |
            exact (hu2 e).elim | exact (hu2 e.symm).elim |
            exact (hw12 e).elim | exact (hw12 e.symm).elim
      rcases ((Fintype.bijective_iff_injective_and_card g).2
        ⟨hg, (Fintype.card_fin 3).trans ((vertexCount_toD M).symm.trans hc).symm⟩).2 z with
        ⟨i, rfl⟩
      rcases fin3_cases i with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hu' : u' = u := by
      rcases hcover u' with h | rfl | rfl
      · exact h
      · exact Bool.noConfusion (hlw1.symm.trans hlu')
      · exact Bool.noConfusion (hlw2.symm.trans hlu')
    rw [hu'] at hp1
    have h01 : ∀ w, loopBit M w = true → pairType M u w = 0 ∨ pairType M u w = 1 := fun w hlw => by
      rcases fin4_cases (pairType M u w) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hno 2 (Or.inl rfl) ((subLE_dMix2_iff 2 M).2 ⟨u, w, hlu, hlw, h⟩)).elim
      · exact (hno 3 (Or.inr rfl) ((subLE_dMix2_iff 3 M).2 ⟨u, w, hlu, hlw, h⟩)).elim
    rcases h01 w₁ hlw1 with h1 | h1
    · have h2 : pairType M u w₂ = 1 := by
        rcases hcover v₁ with rfl | rfl | rfl
        · exact Bool.noConfusion (hlu.symm.trans hlv1)
        · rw [h1] at hp1; cases hp1
        · exact hp1
      left
      refine (eq_of_subLE_of_vertexCount_eq ((model_subLE_iff (mJ11 1 Nat.one_pos) M).2
        ⟨Sum.elim (fun _ => u) fun j => if j = 0 then w₁ else w₂, ?_, ?_⟩) ?_).symm
      · rintro (p | j₁) (q | j₂) e
        · exact congr_arg Sum.inl (Sigma.ext (Subsingleton.elim (α := Fin 1) _ _)
            (heq_of_eq (Subsingleton.elim (α := Fin 1) _ _)))
        · rcases fin2_cases j₂ with rfl | rfl
          · exact (hu1 e).elim
          · exact (hu2 e).elim
        · rcases fin2_cases j₁ with rfl | rfl
          · exact (hu1 e.symm).elim
          · exact (hu2 e.symm).elim
        · rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl <;>
            first | rfl | exact (hw12 e).elim | exact (hw12 e.symm).elim
      · rintro (p | j₁) (q | j₂)
        · have : p.2.val = q.2.val := congr_arg Fin.val (Subsingleton.elim (α := Fin 1) p.2 q.2)
          simpa [this] using ((loopBit_eq_iff M u false).1 hlu).symm
        · rcases fin2_cases j₂ with rfl | rfl
          · simpa using ((pairType_eq_zero_iff M u w₁).1 h1).1
          · simpa using ((pairType_eq_one_iff M u w₂).1 h2).1
        · rcases fin2_cases j₁ with rfl | rfl
          · simpa using ((pairType_eq_zero_iff M u w₁).1 h1).2
          · simpa using ((pairType_eq_one_iff M u w₂).1 h2).2
        · rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl
          · simpa using ((loopBit_eq_iff M w₁ true).1 hlw1).symm
          · simp [fstBit, ((pairType_eq_one_iff M w₁ w₂).1 hpw).1]
          · simpa [sndBit] using ((pairType_eq_one_iff M w₁ w₂).1 hpw).2
          · simpa using ((loopBit_eq_iff M w₂ true).1 hlw2).symm
      · rw [vertexCount_toD, mClusterExt_card, hc]; rfl
    · have h2 : pairType M u w₂ = 0 := by
        rcases hcover v₀ with rfl | rfl | rfl
        · exact Bool.noConfusion (hlu.symm.trans hlv0)
        · rw [h1] at hp0; cases hp0
        · exact hp0
      right
      refine (eq_of_subLE_of_vertexCount_eq ((model_subLE_iff mJ11Neg M).2
        ⟨fun i => match i with | ⟨0, _⟩ => u | ⟨1, _⟩ => w₁ | ⟨2, _⟩ => w₂,
         by { intro a b e
              rcases fin3_cases a with rfl | rfl | rfl <;>
                rcases fin3_cases b with rfl | rfl | rfl <;>
                first | rfl | exact (hu1 e).elim | exact (hu1 e.symm).elim |
                  exact (hu2 e).elim | exact (hu2 e.symm).elim |
                  exact (hw12 e).elim | exact (hw12 e.symm).elim },
         by { intro a b
              rcases fin3_cases a with rfl | rfl | rfl <;>
                rcases fin3_cases b with rfl | rfl | rfl
              · simpa using ((loopBit_eq_iff M u false).1 hlu).symm
              · simpa using ((pairType_eq_one_iff M u w₁).1 h1).1
              · simpa using ((pairType_eq_zero_iff M u w₂).1 h2).1
              · simpa using ((pairType_eq_one_iff M u w₁).1 h1).2
              · simpa using ((loopBit_eq_iff M w₁ true).1 hlw1).symm
              · simpa using ((pairType_eq_one_iff M w₁ w₂).1 hpw).1
              · simpa using ((pairType_eq_zero_iff M u w₂).1 h2).2
              · simpa using ((pairType_eq_one_iff M w₁ w₂).1 hpw).2
              · simpa using ((loopBit_eq_iff M w₂ true).1 hlw2).symm }⟩) hc.symm).symm
  rcases hphi with hbad | hok
  · exfalso
    have hle : SubLE (dJ11 1 Nat.one_pos) mW4.toD :=
      (model_subLE_iff (mJ11 1 Nat.one_pos) mW4).2
        ⟨Sum.elim (fun _ => 0) fun j => if j = 0 then 1 else 3,
         by { rintro (p | j₁) (q | j₂) e
              · exact congr_arg Sum.inl (Sigma.ext (Subsingleton.elim (α := Fin 1) _ _)
                  (heq_of_eq (Subsingleton.elim (α := Fin 1) _ _)))
              · rcases fin2_cases j₂ with rfl | rfl <;> cases e
              · rcases fin2_cases j₁ with rfl | rfl <;> cases e
              · rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl <;>
                  first | rfl | cases e },
         by { rintro (p | j₁) (q | j₂)
              · have h1 : p.2.val = q.2.val :=
                  congr_arg Fin.val (Subsingleton.elim (α := Fin 1) p.2 q.2)
                exact iff_of_false (fun h => h.2 h1) (by simp [mW4])
              · rcases fin2_cases j₂ with rfl | rfl <;> simp [mW4]
              · rcases fin2_cases j₁ with rfl | rfl <;> simp [mW4]
              · rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl <;>
                  simp [mW4, fstBit, sndBit] }⟩
    rw [← hbad, ← fixW, φ.map_rel_iff] at hle
    rcases (model_subLE_iff mJ11Neg mW4).1 hle with ⟨f, hf, hfa⟩
    have hf01 : mW4.adj (f 0) (f 1) := (hfa 0 1).1 (by simp)
    have hf1 : f 1 = 3 := by
      change (if f 0 = f 1 then _ else f 1 = 3) at hf01
      rwa [if_neg (hf.ne (by simp))] at hf01
    have hf12 : mW4.adj (f 1) (f 2) := (hfa 1 2).1 (by simp)
    change (if f 1 = f 2 then _ else f 2 = 3) at hf12
    rw [if_neg (hf.ne (by simp))] at hf12
    exact hf.ne (show (1 : Fin 3) ≠ 2 by intro h; cases h) (hf1.trans hf12.symm)
  · exact hok

private lemma fix_dJ11 {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) {a : ℕ} (ha : 0 < a) :
    φ (dJ11 a ha) = dJ11 a ha := by
  have char : ∀ x : D, x = dJ11 a ha ↔
      vertexCount x = a + 2 ∧ SubLE (dHom2 true 1) x ∧
      SubLE (dPointed a true 0) x ∧ SubLE (dPointed a true 1) x ∧ ¬ SubLE dJ11Neg x := by
    intro x; constructor
    · rintro rfl
      refine ⟨by rw [dJ11, vertexCount_toD, mClusterExt_card]; change (∑ _ : Fin 1, a) + 2 = _
                 simp,
        (subLE_dHom2_iff true 1 (mJ11 a ha)).2 ⟨Sum.inr 0, Sum.inr 1, by simp,
          loopBit_mPair_zero true true 1, loopBit_mPair_one true true 1,
          pairType_mPair true true 1⟩,
        (subLE_dPointed_iff a true 0 (mJ11 a ha)).2
          ⟨fun i => Sum.inl ⟨0, i⟩, Sum.inr 0,
           fun i j e => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj e)).2,
           fun _ => by simp, fun _ => (pbool_eq_false_iff _).2 fun e => e.2 rfl,
           fun i j hij => (pairType_eq_three_iff (mJ11 a ha) _ _).2
             ⟨⟨rfl, Fin.val_ne_of_ne hij⟩, ⟨rfl, Fin.val_ne_of_ne hij.symm⟩⟩,
           loopBit_mPair_zero true true 1,
           fun _ => by rw [pairType_clusterExt_inl_inr]; rfl⟩,
        (subLE_dPointed_iff a true 1 (mJ11 a ha)).2
          ⟨fun i => Sum.inl ⟨0, i⟩, Sum.inr 1,
           fun i j e => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj e)).2,
           fun _ => by simp, fun _ => (pbool_eq_false_iff _).2 fun e => e.2 rfl,
           fun i j hij => (pairType_eq_three_iff (mJ11 a ha) _ _).2
             ⟨⟨rfl, Fin.val_ne_of_ne hij⟩, ⟨rfl, Fin.val_ne_of_ne hij.symm⟩⟩,
           loopBit_mPair_one true true 1,
           fun _ => by rw [pairType_clusterExt_inl_inr]; rfl⟩,
        fun h => ?_⟩
      rcases (model_subLE_iff mJ11Neg (mJ11 a ha)).1 h with ⟨f, hf, hfa⟩
      have hf0 : ∃ p, f 0 = Sum.inl p := by
        cases h0 : f 0 with
        | inl p => exact ⟨p, rfl⟩
        | inr j =>
          have hlj : (mJ11 a ha).adj (Sum.inr j) (Sum.inr j) := by
            rcases fin2_cases j with rfl | rfl <;> simp
          exact ((mt (hfa 0 0).2 (by simp)) (h0 ▸ hlj)).elim
      rcases hf0 with ⟨p, hp⟩
      have hf1 : f 1 = Sum.inr 1 := by
        have h01 := (hfa 0 1).1 (by simp); have h11 := (hfa 1 1).1 (by simp)
        cases h1 : f 1 with
        | inl q => rw [h1] at h11; exact (h11.2 rfl).elim
        | inr j =>
          rw [hp, h1] at h01
          rcases fin2_cases j with rfl | rfl
          · cases h01
          · rfl
      have hf2 : f 2 = Sum.inr 0 := by
        have h22 := (hfa 2 2).1 (by simp)
        cases h2 : f 2 with
        | inl q => rw [h2] at h22; exact (h22.2 rfl).elim
        | inr j =>
          rcases fin2_cases j with rfl | rfl
          · rfl
          · exact (hf.ne (show (1 : Fin 3) ≠ 2 by intro h; cases h) (hf1.trans h2.symm)).elim
      have h12 := (hfa 1 2).1 (by simp)
      rw [hf1, hf2] at h12; simp [sndBit] at h12
    · rintro ⟨hc, hh1, hp0, hp1, hno⟩
      rcases exists_model x with ⟨M, rfl⟩
      let _ : Fintype M.V := M.instFin
      have hcM : Fintype.card M.V = a + 2 := (vertexCount_toD M).symm.trans hc
      rcases (subLE_dHom2_iff true 1 M).1 hh1 with ⟨p, q, hpq, hlp, hlq, hppq⟩
      rcases (subLE_dPointed_iff a true 0 M).1 hp0 with ⟨f, w₀, hf, _, hlf, hff, hlw0, hfw0⟩
      rcases (subLE_dPointed_iff a true 1 M).1 hp1 with ⟨g, w₁, hg, _, hlg, _, hlw1, hgw1⟩
      have hfp : ∀ i, f i ≠ p := fun i e => Bool.noConfusion ((hlf i).symm.trans (e ▸ hlp))
      have hfq : ∀ i, f i ≠ q := fun i e => Bool.noConfusion ((hlf i).symm.trans (e ▸ hlq))
      have htri : ∀ z : M.V, (∃ i, z = f i) ∨ z = p ∨ z = q := fun z => by
        let emb : Fin a ⊕ Fin 2 → M.V := Sum.elim f fun j => if j = 0 then p else q
        have hinj : Function.Injective emb := by
          rintro (i | j₁) (k | j₂) e
          · exact congr_arg Sum.inl (hf e)
          · rcases fin2_cases j₂ with rfl | rfl
            · exact (hfp i e).elim
            · exact (hfq i e).elim
          · rcases fin2_cases j₁ with rfl | rfl
            · exact (hfp k e.symm).elim
            · exact (hfq k e.symm).elim
          · rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl <;>
              first | rfl | exact (hpq e).elim | exact (hpq e.symm).elim
        rcases ((Fintype.bijective_iff_injective_and_card emb).2
          ⟨hinj, by simp [hcM]⟩).2 z with ⟨i | j, rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · rcases fin2_cases j with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      have hgf : ∀ j : Fin a, ∃ i : Fin a, g j = f i := fun j => by
        rcases htri (g j) with h | he | he
        · exact h
        · exact Bool.noConfusion ((hlg j).symm.trans (he ▸ hlp))
        · exact Bool.noConfusion ((hlg j).symm.trans (he ▸ hlq))
      let π : Fin a → Fin a := fun j => Classical.choose (hgf j)
      have hπ : ∀ j, g j = f (π j) := fun j => Classical.choose_spec (hgf j)
      have hπ_inj : Function.Injective π := fun j₁ j₂ e =>
        hg ((hπ j₁).trans ((congr_arg f e).trans (hπ j₂).symm))
      have hfw1 : ∀ i : Fin a, pairType M (f i) w₁ = 1 := fun i => by
        rcases ((Fintype.bijective_iff_injective_and_card π).2 ⟨hπ_inj, rfl⟩).2 i with ⟨j, rfl⟩
        rw [← hπ j]; exact hgw1 j
      have hw0_pq : w₀ = p ∨ w₀ = q := by
        rcases htri w₀ with ⟨i, rfl⟩ | h | h
        · exact Bool.noConfusion ((hlf i).symm.trans hlw0)
        · exact Or.inl h
        · exact Or.inr h
      have hw1_pq : w₁ = p ∨ w₁ = q := by
        rcases htri w₁ with ⟨i, rfl⟩ | h | h
        · exact Bool.noConfusion ((hlf i).symm.trans hlw1)
        · exact Or.inl h
        · exact Or.inr h
      have hw01_ne : w₀ ≠ w₁ := fun e => by
        have := (hfw0 ⟨0, ha⟩).symm.trans (e ▸ hfw1 ⟨0, ha⟩); cases this
      have hpw01 : w₀ = p ∧ w₁ = q := by
        rcases hw0_pq with hw0 | hw0 <;> rcases hw1_pq with hw1 | hw1
        · exact (hw01_ne (hw0.trans hw1.symm)).elim
        · exact ⟨hw0, hw1⟩
        · rw [hw0] at hfw0; rw [hw1] at hfw1
          exfalso; apply hno
          refine (model_subLE_iff mJ11Neg M).2
            ⟨fun i => match i with | ⟨0, _⟩ => f ⟨0, ha⟩ | ⟨1, _⟩ => p | ⟨2, _⟩ => q,
             by { intro r s e
                  rcases fin3_cases r with rfl | rfl | rfl <;>
                    rcases fin3_cases s with rfl | rfl | rfl <;>
                    first | rfl | exact (hfp _ e).elim | exact (hfp _ e.symm).elim |
                      exact (hfq _ e).elim | exact (hfq _ e.symm).elim |
                      exact (hpq e).elim | exact (hpq e.symm).elim },
             by { intro r s
                  rcases fin3_cases r with rfl | rfl | rfl <;>
                    rcases fin3_cases s with rfl | rfl | rfl
                  · simpa using ((loopBit_eq_iff M _ false).1 (hlf ⟨0, ha⟩)).symm
                  · simpa using ((pairType_eq_one_iff M _ p).1 (hfw1 ⟨0, ha⟩)).1
                  · simpa using ((pairType_eq_zero_iff M _ q).1 (hfw0 ⟨0, ha⟩)).1
                  · simpa using ((pairType_eq_one_iff M _ p).1 (hfw1 ⟨0, ha⟩)).2
                  · simpa using ((loopBit_eq_iff M p true).1 hlp).symm
                  · simpa using ((pairType_eq_one_iff M p q).1 hppq).1
                  · simpa using ((pairType_eq_zero_iff M _ q).1 (hfw0 ⟨0, ha⟩)).2
                  · simpa using ((pairType_eq_one_iff M p q).1 hppq).2
                  · simpa using ((loopBit_eq_iff M q true).1 hlq).symm }⟩
        · exact (hw01_ne (hw0.trans hw1.symm)).elim
      rcases hpw01 with ⟨hw0p, hw1q⟩
      rw [← hw0p] at hfp hlp hppq hpq; rw [← hw1q] at hfq hlq hppq hpq
      refine (eq_of_subLE_of_vertexCount_eq ((model_subLE_iff (mJ11 a ha) M).2
        ⟨Sum.elim (fun x => f x.2) fun j => if j = 0 then w₀ else w₁, ?_, ?_⟩) ?_).symm
      · rintro (x | j₁) (y | j₂) e
        · exact congr_arg Sum.inl (Sigma.ext
            (Subsingleton.elim (α := Fin 1) x.1 y.1) (heq_of_eq (hf e)))
        · rcases fin2_cases j₂ with rfl | rfl
          · exact (hfp x.2 e).elim
          · exact (hfq x.2 e).elim
        · rcases fin2_cases j₁ with rfl | rfl
          · exact (hfp y.2 e.symm).elim
          · exact (hfq y.2 e.symm).elim
        · rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl <;>
            first | rfl | exact (hpq e).elim | exact (hpq e.symm).elim
      · rintro (x | j₁) (y | j₂)
        · by_cases hxy : x.2 = y.2
          · have hfalse : ¬ M.adj (f x.2) (f y.2) := by
              rw [hxy]; exact mt ((loopBit_eq_iff M _ false).1 (hlf y.2)).1 (by simp)
            exact iff_of_false (fun h => h.2 (congr_arg Fin.val hxy)) hfalse
          · have h1 := Subsingleton.elim (α := Fin 1) x.1 y.1
            simp [h1, Fin.val_ne_of_ne hxy,
              ((pairType_eq_three_iff M _ _).1 (hff x.2 y.2 hxy)).1]
        · rcases fin2_cases j₂ with rfl | rfl
          · simpa using ((pairType_eq_zero_iff M _ w₀).1 (hfw0 x.2)).1
          · simpa using ((pairType_eq_one_iff M _ w₁).1 (hfw1 x.2)).1
        · rcases fin2_cases j₁ with rfl | rfl
          · simpa using ((pairType_eq_zero_iff M _ w₀).1 (hfw0 y.2)).2
          · simpa using ((pairType_eq_one_iff M _ w₁).1 (hfw1 y.2)).2
        · rcases fin2_cases j₁ with rfl | rfl <;> rcases fin2_cases j₂ with rfl | rfl
          · simpa using ((loopBit_eq_iff M w₀ true).1 hlw0).symm
          · simp [fstBit, ((pairType_eq_one_iff M w₀ w₁).1 hppq).1]
          · simpa [sndBit] using ((pairType_eq_one_iff M w₀ w₁).1 hppq).2
          · simpa using ((loopBit_eq_iff M w₁ true).1 hlw1).symm
      · rw [vertexCount_toD, mClusterExt_card, hc]; change (∑ _ : Fin 1, a) + 2 = _; simp
  rcases (char (dJ11 a ha)).1 rfl with ⟨hc, hh1, hp0, hp1, hno⟩
  exact (char (φ (dJ11 a ha))).2
    ⟨(aut_vertexCount φ _).trans hc, (aut_subLE_of_fix (hφ.2.1 true 1) _).2 hh1,
     (aut_subLE_of_fix (fix_dPointed hφ ha true 0) _).2 hp0,
     (aut_subLE_of_fix (fix_dPointed hφ ha true 1) _).2 hp1,
     fun h => hno ((aut_subLE_of_fix (fix_dJ11Neg hφ) _).1 h)⟩

private lemma pairExt_phi_decomp {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) {k : ℕ}
    (a : Fin (k + 1) → ℕ) (ha : ∀ i, 0 < a i) (hmono : StrictMono a) (ha0 : 4 ≤ a 0)
    (conn : Fin (k + 1) → Fin 2 → Bool) (hdist : ∃ i₀, conn i₀ 0 ≠ conn i₀ 1)
    (b₁ b₂ : Bool) (t : Fin 4) :
    ∃ t' : Fin 4, φ (mClusterExt a ha (mPair b₁ b₂ t) conn).toD =
      (mClusterExt a ha (mPair b₁ b₂ t') conn).toD := by
  rcases clusterExt_phi_decomp hφ a ha hmono (m := 3) (by omega) ha0 (mPair b₁ b₂ t)
    (by change 2 < 3; omega) conn with ⟨U', conn', hU', heq⟩
  let _ : Fintype U'.V := U'.instFin
  have hex : ∀ (u : Fin 2) (b : Bool), loopBit (mPair b₁ b₂ t) u = b →
      ∃ v : U'.V, loopBit U' v = b ∧ ∀ i, conn' i v = conn i u := fun u b hub => by
    refine (subLE_dF1_clusterExt_iff a ha hmono (fun i => conn i u) b U'
      (by rw [hU']; change 2 < a 0; omega) conn').1 ?_
    rw [← heq, aut_subLE_of_fix (fix_dF1 hφ a ha hmono ha0 (fun i => conn i u) b)]
    exact (subLE_dF1_clusterExt_iff a ha hmono (fun i => conn i u) b (mPair b₁ b₂ t)
      (by change 2 < a 0; omega) conn).2 ⟨u, hub, fun _ => rfl⟩
  rcases hex 0 b₁ (loopBit_mPair_zero b₁ b₂ t) with ⟨v₀, hlv0, hcv0⟩
  rcases hex 1 b₂ (loopBit_mPair_one b₁ b₂ t) with ⟨v₁, hlv1, hcv1⟩
  rcases hdist with ⟨i₀, hi₀⟩
  have hv_ne : v₀ ≠ v₁ := fun e => hi₀ ((hcv0 i₀).symm.trans ((e ▸ hcv1 i₀)))
  let g : Fin 2 → U'.V := fun u => if u = 0 then v₀ else v₁
  have hg_inj : Function.Injective g := fun u₁ u₂ e => by
    rcases fin2_cases u₁ with rfl | rfl <;> rcases fin2_cases u₂ with rfl | rfl <;>
      first | rfl | exact (hv_ne e).elim | exact (hv_ne e.symm).elim
  let eU : Fin 2 ≃ U'.V := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg_inj, (Fintype.card_fin 2).trans hU'.symm⟩)
  refine ⟨pairType U' v₀ v₁, heq.trans ((model_toD_eq_iff _ _).2
    ⟨Equiv.sumCongr (Equiv.refl _) eU.symm, ?_⟩)⟩
  have hsym : ∀ u, eU u = g u := fun _ => rfl
  refine fun p q => ?_
  let eFwd : (mClusterExt a ha (mPair b₁ b₂ (pairType U' v₀ v₁)) conn).V ≃
      (mClusterExt a ha U' conn').V := Equiv.sumCongr (Equiv.refl _) eU
  suffices ∀ r s, (mClusterExt a ha (mPair b₁ b₂ (pairType U' v₀ v₁)) conn).adj r s ↔
      (mClusterExt a ha U' conn').adj (eFwd r) (eFwd s) by
    simpa [eFwd] using (this (eFwd.symm p) (eFwd.symm q)).symm
  rintro (x | u₁) (y | u₂)
  · exact Iff.rfl
  · change conn x.1 u₂ = true ↔ conn' x.1 (g u₂) = true
    rcases fin2_cases u₂ with rfl | rfl
    · simp [g, hcv0]
    · simp [g, hcv1]
  · exact Iff.rfl
  · rcases fin2_cases u₁ with rfl | rfl <;> rcases fin2_cases u₂ with rfl | rfl
    · simpa [eFwd, hsym, g] using ((loopBit_eq_iff U' v₀ b₁).1 hlv0).symm
    · simp [eFwd, hsym, g, adj_iff_fstBit_pairType U' v₀ v₁]
    · simp [eFwd, hsym, g, adj_iff_sndBit_pairType U' v₀ v₁]
    · simpa [eFwd, hsym, g] using ((loopBit_eq_iff U' v₁ b₂).1 hlv1).symm

private abbrev mF2Pair (a₀ a₁ : ℕ) (h0 : 0 < a₀) (h1 : 0 < a₁) (b₁ b₂ : Bool) (t : Fin 4) :
    Model :=
  mClusterExt (pairNat a₀ a₁) (pairNat_pos h0 h1) (mPair b₁ b₂ t)
    fun i u => if i = u then true else false

private noncomputable def dF2Pair (a₀ a₁ : ℕ) (h0 : 0 < a₀) (h1 : 0 < a₁) (b₁ b₂ : Bool)
    (t : Fin 4) : D :=
  (mF2Pair a₀ a₁ h0 h1 b₁ b₂ t).toD

private lemma fix_dF2Pair {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) {a₀ a₁ : ℕ}
    (ha0 : 4 ≤ a₀) (h01 : a₀ < a₁) (b₁ b₂ : Bool) (t : Fin 4) :
    φ (dF2Pair a₀ a₁ (by omega) (by omega) b₁ b₂ t) =
      dF2Pair a₀ a₁ (by omega) (by omega) b₁ b₂ t := by
  have h0 : 0 < a₀ := by omega
  have h1 : 0 < a₁ := by omega
  rcases pairExt_phi_decomp hφ (pairNat a₀ a₁) (pairNat_pos h0 h1) (pairNat_strictMono h01) ha0
    (fun i u => if i = u then true else false) ⟨0, by simp⟩ b₁ b₂ t with ⟨t', ht'⟩
  change φ (dF2Pair a₀ a₁ h0 h1 b₁ b₂ t) = dF2Pair a₀ a₁ h0 h1 b₁ b₂ t' at ht'
  suffices hteq : t' = t by rw [ht', hteq]
  have inv : ∀ {u : D}, φ u = u →
      (SubLE u (dF2Pair a₀ a₁ h0 h1 b₁ b₂ t') ↔ SubLE u (dF2Pair a₀ a₁ h0 h1 b₁ b₂ t)) :=
    fun hu => by rw [← ht']; exact aut_subLE_of_fix hu _
  -- Helper: an `a₁`-clique in `mF2Pair a₀ a₁ h0 h1 b₁ b₂ s` lands in component `1`.
  have a1_in_1 : ∀ (s : Fin 4) {f : Fin a₁ → (mF2Pair a₀ a₁ h0 h1 b₁ b₂ s).V},
      Function.Injective f →
      (∀ x y, x ≠ y → pairType (mF2Pair a₀ a₁ h0 h1 b₁ b₂ s) (f x) (f y) = 3) →
      ∃ g : Fin a₁ → Fin a₁, Function.Injective g ∧ ∀ x, f x = Sum.inl ⟨1, g x⟩ := by
    intro s f hf hpf
    rcases clique_in_clusterExt (show (mPair b₁ b₂ s).card < a₁ by change 2 < a₁; omega) hf hpf
      with ⟨j, g, hg, hfg⟩
    rcases fin2_cases j with rfl | rfl
    · have := Fintype.card_le_of_injective g hg
      simp only [Fintype.card_fin] at this; change a₁ ≤ a₀ at this; omega
    · exact ⟨g, hg, hfg⟩
  cases b₁ <;> cases b₂
  · -- Case `(false, false)`: separate `{0, 1, 2, 3}` via `has013`, `dStarIn false`, and `dJ0 a₁`.
    let has013 : D → Prop := fun x => ∃ w : D, vertexCount w = 3 ∧ IsHom false w ∧
      SubLE (dHom2 false 0) w ∧ SubLE (dHom2 false 1) w ∧ SubLE (dHom2 false 3) w ∧ SubLE w x
    have h013_iff : ∀ s : Fin 4, has013 (dF2Pair a₀ a₁ h0 h1 false false s) ↔ s = 3 := fun s => by
      let E := mF2Pair a₀ a₁ h0 h1 false false s
      constructor
      · rintro ⟨w, hcw, hhw, hw0, hw1, hw3, hle⟩
        rcases exists_model w with ⟨W, rfl⟩
        let _ : Fintype W.V := W.instFin
        have hcW : Fintype.card W.V = 3 := (vertexCount_toD W).symm.trans hcw
        rcases (model_subLE_iff W E).1 hle with ⟨f, hf, hfa⟩
        have hpt : ∀ p q, pairType W p q = pairType E (f p) (f q) := fun p q => by
          unfold pairType; rw [pbool_congr (hfa p q), pbool_congr (hfa q p)]
        rcases (subLE_dHom2_iff false 3 W).1 hw3 with ⟨p, q, hpq, _, _, hpq3⟩
        rcases (subLE_dHom2_iff false 0 W).1 hw0 with ⟨a, b, hab, _, _, hab0⟩
        rcases (subLE_dHom2_iff false 1 W).1 hw1 with ⟨c, d, hcd, _, _, hcd1⟩
        have hpqE : pairType E (f p) (f q) = 3 := (hpt p q).symm.trans hpq3
        -- If `f p` and `f q` lie in the same `Sum.inl ⟨i, _⟩`, they are twins to every `r` in `W`!
        have not_inl : ∀ i x y, ¬ (f p = Sum.inl ⟨i, x⟩ ∧ f q = Sum.inl ⟨i, y⟩) := by
          rintro i x y ⟨hfp, hfq⟩
          have twin : ∀ z : W.V, z ≠ p → z ≠ q → pairType W p z = pairType W q z :=
            fun z hzp hzq => by
            rw [hpt p z, hpt q z, hfp, hfq]
            cases hz : f z with
            | inl r =>
              by_cases hir : i = r.1
              · cases r with | mk ri rx =>
                subst hir
                have hx : x.val ≠ rx.val := fun e => hzp (hf (hz.trans
                  ((congr_arg (fun t => (Sum.inl ⟨i, t⟩ : E.V)) (Fin.ext e.symm)).trans hfp.symm)))
                have hy : y.val ≠ rx.val := fun e => hzq (hf (hz.trans
                  ((congr_arg (fun t => (Sum.inl ⟨i, t⟩ : E.V)) (Fin.ext e.symm)).trans hfq.symm)))
                have h3x : pairType E (Sum.inl ⟨i, x⟩) (Sum.inl ⟨i, rx⟩) = 3 :=
                  (pairType_eq_three_iff E _ _).2 ⟨⟨rfl, hx⟩, ⟨rfl, hx.symm⟩⟩
                have h3y : pairType E (Sum.inl ⟨i, y⟩) (Sum.inl ⟨i, rx⟩) = 3 :=
                  (pairType_eq_three_iff E _ _).2 ⟨⟨rfl, hy⟩, ⟨rfl, hy.symm⟩⟩
                rw [h3x, h3y]
              · have h0x : pairType E (Sum.inl ⟨i, x⟩) (Sum.inl r) = 0 :=
                  (pairType_eq_zero_iff E _ _).2 ⟨fun ⟨e, _⟩ => hir e, fun ⟨e, _⟩ => hir e.symm⟩
                have h0y : pairType E (Sum.inl ⟨i, y⟩) (Sum.inl r) = 0 :=
                  (pairType_eq_zero_iff E _ _).2 ⟨fun ⟨e, _⟩ => hir e, fun ⟨e, _⟩ => hir e.symm⟩
                rw [h0x, h0y]
            | inr u =>
              change pairType (mClusterExt _ _ _ _) _ _ = pairType (mClusterExt _ _ _ _) _ _
              rw [pairType_clusterExt_inl_inr, pairType_clusterExt_inl_inr]
          -- Obtain the unique third vertex `r` of `W`.
          have hexr : ∃ r : W.V, r ≠ p ∧ r ≠ q ∧ ∀ z : W.V, z = p ∨ z = q ∨ z = r := by
            let _ : DecidableEq W.V := Classical.decEq W.V
            have hne_s : (Finset.univ \ {p, q} : Finset W.V).Nonempty := by
              apply Finset.card_pos.1
              have hsub : ({p, q} : Finset W.V) ⊆ Finset.univ := Finset.subset_univ _
              rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, Finset.card_pair hpq,
                  Finset.card_univ, hcW]; omega
            rcases hne_s with ⟨r, hr⟩
            rcases Finset.mem_sdiff.1 hr with ⟨_, hrpq⟩
            have hrp : r ≠ p := fun e => hrpq (by simp [e])
            have hrq : r ≠ q := fun e => hrpq (by simp [e])
            refine ⟨r, hrp, hrq, fun z => ?_⟩
            let g : Fin 3 → W.V | ⟨0, _⟩ => p | ⟨1, _⟩ => q | ⟨2, _⟩ => r
            have hg : Function.Injective g := fun u₁ u₂ e => by
              rcases fin3_cases u₁ with rfl | rfl | rfl <;>
                rcases fin3_cases u₂ with rfl | rfl | rfl <;>
                first | rfl | exact (hpq e).elim | exact (hpq e.symm).elim |
                  exact (hrp e.symm).elim | exact (hrp e).elim |
                  exact (hrq e.symm).elim | exact (hrq e).elim
            rcases ((Fintype.bijective_iff_injective_and_card g).2
              ⟨hg, by simp [hcW]⟩).2 z with ⟨u, rfl⟩
            rcases fin3_cases u with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          rcases hexr with ⟨r, hrp, hrq, hcov⟩
          have hpqr : pairType W q p = 3 := (pairType_symm W p q).trans (by rw [hpq3]; rfl)
          have hpr0 : pairType W p r = 0 := by
            rcases hcov a with ha' | ha' | ha' <;> rcases hcov b with hb' | hb' | hb' <;>
              rw [ha', hb'] at hab hab0
            · exact (hab rfl).elim
            · cases hpq3.symm.trans hab0
            · exact hab0
            · cases hpqr.symm.trans hab0
            · exact (hab rfl).elim
            · exact (twin r hrp hrq).trans hab0
            · exact (pairType_symm W r p).trans (by rw [hab0]; rfl)
            · exact (twin r hrp hrq).trans ((pairType_symm W r q).trans (by rw [hab0]; rfl))
            · exact (hab rfl).elim
          have hqr0 : pairType W q r = 0 := (twin r hrp hrq).symm.trans hpr0
          have hrp0 : pairType W r p = 0 := (pairType_symm W p r).trans (by rw [hpr0]; rfl)
          have hrq0 : pairType W r q = 0 := (pairType_symm W q r).trans (by rw [hqr0]; rfl)
          rcases hcov c with hc' | hc' | hc' <;> rcases hcov d with hd' | hd' | hd' <;>
            rw [hc', hd'] at hcd hcd1 <;>
            first | exact (hcd rfl).elim | cases hpq3.symm.trans hcd1 |
              cases hpqr.symm.trans hcd1 | cases hpr0.symm.trans hcd1 |
              cases hqr0.symm.trans hcd1 | cases hrp0.symm.trans hcd1 |
              cases hrq0.symm.trans hcd1
        cases hfp : f p with
        | inl xp =>
          cases hfq : f q with
          | inl xq =>
            rw [hfp, hfq] at hpqE
            have hi : xp.1 = xq.1 := ((pairType_eq_three_iff E _ _).1 hpqE).1.1
            cases xp; cases xq; cases hi; exact (not_inl _ _ _ ⟨hfp, hfq⟩).elim
          | inr u =>
            rw [hfp, hfq] at hpqE; rw [pairType_clusterExt_inl_inr] at hpqE
            by_cases hxu : xp.1 = u
            · simp only [hxu, ↓reduceIte] at hpqE; cases hpqE
            · simp only [hxu, ↓reduceIte] at hpqE; cases hpqE
        | inr u₁ =>
          cases hfq : f q with
          | inl xq =>
            have h3 : pairType E (f q) (f p) = 3 :=
              (pairType_symm E (f p) (f q)).trans (by rw [hpqE]; rfl)
            rw [hfp, hfq] at h3; rw [pairType_clusterExt_inl_inr] at h3
            by_cases hxu : xq.1 = u₁
            · simp only [hxu, ↓reduceIte] at h3; cases h3
            · simp only [hxu, ↓reduceIte] at h3; cases h3
          | inr u₂ =>
            have hu : u₁ ≠ u₂ := fun e => hpq (hf (hfp.trans (e ▸ hfq.symm)))
            rw [hfp, hfq] at hpqE
            change pairType (mPair false false s) u₁ u₂ = 3 at hpqE
            rcases fin2_cases u₁ with rfl | rfl <;> rcases fin2_cases u₂ with rfl | rfl
            · exact (hu rfl).elim
            · rwa [pairType_mPair] at hpqE
            · have := (pairType_symm (mPair false false s) 0 1).symm.trans hpqE
              rw [pairType_mPair] at this
              rcases fin4_cases s with rfl | rfl | rfl | rfl <;> first | rfl | cases this
            · exact (hu rfl).elim
      · rintro rfl
        let mH : Model := finModel 2 fun i j =>
          (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
        refine ⟨mH.toD, rfl,
          (isHom_toD_iff false mH).2 fun i =>
            (loopBit_eq_iff mH i false).2 (by
              rcases fin3_cases i with rfl | rfl | rfl <;> simp [mH]),
          (subLE_dHom2_iff false 0 mH).2 ⟨0, 2, (by intro h; cases h),
            (loopBit_eq_iff mH 0 false).2 (by simp [mH]),
            (loopBit_eq_iff mH 2 false).2 (by simp [mH]),
            (pairType_eq_zero_iff mH 0 2).2 (by simp [mH])⟩,
          (subLE_dHom2_iff false 1 mH).2 ⟨0, 1, by simp,
            (loopBit_eq_iff mH 0 false).2 (by simp [mH]),
            (loopBit_eq_iff mH 1 false).2 (by simp [mH]),
            (pairType_eq_one_iff mH 0 1).2 (by simp [mH])⟩,
          (subLE_dHom2_iff false 3 mH).2 ⟨1, 2, (by intro h; cases h),
            (loopBit_eq_iff mH 1 false).2 (by simp [mH]),
            (loopBit_eq_iff mH 2 false).2 (by simp [mH]),
            (pairType_eq_three_iff mH 1 2).2 (by simp [mH])⟩,
          (model_subLE_iff mH E).2
            ⟨fun i => match i with
              | ⟨0, _⟩ => Sum.inl ⟨0, ⟨0, h0⟩⟩
              | ⟨1, _⟩ => Sum.inr 0
              | ⟨2, _⟩ => Sum.inr 1,
             by { intro a b e
                  rcases fin3_cases a with rfl | rfl | rfl <;>
                    rcases fin3_cases b with rfl | rfl | rfl <;> first | rfl | cases e },
             by { intro a b
                  rcases fin3_cases a with rfl | rfl | rfl <;>
                    rcases fin3_cases b with rfl | rfl | rfl <;> simp [mH, E, fstBit, sndBit] }⟩⟩
    have h013_inv : has013 (dF2Pair a₀ a₁ h0 h1 false false t') ↔
        has013 (dF2Pair a₀ a₁ h0 h1 false false t) := by
      rw [← ht']; constructor
      · rintro ⟨w, hc, hh, h0w, h1w, h3w, hle⟩
        exact ⟨φ.symm w, (aut_vertexCount φ.symm w).trans hc,
          (aut_isHom_iff hφ.1 false _).1 (by simpa using hh),
          (aut_subLE_of_fix (hφ.2.1 false 0) _).1 (by simpa using h0w),
          (aut_subLE_of_fix (hφ.2.1 false 1) _).1 (by simpa using h1w),
          (aut_subLE_of_fix (hφ.2.1 false 3) _).1 (by simpa using h3w),
          φ.map_rel_iff.1 (by simpa using hle)⟩
      · rintro ⟨w, hc, hh, h0w, h1w, h3w, hle⟩
        exact ⟨φ w, (aut_vertexCount φ w).trans hc,
          (aut_isHom_iff hφ.1 false w).2 hh,
          (aut_subLE_of_fix (hφ.2.1 false 0) w).2 h0w,
          (aut_subLE_of_fix (hφ.2.1 false 1) w).2 h1w,
          (aut_subLE_of_fix (hφ.2.1 false 3) w).2 h3w,
          φ.map_rel_iff.2 hle⟩
    have h3eq : t' = 3 ↔ t = 3 := by rw [← h013_iff t', ← h013_iff t]; exact h013_inv
    have hst_iff : ∀ s : Fin 4,
        SubLE (dStarIn false) (dF2Pair a₀ a₁ h0 h1 false false s) ↔ s = 1 ∨ s = 2 := fun s => by
      let E := mF2Pair a₀ a₁ h0 h1 false false s
      constructor
      · intro hle
        by_contra hns
        have hs03 : s = 0 ∨ s = 3 := by
          rcases fin4_cases s with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (hns (Or.inl rfl)).elim
          · exact (hns (Or.inr rfl)).elim
          · exact Or.inr rfl
        rcases (model_subLE_iff (mStarIn false) E).1 hle with ⟨f, hf, hfa⟩
        have h10 : pairType E (f 1) (f 0) = 1 :=
          (pairType_eq_one_iff E _ _).2 ⟨(hfa 1 0).1 (by simp), mt (hfa 0 1).2 (by simp)⟩
        have h20 : pairType E (f 2) (f 0) = 1 :=
          (pairType_eq_one_iff E _ _).2 ⟨(hfa 2 0).1 (by simp), mt (hfa 0 2).2 (by simp)⟩
        have h12 : pairType E (f 1) (f 2) = 0 :=
          (pairType_eq_zero_iff E _ _).2 ⟨mt (hfa 1 2).2 (by simp), mt (hfa 2 1).2 (by simp)⟩
        have hf0 : ∃ u, f 0 = Sum.inr u := by
          cases h : f 0 with
          | inr u => exact ⟨u, rfl⟩
          | inl x =>
            rw [h] at h10
            cases h1 : f 1 with
            | inl y =>
              rw [h1] at h10; rcases (pairType_eq_one_iff E _ _).1 h10 with ⟨e1, n2⟩
              exact (n2 ⟨e1.1.symm, e1.2.symm⟩).elim
            | inr u => rw [h1] at h10; exact (((pairType_eq_one_iff E _ _).1 h10).1).elim
        rcases hf0 with ⟨u, hu⟩
        have hin : ∀ r : Fin 3, pairType E (f r) (Sum.inr u) = 1 →
            ∃ x : Fin (pairNat a₀ a₁ u), f r = Sum.inl ⟨u, x⟩ := fun r hr => by
          cases h : f r with
          | inl y =>
            rw [h, pairType_clusterExt_inl_inr] at hr
            by_cases hyu : y.1 = u
            · cases y; cases hyu; exact ⟨_, rfl⟩
            · rw [if_neg hyu] at hr; cases hr
          | inr v =>
            rw [h] at hr; change pairType (mPair false false s) v u = 1 at hr
            rcases fin2_cases v with rfl | rfl <;> rcases fin2_cases u with rfl | rfl <;>
              rcases hs03 with rfl | rfl
            · have := ((pairType_eq_one_iff (mPair false false 0) 0 0).1 hr).1; simp at this
            · have := ((pairType_eq_one_iff (mPair false false 3) 0 0).1 hr).1; simp at this
            · rw [pairType_mPair] at hr; cases hr
            · rw [pairType_mPair] at hr; cases hr
            · rw [pairType_symm, pairType_mPair] at hr; cases hr
            · rw [pairType_symm, pairType_mPair] at hr; cases hr
            · have := ((pairType_eq_one_iff (mPair false false 0) 1 1).1 hr).1; simp at this
            · have := ((pairType_eq_one_iff (mPair false false 3) 1 1).1 hr).1; simp at this
        rcases hin 1 (hu ▸ h10) with ⟨x₁, hx₁⟩
        rcases hin 2 (hu ▸ h20) with ⟨x₂, hx₂⟩
        have hne : x₁ ≠ x₂ := fun e =>
          hf.ne (show (1 : Fin 3) ≠ 2 by intro h; cases h) (hx₁.trans (e ▸ hx₂.symm))
        rw [hx₁, hx₂] at h12
        exact ((pairType_eq_zero_iff E _ _).1 h12).1 ⟨rfl, Fin.val_ne_of_ne hne⟩
      · rintro (rfl | rfl)
        · refine (model_subLE_iff (mStarIn false) E).2
            ⟨fun i => match i with
              | ⟨0, _⟩ => Sum.inr 1
              | ⟨1, _⟩ => Sum.inl ⟨1, ⟨0, h1⟩⟩
              | ⟨2, _⟩ => Sum.inr 0,
             by { intro a b e
                  rcases fin3_cases a with rfl | rfl | rfl <;>
                    rcases fin3_cases b with rfl | rfl | rfl <;> first | rfl | cases e },
             by { intro a b
                  rcases fin3_cases a with rfl | rfl | rfl <;>
                    rcases fin3_cases b with rfl | rfl | rfl <;> simp [E, fstBit, sndBit] }⟩
        · refine (model_subLE_iff (mStarIn false) E).2
            ⟨fun i => match i with
              | ⟨0, _⟩ => Sum.inr 0
              | ⟨1, _⟩ => Sum.inl ⟨0, ⟨0, h0⟩⟩
              | ⟨2, _⟩ => Sum.inr 1,
             by { intro a b e
                  rcases fin3_cases a with rfl | rfl | rfl <;>
                    rcases fin3_cases b with rfl | rfl | rfl <;> first | rfl | cases e },
             by { intro a b
                  rcases fin3_cases a with rfl | rfl | rfl <;>
                    rcases fin3_cases b with rfl | rfl | rfl <;> simp [E, fstBit, sndBit] }⟩
    have hj0_iff : ∀ s : Fin 4,
        SubLE (dJ0 a₁ h1) (dF2Pair a₀ a₁ h0 h1 false false s) ↔ s = 1 := fun s => by
      let E := mF2Pair a₀ a₁ h0 h1 false false s
      constructor
      · intro hle
        rcases (model_subLE_iff (mJ0 a₁ h1) E).1 hle with ⟨f, hf, hfa⟩
        have hpt : ∀ p q, pairType (mJ0 a₁ h1) p q = pairType E (f p) (f q) := fun p q => by
          unfold pairType; rw [pbool_congr (hfa p q), pbool_congr (hfa q p)]
        rcases a1_in_1 s (f := fun x => f (Sum.inl ⟨0, x⟩))
          (fun x y e => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj (hf e))).2)
          (fun x y hxy => (hpt _ _).symm.trans ((pairType_eq_three_iff (mJ0 a₁ h1) _ _).2
            ⟨⟨rfl, Fin.val_ne_of_ne hxy⟩, ⟨rfl, Fin.val_ne_of_ne hxy.symm⟩⟩)) with ⟨g, _, hfg⟩
        have hw : f (Sum.inr 0) = Sum.inr 1 := by
          have e1 := (hfa (Sum.inl ⟨0, ⟨0, h1⟩⟩) (Sum.inr 0)).1 rfl
          have n2 := mt (hfa (Sum.inr 0) (Sum.inl ⟨0, ⟨0, h1⟩⟩)).2 (by simp)
          have hfg0 : f (Sum.inl ⟨0, ⟨0, h1⟩⟩) = Sum.inl ⟨1, g ⟨0, h1⟩⟩ := hfg ⟨0, h1⟩
          rw [hfg0] at e1 n2
          cases h : f (Sum.inr 0) with
          | inl y => rw [h] at e1 n2; exact (n2 ⟨e1.1.symm, e1.2.symm⟩).elim
          | inr u =>
            rw [h] at e1; rcases fin2_cases u with rfl | rfl
            · cases e1
            · rfl
        let p₁ : (mJ0 a₁ h1).V := Sum.inl ⟨1, ⟨0, Nat.one_pos⟩⟩
        have hu : f p₁ = Sum.inr 0 := by
          have euw := (hfa p₁ (Sum.inr 0)).1 rfl
          have n0u := mt (hfa (Sum.inl ⟨0, ⟨0, h1⟩⟩) p₁).2 (fun e => by cases e.1)
          have hfg0 : f (Sum.inl ⟨0, ⟨0, h1⟩⟩) = Sum.inl ⟨1, g ⟨0, h1⟩⟩ := hfg ⟨0, h1⟩
          rw [hw] at euw; rw [hfg0] at n0u
          cases h : f p₁ with
          | inl y =>
            rw [h] at euw n0u
            rcases fin2_cases y.1 with hy | hy
            · change (if y.1 = 1 then true else false) = true at euw; simp [hy] at euw
            · have : (g ⟨0, h1⟩).val = y.2.val :=
                Classical.byContradiction fun ne => n0u ⟨hy.symm, ne⟩
              have heq_f : f (Sum.inl ⟨0, ⟨0, h1⟩⟩) = f p₁ := by
                rw [hfg0, h]; cases y; cases hy
                exact congr_arg (fun z : Fin a₁ => (Sum.inl ⟨(1 : Fin 2), z⟩ : E.V)) (Fin.ext this)
              cases congr_arg Sigma.fst (Sum.inl.inj (hf heq_f))
          | inr u =>
            rcases fin2_cases u with rfl | rfl
            · rfl
            · exact (hf.ne (show p₁ ≠ Sum.inr 0 by simp) (h.trans hw.symm)).elim
        have h1s : pairType E (f p₁) (f (Sum.inr 0)) = 1 :=
          (hpt _ _).symm.trans (by rw [pairType_clusterExt_inl_inr]; rfl)
        rw [hu, hw] at h1s; exact (pairType_mPair false false s).symm.trans h1s
      · rintro rfl
        refine (model_subLE_iff (mJ0 a₁ h1) E).2
          ⟨Sum.elim (fun ⟨r, x⟩ => match r with
              | ⟨0, _⟩ => Sum.inl ⟨1, x⟩
              | ⟨1, _⟩ => Sum.inr 0) fun _ => Sum.inr 1,
           by { rintro (⟨r₁, x₁⟩ | u₁) (⟨r₂, x₂⟩ | u₂) e
                · rcases fin2_cases r₁ with rfl | rfl <;> rcases fin2_cases r₂ with rfl | rfl
                  · exact congr_arg (fun z : Fin a₁ => (Sum.inl ⟨(0 : Fin 2), z⟩ : (mJ0 a₁ h1).V))
                      (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj e)).2)
                  · cases e
                  · cases e
                  · exact congr_arg (fun z : Fin 1 => (Sum.inl ⟨(1 : Fin 2), z⟩ : (mJ0 a₁ h1).V))
                      (Subsingleton.elim (α := Fin 1) x₁ x₂)
                · rcases fin2_cases r₁ with rfl | rfl <;> cases e
                · rcases fin2_cases r₂ with rfl | rfl <;> cases e
                · exact congr_arg Sum.inr (Subsingleton.elim (α := Fin 1) u₁ u₂) },
           by { rintro (⟨r₁, x₁⟩ | u₁) (⟨r₂, x₂⟩ | u₂)
                · rcases fin2_cases r₁ with rfl | rfl <;> rcases fin2_cases r₂ with rfl | rfl
                  · exact ⟨fun ⟨_, h⟩ => ⟨rfl, h⟩, fun ⟨_, h⟩ => ⟨rfl, h⟩⟩
                  · simp [E]
                  · simp [E]
                  · have hx : x₁.val = x₂.val :=
                      congr_arg Fin.val (Subsingleton.elim (α := Fin 1) x₁ x₂)
                    simp [hx, E]
                · rcases fin2_cases r₁ with rfl | rfl <;> simp [E, fstBit]
                · rcases fin2_cases r₂ with rfl | rfl <;> simp [E, sndBit]
                · simp [E] }⟩
    have h12eq : (t' = 1 ∨ t' = 2) ↔ (t = 1 ∨ t = 2) := by
      rw [← hst_iff t', ← hst_iff t]; exact inv (hφ.2.2.2 false).2
    have h1eq : t' = 1 ↔ t = 1 := by
      rw [← hj0_iff t', ← hj0_iff t]; exact inv (fix_dJ0 hφ (by omega))
    rcases fin4_cases t' with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases t with rfl | rfl | rfl | rfl <;>
      first | rfl | (have := h3eq.1 rfl; cases this) | (have := h3eq.2 rfl; cases this) |
        (have := h1eq.1 rfl; cases this) | (have := h1eq.2 rfl; cases this) |
        (rcases h12eq.1 (Or.inr rfl) with h | h <;> cases h) |
        (rcases h12eq.2 (Or.inr rfl) with h | h <;> cases h)
  · -- Case `(false, true)`: `dMix2 2` (`s = 2`), `dMix2 3` (`s = 3`), `dJ1 a₁` (`s = 1`).
    have hm_iff : ∀ r : Fin 4, r = 2 ∨ r = 3 → ∀ s : Fin 4,
        SubLE (dMix2 r) (dF2Pair a₀ a₁ h0 h1 false true s) ↔ s = r := fun r hr s => by
      let E := mF2Pair a₀ a₁ h0 h1 false true s
      constructor
      · intro hle
        rcases (subLE_dMix2_iff r E).1 hle with ⟨p | u₁, q | u₂, hlp, hlq, hpt⟩
        · have : loopBit E (Sum.inl q) = false := (pbool_eq_false_iff _).2 fun e => e.2 rfl
          exact Bool.noConfusion (this.symm.trans hlq)
        · rw [pairType_clusterExt_inl_inr] at hpt
          by_cases hpu : p.1 = u₂ <;> simp only [hpu, ↓reduceIte] at hpt <;>
            rcases hr with rfl | rfl <;> cases hpt
        · have : loopBit E (Sum.inl q) = false := (pbool_eq_false_iff _).2 fun e => e.2 rfl
          exact Bool.noConfusion (this.symm.trans hlq)
        · rcases fin2_cases u₁ with rfl | rfl <;> rcases fin2_cases u₂ with rfl | rfl
          · exact Bool.noConfusion (hlp.symm.trans hlq)
          · exact (pairType_mPair false true s).symm.trans hpt
          · exact Bool.noConfusion ((loopBit_mPair_one false true s).symm.trans hlp)
          · exact Bool.noConfusion (hlp.symm.trans hlq)
      · intro hs; subst hs
        exact (subLE_dMix2_iff s E).2 ⟨Sum.inr 0, Sum.inr 1,
          loopBit_mPair_zero false true s, loopBit_mPair_one false true s,
          pairType_mPair false true s⟩
    have hj1_iff : ∀ s : Fin 4,
        SubLE (dJ1 a₁ h1) (dF2Pair a₀ a₁ h0 h1 false true s) ↔ s = 1 := fun s => by
      let E := mF2Pair a₀ a₁ h0 h1 false true s
      constructor
      · intro hle
        rcases (model_subLE_iff (mJ1 a₁ h1) E).1 hle with ⟨f, hf, hfa⟩
        have hpt : ∀ p q, pairType (mJ1 a₁ h1) p q = pairType E (f p) (f q) := fun p q => by
          unfold pairType; rw [pbool_congr (hfa p q), pbool_congr (hfa q p)]
        rcases a1_in_1 s (f := fun x => f (Sum.inl ⟨0, x⟩))
          (fun x y e => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj (hf e))).2)
          (fun x y hxy => (hpt _ _).symm.trans ((pairType_eq_three_iff (mJ1 a₁ h1) _ _).2
            ⟨⟨rfl, Fin.val_ne_of_ne hxy⟩, ⟨rfl, Fin.val_ne_of_ne hxy.symm⟩⟩)) with ⟨g, _, hfg⟩
        have hw : f (Sum.inr 0) = Sum.inr 1 := by
          have hww := (hfa (Sum.inr 0) (Sum.inr 0)).1 rfl
          cases h : f (Sum.inr 0) with
          | inl y => rw [h] at hww; exact (hww.2 rfl).elim
          | inr u =>
            rw [h] at hww; rcases fin2_cases u with rfl | rfl
            · simp [E] at hww
            · rfl
        let p₁ : (mJ1 a₁ h1).V := Sum.inl ⟨1, ⟨0, Nat.one_pos⟩⟩
        have hu : f p₁ = Sum.inr 0 := by
          have euw := (hfa p₁ (Sum.inr 0)).1 rfl
          have n0u := mt (hfa (Sum.inl ⟨0, ⟨0, h1⟩⟩) p₁).2 (fun e => by cases e.1)
          have hfg0 : f (Sum.inl ⟨0, ⟨0, h1⟩⟩) = Sum.inl ⟨1, g ⟨0, h1⟩⟩ := hfg ⟨0, h1⟩
          rw [hw] at euw; rw [hfg0] at n0u
          cases h : f p₁ with
          | inl y =>
            rw [h] at euw n0u
            rcases fin2_cases y.1 with hy | hy
            · change (if y.1 = 1 then true else false) = true at euw; simp [hy] at euw
            · have : (g ⟨0, h1⟩).val = y.2.val :=
                Classical.byContradiction fun ne => n0u ⟨hy.symm, ne⟩
              have heq_f : f (Sum.inl ⟨0, ⟨0, h1⟩⟩) = f p₁ := by
                rw [hfg0, h]; cases y; cases hy
                exact congr_arg (fun z : Fin a₁ => (Sum.inl ⟨(1 : Fin 2), z⟩ : E.V)) (Fin.ext this)
              cases congr_arg Sigma.fst (Sum.inl.inj (hf heq_f))
          | inr u =>
            rcases fin2_cases u with rfl | rfl
            · rfl
            · exact (hf.ne (show p₁ ≠ Sum.inr 0 by simp) (h.trans hw.symm)).elim
        have h1s : pairType E (f p₁) (f (Sum.inr 0)) = 1 :=
          (hpt _ _).symm.trans (by rw [pairType_clusterExt_inl_inr]; rfl)
        rw [hu, hw] at h1s; exact (pairType_mPair false true s).symm.trans h1s
      · rintro rfl
        refine (model_subLE_iff (mJ1 a₁ h1) E).2
          ⟨Sum.elim (fun ⟨r, x⟩ => match r with
              | ⟨0, _⟩ => Sum.inl ⟨1, x⟩
              | ⟨1, _⟩ => Sum.inr 0) fun _ => Sum.inr 1,
           by { rintro (⟨r₁, x₁⟩ | u₁) (⟨r₂, x₂⟩ | u₂) e
                · rcases fin2_cases r₁ with rfl | rfl <;> rcases fin2_cases r₂ with rfl | rfl
                  · exact congr_arg (fun z : Fin a₁ => (Sum.inl ⟨(0 : Fin 2), z⟩ : (mJ1 a₁ h1).V))
                      (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj e)).2)
                  · cases e
                  · cases e
                  · exact congr_arg (fun z : Fin 1 => (Sum.inl ⟨(1 : Fin 2), z⟩ : (mJ1 a₁ h1).V))
                      (Subsingleton.elim (α := Fin 1) x₁ x₂)
                · rcases fin2_cases r₁ with rfl | rfl <;> cases e
                · rcases fin2_cases r₂ with rfl | rfl <;> cases e
                · exact congr_arg Sum.inr (Subsingleton.elim (α := Fin 1) u₁ u₂) },
           by { rintro (⟨r₁, x₁⟩ | u₁) (⟨r₂, x₂⟩ | u₂)
                · rcases fin2_cases r₁ with rfl | rfl <;> rcases fin2_cases r₂ with rfl | rfl
                  · exact ⟨fun ⟨_, h⟩ => ⟨rfl, h⟩, fun ⟨_, h⟩ => ⟨rfl, h⟩⟩
                  · simp [E]
                  · simp [E]
                  · have hx : x₁.val = x₂.val :=
                      congr_arg Fin.val (Subsingleton.elim (α := Fin 1) x₁ x₂)
                    simp [hx, E]
                · rcases fin2_cases r₁ with rfl | rfl <;> simp [E, fstBit]
                · rcases fin2_cases r₂ with rfl | rfl <;> simp [E, sndBit]
                · simp [E] }⟩
    have h2 : t' = 2 ↔ t = 2 := by
      rw [← hm_iff 2 (Or.inl rfl) t', ← hm_iff 2 (Or.inl rfl) t]; exact inv (hφ.2.2.1 2)
    have h3 : t' = 3 ↔ t = 3 := by
      rw [← hm_iff 3 (Or.inr rfl) t', ← hm_iff 3 (Or.inr rfl) t]; exact inv (hφ.2.2.1 3)
    have h1eq : t' = 1 ↔ t = 1 := by
      rw [← hj1_iff t', ← hj1_iff t]; exact inv (fix_dJ1 hφ h1)
    rcases fin4_cases t' with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases t with rfl | rfl | rfl | rfl <;>
      first | rfl | cases h1eq.1 rfl | cases h1eq.2 rfl | cases h2.1 rfl | cases h2.2 rfl |
        cases h3.1 rfl | cases h3.2 rfl
  · -- Case `(true, false)`: `dMix2 2` (`swapBC s = 2`, i.e. `s = 1`), `dMix2 3` (`s = 3`),
    -- and `dJ1 a₀` (`s = 2`).
    have hm_iff : ∀ r : Fin 4, r = 2 ∨ r = 3 → ∀ s : Fin 4,
        SubLE (dMix2 r) (dF2Pair a₀ a₁ h0 h1 true false s) ↔ swapBC s = r := fun r hr s => by
      let E := mF2Pair a₀ a₁ h0 h1 true false s
      constructor
      · intro hle
        rcases (subLE_dMix2_iff r E).1 hle with ⟨p | u₁, q | u₂, hlp, hlq, hpt⟩
        · have : loopBit E (Sum.inl q) = false := (pbool_eq_false_iff _).2 fun e => e.2 rfl
          exact Bool.noConfusion (this.symm.trans hlq)
        · rw [pairType_clusterExt_inl_inr] at hpt
          by_cases hpu : p.1 = u₂ <;> simp only [hpu, ↓reduceIte] at hpt <;>
            rcases hr with rfl | rfl <;> cases hpt
        · have : loopBit E (Sum.inl q) = false := (pbool_eq_false_iff _).2 fun e => e.2 rfl
          exact Bool.noConfusion (this.symm.trans hlq)
        · rcases fin2_cases u₁ with rfl | rfl <;> rcases fin2_cases u₂ with rfl | rfl
          · exact Bool.noConfusion (hlp.symm.trans hlq)
          · exact Bool.noConfusion ((loopBit_mPair_zero true false s).symm.trans hlp)
          · change pairType (mPair true false s) 1 0 = r at hpt
            rwa [pairType_symm, pairType_mPair] at hpt
          · exact Bool.noConfusion (hlp.symm.trans hlq)
      · intro hs
        refine (subLE_dMix2_iff r E).2 ⟨Sum.inr 1, Sum.inr 0,
          loopBit_mPair_one true false s, loopBit_mPair_zero true false s, ?_⟩
        change pairType (mPair true false s) 1 0 = r
        rwa [pairType_symm, pairType_mPair]
    have hj1_iff : ∀ s : Fin 4,
        SubLE (dJ1 a₀ h0) (dF2Pair a₀ a₁ h0 h1 true false s) ↔ s = 2 := fun s => by
      let E := mF2Pair a₀ a₁ h0 h1 true false s
      constructor
      · intro hle
        rcases (model_subLE_iff (mJ1 a₀ h0) E).1 hle with ⟨f, hf, hfa⟩
        have hpt : ∀ p q, pairType (mJ1 a₀ h0) p q = pairType E (f p) (f q) := fun p q => by
          unfold pairType; rw [pbool_congr (hfa p q), pbool_congr (hfa q p)]
        rcases clique_in_clusterExt (show (mPair true false s).card < a₀ by change 2 < a₀; omega)
          (f := fun x => f (Sum.inl ⟨0, x⟩))
          (fun x y e => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj (hf e))).2)
          (fun x y hxy => (hpt _ _).symm.trans ((pairType_eq_three_iff (mJ1 a₀ h0) _ _).2
            ⟨⟨rfl, Fin.val_ne_of_ne hxy⟩, ⟨rfl, Fin.val_ne_of_ne hxy.symm⟩⟩)) with ⟨j, g, _, hfg⟩
        have hw : f (Sum.inr 0) = Sum.inr 0 := by
          have hww := (hfa (Sum.inr 0) (Sum.inr 0)).1 rfl
          cases h : f (Sum.inr 0) with
          | inl y => rw [h] at hww; exact (hww.2 rfl).elim
          | inr u =>
            rw [h] at hww; rcases fin2_cases u with rfl | rfl
            · rfl
            · simp [E] at hww
        have hj0 : j = 0 := by
          have e1 := (hfa (Sum.inl ⟨0, ⟨0, h0⟩⟩) (Sum.inr 0)).1 rfl
          have hfg0 : f (Sum.inl ⟨0, ⟨0, h0⟩⟩) = Sum.inl ⟨j, g ⟨0, h0⟩⟩ := hfg ⟨0, h0⟩
          rw [hfg0, hw] at e1
          rcases fin2_cases j with rfl | rfl
          · rfl
          · cases e1
        subst hj0
        let p₁ : (mJ1 a₀ h0).V := Sum.inl ⟨1, ⟨0, Nat.one_pos⟩⟩
        have hu : f p₁ = Sum.inr 1 := by
          have euw := (hfa p₁ (Sum.inr 0)).1 rfl
          have n0u := mt (hfa (Sum.inl ⟨0, ⟨0, h0⟩⟩) p₁).2 (fun e => by cases e.1)
          have hfg0 : f (Sum.inl ⟨0, ⟨0, h0⟩⟩) = Sum.inl ⟨0, g ⟨0, h0⟩⟩ := hfg ⟨0, h0⟩
          rw [hw] at euw; rw [hfg0] at n0u
          cases h : f p₁ with
          | inl y =>
            rw [h] at euw n0u
            rcases fin2_cases y.1 with hy | hy
            · have : (g ⟨0, h0⟩).val = y.2.val :=
                Classical.byContradiction fun ne => n0u ⟨hy.symm, ne⟩
              have heq_f : f (Sum.inl ⟨0, ⟨0, h0⟩⟩) = f p₁ := by
                rw [hfg0, h]; cases y; cases hy
                exact congr_arg (fun z : Fin a₀ => (Sum.inl ⟨(0 : Fin 2), z⟩ : E.V)) (Fin.ext this)
              cases congr_arg Sigma.fst (Sum.inl.inj (hf heq_f))
            · change (if y.1 = 0 then true else false) = true at euw; simp [hy] at euw
          | inr u =>
            rcases fin2_cases u with rfl | rfl
            · exact (hf.ne (show p₁ ≠ Sum.inr 0 by simp) (h.trans hw.symm)).elim
            · rfl
        have h1s : pairType E (f p₁) (f (Sum.inr 0)) = 1 :=
          (hpt _ _).symm.trans (by rw [pairType_clusterExt_inl_inr]; rfl)
        rw [hu, hw] at h1s; change pairType (mPair true false s) 1 0 = 1 at h1s
        rw [pairType_symm, pairType_mPair] at h1s
        rcases fin4_cases s with rfl | rfl | rfl | rfl <;> first | rfl | cases h1s
      · rintro rfl
        refine (model_subLE_iff (mJ1 a₀ h0) E).2
          ⟨Sum.elim (fun ⟨r, x⟩ => match r with
              | ⟨0, _⟩ => Sum.inl ⟨0, x⟩
              | ⟨1, _⟩ => Sum.inr 1) fun _ => Sum.inr 0,
           by { rintro (⟨r₁, x₁⟩ | u₁) (⟨r₂, x₂⟩ | u₂) e
                · rcases fin2_cases r₁ with rfl | rfl <;> rcases fin2_cases r₂ with rfl | rfl
                  · exact congr_arg (fun z : Fin a₀ => (Sum.inl ⟨(0 : Fin 2), z⟩ : (mJ1 a₀ h0).V))
                      (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj e)).2)
                  · cases e
                  · cases e
                  · exact congr_arg (fun z : Fin 1 => (Sum.inl ⟨(1 : Fin 2), z⟩ : (mJ1 a₀ h0).V))
                      (Subsingleton.elim (α := Fin 1) x₁ x₂)
                · rcases fin2_cases r₁ with rfl | rfl <;> cases e
                · rcases fin2_cases r₂ with rfl | rfl <;> cases e
                · exact congr_arg Sum.inr (Subsingleton.elim (α := Fin 1) u₁ u₂) },
           by { rintro (⟨r₁, x₁⟩ | u₁) (⟨r₂, x₂⟩ | u₂)
                · rcases fin2_cases r₁ with rfl | rfl <;> rcases fin2_cases r₂ with rfl | rfl
                  · exact ⟨fun ⟨_, h⟩ => ⟨rfl, h⟩, fun ⟨_, h⟩ => ⟨rfl, h⟩⟩
                  · simp [E]
                  · simp [E]
                  · have hx : x₁.val = x₂.val :=
                      congr_arg Fin.val (Subsingleton.elim (α := Fin 1) x₁ x₂)
                    simp [hx, E]
                · rcases fin2_cases r₁ with rfl | rfl <;> simp [E, sndBit]
                · rcases fin2_cases r₂ with rfl | rfl <;> simp [E, fstBit]
                · simp [E] }⟩
    have h1eq : swapBC t' = 2 ↔ swapBC t = 2 := by
      rw [← hm_iff 2 (Or.inl rfl) t', ← hm_iff 2 (Or.inl rfl) t]; exact inv (hφ.2.2.1 2)
    have h3 : swapBC t' = 3 ↔ swapBC t = 3 := by
      rw [← hm_iff 3 (Or.inr rfl) t', ← hm_iff 3 (Or.inr rfl) t]; exact inv (hφ.2.2.1 3)
    have h2 : t' = 2 ↔ t = 2 := by
      rw [← hj1_iff t', ← hj1_iff t]; exact inv (fix_dJ1 hφ h0)
    rcases fin4_cases t' with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases t with rfl | rfl | rfl | rfl <;>
      first | rfl | cases h1eq.1 rfl | cases h1eq.2 rfl | cases h2.1 rfl | cases h2.2 rfl |
        cases h3.1 rfl | cases h3.2 rfl
  · -- Case `(true, true)`: `dHom2 true 0` (`s = 0`), `dHom2 true 3` (`s = 3`), `dJ11 a₁` (`s = 1`).
    have hh_iff : ∀ r : Fin 4, r = 0 ∨ r = 3 → ∀ s : Fin 4,
        SubLE (dHom2 true r) (dF2Pair a₀ a₁ h0 h1 true true s) ↔ s = r := fun r hr s => by
      let E := mF2Pair a₀ a₁ h0 h1 true true s
      constructor
      · intro hle
        rcases (subLE_dHom2_iff true r E).1 hle with ⟨p | u₁, q | u₂, hne, hlp, hlq, hpt⟩
        · have : loopBit E (Sum.inl p) = false := (pbool_eq_false_iff _).2 fun e => e.2 rfl
          exact Bool.noConfusion (this.symm.trans hlp)
        · have : loopBit E (Sum.inl p) = false := (pbool_eq_false_iff _).2 fun e => e.2 rfl
          exact Bool.noConfusion (this.symm.trans hlp)
        · have : loopBit E (Sum.inl q) = false := (pbool_eq_false_iff _).2 fun e => e.2 rfl
          exact Bool.noConfusion (this.symm.trans hlq)
        · change pairType (mPair true true s) u₁ u₂ = r at hpt
          rcases fin2_cases u₁ with rfl | rfl <;> rcases fin2_cases u₂ with rfl | rfl
          · exact (hne rfl).elim
          · rwa [pairType_mPair] at hpt
          · rw [pairType_symm, pairType_mPair] at hpt
            rcases hr with rfl | rfl <;> rcases fin4_cases s with rfl | rfl | rfl | rfl <;>
              first | rfl | cases hpt
          · exact (hne rfl).elim
      · intro hs; subst hs
        exact (subLE_dHom2_iff true s E).2 ⟨Sum.inr 0, Sum.inr 1, (by intro h; cases h),
          loopBit_mPair_zero true true s, loopBit_mPair_one true true s,
          pairType_mPair true true s⟩
    have hj11_iff : ∀ s : Fin 4,
        SubLE (dJ11 a₁ h1) (dF2Pair a₀ a₁ h0 h1 true true s) ↔ s = 1 := fun s => by
      let E := mF2Pair a₀ a₁ h0 h1 true true s
      constructor
      · intro hle
        rcases (model_subLE_iff (mJ11 a₁ h1) E).1 hle with ⟨f, hf, hfa⟩
        have hpt : ∀ p q, pairType (mJ11 a₁ h1) p q = pairType E (f p) (f q) := fun p q => by
          unfold pairType; rw [pbool_congr (hfa p q), pbool_congr (hfa q p)]
        rcases a1_in_1 s (f := fun x => f (Sum.inl ⟨0, x⟩))
          (fun x y e => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj (hf e))).2)
          (fun x y hxy => (hpt _ _).symm.trans ((pairType_eq_three_iff (mJ11 a₁ h1) _ _).2
            ⟨⟨rfl, Fin.val_ne_of_ne hxy⟩, ⟨rfl, Fin.val_ne_of_ne hxy.symm⟩⟩)) with ⟨g, _, hfg⟩
        have hw1 : f (Sum.inr 1) = Sum.inr 1 := by
          have h11 := (hfa (Sum.inr 1) (Sum.inr 1)).1 (by simp)
          have e1 := (hfa (Sum.inl ⟨0, ⟨0, h1⟩⟩) (Sum.inr 1)).1 (by simp)
          have hfg0 : f (Sum.inl ⟨0, ⟨0, h1⟩⟩) = Sum.inl ⟨1, g ⟨0, h1⟩⟩ := hfg ⟨0, h1⟩
          rw [hfg0] at e1
          cases h : f (Sum.inr 1) with
          | inl y => rw [h] at h11; exact (h11.2 rfl).elim
          | inr u =>
            rw [h] at e1; rcases fin2_cases u with rfl | rfl
            · cases e1
            · rfl
        have hw0 : f (Sum.inr 0) = Sum.inr 0 := by
          have h00 := (hfa (Sum.inr 0) (Sum.inr 0)).1 (by simp)
          cases h : f (Sum.inr 0) with
          | inl y => rw [h] at h00; exact (h00.2 rfl).elim
          | inr u =>
            rcases fin2_cases u with rfl | rfl
            · rfl
            · exact (hf.ne (show (Sum.inr 0 : (mJ11 a₁ h1).V) ≠ Sum.inr 1 by simp)
                (h.trans hw1.symm)).elim
        have h1s : pairType E (f (Sum.inr 0)) (f (Sum.inr 1)) = 1 :=
          (hpt _ _).symm.trans (pairType_mPair true true 1)
        rw [hw0, hw1] at h1s; exact (pairType_mPair true true s).symm.trans h1s
      · rintro rfl
        exact (model_subLE_iff (mJ11 a₁ h1) E).2
          ⟨Sum.map (fun ⟨_, x⟩ => ⟨1, x⟩) id,
           by { rintro (⟨r₁, x₁⟩ | u₁) (⟨r₂, x₂⟩ | u₂) e
                · exact congr_arg Sum.inl (Sigma.ext (Subsingleton.elim (α := Fin 1) r₁ r₂)
                    (heq_of_eq (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj e)).2)))
                · cases e
                · cases e
                · exact congr_arg Sum.inr (Sum.inr.inj e) },
           by { rintro (⟨r₁, x₁⟩ | u₁) (⟨r₂, x₂⟩ | u₂)
                · simp [E, Subsingleton.elim (α := Fin 1) r₁ r₂]
                · rcases fin2_cases u₂ with rfl | rfl <;> simp [E]
                · exact Iff.rfl
                · exact Iff.rfl }⟩
    have h0eq : t' = 0 ↔ t = 0 := by
      rw [← hh_iff 0 (Or.inl rfl) t', ← hh_iff 0 (Or.inl rfl) t]; exact inv (hφ.2.1 true 0)
    have h3 : t' = 3 ↔ t = 3 := by
      rw [← hh_iff 3 (Or.inr rfl) t', ← hh_iff 3 (Or.inr rfl) t]; exact inv (hφ.2.1 true 3)
    have h1eq : t' = 1 ↔ t = 1 := by
      rw [← hj11_iff t', ← hj11_iff t]; exact inv (fix_dJ11 hφ h1)
    rcases fin4_cases t' with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases t with rfl | rfl | rfl | rfl <;>
      first | rfl | cases h0eq.1 rfl | cases h0eq.2 rfl | cases h1eq.1 rfl | cases h1eq.2 rfl |
        cases h3.1 rfl | cases h3.2 rfl

private def connFull {n : ℕ} (i j : Fin n) (r : Fin (n + 1)) (u : Fin 2) : Bool :=
  Fin.cases true
    (fun r' => if u = 0 then (if r' = i then true else false) else (if r' = j then true else false))
    r

private abbrev mF2Full {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : ∀ r, 0 < a r) (i j : Fin n)
    (b₁ b₂ : Bool) (t : Fin 4) : Model :=
  mClusterExt a ha (mPair b₁ b₂ t) (connFull i j)

private noncomputable def dF2Full {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : ∀ r, 0 < a r)
    (i j : Fin n) (b₁ b₂ : Bool) (t : Fin 4) : D :=
  (mF2Full a ha i j b₁ b₂ t).toD

private lemma fix_dF2Full {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) {n : ℕ}
    (a : Fin (n + 1) → ℕ) (ha : ∀ r, 0 < a r) (hmono : StrictMono a) (ha0 : 4 ≤ a 0)
    {i j : Fin n} (hij : i < j) (b₁ b₂ : Bool) (t : Fin 4) :
    φ (dF2Full a ha i j b₁ b₂ t) = dF2Full a ha i j b₁ b₂ t := by
  have hij_ne : i ≠ j := ne_of_lt hij
  rcases pairExt_phi_decomp hφ a ha hmono ha0 (connFull i j)
    ⟨i.succ, by simp [connFull, hij_ne]⟩ b₁ b₂ t with ⟨t', ht'⟩
  change φ (dF2Full a ha i j b₁ b₂ t) = dF2Full a ha i j b₁ b₂ t' at ht'
  suffices hteq : t' = t by rw [ht', hteq]
  have hai : 4 ≤ a i.succ := le_trans ha0 (hmono.monotone (Fin.zero_le i.succ))
  have haij : a i.succ < a j.succ := hmono (Fin.succ_lt_succ_iff.2 hij)
  have hle : SubLE (dF2Pair (a i.succ) (a j.succ) (ha i.succ) (ha j.succ) b₁ b₂ t')
      (dF2Full a ha i j b₁ b₂ t') :=
    (model_subLE_iff _ _).2
      ⟨Sum.map (fun ⟨r, x⟩ => match r with
          | ⟨0, _⟩ => ⟨i.succ, x⟩
          | ⟨1, _⟩ => ⟨j.succ, x⟩) id,
       by { rintro (⟨r₁, x₁⟩ | u₁) (⟨r₂, x₂⟩ | u₂) e
            · rcases fin2_cases r₁ with rfl | rfl <;> rcases fin2_cases r₂ with rfl | rfl
              · exact congr_arg (fun z : Fin (a i.succ) =>
                  (Sum.inl ⟨(0 : Fin 2), z⟩ : (mF2Pair _ _ (ha i.succ) (ha j.succ) b₁ b₂ t').V))
                  (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj e)).2)
              · exact (hij_ne (Fin.succ_injective _ (congr_arg Sigma.fst (Sum.inl.inj e)))).elim
              · exact (hij_ne.symm
                  (Fin.succ_injective _ (congr_arg Sigma.fst (Sum.inl.inj e)))).elim
              · exact congr_arg (fun z : Fin (a j.succ) =>
                  (Sum.inl ⟨(1 : Fin 2), z⟩ : (mF2Pair _ _ (ha i.succ) (ha j.succ) b₁ b₂ t').V))
                  (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj e)).2)
            · cases e
            · cases e
            · exact congr_arg Sum.inr (Sum.inr.inj e) },
       by { rintro (⟨r₁, x₁⟩ | u₁) (⟨r₂, x₂⟩ | u₂)
            · rcases fin2_cases r₁ with rfl | rfl <;> rcases fin2_cases r₂ with rfl | rfl <;>
                simp [Fin.succ_injective n |>.eq_iff, hij_ne, hij_ne.symm]
            · rcases fin2_cases r₁ with rfl | rfl <;> rcases fin2_cases u₂ with rfl | rfl <;>
                simp [connFull, hij_ne, hij_ne.symm]
            · exact Iff.rfl
            · exact Iff.rfl }⟩
  rw [← ht', aut_subLE_of_fix (fix_dF2Pair hφ hai haij b₁ b₂ t')] at hle
  rcases (model_subLE_iff _ _).1 hle with ⟨f, hf, hfa⟩
  have hpt : ∀ p q, pairType (mF2Pair (a i.succ) (a j.succ) (ha i.succ) (ha j.succ) b₁ b₂ t') p q =
      pairType (mF2Full a ha i j b₁ b₂ t) (f p) (f q) := fun p q => by
    unfold pairType; rw [pbool_congr (hfa p q), pbool_congr (hfa q p)]
  -- `C_1` of `mF2Pair` (size `a j.succ`) maps into `C_{r₁}` with `j.succ ≤ r₁`.
  rcases clique_in_clusterExt (show (mPair b₁ b₂ t).card < a j.succ by change 2 < _; omega)
    (f := fun x => f (Sum.inl ⟨1, x⟩))
    (fun x y e => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj (hf e))).2)
    (fun x y hxy => (hpt _ _).symm.trans ((pairType_eq_three_iff _ _ _).2
      ⟨⟨rfl, Fin.val_ne_of_ne hxy⟩, ⟨rfl, Fin.val_ne_of_ne hxy.symm⟩⟩)) with ⟨r₁, g₁, hg₁, hfg₁⟩
  have hjr₁ : j.succ ≤ r₁ := hmono.le_iff_le.1 (by simpa using Fintype.card_le_of_injective g₁ hg₁)
  -- `C_0` of `mF2Pair` maps into some `C_{r₀}`.
  rcases clique_in_clusterExt (show (mPair b₁ b₂ t).card < a i.succ by change 2 < _; omega)
    (f := fun x => f (Sum.inl ⟨0, x⟩))
    (fun x y e => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj (hf e))).2)
    (fun x y hxy => (hpt _ _).symm.trans ((pairType_eq_three_iff _ _ _).2
      ⟨⟨rfl, Fin.val_ne_of_ne hxy⟩, ⟨rfl, Fin.val_ne_of_ne hxy.symm⟩⟩)) with ⟨r₀, g₀, _, hfg₀⟩
  -- `f (Sum.inr 1) = Sum.inr 1` since `connFull i j r₁ u₁ = true` and `j.succ ≤ r₁`!
  have hu1 : f (Sum.inr 1) = Sum.inr 1 := by
    have e1 := (hfa (Sum.inl ⟨1, ⟨0, ha j.succ⟩⟩) (Sum.inr 1)).1 (by simp)
    have n2 := mt (hfa (Sum.inr 1) (Sum.inl ⟨1, ⟨0, ha j.succ⟩⟩)).2 (by simp)
    have hfg10 : f (Sum.inl ⟨1, ⟨0, ha j.succ⟩⟩) = Sum.inl ⟨r₁, g₁ ⟨0, ha j.succ⟩⟩ := hfg₁ _
    rw [hfg10] at e1 n2
    cases h : f (Sum.inr 1) with
    | inl y => rw [h] at e1 n2; exact (n2 ⟨e1.1.symm, e1.2.symm⟩).elim
    | inr u₁ =>
      rw [h] at e1
      rcases Fin.eq_zero_or_eq_succ r₁ with rfl | ⟨r₁', rfl⟩
      · exact (Fin.succ_ne_zero j (le_antisymm hjr₁ (Fin.zero_le _))).elim
      · rcases fin2_cases u₁ with rfl | rfl
        · simp only [connFull, Fin.cases_succ, ↓reduceIte, ite_eq_left_iff,
            Bool.false_eq_true, imp_false, Classical.not_not] at e1
          subst e1
          exact (not_le_of_gt (Fin.succ_lt_succ_iff.2 hij) hjr₁).elim
        · rfl
  -- `f (Sum.inr 0) = Sum.inr 0` since `f (Sum.inr 0)` is `Sum.inr u₀` with `u₀ ≠ 1`.
  have hu0 : f (Sum.inr 0) = Sum.inr 0 := by
    have e1 := (hfa (Sum.inl ⟨0, ⟨0, ha i.succ⟩⟩) (Sum.inr 0)).1 (by simp)
    have n2 := mt (hfa (Sum.inr 0) (Sum.inl ⟨0, ⟨0, ha i.succ⟩⟩)).2 (by simp)
    have hfg00 : f (Sum.inl ⟨0, ⟨0, ha i.succ⟩⟩) = Sum.inl ⟨r₀, g₀ ⟨0, ha i.succ⟩⟩ := hfg₀ _
    rw [hfg00] at e1 n2
    cases h : f (Sum.inr 0) with
    | inl y => rw [h] at e1 n2; exact (n2 ⟨e1.1.symm, e1.2.symm⟩).elim
    | inr u₀ =>
      rcases fin2_cases u₀ with rfl | rfl
      · rfl
      · exact (hf.ne (by simp) (h.trans hu1.symm)).elim
  have htp := hpt (Sum.inr 0) (Sum.inr 1)
  rw [hu0, hu1] at htp
  exact (pairType_mPair b₁ b₂ t').symm.trans (htp.trans (pairType_mPair b₁ b₂ t))

/-! ### Section 4: Clique-tagged digraphs, isolated-vertex monotonicity, and main theorems -/

private def tagSizes (n : ℕ) (r : Fin (n + 1)) : ℕ := n + 4 + r.val

private lemma tagSizes_pos (n : ℕ) (r : Fin (n + 1)) : 0 < tagSizes n r := by
  unfold tagSizes; omega

private lemma tagSizes_strictMono (n : ℕ) : StrictMono (tagSizes n) := fun r s hrs => by
  unfold tagSizes; have : r.val < s.val := hrs; omega

private def tagConn {M : Model} {n : ℕ} (e : Fin n ≃ M.V) (r : Fin (n + 1)) (v : M.V) : Bool :=
  Fin.cases true (fun i => if e.symm v = i then true else false) r

private abbrev mTagged (M : Model) {n : ℕ} (e : Fin n ≃ M.V) : Model :=
  mClusterExt (tagSizes n) (tagSizes_pos n) M (tagConn e)

private lemma eq_id_of_injective_le {m : ℕ} {q : Fin m → Fin m} (hq : Function.Injective q)
    (hle : ∀ r, r ≤ q r) : ∀ r, q r = r := by
  suffices ∀ d : ℕ, ∀ r : Fin m, m - 1 - r.val = d → q r = r from
    fun r => this (m - 1 - r.val) r rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro r hd
    by_contra hne
    have hlt : r < q r := lt_of_le_of_ne (hle r) (Ne.symm hne)
    have hfix : q (q r) = q r :=
      ih (m - 1 - (q r).val) (by have : r.val < (q r).val := hlt; have := (q r).2; omega) (q r) rfl
    exact hne (hq hfix)

private lemma fix_mTagged {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) (M : Model) {n : ℕ}
    (e : Fin n ≃ M.V) : φ (mTagged M e).toD = (mTagged M e).toD := by
  let _ : Fintype M.V := M.instFin
  have hcM : M.card = n := (Fintype.card_congr e).symm.trans (Fintype.card_fin n)
  let a := tagSizes n
  let ha := tagSizes_pos n
  have hmono : StrictMono a := tagSizes_strictMono n
  have ha0 : 4 ≤ a 0 := by change 4 ≤ n + 4 + 0; omega
  rcases clusterExt_phi_decomp hφ a ha hmono (m := n + 3) (by omega)
    (by change n + 3 + 1 ≤ n + 4 + 0; omega) M (by omega) (tagConn e) with
    ⟨M', conn', hcM', heq⟩
  let _ : Fintype M'.V := M'.instFin
  have hcM'n : Fintype.card M'.V = n := hcM'.trans hcM
  -- Recover the vertex bijection `g : Fin n ≃ M'.V`, loop bits, and `conn'` via `fix_dF1`.
  have hex : ∀ i : Fin n, ∃ w : M'.V, loopBit M' w = loopBit M (e i) ∧
      ∀ r, conn' r w = tagConn e r (e i) := fun i => by
    let S : Fin (n + 1) → Bool := fun r => tagConn e r (e i)
    refine (subLE_dF1_clusterExt_iff a ha hmono S (loopBit M (e i)) M'
      (by change Fintype.card M'.V < n + 4 + 0; omega) conn').1 ?_
    rw [← heq, aut_subLE_of_fix (fix_dF1 hφ a ha hmono ha0 S (loopBit M (e i)))]
    exact (subLE_dF1_clusterExt_iff a ha hmono S (loopBit M (e i)) M
      (by change M.card < n + 4 + 0; omega) (tagConn e)).2 ⟨e i, rfl, fun _ => rfl⟩
  let gFun : Fin n → M'.V := fun i => Classical.choose (hex i)
  have hg_loop : ∀ i, loopBit M' (gFun i) = loopBit M (e i) :=
    fun i => (Classical.choose_spec (hex i)).1
  have hg_conn : ∀ i r, conn' r (gFun i) = tagConn e r (e i) :=
    fun i => (Classical.choose_spec (hex i)).2
  have hg_inj : Function.Injective gFun := fun i j hij => by
    by_contra hne
    have h1 : conn' i.succ (gFun i) = true := by simp [hg_conn, tagConn]
    have h2 : conn' i.succ (gFun j) = false := by simp [hg_conn, tagConn, Ne.symm hne]
    exact Bool.noConfusion (h1.symm.trans (hij ▸ h2))
  let g : Fin n ≃ M'.V := Equiv.ofBijective gFun
    ((Fintype.bijective_iff_injective_and_card gFun).2
      ⟨hg_inj, (Fintype.card_fin n).trans hcM'n.symm⟩)
  -- Recover every ordered pair type for `i < j` via `fix_dF2Full`.
  have hg_pair_lt : ∀ {i j : Fin n}, i < j →
      pairType M' (gFun i) (gFun j) = pairType M (e i) (e j) := fun {i j} hij => by
    let b₁ := loopBit M (e i); let b₂ := loopBit M (e j); let t := pairType M (e i) (e j)
    have hne : i ≠ j := ne_of_lt hij
    have hle : SubLE (dF2Full a ha i j b₁ b₂ t) (mTagged M e).toD :=
      (model_subLE_iff (mF2Full a ha i j b₁ b₂ t) (mTagged M e)).2
        ⟨Sum.map id fun u => if u = 0 then e i else e j,
         by { rintro (p | u₁) (q | u₂) h
              · exact congr_arg Sum.inl (Sum.inl.inj h)
              · cases h
              · cases h
              · rcases fin2_cases u₁ with rfl | rfl <;> rcases fin2_cases u₂ with rfl | rfl <;>
                  first | rfl | exact (hne (e.injective (Sum.inr.inj h))).elim |
                    exact (hne.symm (e.injective (Sum.inr.inj h))).elim },
         by { rintro (p | u₁) (q | u₂)
              · exact Iff.rfl
              · rcases Fin.eq_zero_or_eq_succ p.1 with hp0 | ⟨r', hpr⟩
                · change connFull i j p.1 u₂ = true ↔ tagConn e p.1 _ = true
                  rw [hp0]; rfl
                · change connFull i j p.1 u₂ = true ↔ tagConn e p.1 _ = true
                  rw [hpr]
                  rcases fin2_cases u₂ with rfl | rfl <;> simp [connFull, tagConn, eq_comm]
              · exact Iff.rfl
              · rcases fin2_cases u₁ with rfl | rfl <;> rcases fin2_cases u₂ with rfl | rfl
                · simpa using ((loopBit_eq_iff M (e i) b₁).1 rfl).symm
                · simp [adj_iff_fstBit_pairType M (e i) (e j), t]
                · simp [adj_iff_sndBit_pairType M (e i) (e j), t]
                · simpa using ((loopBit_eq_iff M (e j) b₂).1 rfl).symm }⟩
    rw [← aut_subLE_of_fix (fix_dF2Full hφ a ha hmono ha0 hij b₁ b₂ t), heq] at hle
    rcases (model_subLE_iff (mF2Full a ha i j b₁ b₂ t) (mClusterExt a ha M' conn')).1 hle with
      ⟨f, hf, hfa⟩
    have hpt : ∀ p q, pairType (mF2Full a ha i j b₁ b₂ t) p q =
        pairType (mClusterExt a ha M' conn') (f p) (f q) := fun p q => by
      unfold pairType; rw [pbool_congr (hfa p q), pbool_congr (hfa q p)]
    have hcomp : ∀ r : Fin (n + 1), ∃ (qr : Fin (n + 1)) (gr : Fin (a r) → Fin (a qr)),
        Function.Injective gr ∧ r ≤ qr ∧ ∀ x, f (Sum.inl ⟨r, x⟩) = Sum.inl ⟨qr, gr x⟩ := fun r => by
      have hgt : M'.card < a r := by
        have : a 0 ≤ a r := hmono.monotone (Fin.zero_le r)
        change Fintype.card M'.V < a r; have : n + 4 ≤ a 0 := le_rfl; omega
      rcases clique_in_clusterExt hgt
        (fun x y h => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj (hf h))).2)
        (fun x y hxy => (hpt _ _).symm.trans ((pairType_eq_three_iff _ _ _).2
          ⟨⟨rfl, Fin.val_ne_of_ne hxy⟩, ⟨rfl, Fin.val_ne_of_ne hxy.symm⟩⟩)) with ⟨qr, gr, hgr, hfg⟩
      exact ⟨qr, gr, hgr, hmono.le_iff_le.1 (by simpa using Fintype.card_le_of_injective gr hgr),
        hfg⟩
    let q : Fin (n + 1) → Fin (n + 1) := fun r => Classical.choose (hcomp r)
    have hq_inj : Function.Injective q := fun r₁ r₂ hqeq => by
      by_contra hrne
      rcases Classical.choose_spec (hcomp r₁) with ⟨g₁, _, _, hf₁⟩
      rcases Classical.choose_spec (hcomp r₂) with ⟨g₂, _, _, hf₂⟩
      by_cases hv : (g₁ ⟨0, ha r₁⟩).val = (g₂ ⟨0, ha r₂⟩).val
      · exact hrne (congr_arg Sigma.fst (Sum.inl.inj (hf ((hf₁ _).trans
          ((congr_arg Sum.inl (Sigma.ext hqeq
            ((Fin.heq_ext_iff (congr_arg a hqeq)).2 hv))).trans (hf₂ _).symm)))))
      · have hp0 := (hpt (Sum.inl ⟨r₁, ⟨0, ha r₁⟩⟩) (Sum.inl ⟨r₂, ⟨0, ha r₂⟩⟩)).symm.trans
          ((pairType_eq_zero_iff _ _ _).2 ⟨fun c => hrne c.1, fun c => hrne c.1.symm⟩)
        rw [hf₁, hf₂] at hp0
        exact ((pairType_eq_zero_iff (mClusterExt a ha M' conn') _ _).1 hp0).1 ⟨hqeq, hv⟩
    have hq_id : ∀ r, q r = r := eq_id_of_injective_le hq_inj fun r => by
      rcases Classical.choose_spec (hcomp r) with ⟨_, _, h, _⟩; exact h
    have hmap_apex : ∀ (u : Fin 2) (idx : Fin n),
        connFull i j idx.succ u = true → f (Sum.inr u) = Sum.inr (gFun idx) := fun u idx hcu => by
      rcases Classical.choose_spec (hcomp idx.succ) with ⟨gu, _, _, hfu⟩
      have hqid : q idx.succ = idx.succ := hq_id idx.succ
      have e1 := (hfa (Sum.inl ⟨idx.succ, ⟨0, ha _⟩⟩) (Sum.inr u)).1 hcu
      have n2 := mt (hfa (Sum.inr u) (Sum.inl ⟨idx.succ, ⟨0, ha _⟩⟩)).2 (by simp)
      rw [hfu] at e1 n2
      cases h : f (Sum.inr u) with
      | inl y => rw [h] at e1 n2; exact (n2 ⟨e1.1.symm, e1.2.symm⟩).elim
      | inr w =>
        rw [h] at e1; change conn' (q idx.succ) w = true at e1; rw [hqid] at e1
        obtain ⟨idx', hidx'⟩ : ∃ idx', gFun idx' = w := ⟨g.symm w, g.apply_symm_apply w⟩
        rw [← hidx', hg_conn] at e1
        simp only [tagConn, Fin.cases_succ, Equiv.symm_apply_apply, ite_eq_left_iff,
          Bool.false_eq_true, imp_false, Classical.not_not] at e1
        rw [← hidx', e1]
    have hf0 := hmap_apex 0 i (by simp [connFull])
    have hf1 := hmap_apex 1 j (by simp [connFull])
    have htp := (hpt (Sum.inr 0) (Sum.inr 1)).symm.trans (pairType_mPair b₁ b₂ t)
    rwa [hf0, hf1] at htp
  -- Assemble the isomorphism `mClusterExt a ha M' conn' ≅ mTagged M e`.
  let eFwd : (mTagged M e).V ≃ (mClusterExt a ha M' conn').V :=
    Equiv.sumCongr (Equiv.refl _) (e.symm.trans g)
  refine heq.trans ((model_toD_eq_iff _ _).2 ⟨eFwd.symm, fun p q => ?_⟩)
  suffices ∀ r s, (mTagged M e).adj r s ↔ (mClusterExt a ha M' conn').adj (eFwd r) (eFwd s) by
    simpa using (this (eFwd.symm p) (eFwd.symm q)).symm
  rintro (x | u) (y | v)
  · exact Iff.rfl
  · change tagConn e x.1 v = true ↔ conn' x.1 (gFun (e.symm v)) = true
    rw [hg_conn, e.apply_symm_apply]
  · exact Iff.rfl
  · change M.adj u v ↔ M'.adj (gFun (e.symm u)) (gFun (e.symm v))
    by_cases huv : u = v
    · subst huv
      rw [← pbool_eq_true_iff (M.adj u u), ← pbool_eq_true_iff (M'.adj _ _)]
      have hl : loopBit M u = loopBit M' (gFun (e.symm u)) :=
        ((hg_loop (e.symm u)).trans (by rw [e.apply_symm_apply])).symm
      change loopBit M u = true ↔ loopBit M' (gFun (e.symm u)) = true
      rw [hl]
    · have hij : e.symm u ≠ e.symm v := e.symm.injective.ne huv
      have hpeq : pairType M' (gFun (e.symm u)) (gFun (e.symm v)) = pairType M u v := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · simpa [e.apply_symm_apply] using hg_pair_lt hlt
        · rw [pairType_symm M', hg_pair_lt hgt, e.apply_symm_apply, e.apply_symm_apply,
              ← pairType_symm M]
      rw [adj_iff_fstBit_pairType M u v, adj_iff_fstBit_pairType M', hpeq]

private abbrev mCone (K : ℕ) (hK : 0 < K) (M : Model) : Model :=
  mClusterExt (fun _ : Fin 1 => K) (fun _ => hK) M fun _ _ => true

private lemma fix_mCone {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) (M : Model)
    (hM : 2 ≤ M.card) :
    φ (mCone (M.card + 4) (by omega) M).toD = (mCone (M.card + 4) (by omega) M).toD := by
  let _ : Fintype M.V := M.instFin
  set n := M.card
  let K := n + 4
  have hK : 0 < K := by omega
  let e : Fin n ≃ M.V := (Fintype.equivFin M.V).symm
  let C := mCone K hK M
  let T := mTagged M e
  have hcardC : C.card = K + n := by
    rw [mClusterExt_card]; change (∑ _ : Fin 1, K) + n = K + n; simp
  have hCT : SubLE C.toD T.toD :=
    (model_subLE_iff C T).2
      ⟨Sum.map (fun ⟨_, x⟩ => ⟨0, Fin.cast (show K = tagSizes n 0 from rfl) x⟩)
        id,
       by { rintro (⟨r₁, x₁⟩ | u) (⟨r₂, x₂⟩ | v) h
            · have hx := eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj h)).2
              exact congr_arg Sum.inl (Sigma.ext (Subsingleton.elim (α := Fin 1) r₁ r₂)
                (heq_of_eq (Fin.ext (by simpa using congr_arg Fin.val hx))))
            · cases h
            · cases h
            · exact congr_arg Sum.inr (Sum.inr.inj h) },
       by { rintro (⟨r₁, x₁⟩ | u) (⟨r₂, x₂⟩ | v)
            · exact ⟨fun ⟨_, h⟩ => ⟨rfl, h⟩,
                fun ⟨_, h⟩ => ⟨Subsingleton.elim (α := Fin 1) r₁ r₂, h⟩⟩
            · exact Iff.rfl
            · exact Iff.rfl
            · exact Iff.rfl }⟩
  have hclK : SubLE (dClique K) C.toD :=
    (subLE_dClique_iff hK C).2
      ⟨fun x => Sum.inl ⟨0, x⟩,
       fun x y h => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj h)).2,
       fun _ => (pbool_eq_false_iff _).2 fun h => h.2 rfl,
       fun x y hxy => (pairType_eq_three_iff C _ _).2
         ⟨⟨rfl, Fin.val_ne_of_ne hxy⟩, ⟨rfl, Fin.val_ne_of_ne hxy.symm⟩⟩⟩
  have hnoK1 : ¬ SubLE (dClique (K + 1)) C.toD := fun h => by
    rcases (subLE_dClique_iff (by omega) C).1 h with ⟨f, hf, _, hpf⟩
    rcases clique_in_clusterExt (show M.card < K + 1 by omega) hf hpf with ⟨_, g, hg, _⟩
    have := Fintype.card_le_of_injective g hg; simp only [Fintype.card_fin] at this; omega
  have hnoP0 : ∀ b : Bool, ¬ SubLE (dPointed K b 0) C.toD := fun b h => by
    rcases (subLE_dPointed_iff K b 0 C).1 h with ⟨f, v, hf, hfv, _, hpf, _, hpv⟩
    rcases clique_in_clusterExt (show M.card < K by omega) hf hpf with ⟨r, g, hg, hfg⟩
    have hr : r = 0 := Subsingleton.elim (α := Fin 1) r 0; subst hr
    cases hv : v with
    | inl y =>
      have hy : y.1 = 0 := Subsingleton.elim (α := Fin 1) y.1 0
      rcases ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, rfl⟩).2 y.2 with ⟨x, hx⟩
      apply hfv x; rw [hfg x, hv]; cases y; cases hy
      exact congr_arg (fun z : Fin K => (Sum.inl ⟨(0 : Fin 1), z⟩ : C.V)) hx
    | inr u =>
      have := hpv ⟨0, hK⟩; rw [hfg, hv, pairType_clusterExt_inl_inr] at this; cases this
  -- Inspect `Y` representing `φ C.toD`.
  rcases exists_model (φ C.toD) with ⟨Y, hY⟩
  rw [← hY]
  let _ : Fintype Y.V := Y.instFin
  have hcY : Fintype.card Y.V = K + n :=
    (vertexCount_toD Y).symm.trans (hY ▸ (aut_vertexCount φ C.toD).trans
      ((vertexCount_toD C).trans hcardC))
  have hYT : SubLE Y.toD T.toD := by
    have := φ.map_rel_iff.2 hCT; rwa [fix_mTagged hφ M e, ← hY] at this
  have hYcl : SubLE (dClique K) Y.toD :=
    hY ▸ (aut_subLE_of_fix (fix_dClique hφ hK) C.toD).2 hclK
  have hYnoK1 : ¬ SubLE (dClique (K + 1)) Y.toD := fun h =>
    hnoK1 ((aut_subLE_of_fix (fix_dClique hφ (by omega)) C.toD).1 (hY.symm ▸ h))
  have hYnoP0 : ∀ b, ¬ SubLE (dPointed K b 0) Y.toD := fun b h =>
    hnoP0 b ((aut_subLE_of_fix (fix_dPointed hφ hK b 0) C.toD).1 (hY.symm ▸ h))
  rcases (model_subLE_iff Y T).1 hYT with ⟨f, hf, hfa⟩
  have hpt : ∀ p q, pairType Y p q = pairType T (f p) (f q) := fun p q => by
    unfold pairType; rw [pbool_congr (hfa p q), pbool_congr (hfa q p)]
  rcases (subLE_dClique_iff hK Y).1 hYcl with ⟨c, hc, hlc, hpc⟩
  rcases clique_in_clusterExt (show M.card < K by omega) (hf.comp hc)
    (fun x y hxy => (hpt _ _).symm.trans (hpc x y hxy)) with ⟨r₀, gc, hgc, hfgc⟩
  -- Every vertex of `Y` outside `range c` maps to `Sum.inr v` with `tagConn e r₀ v = true`.
  have hout : ∀ y : Y.V, (∀ x, c x ≠ y) →
      ∃ v : M.V, f y = Sum.inr v ∧ tagConn e r₀ v = true := fun y hy => by
    cases hfy : f y with
    | inl p =>
      by_cases hpr : p.1 = r₀
      · exfalso; apply hYnoK1
        refine (subLE_dClique_iff (by omega) Y).2
          ⟨Fin.lastCases y c,
           by { intro a; refine Fin.lastCases ?_ (fun a' => ?_) a <;>
                  intro b <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;>
                  intro h
                · rfl
                · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
                  exact (hy b' h.symm).elim
                · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
                  exact (hy a' h).elim
                · simp only [Fin.lastCases_castSucc] at h
                  exact congr_arg Fin.castSucc (hc h) },
           fun a => Fin.lastCases
             (by simp only [Fin.lastCases_last]
                 exact (pbool_eq_false_iff _).2 fun h => by
                   have h' := (hfa y y).1 h; rw [hfy] at h'; exact h'.2 rfl)
             (fun a' => by simp only [Fin.lastCases_castSucc]; exact hlc a') a,
           fun a b hab => ?_⟩
        have hcy : ∀ x : Fin K, pairType Y (c x) y = 3 := fun x => by
          have hfcx : f (c x) = Sum.inl ⟨r₀, gc x⟩ := hfgc x
          rw [hpt (c x) y, hfcx, hfy]
          cases p with | mk pr pz =>
          subst hpr
          have hne : (gc x).val ≠ pz.val := fun he =>
            hy x (hf ((hfgc x).trans
              ((congr_arg (fun z : Fin (tagSizes n pr) =>
                (Sum.inl ⟨pr, z⟩ : T.V)) (Fin.ext he)).trans hfy.symm)))
          exact (pairType_eq_three_iff T _ _).2 ⟨⟨rfl, hne⟩, ⟨rfl, hne.symm⟩⟩
        refine Fin.lastCases
          (Fin.lastCases (fun h => (h rfl).elim)
            (fun b' _ => by
              simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
              exact (pairType_symm Y (c b') y).trans (by rw [hcy b']; rfl)) b)
          (fun a' => Fin.lastCases
            (fun _ => by simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; exact hcy a')
            (fun b' h => by
              simp only [Fin.lastCases_castSucc]
              exact hpc a' b' fun he => h (congr_arg Fin.castSucc he)) b) a hab
      · exfalso; apply hYnoP0 false
        refine (subLE_dPointed_iff K false 0 Y).2
          ⟨c, y, hc, hy, hlc, hpc,
           (pbool_eq_false_iff _).2 fun h => by
             have h' := (hfa y y).1 h; rw [hfy] at h'; exact h'.2 rfl,
           fun x => by
             have hfcx : f (c x) = Sum.inl ⟨r₀, gc x⟩ := hfgc x
             rw [hpt (c x) y, hfcx, hfy]
             exact (pairType_eq_zero_iff T _ _).2
               ⟨fun h => hpr h.1.symm, fun h => hpr h.1⟩⟩
    | inr v =>
      refine ⟨v, rfl, ?_⟩
      cases htc : tagConn e r₀ v
      · exfalso; apply hYnoP0 (loopBit Y y)
        exact (subLE_dPointed_iff K (loopBit Y y) 0 Y).2
          ⟨c, y, hc, hy, hlc, hpc, rfl, fun x => by
            have hfcx : f (c x) = Sum.inl ⟨r₀, gc x⟩ := hfgc x
            rw [hpt (c x) y, hfcx, hfy, pairType_clusterExt_inl_inr, htc]; rfl⟩
      · rfl
  -- Since `|Y.V \ range c| = n ≥ 2`, there are two distinct vertices outside `range c`, forcing
  -- `r₀ = 0`!
  have hr0 : r₀ = 0 := by
    let _ : DecidableEq Y.V := Classical.decEq Y.V
    let rest : Finset Y.V := Finset.univ \ Finset.univ.image c
    have hcard_rest : rest.card = n := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ _),
          Finset.card_image_of_injective _ hc, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, hcY]; omega
    rcases Finset.one_lt_card.1 (show 1 < rest.card by omega) with ⟨y₁, hy₁, y₂, hy₂, hy12⟩
    have hny₁ : ∀ x, c x ≠ y₁ := fun x hx =>
      (Finset.mem_sdiff.1 hy₁).2 (Finset.mem_image.2 ⟨x, Finset.mem_univ x, hx⟩)
    have hny₂ : ∀ x, c x ≠ y₂ := fun x hx =>
      (Finset.mem_sdiff.1 hy₂).2 (Finset.mem_image.2 ⟨x, Finset.mem_univ x, hx⟩)
    rcases hout y₁ hny₁ with ⟨v₁, hfv₁, ht₁⟩
    rcases hout y₂ hny₂ with ⟨v₂, hfv₂, ht₂⟩
    rcases Fin.eq_zero_or_eq_succ r₀ with h0 | ⟨i, rfl⟩
    · exact h0
    · simp only [tagConn, Fin.cases_succ, ite_eq_left_iff, Bool.false_eq_true, imp_false,
        Classical.not_not] at ht₁ ht₂
      exact (hy12 (hf (hfv₁.trans
        ((congr_arg Sum.inr (e.symm.injective (ht₁.trans ht₂.symm))).trans hfv₂.symm)))).elim
  subst hr0
  -- Embed `Y` directly into `C` (`tagSizes n 0 = K`), and conclude by equal cardinality.
  have hts0 : tagSizes n 0 = K := rfl
  have hY_to_C : ∀ y : Y.V, ∃ z : C.V,
      f y = Sum.map (fun ⟨_, x⟩ => ⟨(0 : Fin (n + 1)), Fin.cast hts0.symm x⟩) id z := fun y => by
    by_cases hy : ∃ x, c x = y
    · rcases hy with ⟨x, rfl⟩
      exact ⟨Sum.inl ⟨0, Fin.cast hts0 (gc x)⟩, hfgc x⟩
    · rcases hout y (fun x hx => hy ⟨x, hx⟩) with ⟨v, hfv, _⟩
      exact ⟨Sum.inr v, hfv⟩
  let emb : Y.V → C.V := fun y => Classical.choose (hY_to_C y)
  have hemb : ∀ y,
      f y = Sum.map (fun ⟨_, x⟩ => ⟨(0 : Fin (n + 1)), Fin.cast hts0.symm x⟩) id (emb y) :=
    fun y => Classical.choose_spec (hY_to_C y)
  refine eq_of_subLE_of_vertexCount_eq ((model_subLE_iff Y C).2
    ⟨emb, fun y₁ y₂ he => hf ((hemb y₁).trans (he ▸ (hemb y₂).symm)),
     fun y₁ y₂ => (hfa y₁ y₂).trans ?_⟩)
    ((vertexCount_toD Y).trans (hcY.trans (hcardC.symm.trans (vertexCount_toD C).symm)))
  rw [hemb y₁, hemb y₂]
  rcases emb y₁ with ⟨r₁, x₁⟩ | u₁ <;> rcases emb y₂ with ⟨r₂, x₂⟩ | u₂
  · exact ⟨fun ⟨_, h⟩ => ⟨Subsingleton.elim (α := Fin 1) r₁ r₂, h⟩, fun ⟨_, h⟩ => ⟨rfl, h⟩⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl

private def HasProperBCore (M : Model) : Prop :=
  let _ : Fintype M.V := M.instFin
  ∃ R : Finset M.V, R.Nonempty ∧ R.card < Fintype.card M.V ∧
    (∀ u, u ∉ R → loopBit M u = false) ∧
    ∀ u, u ∉ R → ∀ v ∈ R, pairType M u v = 1

private lemma fix_of_not_hasProperBCore {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) (M : Model)
    (hM : 2 ≤ M.card) (hno : ¬ HasProperBCore M) : φ M.toD = M.toD := by
  let _ : Fintype M.V := M.instFin
  set n := M.card
  by_cases hcl : M.toD = dClique n
  · rw [hcl]; exact fix_dClique hφ (by omega)
  · rcases exists_model (φ.symm M.toD) with ⟨Y, hY⟩
    have hcY : Y.card = n :=
      (vertexCount_toD Y).symm.trans (hY ▸ (aut_vertexCount φ.symm M.toD).trans (vertexCount_toD M))
    have hY2 : 2 ≤ Y.card := by omega
    let K := Y.card + 4
    have hK : 0 < K := by omega
    have hYC : SubLE Y.toD (mCone K hK Y).toD :=
      (model_subLE_iff Y (mCone K hK Y)).2 ⟨Sum.inr, Sum.inr_injective, fun _ _ => Iff.rfl⟩
    have hMC : SubLE M.toD (mCone K hK Y).toD := by
      have := φ.map_rel_iff.2 hYC
      rwa [hY, φ.apply_symm_apply, fix_mCone hφ Y hY2] at this
    rcases (model_subLE_iff M (mCone K hK Y)).1 hMC with ⟨f, hf, hfa⟩
    let pR : M.V → Prop := fun u => ∃ v : Y.V, f u = Sum.inr v
    let dR : DecidablePred pR := Classical.decPred pR
    let R : Finset M.V := @Finset.filter M.V pR dR Finset.univ
    have hmemR : ∀ u, u ∈ R ↔ pR u := fun u =>
      ⟨fun h => ((@Finset.mem_filter M.V pR dR Finset.univ u).1 h).2,
       fun h => (@Finset.mem_filter M.V pR dR Finset.univ u).2 ⟨Finset.mem_univ u, h⟩⟩
    have hnotR : ∀ u, u ∉ R → ∃ x : Fin K, f u = Sum.inl ⟨0, x⟩ := fun u hu => by
      cases h : f u with
      | inl p => exact ⟨p.2, by cases p with | mk r x => rw [Subsingleton.elim (α := Fin 1) r 0]⟩
      | inr v => exact (hu ((hmemR u).2 ⟨v, h⟩)).elim
    have hRne : R.Nonempty := by
      by_contra hmt
      have hall : ∀ u : M.V, ∃ x : Fin K, f u = Sum.inl ⟨0, x⟩ := fun u =>
        hnotR u fun hu => hmt ⟨u, hu⟩
      apply hcl
      let eM : Fin n ≃ M.V := (Fintype.equivFin M.V).symm
      refine (eq_of_subLE_of_vertexCount_eq ((subLE_dClique_iff (by omega) M).2
        ⟨eM, eM.injective, fun i => ?_, fun i j hij => ?_⟩)
        ((vertexCount_dClique (by omega)).trans (vertexCount_toD M).symm)).symm
      · rcases hall (eM i) with ⟨x, hx⟩
        exact (pbool_eq_false_iff _).2 fun h => by
          have h' := (hfa _ _).1 h; rw [hx] at h'; exact h'.2 rfl
      · rcases hall (eM i) with ⟨x, hx⟩
        rcases hall (eM j) with ⟨y, hy⟩
        have hxy : x.val ≠ y.val := fun he =>
          hij (eM.injective (hf (hx.trans
            ((congr_arg (fun z : Fin K => (Sum.inl ⟨(0 : Fin 1), z⟩ : (mCone K hK Y).V))
            (Fin.ext he)).trans hy.symm))))
        exact (pairType_eq_three_iff M _ _).2
          ⟨(hfa _ _).2 (by rw [hx, hy]; exact ⟨rfl, hxy⟩),
           (hfa _ _).2 (by rw [hx, hy]; exact ⟨rfl, hxy.symm⟩)⟩
    have hRuniv : ∀ u : M.V, ∃ v : Y.V, f u = Sum.inr v := by
      by_cases hlt : R.card < Fintype.card M.V
      · exfalso; apply hno
        refine ⟨R, hRne, hlt, fun u hu => ?_, fun u hu v hv => ?_⟩
        · rcases hnotR u hu with ⟨x, hx⟩
          exact (pbool_eq_false_iff _).2 fun h => by
            have h' := (hfa u u).1 h; rw [hx] at h'; exact h'.2 rfl
        · rcases hnotR u hu with ⟨x, hx⟩
          rcases (hmemR v).1 hv with ⟨w, hw⟩
          have hpt : pairType M u v = pairType (mCone K hK Y) (f u) (f v) := by
            unfold pairType; rw [pbool_congr (hfa u v), pbool_congr (hfa v u)]
          rw [hpt, hx, hw, pairType_clusterExt_inl_inr]; rfl
      · have heqR : R = Finset.univ :=
          Finset.eq_univ_of_card R (le_antisymm (Finset.card_le_univ R) (Nat.le_of_not_lt hlt))
        intro u; exact (hmemR u).1 (heqR.symm ▸ Finset.mem_univ u)
    let g : M.V → Y.V := fun u => Classical.choose (hRuniv u)
    have hg : ∀ u, f u = Sum.inr (g u) := fun u => Classical.choose_spec (hRuniv u)
    have hMY : M.toD = Y.toD := eq_of_subLE_of_vertexCount_eq
      ((model_subLE_iff M Y).2
        ⟨g, fun u₁ u₂ he => hf ((hg u₁).trans ((congr_arg Sum.inr he).trans (hg u₂).symm)),
         fun u₁ u₂ => (hfa u₁ u₂).trans (by rw [hg u₁, hg u₂])⟩)
      ((vertexCount_toD M).trans (hcY.symm.trans (vertexCount_toD Y).symm))
    have : φ.symm M.toD = M.toD := hY.symm.trans hMY.symm
    simpa using (congr_arg φ this).symm

private abbrev mAddIso (M : Model) : Model :=
  ⟨Option M.V, @instFintypeOption M.V M.instFin, ⟨none⟩,
   fun a b => match a, b with
     | some u, some v => M.adj u v
     | _, _ => False⟩

private lemma fix_mAddIso {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) (M : Model) :
    φ (mAddIso M).toD = (mAddIso M).toD := by
  let _ : Fintype M.V := M.instFin
  have hpos : 0 < Fintype.card M.V := @Fintype.card_pos M.V _ M.instNe
  have hc : 2 ≤ (mAddIso M).card := by
    change 2 ≤ Fintype.card (Option M.V); rw [Fintype.card_option]; omega
  refine fix_of_not_hasProperBCore hφ (mAddIso M) hc ?_
  rintro ⟨R, ⟨r₀, hr₀⟩, hlt, _, hdom⟩
  have hex_out : ∃ u₀ : Option M.V, u₀ ∉ R := by
    by_contra hall
    have : R = Finset.univ := Finset.eq_univ_iff_forall.2 fun u =>
      Classical.byContradiction fun hu => hall ⟨u, hu⟩
    rw [this, Finset.card_univ] at hlt; exact lt_irrefl _ hlt
  rcases hex_out with ⟨u₀, hu₀⟩
  by_cases hn : (none : Option M.V) ∈ R
  · have h1 := ((pairType_eq_one_iff (mAddIso M) u₀ none).1 (hdom u₀ hu₀ none hn)).1
    cases u₀ <;> exact h1
  · have h1 := ((pairType_eq_one_iff (mAddIso M) none r₀).1 (hdom none hn r₀ hr₀)).1
    exact h1

private def IsIso0 (M : Model) (v : M.V) : Prop :=
  loopBit M v = false ∧ ∀ w : M.V, w ≠ v → pairType M v w = 0

private noncomputable def modelIso0 (M : Model) : ℕ :=
  let _ : Fintype M.V := M.instFin
  (@Finset.filter M.V (IsIso0 M) (Classical.decPred _) (@Finset.univ M.V M.instFin)).card

private lemma modelIso0_congr {M₁ M₂ : Model} (h : ModelIso M₁ M₂) :
    modelIso0 M₁ = modelIso0 M₂ := by
  rcases h with ⟨e, he⟩
  let _ : Fintype M₁.V := M₁.instFin
  let _ : Fintype M₂.V := M₂.instFin
  let d1 : DecidablePred (IsIso0 M₁) := Classical.decPred _
  let d2 : DecidablePred (IsIso0 M₂) := Classical.decPred _
  have hiff : ∀ v : M₁.V, IsIso0 M₁ v ↔ IsIso0 M₂ (e v) := fun v => by
    have hl : loopBit M₁ v = loopBit M₂ (e v) := pbool_congr (he v v)
    have hp : ∀ w, pairType M₁ v w = pairType M₂ (e v) (e w) := fun w => by
      unfold pairType; rw [pbool_congr (he v w), pbool_congr (he w v)]
    refine ⟨fun ⟨h1, h2⟩ => ⟨hl.symm.trans h1, fun w' hw' => ?_⟩,
            fun ⟨h1, h2⟩ => ⟨hl.trans h1, fun w hw => (hp w).trans (h2 (e w) (e.injective.ne hw))⟩⟩
    obtain ⟨w, rfl⟩ : ∃ w, e w = w' := ⟨e.symm w', e.apply_symm_apply w'⟩
    exact (hp w).symm.trans (h2 w fun hv => hw' (congr_arg e hv))
  let _ : DecidableEq M₂.V := Classical.decEq M₂.V
  let F₁ : Finset M₁.V := @Finset.filter M₁.V (IsIso0 M₁) d1 Finset.univ
  let F₂ : Finset M₂.V := @Finset.filter M₂.V (IsIso0 M₂) d2 Finset.univ
  have himg : F₁.image e = F₂ := Finset.ext fun w' => by
    rw [Finset.mem_image]
    refine ⟨fun ⟨v, hv, hvw⟩ => ?_, fun hw' => ?_⟩
    · have hv' : IsIso0 M₁ v := ((@Finset.mem_filter M₁.V (IsIso0 M₁) d1 _ v).1 hv).2
      exact (@Finset.mem_filter M₂.V (IsIso0 M₂) d2 _ w').2
        ⟨Finset.mem_univ w', hvw ▸ (hiff v).1 hv'⟩
    · have hw'' : IsIso0 M₂ w' := ((@Finset.mem_filter M₂.V (IsIso0 M₂) d2 _ w').1 hw').2
      exact ⟨e.symm w', (@Finset.mem_filter M₁.V (IsIso0 M₁) d1 _ _).2
        ⟨Finset.mem_univ _, (hiff _).2 (by simpa using hw'')⟩, e.apply_symm_apply w'⟩
  change F₁.card = F₂.card
  rw [← himg, Finset.card_image_of_injective F₁ e.injective]

private lemma modelIso0_le_of_embed_addIso {Y M : Model} (hc : Y.card = M.card)
    (hemb : ModelEmbed Y (mAddIso M)) :
    modelIso0 M ≤ modelIso0 Y ∧ (modelIso0 M = modelIso0 Y → ModelIso Y M) := by
  let _ : Fintype Y.V := Y.instFin
  let _ : Fintype M.V := M.instFin
  rcases hemb with ⟨f, hf, hfa⟩
  let _ : Fintype (Option M.V) := @instFintypeOption M.V M.instFin
  let eY : Fin Y.card ≃ Y.V := (Fintype.equivFin Y.V).symm
  have hcard_opt : Fintype.card (Option M.V) = Y.card + 1 := by
    rw [Fintype.card_option]; change M.card + 1 = Y.card + 1; omega
  rcases omit_of_card_succ hcard_opt (hf.comp eY.injective) with ⟨o₀, hfo', hmem'⟩
  have hfo : ∀ y, f y ≠ o₀ := fun y => by simpa using hfo' (eY.symm y)
  have hmem : ∀ o, o ≠ o₀ → ∃ y, f y = o := fun o ho =>
    let ⟨idx, hidx⟩ := hmem' o ho; ⟨eY idx, hidx⟩
  cases o₀ with
  | none =>
    have hsome : ∀ y : Y.V, ∃ v : M.V, f y = some v := fun y => by
      cases h : f y with
      | none => exact (hfo y h).elim
      | some v => exact ⟨v, rfl⟩
    let g : Y.V → M.V := fun y => Classical.choose (hsome y)
    have hg : ∀ y, f y = some (g y) := fun y => Classical.choose_spec (hsome y)
    have hginj : Function.Injective g := fun y₁ y₂ e =>
      hf ((hg y₁).trans ((congr_arg some e).trans (hg y₂).symm))
    have hiso : ModelIso Y M :=
      ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hginj, hc⟩),
       fun y₁ y₂ => (hfa y₁ y₂).trans (by rw [hg y₁, hg y₂]; exact Iff.rfl)⟩
    exact ⟨le_of_eq (modelIso0_congr hiso).symm, fun _ => hiso⟩
  | some v₀ =>
    by_cases hv₀ : IsIso0 M v₀
    · -- Swapping the omitted isolated vertex `v₀` for `none` yields `Y ≅ M`.
      let g : Y.V → M.V := fun y => match f y with | none => v₀ | some v => v
      have hginj : Function.Injective g := fun y₁ y₂ e => by
        cases h1 : f y₁ <;> cases h2 : f y₂ <;> simp only [g, h1, h2] at e
        · exact hf (h1.trans h2.symm)
        · exact (hfo y₂ (e ▸ h2)).elim
        · exact (hfo y₁ (e.symm ▸ h1)).elim
        · exact hf (h1.trans ((congr_arg some e).trans h2.symm))
      have hiso : ModelIso Y M :=
        ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hginj, hc⟩),
         fun y₁ y₂ => by
           refine (hfa y₁ y₂).trans ?_
           change (mAddIso M).adj (f y₁) (f y₂) ↔ M.adj (g y₁) (g y₂)
           cases h1 : f y₁ <;> cases h2 : f y₂
           · simpa [g, h1, h2] using ((loopBit_eq_iff M v₀ false).1 hv₀.1).symm
           · rename_i v₂; have hne : v₂ ≠ v₀ := fun he => hfo y₂ (he ▸ h2)
             simpa [g, h1, h2] using ((pairType_eq_zero_iff M v₀ v₂).1 (hv₀.2 v₂ hne)).1
           · rename_i v₁; have hne : v₁ ≠ v₀ := fun he => hfo y₁ (he ▸ h1)
             simpa [g, h1, h2] using ((pairType_eq_zero_iff M v₀ v₁).1 (hv₀.2 v₁ hne)).2
           · simp only [g, h1, h2]⟩
      exact ⟨le_of_eq (modelIso0_congr hiso).symm, fun _ => hiso⟩
    · -- Otherwise `modelIso0 M < modelIso0 Y` strictly!
      suffices hlt : modelIso0 M < modelIso0 Y from
        ⟨le_of_lt hlt, fun he => (ne_of_lt hlt he).elim⟩
      rcases hmem none (by simp) with ⟨yn, hyn⟩
      have hyn_iso : IsIso0 Y yn :=
        ⟨(pbool_eq_false_iff _).2 fun h => by have h' := (hfa yn yn).1 h; rw [hyn] at h'; exact h',
         fun w _ => (pairType_eq_zero_iff Y yn w).2
           ⟨fun h => by have h' := (hfa yn w).1 h; rw [hyn] at h'; exact h',
            fun h => by
              have h' : (mAddIso M).adj (f w) (f yn) := (hfa w yn).1 h
              rw [hyn] at h'; cases hfw : f w <;> rw [hfw] at h' <;> exact h'⟩⟩
      let dM : DecidablePred (IsIso0 M) := Classical.decPred _
      let dY : DecidablePred (IsIso0 Y) := Classical.decPred _
      let FM : Finset M.V := @Finset.filter M.V (IsIso0 M) dM Finset.univ
      let FY : Finset Y.V := @Finset.filter Y.V (IsIso0 Y) dY Finset.univ
      have hpre : ∀ v ∈ FM, ∃ y : Y.V, f y = some v := fun v hv => by
        have hiso_v : IsIso0 M v := (@Finset.mem_filter M.V (IsIso0 M) dM _ v).1 hv |>.2
        have hne : v ≠ v₀ := fun e => hv₀ (e ▸ hiso_v)
        exact hmem (some v) (Option.some_injective M.V |>.ne hne)
      let dMem : DecidablePred (· ∈ FM) := Classical.decPred _
      let ι : M.V → Y.V := fun v => @dite _ (v ∈ FM) (dMem v)
        (fun hv => Classical.choose (hpre v hv)) (fun _ => yn)
      have hι : ∀ v (hv : v ∈ FM), f (ι v) = some v := fun v hv => by
        simp only [ι, dif_pos hv]; exact Classical.choose_spec (hpre v hv)
      have hinj : Set.InjOn ι FM := fun v₁ hv₁ v₂ hv₂ he =>
        Option.some.inj ((hι v₁ hv₁).symm.trans ((congr_arg f he).trans (hι v₂ hv₂)))
      let _ : DecidableEq Y.V := Classical.decEq Y.V
      have hsub : FM.image ι ⊆ FY.erase yn := fun y hy => by
        rcases Finset.mem_image.1 hy with ⟨v, hv, rfl⟩
        have hfv := hι v hv
        have hiso_v : IsIso0 M v := (@Finset.mem_filter M.V (IsIso0 M) dM _ v).1 hv |>.2
        have hne_yn : ι v ≠ yn := fun e => by
          have := hfv.symm.trans ((congr_arg f e).trans hyn); cases this
        have hiso_y : IsIso0 Y (ι v) :=
          ⟨(pbool_eq_false_iff _).2 fun h => by
             have h' := (hfa _ _).1 h; rw [hfv] at h'
             exact Bool.noConfusion (((pbool_eq_true_iff _).2 h').symm.trans hiso_v.1),
           fun w hw => (pairType_eq_zero_iff Y (ι v) w).2
             ⟨fun h => by
                have h' := (hfa _ _).1 h; rw [hfv] at h'
                cases hfw : f w with
                | none => rw [hfw] at h'; exact h'
                | some u =>
                  rw [hfw] at h'
                  have huv : u ≠ v := fun e => hw (hf (hfw.trans (e ▸ hfv.symm)))
                  exact ((pairType_eq_zero_iff M v u).1 (hiso_v.2 u huv)).1 h',
              fun h => by
                have h' := (hfa _ _).1 h; rw [hfv] at h'
                cases hfw : f w with
                | none => rw [hfw] at h'; exact h'
                | some u =>
                  rw [hfw] at h'
                  have huv : u ≠ v := fun e => hw (hf (hfw.trans (e ▸ hfv.symm)))
                  exact ((pairType_eq_zero_iff M v u).1 (hiso_v.2 u huv)).2 h'⟩⟩
        exact Finset.mem_erase.2 ⟨hne_yn,
          (@Finset.mem_filter Y.V (IsIso0 Y) dY _ (ι v)).2 ⟨Finset.mem_univ _, hiso_y⟩⟩
      have hyn_mem : yn ∈ FY :=
        (@Finset.mem_filter Y.V (IsIso0 Y) dY _ yn).2 ⟨Finset.mem_univ yn, hyn_iso⟩
      have hle_er : FM.card ≤ (FY.erase yn).card := by
        rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
      have hadd := Finset.card_erase_add_one hyn_mem
      change FM.card < FY.card; omega

private noncomputable def iso0Count (x : D) : ℕ :=
  modelIso0 (Classical.choose (exists_model x))

private lemma iso0Count_toD (M : Model) : iso0Count M.toD = modelIso0 M :=
  modelIso0_congr ((model_toD_eq_iff _ M).1 (Classical.choose_spec (exists_model M.toD)))

private lemma iso0Count_le_vertexCount (x : D) : iso0Count x ≤ vertexCount x := by
  rcases exists_model x with ⟨M, rfl⟩
  rw [iso0Count_toD, vertexCount_toD]
  let _ : Fintype M.V := M.instFin
  exact @Finset.card_filter_le M.V _ (IsIso0 M) (Classical.decPred _)

private lemma isNormalized_eq_one {φ : SubLE ≃r SubLE} (hφ : IsNormalized φ) (x : D) :
    φ x = x := by
  set n := vertexCount x
  let ψ : {z : D // vertexCount z = n} → {z : D // vertexCount z = n} :=
    fun ⟨z, hz⟩ => ⟨φ.symm z, (aut_vertexCount φ.symm z).trans hz⟩
  have hψ_inj : Function.Injective ψ := fun ⟨z₁, _⟩ ⟨z₂, _⟩ h =>
    Subtype.ext (φ.symm.injective (congr_arg Subtype.val h))
  let μ : {z : D // vertexCount z = n} → ℕ := fun z => iso0Count z.1
  have hstep : ∀ z : {z : D // vertexCount z = n},
      μ z ≤ μ (ψ z) ∧ (μ z = μ (ψ z) → ψ z = z) := by
    rintro ⟨z, hz⟩
    rcases exists_model z with ⟨M, rfl⟩
    rcases exists_model (φ.symm M.toD) with ⟨Y, hY⟩
    have hc : Y.card = M.card :=
      (vertexCount_toD Y).symm.trans (hY ▸ aut_vertexCount φ.symm M.toD |>.trans
        (vertexCount_toD M))
    have hMA : SubLE M.toD (mAddIso M).toD :=
      (model_subLE_iff M (mAddIso M)).2 ⟨some, Option.some_injective M.V, fun _ _ => Iff.rfl⟩
    have hYA : SubLE Y.toD (mAddIso M).toD := by
      apply φ.map_rel_iff.1; rwa [hY, φ.apply_symm_apply, fix_mAddIso hφ M]
    rcases modelIso0_le_of_embed_addIso hc ((model_subLE_iff Y (mAddIso M)).1 hYA) with
      ⟨hle, heq⟩
    have hμz : μ ⟨M.toD, hz⟩ = modelIso0 M := iso0Count_toD M
    have hμψ : μ (ψ ⟨M.toD, hz⟩) = modelIso0 Y := by
      change iso0Count (φ.symm M.toD) = modelIso0 Y; rw [← hY, iso0Count_toD]
    refine ⟨by rw [hμz, hμψ]; exact hle, fun he => Subtype.ext ?_⟩
    rw [hμz, hμψ] at he
    exact hY.symm.trans ((model_toD_eq_iff Y M).2 (heq he))
  have hfix : ψ ⟨x, rfl⟩ = ⟨x, rfl⟩ :=
    fixed_of_injective_mono hψ_inj (B := n)
      (fun z => z.2 ▸ iso0Count_le_vertexCount z.1)
      (fun z => (hstep z).1) (fun z => (hstep z).2) ⟨x, rfl⟩
  have hsym : φ.symm x = x := congr_arg Subtype.val hfix
  simpa using (congr_arg φ hsym).symm

/-! ### Main exported theorems -/

theorem aut_eq_id_of_fixes_le_three (φ : SubLE ≃r SubLE)
    (h : ∀ x : D, vertexCount x ≤ 3 → φ x = x) : φ = RelIso.refl SubLE :=
  RelIso.ext fun x => isNormalized_eq_one (isNormalized_of_fixes_le_three h) x

theorem arxiv_1806_09209 :
    Nonempty ((SubLE ≃r SubLE) ≃* (N ⋊[alpha] Multiplicative (ZMod 2))) := by
  refine ⟨(MulEquiv.ofBijective actionHom ⟨actionHom_injective, fun φ => ?_⟩).symm⟩
  rcases exists_actionHom_isNormalized φ with ⟨g, hg⟩
  have hmul : actionHom g * φ = 1 := RelIso.ext (isNormalized_eq_one hg)
  refine ⟨g⁻¹, ?_⟩
  calc
    actionHom g⁻¹ = actionHom g⁻¹ * (actionHom g * φ) := by rw [hmul, mul_one]
    _ = (actionHom g⁻¹ * actionHom g) * φ := (mul_assoc _ _ _).symm
    _ = actionHom (g⁻¹ * g) * φ := by rw [← actionHom.map_mul]
    _ = φ := by rw [inv_mul_cancel, actionHom.map_one, one_mul]

end Arxiv180609209

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_09209.main := by
  rcases Arxiv180609209.arxiv_1806_09209 with ⟨e⟩
  exact ⟨e⟩
