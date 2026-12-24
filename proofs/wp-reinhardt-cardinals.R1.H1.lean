import OMAReductions.R_wp_reinhardt_cardinals_R1
import Mathlib

/-!
Proves `wp-reinhardt-cardinals.R1.H1`: there exists a countable model of ZF with the trivial
identity embedding `id` and full Separation and Collection for formulas of `embLanguage`.

Equip `ZFSet.{0}` with the `embLanguage` structure interpreting the unary symbol `j` as the
identity and the binary symbol `mem` as set membership. Since `embLanguage` is finite and
`ZFSet.{0}` is infinite, the downward Lowenheim-Skolem theorem yields a countably infinite
elementary substructure `S` of `ZFSet.{0}`. Transporting the structure along a bijection between
`S` and `ℕ` gives an elementary embedding from `(ℕ, E₀, id)` into `ZFSet.{0}`. Every ZF axiom,
together with each instance of Separation and Collection over `embLanguage`, holds in `ZFSet.{0}`
and transfers back along elementarity to `(ℕ, E₀, id)`.
-/

namespace OMA.P_wp_reinhardt_cardinals_R1_H1

open FirstOrder FirstOrder.Language OMA.S_wp_reinhardt_cardinals
open scoped Cardinal

private abbrev zfEmbStructure : embLanguage.Structure ZFSet.{0} where
  funMap f v :=
    match f with
    | .j => v 0
  RelMap r v :=
    match r with
    | .mem => v 0 ∈ v 1

private lemma embLanguage_card_le_aleph0 : embLanguage.card ≤ Cardinal.aleph0 := by
  have hsubF : Subsingleton (Σ l, embLanguage.Functions l) :=
    ⟨fun ⟨_, f₁⟩ ⟨_, f₂⟩ => by cases f₁; cases f₂; rfl⟩
  have hsubR : Subsingleton (Σ l, embLanguage.Relations l) :=
    ⟨fun ⟨_, r₁⟩ ⟨_, r₂⟩ => by cases r₁; cases r₂; rfl⟩
  have : Finite (Σ l, embLanguage.Functions l) := Finite.of_subsingleton
  have : Finite (Σ l, embLanguage.Relations l) := Finite.of_subsingleton
  exact (Cardinal.add_lt_aleph0 (Cardinal.mk_lt_aleph0) (Cardinal.mk_lt_aleph0)).le

private lemma infinite_zfset : Infinite ZFSet.{0} :=
  Infinite.of_injective (fun n : ℕ => (n : Ordinal.{0}).toZFSet)
    (Ordinal.toZFSet_injective.comp Nat.cast_injective)

private abbrev bvar {α : Type*} {n : ℕ} (i : Fin n) : embLanguage.Term (α ⊕ Fin n) :=
  Term.var (Sum.inr i)

private abbrev fvar {α : Type*} {n : ℕ} (a : α) : embLanguage.Term (α ⊕ Fin n) :=
  Term.var (Sum.inl a)

private abbrev memBF {α : Type*} {n : ℕ} (t₁ t₂ : embLanguage.Term (α ⊕ Fin n)) :
    embLanguage.BoundedFormula α n :=
  BoundedFormula.rel MembershipSymbol.mem ![t₁, t₂]

private def extSentence : embLanguage.Sentence :=
  ((((memBF (bvar 2) (bvar 0)).iff (memBF (bvar 2) (bvar 1))).all).imp
    (bvar 0 =' bvar 1)).all.all

private def emptySentence : embLanguage.Sentence :=
  ((memBF (bvar 1) (bvar 0)).not).all.ex

private def pairSentence : embLanguage.Sentence :=
  (((memBF (bvar 3) (bvar 2)).iff ((bvar 3 =' bvar 0) ⊔ (bvar 3 =' bvar 1))).all.ex).all.all

private def unionSentence : embLanguage.Sentence :=
  (((memBF (bvar 2) (bvar 1)).iff
    ((memBF (bvar 3) (bvar 0)) ⊓ (memBF (bvar 2) (bvar 3))).ex).all.ex).all

private def powerSentence : embLanguage.Sentence :=
  (((memBF (bvar 2) (bvar 1)).iff
    ((memBF (bvar 3) (bvar 2)).imp (memBF (bvar 3) (bvar 0))).all).all.ex).all

private def infSentence : embLanguage.Sentence :=
  (((((memBF (bvar 2) (bvar 1)).not).all ⊓ memBF (bvar 1) (bvar 0)).ex) ⊓
    ((memBF (bvar 1) (bvar 0)).imp
      (((memBF (bvar 3) (bvar 2)).iff
        (memBF (bvar 3) (bvar 1) ⊔ (bvar 3 =' bvar 1))).all ⊓
        memBF (bvar 2) (bvar 0)).ex).all).ex

private def foundationSentence : embLanguage.Sentence :=
  (((memBF (bvar 1) (bvar 0)).ex).imp
    ((memBF (bvar 1) (bvar 0)) ⊓
      ((memBF (bvar 2) (bvar 0)).imp (memBF (bvar 2) (bvar 1)).not).all).ex).all

private def sepFormula {n : ℕ} (φ : embLanguage.Formula (Fin (n + 1))) :
    embLanguage.Formula (Fin (n + 1)) :=
  let φRel : embLanguage.BoundedFormula (Fin (n + 1)) 2 :=
    BoundedFormula.relabel
      (Fin.cases (Sum.inr (1 : Fin 2)) (fun i => Sum.inl i.succ)) φ
  ((memBF (bvar 1) (bvar 0)).iff (memBF (bvar 1) (fvar 0) ⊓ φRel)).all.ex

private def collFormula {n : ℕ} (φ : embLanguage.Formula (Fin (n + 2))) :
    embLanguage.Formula (Fin (n + 1)) :=
  let φHyp : embLanguage.BoundedFormula (Fin (n + 1)) 2 :=
    BoundedFormula.relabel
      (Fin.cases (Sum.inr (0 : Fin 2))
        (Fin.cases (Sum.inr (1 : Fin 2)) (fun i => Sum.inl i.succ))) φ
  let φConcl : embLanguage.BoundedFormula (Fin (n + 1)) 3 :=
    BoundedFormula.relabel
      (Fin.cases (Sum.inr (1 : Fin 3))
        (Fin.cases (Sum.inr (2 : Fin 3)) (fun i => Sum.inl i.succ))) φ
  (((memBF (bvar 0) (fvar 0)).imp φHyp.ex).all).imp
    (((memBF (bvar 1) (fvar 0)).imp ((memBF (bvar 2) (bvar 0)) ⊓ φConcl).ex).all.ex)

private lemma realize_memBF_nat {E : Membership} {α : Type*} {n : ℕ}
    (t₁ t₂ : embLanguage.Term (α ⊕ Fin n)) (v : α → ℕ) (xs : Fin n → ℕ) :
    letI := embStructure E id
    (memBF t₁ t₂).Realize v xs ↔
      E (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  rfl

private lemma realize_memBF_zf {α : Type*} {n : ℕ}
    (t₁ t₂ : embLanguage.Term (α ⊕ Fin n)) (v : α → ZFSet.{0}) (xs : Fin n → ZFSet.{0}) :
    letI := zfEmbStructure
    (memBF t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) ∈ t₂.realize (Sum.elim v xs) := by
  rfl

private lemma realize_formula_eq_bounded {M : Type*} [embLanguage.Structure M]
    {α : Type*} (φ : embLanguage.Formula α) (v : α → M) (xs : Fin 0 → M) :
    BoundedFormula.Realize φ v xs ↔ φ.Realize v := by
  rw [Formula.Realize, Unique.eq_default xs]

private lemma fin_cons_relabel_sep {M : Type*} {n : ℕ} (a b x : M) (v : Fin n → M) :
    (Sum.elim (Fin.cons a v) (Fin.snoc (Fin.snoc (default : Fin 0 → M) b) x ∘ Fin.castAdd 0) ∘
      Fin.cases (Sum.inr (1 : Fin 2)) (fun i => Sum.inl i.succ)) = Fin.cons x v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.snoc]

private lemma fin_cons_relabel_coll_hyp {M : Type*} {n : ℕ} (a x y : M) (v : Fin n → M) :
    (Sum.elim (Fin.cons a v) (Fin.snoc (Fin.snoc (default : Fin 0 → M) x) y ∘ Fin.castAdd 0) ∘
      Fin.cases (Sum.inr (0 : Fin 2))
        (Fin.cases (Sum.inr (1 : Fin 2)) (fun i => Sum.inl i.succ))) =
      Fin.cons x (Fin.cons y v) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [Fin.snoc]
  · simp only [Function.comp_apply, Fin.cases_succ, Fin.cases_zero, Fin.cons_succ, Fin.cons_zero,
      Sum.elim_inr]
    simp [Fin.snoc]
  · simp

private lemma fin_cons_relabel_coll_concl {M : Type*} {n : ℕ} (a b x y : M) (v : Fin n → M) :
    (Sum.elim (Fin.cons a v)
        (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → M) b) x) y ∘ Fin.castAdd 0) ∘
      Fin.cases (Sum.inr (1 : Fin 3))
        (Fin.cases (Sum.inr (2 : Fin 3)) (fun i => Sum.inl i.succ))) =
      Fin.cons x (Fin.cons y v) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [Fin.snoc]
  · simp only [Function.comp_apply, Fin.cases_succ, Fin.cases_zero, Fin.cons_succ, Fin.cons_zero,
      Sum.elim_inr]
    simp [Fin.snoc]
  · simp

private lemma zf_models_ext :
    letI := zfEmbStructure
    ZFSet.{0} ⊨ extSentence := by
  let _ := zfEmbStructure
  simp only [Sentence.Realize, Formula.Realize, extSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
    realize_memBF_zf, Term.realize_var, Sum.elim_inr]
  intro a b h
  exact ZFSet.ext (by simpa [Fin.snoc] using h)

private lemma zf_models_empty :
    letI := zfEmbStructure
    ZFSet.{0} ⊨ emptySentence := by
  let _ := zfEmbStructure
  simp only [Sentence.Realize, Formula.Realize, emptySentence, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_not, realize_memBF_zf, Term.realize_var,
    Sum.elim_inr]
  refine ⟨∅, fun x => ?_⟩
  simp [Fin.snoc]

private lemma zf_models_pair :
    letI := zfEmbStructure
    ZFSet.{0} ⊨ pairSentence := by
  let _ := zfEmbStructure
  simp only [Sentence.Realize, Formula.Realize, pairSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, realize_memBF_zf, Term.realize_var, Sum.elim_inr]
  intro a b
  refine ⟨{a, b}, fun x => ?_⟩
  simp [Fin.snoc]

private lemma zf_models_union :
    letI := zfEmbStructure
    ZFSet.{0} ⊨ unionSentence := by
  let _ := zfEmbStructure
  simp only [Sentence.Realize, Formula.Realize, unionSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    realize_memBF_zf, Term.realize_var, Sum.elim_inr]
  intro a
  refine ⟨ZFSet.sUnion a, fun x => ?_⟩
  simp [Fin.snoc, ZFSet.mem_sUnion]

private lemma zf_models_power :
    letI := zfEmbStructure
    ZFSet.{0} ⊨ powerSentence := by
  let _ := zfEmbStructure
  simp only [Sentence.Realize, Formula.Realize, powerSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_imp,
    realize_memBF_zf, Term.realize_var, Sum.elim_inr]
  intro a
  refine ⟨ZFSet.powerset a, fun x => ?_⟩
  simp [Fin.snoc, ZFSet.subset_def]

private lemma zf_models_inf :
    letI := zfEmbStructure
    ZFSet.{0} ⊨ infSentence := by
  let _ := zfEmbStructure
  simp only [Sentence.Realize, Formula.Realize, infSentence, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_memBF_zf, Term.realize_var, Sum.elim_inr]
  refine ⟨ZFSet.omega, ⟨∅, ?_, ?_⟩, fun x hx => ?_⟩
  · intro y
    simp [Fin.snoc]
  · simp [Fin.snoc]
  · have hx' : x ∈ ZFSet.omega := by simpa [Fin.snoc] using hx
    refine ⟨insert x x, fun y => ?_, ?_⟩
    · simp [Fin.snoc, ZFSet.mem_insert_iff, or_comm]
    · simpa [Fin.snoc] using ZFSet.omega_succ hx'

private lemma zf_models_foundation :
    letI := zfEmbStructure
    ZFSet.{0} ⊨ foundationSentence := by
  let _ := zfEmbStructure
  simp only [Sentence.Realize, Formula.Realize, foundationSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_memBF_zf, Term.realize_var, Sum.elim_inr]
  intro a ⟨x, hx⟩
  have hx' : x ∈ a := by simpa [Fin.snoc] using hx
  have hne : a ≠ ∅ := fun h => ZFSet.notMem_empty x (h ▸ hx')
  obtain ⟨m, hm, hdisj⟩ := ZFSet.regularity a hne
  refine ⟨m, by simpa [Fin.snoc] using hm, fun y hya => ?_⟩
  have hya' : y ∈ a := by simpa [Fin.snoc] using hya
  simp only [Fin.snoc, Fin.val_two, Fin.val_one, Nat.lt_irrefl, ↓reduceDIte,
    Nat.one_lt_two, cast_eq]
  intro hym
  have : y ∈ a ∩ m := ZFSet.mem_inter.mpr ⟨hya', hym⟩
  rw [hdisj] at this
  exact ZFSet.notMem_empty y this

private lemma zf_models_sep {n : ℕ} (φ : embLanguage.Formula (Fin (n + 1)))
    (v : Fin n → ZFSet.{0}) (a : ZFSet.{0}) :
    letI := zfEmbStructure
    (sepFormula φ).Realize (Fin.cons a v) := by
  let _ := zfEmbStructure
  simp only [Formula.Realize, sepFormula, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_relabel,
    realize_memBF_zf, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero]
  refine ⟨a.sep (fun x => φ.Realize (Fin.cons x v)), fun x => ?_⟩
  rw [fin_cons_relabel_sep, realize_formula_eq_bounded]
  simp [Fin.snoc, ZFSet.mem_sep]

private lemma zf_models_coll {n : ℕ} (φ : embLanguage.Formula (Fin (n + 2)))
    (v : Fin n → ZFSet.{0}) (a : ZFSet.{0}) :
    letI := zfEmbStructure
    (collFormula φ).Realize (Fin.cons a v) := by
  let _ := zfEmbStructure
  simp only [Formula.Realize, collFormula, BoundedFormula.realize_imp, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_relabel,
    realize_memBF_zf, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero]
  intro h
  have h' : ∀ x : a, ∃ y : ZFSet.{0}, φ.Realize (Fin.cons x.1 (Fin.cons y v)) := by
    intro x
    obtain ⟨y, hy⟩ := h x.1 (by simp [Fin.snoc])
    rw [fin_cons_relabel_coll_hyp, realize_formula_eq_bounded] at hy
    exact ⟨y, hy⟩
  let g : a → ZFSet.{0} := fun x => Classical.choose (h' x)
  refine ⟨ZFSet.range g, fun x hx => ?_⟩
  have hx' : x ∈ a := by simpa [Fin.snoc] using hx
  refine ⟨g ⟨x, hx'⟩, ?_, ?_⟩
  · simp [Fin.snoc]
  · rw [fin_cons_relabel_coll_concl, realize_formula_eq_bounded]
    exact Classical.choose_spec (h' ⟨x, hx'⟩)

theorem exists_countable_model : ∃ E₀ : Membership, ModelsZFWithEmbedding E₀ id := by
  let _ : embLanguage.Structure ZFSet.{0} := zfEmbStructure
  have : Infinite ZFSet.{0} := infinite_zfset
  have h4 : Cardinal.lift.{1} (Cardinal.aleph0 : Cardinal.{0}) ≤ Cardinal.lift.{0} #ZFSet.{0} := by
    simp
  obtain ⟨S, -, hcard⟩ :=
    FirstOrder.Language.exists_elementarySubstructure_card_eq
      (L := embLanguage) (M := ZFSet.{0}) (∅ : Set ZFSet.{0}) (Cardinal.aleph0 : Cardinal.{0})
      le_rfl (by simp) (by simpa using embLanguage_card_le_aleph0) h4
  have hcard' : #S = #(ULift.{1} ℕ) := by
    simpa [Cardinal.mk_nat] using hcard
  let e : S ≃ ℕ := (Classical.choice (Cardinal.eq.mp hcard')).trans Equiv.ulift
  let E₀ : Membership := fun x y => (e.symm x : ZFSet.{0}) ∈ (e.symm y : ZFSet.{0})
  let _ : embLanguage.Structure ℕ := embStructure E₀ id
  let φIso : ℕ ≃[embLanguage] S :=
    { toEquiv := e.symm
      map_fun' := fun {k} f x => by
        cases f
        apply Subtype.ext
        rfl
      map_rel' := fun {k} r x => by
        cases r
        rfl }
  let ψ : ℕ ↪ₑ[embLanguage] ZFSet.{0} := S.subtype.comp φIso.toElementaryEmbedding
  refine ⟨E₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (ψ.map_sentence extSentence).mpr zf_models_ext
    simp only [Sentence.Realize, Formula.Realize, extSentence, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
      realize_memBF_nat, Term.realize_var, Sum.elim_inr] at h
    intro a b hab
    exact h a b (by simpa [Fin.snoc] using hab)
  · have h := (ψ.map_sentence emptySentence).mpr zf_models_empty
    simp only [Sentence.Realize, Formula.Realize, emptySentence, BoundedFormula.realize_ex,
      BoundedFormula.realize_all, BoundedFormula.realize_not, realize_memBF_nat, Term.realize_var,
      Sum.elim_inr] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, fun x => by simpa [Fin.snoc] using ha x⟩
  · have h := (ψ.map_sentence pairSentence).mpr zf_models_pair
    simp only [Sentence.Realize, Formula.Realize, pairSentence, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
      BoundedFormula.realize_bdEqual, realize_memBF_nat, Term.realize_var, Sum.elim_inr] at h
    intro a b
    obtain ⟨p, hp⟩ := h a b
    exact ⟨p, fun x => by simpa [Fin.snoc] using hp x⟩
  · have h := (ψ.map_sentence unionSentence).mpr zf_models_union
    simp only [Sentence.Realize, Formula.Realize, unionSentence, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
      realize_memBF_nat, Term.realize_var, Sum.elim_inr] at h
    intro a
    obtain ⟨u, hu⟩ := h a
    exact ⟨u, fun x => by simpa [Fin.snoc] using hu x⟩
  · have h := (ψ.map_sentence powerSentence).mpr zf_models_power
    simp only [Sentence.Realize, Formula.Realize, powerSentence, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_imp,
      realize_memBF_nat, Term.realize_var, Sum.elim_inr] at h
    intro a
    obtain ⟨p, hp⟩ := h a
    exact ⟨p, fun x => by simpa [Fin.snoc, IsSubset] using hp x⟩
  · have h := (ψ.map_sentence infSentence).mpr zf_models_inf
    simp only [Sentence.Realize, Formula.Realize, infSentence, BoundedFormula.realize_ex,
      BoundedFormula.realize_all, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
      BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, realize_memBF_nat, Term.realize_var, Sum.elim_inr] at h
    obtain ⟨a, ⟨e₀, he₀, hea⟩, hsucc⟩ := h
    refine ⟨a, ⟨e₀, fun x => by simpa [Fin.snoc] using he₀ x, by simpa [Fin.snoc] using hea⟩,
      fun x hx => ?_⟩
    obtain ⟨s, hs, hsa⟩ := hsucc x (by simpa [Fin.snoc] using hx)
    exact ⟨s, fun y => by simpa [Fin.snoc] using hs y, by simpa [Fin.snoc] using hsa⟩
  · have h := (ψ.map_sentence foundationSentence).mpr zf_models_foundation
    simp only [Sentence.Realize, Formula.Realize, foundationSentence, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, realize_memBF_nat, Term.realize_var, Sum.elim_inr] at h
    intro a ⟨x, hx⟩
    obtain ⟨m, hm, hmin⟩ := h a ⟨x, by simpa [Fin.snoc] using hx⟩
    exact ⟨m, by simpa [Fin.snoc] using hm,
      fun y hy => by simpa [Fin.snoc] using hmin y (by simpa [Fin.snoc] using hy)⟩
  · intro n φ v a
    have hzf : (sepFormula φ).Realize (ψ ∘ Fin.cons a v) := by
      have hcomp : ψ ∘ Fin.cons a v = Fin.cons (ψ a) (ψ ∘ v) := by
        funext i
        refine Fin.cases rfl (fun _ => rfl) i
      rw [hcomp]
      exact zf_models_sep φ (ψ ∘ v) (ψ a)
    have hnat := (ψ.map_formula (sepFormula φ) (Fin.cons a v)).mp hzf
    simp only [Formula.Realize, sepFormula, BoundedFormula.realize_ex, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_relabel,
      realize_memBF_nat, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero] at hnat
    obtain ⟨b, hb⟩ := hnat
    refine ⟨b, fun x => ?_⟩
    have hbx := hb x
    rw [fin_cons_relabel_sep, realize_formula_eq_bounded] at hbx
    simpa [Fin.snoc, SatisfiesEmb] using hbx
  · intro n φ v a hpre
    have hzf : (collFormula φ).Realize (ψ ∘ Fin.cons a v) := by
      have hcomp : ψ ∘ Fin.cons a v = Fin.cons (ψ a) (ψ ∘ v) := by
        funext i
        refine Fin.cases rfl (fun _ => rfl) i
      rw [hcomp]
      exact zf_models_coll φ (ψ ∘ v) (ψ a)
    have hnat := (ψ.map_formula (collFormula φ) (Fin.cons a v)).mp hzf
    simp only [Formula.Realize, collFormula, BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_relabel,
      realize_memBF_nat, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero] at hnat
    obtain ⟨b, hb⟩ := hnat (fun x hxa => by
      obtain ⟨y, hy⟩ := hpre x (by simpa [Fin.snoc] using hxa)
      refine ⟨y, ?_⟩
      rw [fin_cons_relabel_coll_hyp, realize_formula_eq_bounded]
      exact hy)
    refine ⟨b, fun x hxa => ?_⟩
    obtain ⟨y, hyb, hyφ⟩ := hb x (by simpa [Fin.snoc] using hxa)
    rw [fin_cons_relabel_coll_concl, realize_formula_eq_bounded] at hyφ
    exact ⟨y, by simpa [Fin.snoc] using hyb, hyφ⟩

end OMA.P_wp_reinhardt_cardinals_R1_H1

theorem OMA.solution : OMA.R_wp_reinhardt_cardinals_R1.H1 :=
  OMA.P_wp_reinhardt_cardinals_R1_H1.exists_countable_model
