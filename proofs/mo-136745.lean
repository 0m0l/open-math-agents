import OMAStatements.S_mo_136745
import Mathlib

open FirstOrder FirstOrder.Language Cardinal OMA.S_mo_136745
universe u

namespace OMA_Helpers

def E : FirstOrder.Language.{u, u} := ⟨fun _ => PEmpty, fun _ => PEmpty⟩

instance symEmpty : IsEmpty E.Symbols := by
  change IsEmpty ((Σ _ : ℕ, PEmpty) ⊕ (Σ _ : ℕ, PEmpty))
  constructor
  rintro (⟨_, f⟩|⟨_, f⟩) <;> exact f.elim

variable {M N : Type u} [E.Structure M] [E.Structure N] [Infinite M] [Infinite N]

-- Two tuples have the same equality pattern.
def Match {ι : Type*} (v : ι → M) (w : ι → N) : Prop :=
  ∀ i j, v i = v j ↔ w i = w j

omit [E.Structure M] [E.Structure N] [Infinite M] in
lemma more {α : Type*} [Finite α] {n : ℕ} {v : α → M} {w : α → N}
    {x : Fin n → M} {y : Fin n → N}
    (h : Match (Sum.elim v x) (Sum.elim w y)) (a : M) :
    ∃ b : N, Match (Sum.elim v (Fin.snoc x a)) (Sum.elim w (Fin.snoc y b)) := by
  have H : ∃ b : N, ∀ i, Sum.elim v x i = a ↔ Sum.elim w y i = b := by
    by_cases ha : a ∈ Set.range (Sum.elim v x)
    · obtain ⟨j, rfl⟩ := ha
      exact ⟨_, fun i => h i j⟩
    · obtain ⟨b, hb⟩ := (Set.finite_range (Sum.elim w y)).exists_notMem
      exact ⟨b, fun i => iff_of_false (fun e => ha ⟨i, e⟩) (fun e => hb ⟨i, e⟩)⟩
  obtain ⟨b, hb⟩ := H
  refine ⟨b, ?_⟩
  rintro (i|i) (j|j)
  · exact h (.inl i) (.inl j)
  · cases j using Fin.lastCases with
    | last => simpa using hb (.inl i)
    | cast j => simpa using h (.inl i) (.inr j)
  · rw [eq_comm, @eq_comm N]
    cases i using Fin.lastCases with
    | last => simpa using hb (.inl j)
    | cast i => simpa using h (.inl j) (.inr i)
  · cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => simp
      | cast j => simpa [eq_comm] using hb (.inr j)
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa using hb (.inr i)
      | cast j => simpa using h (.inr i) (.inr j)

lemma pure {α : Type*} [Finite α] {n : ℕ} (φ : E.BoundedFormula α n)
    (v : α → M) (w : α → N) (x : Fin n → M) (y : Fin n → N)
    (h : Match (Sum.elim v x) (Sum.elim w y)) :
    φ.Realize v x ↔ φ.Realize w y := by
  induction φ with
  | falsum => rfl
  | equal t s =>
    cases t with
    | func f _ => exact PEmpty.elim f
    | var i =>
      cases s with
      | func f _ => exact PEmpty.elim f
      | var j => exact h i j
  | rel R _ => exact PEmpty.elim R
  | imp _ _ ih ik => exact imp_congr (ih x y h) (ik x y h)
  | all _ ih =>
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    constructor
    · intro H b
      obtain ⟨a, ha⟩ := more (v := w) (w := v) (x := y) (y := x)
        (fun i j => (h i j).symm) b
      exact (ih _ _ (fun i j => (ha i j).symm)).mp (H a)
    · intro H a
      obtain ⟨b, hb⟩ := more h a
      exact (ih _ _ hb).mpr (H b)

-- Each formula mentions only finitely many of the named parameters.
lemma transfer {A α : Type*} [E[[A]].Structure M] [E[[A]].Structure N]
    [(E.lhomWithConstants A).IsExpansionOn M] [(E.lhomWithConstants A).IsExpansionOn N]
    (φ : E[[A]].Formula α) (v : α → M) (w : α → N)
    (h : Match (Sum.elim (fun a : A => (E.con a : M)) v)
      (Sum.elim (fun a : A => (E.con a : N)) w)) : φ.Realize v ↔ φ.Realize w := by
  classical
  unfold Formula.Realize
  rw [← BoundedFormula.realize_constantsVarsEquiv, ← BoundedFormula.realize_constantsVarsEquiv (M := N)]
  let ψ := BoundedFormula.constantsVarsEquiv φ
  rw [← BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := id)
    (v := fun i => Sum.elim (fun a : A => (E.con a : M)) v i.val) _ (fun _ => rfl),
    ← BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := id)
    (v := fun i => Sum.elim (fun a : A => (E.con a : N)) w i.val) _ (fun _ => rfl)]
  apply pure
  rintro (i|i) (j|j)
  · exact h i.val j.val
  all_goals first | exact Fin.elim0 i | exact Fin.elim0 j

lemma infModel {L : FirstOrder.Language.{u, u}} (X Y : Type u)
    [L.Structure X] [L.Structure Y] [Infinite X] [Y ⊨ L.completeTheory X] : Infinite Y := by
  apply (model_infiniteTheory_iff L).mp
  apply Theory.model_iff_subset_completeTheory.mpr
  exact (Theory.model_iff_subset_completeTheory.mp (model_infiniteTheory L (M := X))).trans
    (Theory.model_iff_subset_completeTheory.mp (by infer_instance : Y ⊨ L.completeTheory X))

omit [Infinite M] in
lemma con_inj {N : Type u} {A : Set M} [E[[A]].Structure N]
    [N ⊨ E[[A]].completeTheory M] :
    Function.Injective (fun a : A => (E.con a : N)) := by
  intro i j hij
  have H := realize_iff_of_model_completeTheory M N
    ((E.con i).term.equal (E.con j).term : E[[A]].Sentence)
  unfold Sentence.Realize at H
  rw [Formula.realize_equal, Formula.realize_equal, Term.realize_constants, Term.realize_constants,
      Term.realize_constants, Term.realize_constants] at H
  exact Subtype.ext (H.mp hij)

-- Record the unique parameter equal to a realization, if there is one.
lemma stable (T : E.Theory) (ht : ∀ X : Theory.ModelType.{u, u, u} T, Infinite X)
    (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) : StableAt T κ := by
  classical
  intro X A hA
  let := ht X
  let D := E[[A]].completeTheory X
  let P := D.CompleteType Unit
  have H (p : P) : ∃ (Y : Theory.ModelType.{u, u, u} D) (v : Unit → Y), D.typeOf v = p := by
    obtain ⟨Y, v, hv⟩ := Theory.exists_modelType_is_realized_in D p
    exact ⟨Y, v, hv⟩
  choose Y v hv using H
  let c (p : P) (a : A) : Y p := E.con a
  have hc (p : P) : Function.Injective (c p) := con_inj (M := X) (A := A)
  let code (p : P) : Option A :=
    if h : ∃ a, c p a = v p () then some h.choose else none
  have hc' (p : P) (a : A) : c p a = v p () ↔ code p = some a := by
    unfold code
    split
    next h =>
      rw [Option.some.injEq]
      exact ⟨fun e => hc p (h.choose_spec.trans e.symm), fun e => e ▸ h.choose_spec⟩
    next h => simp [show c p a ≠ v p () from fun e => h ⟨a, e⟩]
  change #P ≤ κ
  refine le_trans (mk_le_of_injective (f := code) ?_) ?_
  · intro p q hpq
    have ip := infModel (L := E[[A]]) X (Y p)
    have iq := infModel (L := E[[A]]) X (Y q)
    let := (E.lhomWithConstants A).reduct (Y p)
    let := (E.lhomWithConstants A).reduct (Y q)
    have hm : Match (Sum.elim (c p) (v p)) (Sum.elim (c q) (v q)) := by
      rintro (i|⟨⟩) (j|⟨⟩)
      · exact (hc p).eq_iff.trans (hc q).eq_iff.symm
      · exact (hc' p i).trans (hpq ▸ (hc' q i).symm)
      · simpa only [Sum.elim_inl, Sum.elim_inr, eq_comm] using
          ((hc' p j).trans (show code p = some j ↔ c q j = v q () by rw [hpq, hc']))
      · simp
    rw [← hv p, ← hv q]
    apply SetLike.ext
    intro φ
    rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
    exact transfer _ _ _ hm
  · rw [mk_option]
    exact (add_le_add hA (one_le_aleph0.trans hk)).trans (add_eq_self hk).le

abbrev blank (X : Type u) : E.Structure X where
  funMap f := PEmpty.elim f
  RelMap r := PEmpty.elim r

-- The extra point in Option M realizes a type omitted over the whole of M.
lemma large [Nonempty M] {κ : Cardinal.{u}} (hs : SaturatedAt E M κ) : κ ≤ #M := by
  by_contra! h
  let A : Set M := Set.univ
  have ha : #A < κ := by simpa [A] using h
  let D := E[[A]].completeTheory M
  let := blank (Option M)
  let := constantsOn.structure (fun a : A => some a.val)
  have : Infinite (Option M) := Infinite.of_injective some (Option.some_injective M)
  have : (Option M) ⊨ D := by
    apply Theory.model_iff_subset_completeTheory.mpr
    intro φ hφ
    change (Option M) ⊨ φ
    unfold Sentence.Realize
    refine (transfer φ (default : Empty → M) _ ?_).mp hφ
    rintro (a|a) (b|b)
    · exact (Option.some_injective M).eq_iff.symm
    all_goals contradiction
  let v : Unit → Option M := fun _ => none
  have hr : D.typeOf v ∈ D.realizedTypes M Unit := by
    rw [show D.realizedTypes M Unit = Set.univ from hs A ha]
    trivial
  obtain ⟨w, hw⟩ := hr
  let a : A := ⟨w (), Set.mem_univ _⟩
  let φ : E[[A]].Formula Unit := (Term.var ()).equal (E.con a).term
  have ht : Formula.equivSentence φ ∈ D.typeOf w := by
    rw [Theory.CompleteType.formula_mem_typeOf]
    unfold φ
    rw [Formula.realize_equal, Term.realize_constants]
    rfl
  rw [hw, Theory.CompleteType.formula_mem_typeOf] at ht
  unfold φ at ht
  rw [Formula.realize_equal, Term.realize_constants] at ht
  change (none : Option M) = some a.val at ht
  cases ht

-- Treat the chosen Skolem functions as the symbols of a countable language.
omit [Infinite M] in
lemma small {κ : Cardinal.{u}} (hk : ℵ₀ < κ) {A : Set M} (ha : #A < κ)
    (hg : GeneratesSkolemHull E A) : #M < κ := by
  obtain ⟨f, _, hf⟩ := hg
  let K : FirstOrder.Language.{u, u} :=
    ⟨fun n => E.Formula (Option (Fin n)), fun _ => PEmpty⟩
  let : K.Structure M := {
    funMap := fun {n} φ v => f n φ v
    RelMap := fun r => PEmpty.elim r }
  let C := Substructure.closure K A
  let S : E.Substructure M := {
    carrier := (C : Set M)
    fun_mem := fun {_} g => PEmpty.elim g }
  have hs : S = ⊤ := hf S (Substructure.subset_closure (L := K))
    (fun n φ v hv => C.fun_mem φ v hv)
  have he : (C : Set M) = Set.univ := by
    change (S : Set M) = _
    rw [hs]
    rfl
  have hc : Countable (Σ n, K.Functions n) := by
    change Countable (Σ n, E.Formula (Option (Fin n)))
    infer_instance
  have h := Substructure.lift_card_closure_le (L := K) (s := A)
  simp only [Cardinal.lift_id] at h
  have h' : #(C : Set M) < κ := h.trans_lt (max_lt hk
    (Cardinal.add_lt_of_lt hk.le ha (mk_le_aleph0.trans_lt hk)))
  simpa only [he, mk_univ] using h'

open Ordinal

lemma counter : ∃ (L : FirstOrder.Language.{u, u}) (T : L.Theory) (κ : Cardinal.{u}),
    T.IsComplete ∧ ℵ₀ ≤ κ ∧ κ.ord.cof < κ ∧ StableAt T κ ∧
    ∀ (M : Theory.ModelType.{u, u, u} T) (γ : Ordinal.{u}) (a : γ.ToType → M),
    SaturatedAt L M κ → γ.card < κ → GeneratesSkolemHull L (Set.range a) → False := by
  let κ : Cardinal.{u} := ℵ_ ω
  have hk : ℵ₀ < κ := aleph0_lt_aleph.mpr omega0_pos
  let X := ULift.{u} ℕ
  let := blank X
  let T := E.completeTheory X
  have ht (M : Theory.ModelType.{u, u, u} T) : Infinite M := infModel (L := E) X M
  refine ⟨E, T, κ, completeTheory.isComplete E X, hk.le, ?_, stable T ht κ hk.le, ?_⟩
  · unfold κ
    rw [ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0]
    exact hk
  · intro M γ a hs hγ hg
    let := ht M
    have ha : #(Set.range a) < κ := mk_range_le.trans_lt (by rwa [mk_toType])
    exact (small hk ha hg).not_ge (large hs)

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136745.main) := by
  intro h
  obtain ⟨L, T, κ, ht, hk, hc, hs, hno⟩ := OMA_Helpers.counter
  obtain ⟨M, γ, a, hm, hγ,_, hg⟩ := h L T κ ht hk hc hs
  exact hno M γ a hm hγ hg
