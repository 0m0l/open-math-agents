import OMAStatements.S_mo_218458

open FirstOrder FirstOrder.Language
open scoped FirstOrder Cardinal

namespace OMA.S_mo_218458

/-- The unary symbol indexes a fiber, and the binary symbol acts on it by translation. -/
private inductive Symbols : ℕ → Type
  | index : Symbols 1
  | shift : Symbols 2

private def L : Language := ⟨Symbols, fun _ => Empty⟩

private abbrev Carrier := ℤ ⊕ (ℤ × ℤ)

private def coord : Carrier → ℤ
  | .inl a => a
  | .inr (a, _) => a

private def indexModel (x : Carrier) : Carrier := .inl (coord x)

private def shiftModel : Carrier → Carrier → Carrier
  | .inl d, .inr (i, z) => .inr (i, z + d)
  | _, x => x

private instance : L.Structure Carrier where
  funMap := by
    intro n f v
    change Symbols n at f
    cases f with
    | index => exact indexModel (v 0)
    | shift => exact shiftModel (v 0) (v 1)
  RelMap r := r.elim

private def idx {α : Type} (x : L.Term α) : L.Term α :=
  .func Symbols.index (fun _ => x)

private def shift {α : Type} (d x : L.Term α) : L.Term α :=
  .func Symbols.shift ![d, x]

private def base {α : Type} (x : L.Term α) : L.Formula α :=
  (idx x).equal x

private def phi : L.Formula Unit := base (.var ())

private def P {M : Type} [L.Structure M] (x : M) : Prop :=
  (Structure.funMap (L := L) Symbols.index (fun _ => x) : M) = x

private def index {M : Type} [L.Structure M] (x : M) : M :=
  Structure.funMap (L := L) Symbols.index (fun _ => x)

private def act {M : Type} [L.Structure M] (d x : M) : M :=
  Structure.funMap (L := L) Symbols.shift ![d, x]

@[simp] private theorem realize_base {α M : Type} [L.Structure M]
    (x : L.Term α) (v : α → M) : (base x).Realize v ↔ P (x.realize v) := by
  rw [base, Formula.realize_equal]
  rfl

@[simp] private theorem realize_idx {α M : Type} [L.Structure M]
    (x : L.Term α) (v : α → M) : (idx x).realize v = index (x.realize v) := rfl

@[simp] private theorem realize_shift {α M : Type} [L.Structure M]
    (d x : L.Term α) (v : α → M) : (shift d x).realize v = act (d.realize v) (x.realize v) := by
  change Structure.funMap (L := L) Symbols.shift (fun i => (![d, x] : Fin 2 → L.Term α) i |>.realize v) = _
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem mem_realized {M : Type} [L.Structure M] (x : M) :
    x ∈ realized phi M ↔ P x :=
  realize_base (.var ()) (fun _ => x)

private def translate (i d : ℤ) : Carrier → Carrier
  | .inl a => .inl a
  | .inr (j, z) => .inr (j, if j = i then z + d else z)

/-- Translate the i-th fiber and fix every point outside it. -/
private def fiberAut (i d : ℤ) : Carrier ≃[L] Carrier where
  toEquiv :=
    { toFun := translate i d
      invFun := translate i (-d)
      left_inv := by
        rintro (a | ⟨j, z⟩)
        · rfl
        · by_cases hj : j = i <;> simp [translate, hj, add_assoc]
      right_inv := by
        rintro (a | ⟨j, z⟩)
        · rfl
        · by_cases hj : j = i <;> simp [translate, hj, add_assoc] }
  map_fun' := by
    intro n f v
    cases f with
    | index =>
      change translate i d (indexModel (v 0)) = indexModel (translate i d (v 0))
      rcases v 0 with a | ⟨j, z⟩ <;> rfl
    | shift =>
      change translate i d (shiftModel (v 0) (v 1)) =
        shiftModel (translate i d (v 0)) (translate i d (v 1))
      rcases v 0 with a | ⟨j, z⟩ <;> rcases v 1 with b | ⟨k, w⟩
      · rfl
      · by_cases hk : k = i <;> simp [translate, shiftModel, hk, add_right_comm]
      · by_cases hj : j = i <;> simp [translate, shiftModel, hj]
      · by_cases hj : j = i <;> by_cases hk : k = i <;> simp [translate, shiftModel, hj, hk]
  map_rel' r := r.elim

private def fiber (i : ℤ) : Set Carrier :=
  Set.range (fun z : ℤ => Sum.inr (i, z))

private theorem fixes_outside {i d : ℤ} {x : Carrier} (hx : x ∉ fiber i) :
    fiberAut i d x = x := by
  rcases x with a | ⟨j, z⟩
  · rfl
  · have hj : j ≠ i := by
      rintro rfl
      exact hx ⟨z, rfl⟩
    change translate i d (.inr (j, z)) = .inr (j, z)
    simp [translate, hj]

private theorem fiber_transitive {i : ℤ} {x y : Carrier} (hx : x ∈ fiber i) (hy : y ∈ fiber i) :
    ∃ d, fiberAut i d x = y := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  refine ⟨w - z, ?_⟩
  change translate i (w - z) (.inr (i, z)) = .inr (i, w)
  simp [translate, add_comm z]

private theorem eval_invariant {M : Type} [L.Structure M] (e : M ≃[L] M)
    {A : Set M} (he : ∀ a ∈ A, e a = a) (ψ : L.Formula (Option A)) (x : M) :
    evalAt ψ (e x) ↔ evalAt ψ x := by
  have hv : e ∘ (fun a : Option A => a.elim x Subtype.val) =
      (fun a : Option A => a.elim (e x) Subtype.val) := by
    funext a
    cases a with
    | none => rfl
    | some a => exact he a a.property
  unfold evalAt
  rw [← hv]
  exact StrongHomClass.realize_formula e ψ

/-- A finite parameter set leaves an entire infinite fiber untouched.
At the first step that meets this fiber, its points all have the same type. -/
private theorem robust_chain (B : Finset Carrier) : ChainCondition phi B := by
  classical
  intro n chain hdef hstart hend
  obtain ⟨i, hi⟩ := (B.image coord).exists_notMem
  have hb : ∀ x ∈ (B : Set Carrier), x ∉ fiber i := by
    intro x hx hf
    obtain ⟨z, rfl⟩ := hf
    exact hi (Finset.mem_image.mpr ⟨_, hx, rfl⟩)
  have same_mem (j : Fin (n + 1)) {x y : Carrier} (hx : x ∈ fiber i) (hy : y ∈ fiber i) :
      y ∈ chain j ↔ x ∈ chain j := by
    obtain ⟨ψ, hψ⟩ := hdef j
    obtain ⟨d, hd⟩ := fiber_transitive hx hy
    rw [hψ, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hd]
    exact eval_invariant (fiberAut i d) (fun b h => fixes_outside (hb b h)) ψ x
  let q : Carrier := .inr (i, 0)
  have hq : q ∈ fiber i := ⟨0, rfl⟩
  have hzero : q ∉ chain 0 := by
    rw [hstart, mem_realized]
    change ¬ (Sum.inl i : Carrier) = Sum.inr (i, 0)
    simp
  have hlast : q ∈ chain (Fin.last n) := by rw [hend]; exact Set.mem_univ q
  have hcross : ∃ j : Fin n, q ∉ chain j.castSucc ∧ q ∈ chain j.succ := by
    by_contra hn
    have hnone : ∀ j : Fin (n + 1), q ∉ chain j :=
      Fin.induction hzero (fun j hprev hnext => hn ⟨j, hprev, hnext⟩)
    exact hnone (Fin.last n) hlast
  obtain ⟨j, hprev, hnext⟩ := hcross
  refine ⟨j, fiber i, ?_, fun x hx => (same_mem _ hq hx).2 hnext, ?_⟩
  · apply Set.infinite_range_of_injective
    intro z w h
    exact congrArg Prod.snd (Sum.inr.inj h)
  · intro x hx y hy ψ
    obtain ⟨d, hd⟩ := fiber_transitive hx hy
    have hfix : ∀ a ∈ chain j.castSucc ∪ (B : Set Carrier), fiberAut i d a = a := by
      intro a ha
      apply fixes_outside
      intro hf
      rcases ha with ha | ha
      · exact hprev ((same_mem _ hq hf).1 ha)
      · exact hb a ha hf
    rw [← hd]
    exact (eval_invariant (fiberAut i d) hfix ψ x).symm

/-- Every model of the complete theory inherits the relevant first-order
facts about indices and the translation action. -/
private abbrev T : L.Theory := L.completeTheory Carrier

private noncomputable def indexSentence : L.Sentence :=
  (base (idx (.var (Sum.inr ()) : L.Term (Empty ⊕ Unit)))).iAlls Unit

private noncomputable def inhabitedSentence : L.Sentence :=
  let p : L.Term ((Empty ⊕ Unit) ⊕ Unit) := .var (.inl (.inr ()))
  let q : L.Term ((Empty ⊕ Unit) ⊕ Unit) := .var (.inr ())
  (Formula.imp (base (.var (.inr ()) : L.Term (Empty ⊕ Unit)))
      (((base q).not ⊓ (idx q).equal p).iExs Unit)).iAlls Unit

private noncomputable def transitiveSentence : L.Sentence :=
  let x : L.Term (Empty ⊕ Fin 2) := .var (.inr 0)
  let y : L.Term (Empty ⊕ Fin 2) := .var (.inr 1)
  let x' : L.Term ((Empty ⊕ Fin 2) ⊕ Unit) := .var (.inl (.inr 0))
  let y' : L.Term ((Empty ⊕ Fin 2) ⊕ Unit) := .var (.inl (.inr 1))
  let a : L.Term ((Empty ⊕ Fin 2) ⊕ Unit) := .var (.inr ())
  (Formula.imp ((idx x).equal (idx y) ⊓ (base x).not ⊓ (base y).not)
    ((base a ⊓ (shift a x').equal y').iExs Unit)).iAlls (Fin 2)

private theorem index_iff {M : Type} [L.Structure M] :
    (M ⊨ indexSentence) ↔ ∀ x : M, P (index x) := by
  change Formula.Realize indexSentence (default : Empty → M) ↔ _
  simp only [indexSentence, Formula.realize_iAlls, realize_base, realize_idx, Term.realize,
    Sum.elim_inr]
  exact ⟨fun h x => h (fun _ => x), fun h v => h (v ())⟩

private theorem inhabited_iff {M : Type} [L.Structure M] :
    (M ⊨ inhabitedSentence) ↔ ∀ p : M, P p → ∃ q : M, ¬ P q ∧ index q = p := by
  change Formula.Realize inhabitedSentence (default : Empty → M) ↔ _
  simp only [inhabitedSentence, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iExs, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    realize_base, realize_idx, Term.realize, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h p hp => let ⟨v, hv⟩ := h (fun _ => p) hp; ⟨v (), hv⟩,
    fun h v hv => let ⟨q, hq⟩ := h (v ()) hv; ⟨fun _ => q, hq⟩⟩

private theorem transitive_iff {M : Type} [L.Structure M] :
    (M ⊨ transitiveSentence) ↔
      ∀ x y : M, index x = index y → ¬ P x → ¬ P y → ∃ a : M, P a ∧ act a x = y := by
  change Formula.Realize transitiveSentence (default : Empty → M) ↔ _
  simp only [transitiveSentence, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iExs, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    realize_base, realize_idx, realize_shift, Term.realize, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h x y hxy hx hy
    obtain ⟨v, hv⟩ := h ![x, y] ⟨⟨hxy, hx⟩, hy⟩
    exact ⟨v (), hv⟩
  · intro h v ⟨⟨hxy, hx⟩, hy⟩
    obtain ⟨a, ha⟩ := h (v 0) (v 1) hxy hx hy
    exact ⟨fun _ => a, ha⟩

private theorem model_index {M : Type} [L.Structure M] [M ⊨ T] (x : M) : P (index x) :=
  index_iff.mp (T.realize_sentence_of_mem (mem_completeTheory.mpr (index_iff.mpr
    (fun x : Carrier => by cases x <;> rfl)))) x

private theorem model_inhabited {M : Type} [L.Structure M] [M ⊨ T]
    (p : M) (hp : P p) : ∃ q : M, ¬ P q ∧ index q = p := by
  apply inhabited_iff.mp (T.realize_sentence_of_mem (mem_completeTheory.mpr (inhabited_iff.mpr ?_))) p hp
  rintro (i | ⟨i, z⟩) h
  · exact ⟨.inr (i, 0), by
      change (Sum.inl i : Carrier) ≠ .inr (i, 0)
      simp, rfl⟩
  · change (Sum.inl i : Carrier) = .inr (i, z) at h
    cases h

private theorem model_transitive {M : Type} [L.Structure M] [M ⊨ T]
    (x y : M) (hxy : index x = index y) (hx : ¬ P x) (hy : ¬ P y) :
    ∃ a : M, P a ∧ act a x = y := by
  apply transitive_iff.mp (T.realize_sentence_of_mem (mem_completeTheory.mpr (transitive_iff.mpr ?_)))
    x y hxy hx hy
  rintro (a | ⟨i, z⟩) (b | ⟨j, w⟩) h hx hy
  · exact (hx rfl).elim
  · exact (hx rfl).elim
  · exact (hy rfl).elim
  · change (Sum.inl i : Carrier) = .inl j at h
    have hij := Sum.inl.inj h
    subst j
    refine ⟨.inl (w - z), rfl, ?_⟩
    change (Sum.inr (i, z + (w - z)) : Carrier) = .inr (i, w)
    simp [add_comm z]

/-- Countably many indices and countably many translations per index give a countable model. -/
private theorem model_countable {M : Type} [L.Structure M] [M ⊨ T]
    (h : Cardinal.mk (realized phi M) = ℵ₀) : Countable M := by
  classical
  let Base := realized phi M
  haveI : Countable Base := Cardinal.mk_le_aleph0_iff.mp h.le
  have hex (p : Base) := model_inhabited p.val ((mem_realized p.val).mp p.property)
  choose anchor hanchor hindex using hex
  let enumerate : (Base ⊕ (Base × Base)) → M
    | .inl p => p.val
    | .inr (p, a) => act a.val (anchor p)
  apply Function.Surjective.countable (f := enumerate)
  intro q
  by_cases hq : P q
  · exact ⟨.inl ⟨q, (mem_realized q).mpr hq⟩, rfl⟩
  · let p : Base := ⟨index q, (mem_realized (index q)).mpr (model_index q)⟩
    obtain ⟨a, ha, heq⟩ := model_transitive (anchor p) q (hindex p) (hanchor p) hq
    exact ⟨.inr (p, ⟨a, (mem_realized a).mpr ha⟩), heq⟩

private theorem impossible_pair : ¬ Admits T phi (Cardinal.aleph 1) ℵ₀ := by
  rintro ⟨M, str, hT, hM, hP⟩
  letI := str
  haveI : M ⊨ T := hT
  have hle : Cardinal.mk M ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr (model_countable hP)
  rw [hM] at hle
  exact (not_le_of_gt (by
    simpa only [Cardinal.aleph_zero] using
      (Cardinal.aleph_lt_aleph.mpr (show (0 : Ordinal) < 1 by exact zero_lt_one)))) hle

end OMA.S_mo_218458

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218458.main) := by
  intro h
  apply OMA.S_mo_218458.impossible_pair
  exact h _ _ _ ⟨OMA.S_mo_218458.Carrier, inferInstance, inferInstance,
    OMA.S_mo_218458.robust_chain ∅⟩ (Cardinal.aleph 1) ℵ₀ le_rfl
    (by simpa only [Cardinal.aleph_zero] using
      (Cardinal.aleph_le_aleph.mpr (show (0 : Ordinal) ≤ 1 by exact zero_le_one)))
