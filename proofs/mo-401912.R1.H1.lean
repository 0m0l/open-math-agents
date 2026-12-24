import OMAReductions.R_mo_401912_R1

open FirstOrder FirstOrder.Language OMA.S_mo_401912

namespace OMA.Mo401912H1Proof

/-- Semantic membership in a model of `LSet`. -/
private abbrev memM {M : Type} [LSet.Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := LSet) memRel ![x, y]

private theorem zf_ax {M : Type} [LSet.Structure M] [hM : M ⊨ ZF]
    {φ : LSet.Sentence} (h : IsZFAxiom φ) : M ⊨ φ :=
  hM.realize_of_mem φ h

private theorem realize_alls_apply {M : Type} [LSet.Structure M] :
    ∀ {n : ℕ} (φ : LSet.BoundedFormula Empty n) (xs : Fin n → M),
      φ.alls.Realize (default : Empty → M) → φ.Realize default xs
  | 0, φ, xs, h => by
    have hxs : xs = default := funext fun i => Fin.elim0 i
    subst hxs
    exact h
  | n + 1, φ, xs, h => by
    have h1 := realize_alls_apply φ.all (Fin.init xs) h
    have h2 := (BoundedFormula.realize_all.mp h1) (xs (Fin.last n))
    simpa only [Fin.snoc_init_self] using h2

private theorem realize_formula_relabel {M : Type} [LSet.Structure M]
    {α β : Type} {k : ℕ} (φ : LSet.Formula α) (g : α → β ⊕ Fin k)
    (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel g φ).Realize v xs ↔ φ.Realize (Sum.elim v xs ∘ g) := by
  rw [BoundedFormula.realize_relabel]
  change _ ↔ BoundedFormula.Realize φ _ default
  have hx : xs ∘ Fin.castAdd 0 = xs := by
    funext i
    exact congrArg xs (Fin.ext rfl)
  have hy : xs ∘ Fin.natAdd k = (default : Fin 0 → M) :=
    funext fun i => Fin.elim0 i
  rw [hx, hy]

private theorem realize_one {M : Type} [LSet.Structure M] {β : Type} {k : ℕ}
    (φ : LSet.Formula (Fin 1)) (a : β ⊕ Fin k) (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a] φ).Realize v xs ↔ φ.Realize ![Sum.elim v xs a] := by
  rw [realize_formula_relabel]
  have h : Sum.elim v xs ∘ ![a] = ![Sum.elim v xs a] := by
    funext i; fin_cases i; rfl
  rw [h]

private theorem realize_two {M : Type} [LSet.Structure M] {β : Type} {k : ℕ}
    (φ : LSet.Formula (Fin 2)) (a b : β ⊕ Fin k) (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a, b] φ).Realize v xs ↔
      φ.Realize ![Sum.elim v xs a, Sum.elim v xs b] := by
  rw [realize_formula_relabel]
  have h : Sum.elim v xs ∘ ![a, b] = ![Sum.elim v xs a, Sum.elim v xs b] := by
    funext i; fin_cases i <;> rfl
  rw [h]

private theorem realize_three {M : Type} [LSet.Structure M] {β : Type} {k : ℕ}
    (φ : LSet.Formula (Fin 3)) (a b c : β ⊕ Fin k) (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a, b, c] φ).Realize v xs ↔
      φ.Realize ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c] := by
  rw [realize_formula_relabel]
  have h : Sum.elim v xs ∘ ![a, b, c] =
      ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c] := by
    funext i; fin_cases i <;> rfl
  rw [h]

private theorem realize_five {M : Type} [LSet.Structure M] {β : Type} {k : ℕ}
    (φ : LSet.Formula (Fin 5)) (a b c d e : β ⊕ Fin k) (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a, b, c, d, e] φ).Realize v xs ↔
      φ.Realize ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c,
        Sum.elim v xs d, Sum.elim v xs e] := by
  rw [realize_formula_relabel]
  have h : Sum.elim v xs ∘ ![a, b, c, d, e] =
      ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c,
        Sum.elim v xs d, Sum.elim v xs e] := by
    funext i; fin_cases i <;> rfl
  rw [h]

private theorem realize_six {M : Type} [LSet.Structure M] {β : Type} {k : ℕ}
    (φ : LSet.Formula (Fin 6)) (a b c d e f : β ⊕ Fin k) (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel ![a, b, c, d, e, f] φ).Realize v xs ↔
      φ.Realize ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c,
        Sum.elim v xs d, Sum.elim v xs e, Sum.elim v xs f] := by
  rw [realize_formula_relabel]
  have h : Sum.elim v xs ∘ ![a, b, c, d, e, f] =
      ![Sum.elim v xs a, Sum.elim v xs b, Sum.elim v xs c,
        Sum.elim v xs d, Sum.elim v xs e, Sum.elim v xs f] := by
    funext i; fin_cases i <;> rfl
  rw [h]

private theorem realize_mem {M : Type} [LSet.Structure M] {α : Type} {k : ℕ}
    (a b : α ⊕ Fin k) (v : α → M) (xs : Fin k → M) :
    (mem a b).Realize v xs ↔ memM (Sum.elim v xs a) (Sum.elim v xs b) := by
  simp only [mem, Relations.boundedFormula₂, Relations.boundedFormula, memM]
  change Structure.RelMap (L := LSet) memRel
    (fun i : Fin 2 => Term.realize (Sum.elim v xs)
      (![(Term.var a : LSet.Term (α ⊕ Fin k)), Term.var b] i)) ↔ _
  have h : (fun i : Fin 2 => Term.realize (Sum.elim v xs)
      (![(Term.var a : LSet.Term (α ⊕ Fin k)), Term.var b] i)) =
      ![Sum.elim v xs a, Sum.elim v xs b] := by
    funext i; fin_cases i <;> rfl
  rw [h]

private theorem realize_equal {M : Type} [LSet.Structure M] {α : Type} {k : ℕ}
    (a b : α ⊕ Fin k) (v : α → M) (xs : Fin k → M) :
    (equal a b).Realize v xs ↔ Sum.elim v xs a = Sum.elim v xs b := by
  simp only [equal, BoundedFormula.realize_bdEqual, Term.realize_var]

private theorem snoc_0 {M : Type} (xs : Fin 0 → M) (a : M) :
    Fin.snoc (α := fun _ : Fin 1 => M) xs a = ![a] := by
  funext i; fin_cases i
  exact Fin.snoc_last (α := fun _ : Fin 1 => M) a xs

private theorem snoc_1 {M : Type} (xs : Fin 1 → M) (a : M) :
    Fin.snoc (α := fun _ : Fin 2 => M) xs a = ![xs 0, a] := by
  funext i; fin_cases i
  · exact Fin.snoc_castSucc (α := fun _ : Fin 2 => M) a xs 0
  · exact Fin.snoc_last (α := fun _ : Fin 2 => M) a xs

private theorem snoc_2 {M : Type} (xs : Fin 2 → M) (a : M) :
    Fin.snoc (α := fun _ : Fin 3 => M) xs a = ![xs 0, xs 1, a] := by
  funext i; fin_cases i
  · exact Fin.snoc_castSucc (α := fun _ : Fin 3 => M) a xs 0
  · exact Fin.snoc_castSucc (α := fun _ : Fin 3 => M) a xs 1
  · exact Fin.snoc_last (α := fun _ : Fin 3 => M) a xs

private theorem snoc_3 {M : Type} (xs : Fin 3 → M) (a : M) :
    Fin.snoc (α := fun _ : Fin 4 => M) xs a = ![xs 0, xs 1, xs 2, a] := by
  funext i; fin_cases i
  · exact Fin.snoc_castSucc (α := fun _ : Fin 4 => M) a xs 0
  · exact Fin.snoc_castSucc (α := fun _ : Fin 4 => M) a xs 1
  · exact Fin.snoc_castSucc (α := fun _ : Fin 4 => M) a xs 2
  · exact Fin.snoc_last (α := fun _ : Fin 4 => M) a xs

private theorem snoc_4 {M : Type} (xs : Fin 4 → M) (a : M) :
    Fin.snoc (α := fun _ : Fin 5 => M) xs a = ![xs 0, xs 1, xs 2, xs 3, a] := by
  funext i; fin_cases i
  · exact Fin.snoc_castSucc (α := fun _ : Fin 5 => M) a xs 0
  · exact Fin.snoc_castSucc (α := fun _ : Fin 5 => M) a xs 1
  · exact Fin.snoc_castSucc (α := fun _ : Fin 5 => M) a xs 2
  · exact Fin.snoc_castSucc (α := fun _ : Fin 5 => M) a xs 3
  · exact Fin.snoc_last (α := fun _ : Fin 5 => M) a xs

private theorem snoc_5 {M : Type} (xs : Fin 5 → M) (a : M) :
    Fin.snoc (α := fun _ : Fin 6 => M) xs a = ![xs 0, xs 1, xs 2, xs 3, xs 4, a] := by
  funext i; fin_cases i
  · exact Fin.snoc_castSucc (α := fun _ : Fin 6 => M) a xs 0
  · exact Fin.snoc_castSucc (α := fun _ : Fin 6 => M) a xs 1
  · exact Fin.snoc_castSucc (α := fun _ : Fin 6 => M) a xs 2
  · exact Fin.snoc_castSucc (α := fun _ : Fin 6 => M) a xs 3
  · exact Fin.snoc_castSucc (α := fun _ : Fin 6 => M) a xs 4
  · exact Fin.snoc_last (α := fun _ : Fin 6 => M) a xs

private theorem snoc_6 {M : Type} (xs : Fin 6 → M) (a : M) :
    Fin.snoc (α := fun _ : Fin 7 => M) xs a = ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5, a] := by
  funext i; fin_cases i
  · exact Fin.snoc_castSucc (α := fun _ : Fin 7 => M) a xs 0
  · exact Fin.snoc_castSucc (α := fun _ : Fin 7 => M) a xs 1
  · exact Fin.snoc_castSucc (α := fun _ : Fin 7 => M) a xs 2
  · exact Fin.snoc_castSucc (α := fun _ : Fin 7 => M) a xs 3
  · exact Fin.snoc_castSucc (α := fun _ : Fin 7 => M) a xs 4
  · exact Fin.snoc_castSucc (α := fun _ : Fin 7 => M) a xs 5
  · exact Fin.snoc_last (α := fun _ : Fin 7 => M) a xs

/-- Semantic predicates corresponding to the `LSet` formulas of `OMA.S_mo_401912`. -/
private def subM {M : Type} [LSet.Structure M] (a b : M) : Prop :=
  ∀ z : M, memM z a → memM z b

private def upairM {M : Type} [LSet.Structure M] (p x y : M) : Prop :=
  ∀ z : M, memM z p ↔ z = x ∨ z = y

private def kpairM {M : Type} [LSet.Structure M] (p x y : M) : Prop :=
  ∃ s₁ s₂ : M, (upairM s₁ x x ∧ upairM s₂ x y) ∧ upairM p s₁ s₂

private def pairMemM {M : Type} [LSet.Structure M] (f x y : M) : Prop :=
  ∃ p : M, memM p f ∧ kpairM p x y

private def funOnM {M : Type} [LSet.Structure M] (f d : M) : Prop :=
  (∀ p : M, memM p f → ∃ x y : M, memM x d ∧ kpairM p x y) ∧
  (∀ x : M, memM x d → ∃ y : M, pairMemM f x y ∧ ∀ y' : M, pairMemM f x y' → y' = y)

private def mapsToM {M : Type} [LSet.Structure M] (f d r : M) : Prop :=
  funOnM f d ∧ ∀ x y : M, (memM x d ∧ pairMemM f x y) → memM y r

private def injM {M : Type} [LSet.Structure M] (f d r : M) : Prop :=
  mapsToM f d r ∧ ∀ x₁ x₂ y : M,
    (((memM x₁ d ∧ memM x₂ d) ∧ pairMemM f x₁ y) ∧ pairMemM f x₂ y) → x₁ = x₂

private def powM {M : Type} [LSet.Structure M] (p a : M) : Prop :=
  ∀ x : M, memM x p ↔ subM x a

private def cardLtM {M : Type} [LSet.Structure M] (a b : M) : Prop :=
  (∃ f : M, injM f a b) ∧ ¬ ∃ f : M, injM f b a

private def choiceOnM {M : Type} [LSet.Structure M] (c A : M) : Prop :=
  funOnM c A ∧ ∀ s : M, memM s A → ∃ y : M, pairMemM c s y ∧ memM y s

private def isUnionM {M : Type} [LSet.Structure M] (u S : M) : Prop :=
  ∀ z : M, memM z u ↔ ∃ s : M, memM s S ∧ memM z s

private theorem vcons_0 {M : Type} {n : ℕ} (a : M) (xs : Fin n → M) :
    Matrix.vecCons a xs 0 = a := rfl
private theorem vcons_1 {M : Type} {n : ℕ} (a b : M) (xs : Fin n → M) :
    Matrix.vecCons a (Matrix.vecCons b xs) 1 = b := rfl
private theorem vcons_2 {M : Type} {n : ℕ} (a b c : M) (xs : Fin n → M) :
    Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c xs)) 2 = c := rfl
private theorem vcons_3 {M : Type} {n : ℕ} (a b c d : M) (xs : Fin n → M) :
    Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c (Matrix.vecCons d xs))) 3 = d := rfl
private theorem vcons_4 {M : Type} {n : ℕ} (a b c d e : M) (xs : Fin n → M) :
    Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c
      (Matrix.vecCons d (Matrix.vecCons e xs)))) 4 = e := rfl
private theorem vcons_5 {M : Type} {n : ℕ} (a b c d e f : M) (xs : Fin n → M) :
    Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c
      (Matrix.vecCons d (Matrix.vecCons e (Matrix.vecCons f xs))))) 5 = f := rfl
private theorem vcons_6 {M : Type} {n : ℕ} (a b c d e f g : M) (xs : Fin n → M) :
    Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c
      (Matrix.vecCons d (Matrix.vecCons e (Matrix.vecCons f (Matrix.vecCons g xs)))))) 6 = g := rfl

private theorem realize_subsetF {M : Type} [LSet.Structure M] (a b : M) :
    subsetF.Realize ![a, b] ↔ subM a b := by
  change BoundedFormula.Realize subsetF ![a, b] default ↔ _
  simp only [subsetF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_mem, bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0, vcons_1, subM]

private theorem realize_isEmptyF {M : Type} [LSet.Structure M] (a : M) :
    isEmptyF.Realize ![a] ↔ ∀ z : M, ¬ memM z a := by
  change BoundedFormula.Realize isEmptyF ![a] default ↔ _
  simp only [isEmptyF, BoundedFormula.realize_all, BoundedFormula.realize_not,
    realize_mem, bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0]

private theorem realize_isNonemptyF {M : Type} [LSet.Structure M] (a : M) :
    isNonemptyF.Realize ![a] ↔ ∃ z : M, memM z a := by
  change BoundedFormula.Realize isNonemptyF ![a] default ↔ _
  simp only [isNonemptyF, BoundedFormula.realize_ex,
    realize_mem, bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0]

private theorem realize_unorderedPairF {M : Type} [LSet.Structure M] (p x y : M) :
    unorderedPairF.Realize ![p, x, y] ↔ upairM p x y := by
  change BoundedFormula.Realize unorderedPairF ![p, x, y] default ↔ _
  simp only [unorderedPairF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_mem, realize_equal,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0, vcons_1, vcons_2, upairM]

private theorem realize_orderedPairF {M : Type} [LSet.Structure M] (p x y : M) :
    orderedPairF.Realize ![p, x, y] ↔ kpairM p x y := by
  change BoundedFormula.Realize orderedPairF ![p, x, y] default ↔ _
  simp only [orderedPairF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    unorderedPair, realize_three, realize_unorderedPairF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1, vcons_0, vcons_1, vcons_2, kpairM]

private theorem realize_pairMemF {M : Type} [LSet.Structure M] (f x y : M) :
    pairMemF.Realize ![f, x, y] ↔ pairMemM f x y := by
  change BoundedFormula.Realize pairMemF ![f, x, y] default ↔ _
  simp only [pairMemF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_mem, orderedPair, realize_three, realize_orderedPairF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0, vcons_1, vcons_2, pairMemM]

private theorem realize_functionOnF {M : Type} [LSet.Structure M] (f d : M) :
    functionOnF.Realize ![f, d] ↔ funOnM f d := by
  change BoundedFormula.Realize functionOnF ![f, d] default ↔ _
  simp only [functionOnF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    realize_mem, realize_equal, orderedPair, pairMem, realize_three,
    realize_orderedPairF, realize_pairMemF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1, snoc_2,
    vcons_0, vcons_1, vcons_2, funOnM]

private theorem realize_mapsToF {M : Type} [LSet.Structure M] (f d r : M) :
    mapsToF.Realize ![f, d, r] ↔ mapsToM f d r := by
  change BoundedFormula.Realize mapsToF ![f, d, r] default ↔ _
  simp only [mapsToF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, functionOn, pairMem, realize_two, realize_three,
    realize_functionOnF, realize_pairMemF, realize_mem,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1,
    vcons_0, vcons_1, vcons_2, mapsToM]

private theorem realize_injectionF {M : Type} [LSet.Structure M] (f d r : M) :
    injectionF.Realize ![f, d, r] ↔ injM f d r := by
  change BoundedFormula.Realize injectionF ![f, d, r] default ↔ _
  simp only [injectionF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, mapsTo, pairMem, realize_three,
    realize_mapsToF, realize_pairMemF, realize_mem, realize_equal,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1, snoc_2,
    vcons_0, vcons_1, vcons_2, injM]

private theorem realize_isPowerSetF {M : Type} [LSet.Structure M] (p a : M) :
    isPowerSetF.Realize ![p, a] ↔ powM p a := by
  change BoundedFormula.Realize isPowerSetF ![p, a] default ↔ _
  simp only [isPowerSetF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_mem, subset, realize_two, realize_subsetF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0, vcons_1, powM]

private theorem realize_cardLtF {M : Type} [LSet.Structure M] (a b : M) :
    cardLtF.Realize ![a, b] ↔ cardLtM a b := by
  change BoundedFormula.Realize cardLtF ![a, b] default ↔ _
  simp only [cardLtF, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, injection, realize_three, realize_injectionF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0, vcons_1, cardLtM]

private theorem realize_choiceOnF {M : Type} [LSet.Structure M] (c A : M) :
    choiceOnF.Realize ![c, A] ↔ choiceOnM c A := by
  change BoundedFormula.Realize choiceOnF ![c, A] default ↔ _
  simp only [choiceOnF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    functionOn, pairMem, realize_two, realize_three,
    realize_functionOnF, realize_pairMemF, realize_mem,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1,
    vcons_0, vcons_1, choiceOnM]

private theorem mem_ext {M : Type} [LSet.Structure M] [M ⊨ ZF] {a b : M}
    (h : ∀ x : M, memM x a ↔ memM x b) : a = b := by
  have hax : BoundedFormula.Realize extensionality (default : Empty → M) default :=
    zf_ax IsZFAxiom.extensionality
  simp only [extensionality, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, realize_mem, realize_equal,
    bv, Sum.elim_inr, snoc_0, snoc_1, snoc_2, vcons_0, vcons_1, vcons_2] at hax
  exact hax a b h

private theorem exists_empty {M : Type} [LSet.Structure M] [M ⊨ ZF] :
    ∃ e : M, ∀ x : M, ¬ memM x e := by
  have hax : BoundedFormula.Realize emptySet (default : Empty → M) default :=
    zf_ax IsZFAxiom.emptySet
  simp only [emptySet, BoundedFormula.realize_ex, isEmpty, realize_one, realize_isEmptyF,
    bv, Sum.elim_inr, snoc_0, vcons_0] at hax
  exact hax

private theorem exists_pair {M : Type} [LSet.Structure M] [M ⊨ ZF] (x y : M) :
    ∃ p : M, upairM p x y := by
  have hax : BoundedFormula.Realize pairing (default : Empty → M) default :=
    zf_ax IsZFAxiom.pairing
  simp only [pairing, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    unorderedPair, realize_three, realize_unorderedPairF,
    bv, Sum.elim_inr, snoc_0, snoc_1, snoc_2, vcons_0, vcons_1, vcons_2] at hax
  exact hax x y

private theorem exists_singleton {M : Type} [LSet.Structure M] [M ⊨ ZF] (x : M) :
    ∃ s : M, upairM s x x :=
  exists_pair x x

private theorem exists_kpair {M : Type} [LSet.Structure M] [M ⊨ ZF] (x y : M) :
    ∃ p : M, kpairM p x y := by
  obtain ⟨s₁, hs₁⟩ := exists_pair x x
  obtain ⟨s₂, hs₂⟩ := exists_pair x y
  obtain ⟨p, hp⟩ := exists_pair s₁ s₂
  exact ⟨p, s₁, s₂, ⟨hs₁, hs₂⟩, hp⟩

private theorem exists_sUnion {M : Type} [LSet.Structure M] [M ⊨ ZF] (A : M) :
    ∃ u : M, isUnionM u A := by
  have hax : BoundedFormula.Realize union (default : Empty → M) default :=
    zf_ax IsZFAxiom.union
  simp only [union, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_mem,
    bv, Sum.elim_inr, snoc_0, snoc_1, snoc_2, snoc_3,
    vcons_0, vcons_1, vcons_2, vcons_3] at hax
  exact hax A

private theorem exists_binUnion {M : Type} [LSet.Structure M] [M ⊨ ZF] (a b : M) :
    ∃ u : M, ∀ z : M, memM z u ↔ memM z a ∨ memM z b := by
  obtain ⟨p, hp⟩ := exists_pair a b
  obtain ⟨u, hu⟩ := exists_sUnion p
  refine ⟨u, fun z => ?_⟩
  rw [hu]
  constructor
  · rintro ⟨s, hs, hzs⟩
    rcases (hp s).mp hs with rfl | rfl
    · exact Or.inl hzs
    · exact Or.inr hzs
  · rintro (hza | hzb)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), hza⟩
    · exact ⟨b, (hp b).mpr (Or.inr rfl), hzb⟩

private theorem exists_insert {M : Type} [LSet.Structure M] [M ⊨ ZF] (f p : M) :
    ∃ g : M, ∀ z : M, memM z g ↔ memM z f ∨ z = p := by
  obtain ⟨s, hs⟩ := exists_singleton p
  obtain ⟨g, hg⟩ := exists_binUnion f s
  refine ⟨g, fun z => ?_⟩
  rw [hg, hs]
  simp only [or_self]

private theorem exists_pow {M : Type} [LSet.Structure M] [M ⊨ ZF] (a : M) :
    ∃ p : M, powM p a := by
  have hax : BoundedFormula.Realize powerSet (default : Empty → M) default :=
    zf_ax IsZFAxiom.powerSet
  simp only [powerSet, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    isPowerSet, realize_two, realize_isPowerSetF,
    bv, Sum.elim_inr, snoc_0, snoc_1, vcons_0, vcons_1] at hax
  exact hax a

private theorem ac_exists {M : Type} [LSet.Structure M] (hAC : M ⊨ AC) (A : M)
    (hne : ∀ s : M, memM s A → ∃ x : M, memM x s) :
    ∃ c : M, choiceOnM c A := by
  have hax : BoundedFormula.Realize AC (default : Empty → M) default := hAC
  simp only [AC, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, isNonempty, choiceOn, realize_one, realize_two,
    realize_isNonemptyF, realize_choiceOnF, realize_mem,
    bv, Sum.elim_inr, snoc_0, snoc_1, vcons_0, vcons_1] at hax
  exact hax A hne

private theorem sep_exists {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {n : ℕ} (φ : LSet.Formula (Fin (n + 1))) (ps : Fin n → M) (a : M) :
    ∃ b : M, ∀ x : M, memM x b ↔ memM x a ∧ φ.Realize (Fin.snoc ps x) := by
  have hax : BoundedFormula.Realize (separation φ) (default : Empty → M) default :=
    zf_ax (IsZFAxiom.separation φ)
  have h0 := realize_alls_apply _ ps hax
  rw [BoundedFormula.realize_all] at h0
  obtain ⟨b, hb⟩ := BoundedFormula.realize_ex.mp (h0 a)
  refine ⟨b, fun x => ?_⟩
  have hx := BoundedFormula.realize_all.mp hb x
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    realize_mem, realize_mem, realize_formula_relabel] at hx
  have hxs_x : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ps a) b) x (Fin.last (n + 2)) = x := by
    rw [Fin.snoc_last]
  have hxs_b : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ps a) b) x ((Fin.last (n + 1)).castSucc) = b := by
    rw [Fin.snoc_castSucc, Fin.snoc_last]
  have hxs_a : Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ps a) b) x
      ((Fin.last n).castSucc.castSucc) = a := by
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hg : Sum.elim (default : Empty → M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ps a) b) x) ∘
      Fin.lastCases (bv (Fin.last (n + 2))) (fun i => bv (Fin.castAdd 3 i)) = Fin.snoc (α := fun _ => M) ps x := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · rw [Function.comp_apply, Fin.lastCases_last, Fin.snoc_last]
      exact hxs_x
    · intro i
      have hi : Fin.castAdd 3 i = i.castSucc.castSucc.castSucc := Fin.ext rfl
      rw [Function.comp_apply, Fin.lastCases_castSucc, Fin.snoc_castSucc]
      change Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ps a) b) x (Fin.castAdd 3 i) = ps i
      rw [hi, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  simp only [bv, Sum.elim_inr] at hx
  rwa [hxs_x, hxs_b, hxs_a, hg] at hx

private theorem upairM_ext {M : Type} [LSet.Structure M] [M ⊨ ZF] {u u' x y : M}
    (h1 : upairM u x y) (h2 : upairM u' x y) : u = u' :=
  mem_ext fun z => (h1 z).trans (h2 z).symm

private theorem kpairM_inj {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {p x₁ y₁ x₂ y₂ : M} (h1 : kpairM p x₁ y₁) (h2 : kpairM p x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  obtain ⟨a₁, b₁, ⟨ha₁, hb₁⟩, hp₁⟩ := h1
  obtain ⟨a₂, b₂, ⟨ha₂, hb₂⟩, hp₂⟩ := h2
  have ha₁_in : a₁ = a₂ ∨ a₁ = b₂ := (hp₂ a₁).mp ((hp₁ a₁).mpr (Or.inl rfl))
  have hb₁_in : b₁ = a₂ ∨ b₁ = b₂ := (hp₂ b₁).mp ((hp₁ b₁).mpr (Or.inr rfl))
  have hb₂_in : b₂ = a₁ ∨ b₂ = b₁ := (hp₁ b₂).mp ((hp₂ b₂).mpr (Or.inr rfl))
  have hx : x₁ = x₂ := by
    rcases ha₁_in with h | h
    · have := (ha₂ x₁).mp (h ▸ (ha₁ x₁).mpr (Or.inl rfl))
      rcases this with rfl | rfl <;> rfl
    · have := (ha₁ x₂).mp (h.symm ▸ (hb₂ x₂).mpr (Or.inl rfl))
      rcases this with rfl | rfl <;> rfl
  refine ⟨hx, ?_⟩
  subst hx
  have ha_eq : a₁ = a₂ := upairM_ext ha₁ ha₂
  subst ha_eq
  have hy_case : y₁ = x₁ → y₂ = x₁ := by
    intro hy₁
    have hb₁_eq : b₁ = a₁ := by
      apply mem_ext; intro z
      rw [hb₁, ha₁, hy₁]
    have hb₂_eq : b₂ = a₁ := by
      rcases hb₂_in with h | h
      · exact h
      · exact h.trans hb₁_eq
    have := (ha₁ y₂).mp (hb₂_eq ▸ (hb₂ y₂).mpr (Or.inr rfl))
    rcases this with rfl | rfl <;> rfl
  rcases hb₁_in with h | h
  · have := (ha₁ y₁).mp (h ▸ (hb₁ y₁).mpr (Or.inr rfl))
    have hy₁ : y₁ = x₁ := by rcases this with rfl | rfl <;> rfl
    exact hy₁.trans (hy_case hy₁).symm
  · have := (hb₂ y₁).mp (h ▸ (hb₁ y₁).mpr (Or.inr rfl))
    rcases this with hy₁ | hy
    · exact hy₁.trans (hy_case hy₁).symm
    · exact hy

private theorem kpairM_uniq {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {p₁ p₂ x y : M} (h1 : kpairM p₁ x y) (h2 : kpairM p₂ x y) : p₁ = p₂ := by
  obtain ⟨a₁, b₁, ⟨ha₁, hb₁⟩, hp₁⟩ := h1
  obtain ⟨a₂, b₂, ⟨ha₂, hb₂⟩, hp₂⟩ := h2
  have ha : a₁ = a₂ := upairM_ext ha₁ ha₂
  have hb : b₁ = b₂ := upairM_ext hb₁ hb₂
  subst ha; subst hb
  exact upairM_ext hp₁ hp₂

private def prodSepF : LSet.Formula (Fin 3) :=
  ∃' ∃' ((mem (bv 0) (fv 0) ⊓ mem (bv 1) (fv 1)) ⊓ orderedPair (fv 2) (bv 0) (bv 1))

private theorem exists_prod {M : Type} [LSet.Structure M] [M ⊨ ZF] (a b : M) :
    ∃ prod : M, ∀ p : M, memM p prod ↔ ∃ x y : M, (memM x a ∧ memM y b) ∧ kpairM p x y := by
  obtain ⟨u, hu⟩ := exists_binUnion a b
  obtain ⟨pu, hpu⟩ := exists_pow u
  obtain ⟨ppu, hppu⟩ := exists_pow pu
  obtain ⟨prod, hprod⟩ := sep_exists prodSepF ![a, b] ppu
  refine ⟨prod, fun p => ?_⟩
  rw [hprod, Formula.Realize]
  simp only [snoc_2, prodSepF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_mem, orderedPair, realize_three, realize_orderedPairF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1,
    vcons_0, vcons_1, vcons_2]
  constructor
  · exact fun h => h.2
  · rintro ⟨x, y, ⟨hxa, hyb⟩, hk⟩
    refine ⟨?_, ⟨x, y, ⟨hxa, hyb⟩, hk⟩⟩
    obtain ⟨s₁, s₂, ⟨hs₁, hs₂⟩, hp⟩ := hk
    rw [hppu]
    intro z hz
    rw [hpu]
    rcases (hp z).mp hz with rfl | rfl
    · intro w hw
      have hw' : w = x := by rcases (hs₁ w).mp hw with rfl | rfl <;> rfl
      exact (hu w).mpr (Or.inl (hw' ▸ hxa))
    · intro w hw
      rcases (hs₂ w).mp hw with rfl | rfl
      · exact (hu w).mpr (Or.inl hxa)
      · exact (hu w).mpr (Or.inr hyb)

private def imageSubF : LSet.Formula (Fin 3) :=
  ∃' (mem (bv 0) (fv 1) ⊓ pairMem (fv 0) (bv 0) (fv 2))

private def powMapSepF : LSet.Formula (Fin 2) :=
  ∃' ∃' (orderedPair (fv 1) (bv 0) (bv 1) ⊓
    ∀' (mem (bv 2) (bv 1) ⇔ ∃' (mem (bv 3) (bv 0) ⊓ pairMem (fv 0) (bv 3) (bv 2))))

/-- Power set monotonicity in ZF: an injection `n ↪ m` induces an injection `𝒫(n) ↪ 𝒫(m)`. -/
private theorem pow_mono {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {f n m pm pn : M} (hf : injM f n m) (hpm : powM pm m) (hpn : powM pn n) :
    ∃ g : M, injM g pn pm := by
  obtain ⟨prod, hprod⟩ := exists_prod pn pm
  obtain ⟨g, hg⟩ := sep_exists powMapSepF ![f] prod
  have hg_iff : ∀ p : M, memM p g ↔ memM p prod ∧
      ∃ s t : M, kpairM p s t ∧
        ∀ y : M, memM y t ↔ ∃ x : M, memM x s ∧ pairMemM f x y := by
    intro p
    rw [hg, Formula.Realize]
    simp only [snoc_1, powMapSepF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_iff,
      orderedPair, pairMem, realize_three, realize_orderedPairF, realize_pairMemF,
      realize_mem, bv, fv, Sum.elim_inr, Sum.elim_inl,
      snoc_0, snoc_1, snoc_2, snoc_3, vcons_0, vcons_1, vcons_2, vcons_3]
  have hpair_iff : ∀ s t : M, pairMemM g s t ↔
      memM s pn ∧ memM t pm ∧ ∀ y : M, memM y t ↔ ∃ x : M, memM x s ∧ pairMemM f x y := by
    intro s t
    constructor
    · rintro ⟨p, hpg, hk⟩
      obtain ⟨hp_prod, s', t', hk', hdef⟩ := (hg_iff p).mp hpg
      obtain ⟨hs_eq, ht_eq⟩ := kpairM_inj hk hk'
      subst hs_eq; subst ht_eq
      obtain ⟨s'', t'', ⟨hs'', ht''⟩, hk''⟩ := (hprod p).mp hp_prod
      obtain ⟨hs_eq2, ht_eq2⟩ := kpairM_inj hk hk''
      subst hs_eq2; subst ht_eq2
      exact ⟨hs'', ht'', hdef⟩
    · rintro ⟨hs, ht, hdef⟩
      obtain ⟨p, hk⟩ := exists_kpair s t
      refine ⟨p, (hg_iff p).mpr ⟨(hprod p).mpr ⟨s, t, ⟨hs, ht⟩, hk⟩, s, t, hk, hdef⟩, hk⟩
  refine ⟨g, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · intro p hpg
    obtain ⟨hp_prod, s, t, hk, _⟩ := (hg_iff p).mp hpg
    obtain ⟨s', t', ⟨hs', _⟩, hk'⟩ := (hprod p).mp hp_prod
    obtain ⟨rfl, rfl⟩ := kpairM_inj hk hk'
    exact ⟨s, t, hs', hk⟩
  · intro s hs
    obtain ⟨t, ht⟩ := sep_exists imageSubF ![f, s] m
    have ht_def : ∀ y : M, memM y t ↔ memM y m ∧ ∃ x : M, memM x s ∧ pairMemM f x y := by
      intro y
      rw [ht, Formula.Realize]
      simp only [snoc_2, imageSubF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_mem, pairMem, realize_three, realize_pairMemF,
        bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0, vcons_1, vcons_2]
    have ht_pm : memM t pm := (hpm t).mpr fun y hy => ((ht_def y).mp hy).1
    have ht_img : ∀ y : M, memM y t ↔ ∃ x : M, memM x s ∧ pairMemM f x y := by
      intro y
      rw [ht_def]
      constructor
      · exact fun h => h.2
      · rintro ⟨x, hxs, hfx⟩
        have hxn : memM x n := ((hpn s).mp hs) x hxs
        exact ⟨hf.1.2 x y ⟨hxn, hfx⟩, ⟨x, hxs, hfx⟩⟩
    refine ⟨t, (hpair_iff s t).mpr ⟨hs, ht_pm, ht_img⟩, ?_⟩
    intro t' ht'
    exact mem_ext fun y => (((hpair_iff s t').mp ht').2.2 y).trans (ht_img y).symm
  · rintro s t ⟨_, hgst⟩
    exact ((hpair_iff s t).mp hgst).2.1
  · rintro s₁ s₂ t ⟨⟨⟨hs₁, hs₂⟩, hg₁⟩, hg₂⟩
    have hd₁ := ((hpair_iff s₁ t).mp hg₁).2.2
    have hd₂ := ((hpair_iff s₂ t).mp hg₂).2.2
    have hsub : ∀ a b : M, memM a pn →
        (∀ y : M, memM y t ↔ ∃ x : M, memM x a ∧ pairMemM f x y) →
        (∀ y : M, memM y t ↔ ∃ x : M, memM x b ∧ pairMemM f x y) →
        memM b pn → subM a b := by
      intro a b ha hda hdb hb x hxa
      have hxn : memM x n := ((hpn a).mp ha) x hxa
      obtain ⟨y, hfxy, _⟩ := hf.1.1.2 x hxn
      have hyt : memM y t := (hda y).mpr ⟨x, hxa, hfxy⟩
      obtain ⟨x', hx'b, hfx'y⟩ := (hdb y).mp hyt
      have hx'n : memM x' n := ((hpn b).mp hb) x' hx'b
      have heq : x = x' := hf.2 x x' y ⟨⟨⟨hxn, hx'n⟩, hfxy⟩, hfx'y⟩
      exact heq ▸ hx'b
    exact mem_ext fun x =>
      ⟨hsub s₁ s₂ hs₁ hd₁ hd₂ hs₂ x, hsub s₂ s₁ hs₂ hd₂ hd₁ hs₁ x⟩

private def isUnionF : LSet.Formula (Fin 2) :=
  ∀' (mem (bv 0) (fv 0) ⇔ ∃' (mem (bv 1) (fv 1) ⊓ mem (bv 0) (bv 1)))

private def isUnion {α : Type*} {k : ℕ} (u S : α ⊕ Fin k) : LSet.BoundedFormula α k :=
  BoundedFormula.relabel ![u, S] isUnionF

private theorem realize_isUnionF {M : Type} [LSet.Structure M] (u S : M) :
    isUnionF.Realize ![u, S] ↔ isUnionM u S := by
  change BoundedFormula.Realize isUnionF ![u, S] default ↔ _
  simp only [isUnionF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_mem,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1, vcons_0, vcons_1, isUnionM]

private def diffDomM {M : Type} [LSet.Structure M] (m f d : M) : Prop :=
  ∀ x : M, memM x d ↔ memM x m ∧ ¬ ∃ y : M, pairMemM f x y

private def diffDomF : LSet.Formula (Fin 3) :=
  ∀' (mem (bv 0) (fv 2) ⇔ (mem (bv 0) (fv 0) ⊓ ∼(∃' pairMem (fv 1) (bv 0) (bv 1))))

private def diffDom {α : Type*} {k : ℕ} (m f d : α ⊕ Fin k) : LSet.BoundedFormula α k :=
  BoundedFormula.relabel ![m, f, d] diffDomF

private theorem realize_diffDomF {M : Type} [LSet.Structure M] (m f d : M) :
    diffDomF.Realize ![m, f, d] ↔ diffDomM m f d := by
  change BoundedFormula.Realize diffDomF ![m, f, d] default ↔ _
  simp only [diffDomF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    realize_mem, pairMem, realize_three, realize_pairMemF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1,
    vcons_0, vcons_1, vcons_2, diffDomM]

private def diffRanM {M : Type} [LSet.Structure M] (n f r : M) : Prop :=
  ∀ y : M, memM y r ↔ memM y n ∧ ¬ ∃ x : M, pairMemM f x y

private def diffRanF : LSet.Formula (Fin 3) :=
  ∀' (mem (bv 0) (fv 2) ⇔ (mem (bv 0) (fv 0) ⊓ ∼(∃' pairMem (fv 1) (bv 1) (bv 0))))

private def diffRan {α : Type*} {k : ℕ} (n f r : α ⊕ Fin k) : LSet.BoundedFormula α k :=
  BoundedFormula.relabel ![n, f, r] diffRanF

private theorem realize_diffRanF {M : Type} [LSet.Structure M] (n f r : M) :
    diffRanF.Realize ![n, f, r] ↔ diffRanM n f r := by
  change BoundedFormula.Realize diffRanF ![n, f, r] default ↔ _
  simp only [diffRanF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    realize_mem, pairMem, realize_three, realize_pairMemF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1,
    vcons_0, vcons_1, vcons_2, diffRanM]

private def activeM {M : Type} [LSet.Structure M] (m n f : M) : Prop :=
  (∃ x : M, memM x m ∧ ¬ ∃ y : M, pairMemM f x y) ∧
  (∃ y : M, memM y n ∧ ¬ ∃ x : M, pairMemM f x y)

private def activeF : LSet.Formula (Fin 3) :=
  (∃' (mem (bv 0) (fv 0) ⊓ ∼(∃' pairMem (fv 2) (bv 0) (bv 1)))) ⊓
  (∃' (mem (bv 0) (fv 1) ⊓ ∼(∃' pairMem (fv 2) (bv 1) (bv 0))))

private def active {α : Type*} {k : ℕ} (m n f : α ⊕ Fin k) : LSet.BoundedFormula α k :=
  BoundedFormula.relabel ![m, n, f] activeF

private theorem realize_activeF {M : Type} [LSet.Structure M] (m n f : M) :
    activeF.Realize ![m, n, f] ↔ activeM m n f := by
  change BoundedFormula.Realize activeF ![m, n, f] default ↔ _
  simp only [activeF, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    BoundedFormula.realize_not, realize_mem, pairMem, realize_three, realize_pairMemF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1,
    vcons_0, vcons_1, vcons_2, activeM]

private def isStepM {M : Type} [LSet.Structure M] (m n cm cn f g : M) : Prop :=
  (activeM m n f →
    ∃ d r x y p : M,
      (((((diffDomM m f d ∧ diffRanM n f r) ∧ pairMemM cm d x) ∧
        pairMemM cn r y) ∧ kpairM p x y) ∧
       ∀ z : M, memM z g ↔ memM z f ∨ z = p)) ∧
  (¬ activeM m n f → g = f)

private def isStepF : LSet.Formula (Fin 6) :=
  (active (fv 0) (fv 1) (fv 4) ⟹
    ∃' ∃' ∃' ∃' ∃'
      (((((diffDom (fv 0) (fv 4) (bv 0) ⊓ diffRan (fv 1) (fv 4) (bv 1)) ⊓
          pairMem (fv 2) (bv 0) (bv 2)) ⊓
          pairMem (fv 3) (bv 1) (bv 3)) ⊓
          orderedPair (bv 4) (bv 2) (bv 3)) ⊓
        ∀' (mem (bv 5) (fv 5) ⇔ (mem (bv 5) (fv 4) ⊔ equal (bv 5) (bv 4))))) ⊓
  (∼(active (fv 0) (fv 1) (fv 4)) ⟹ equal (fv 5) (fv 4))

private def isStep {α : Type*} {k : ℕ} (m n cm cn f g : α ⊕ Fin k) :
    LSet.BoundedFormula α k :=
  BoundedFormula.relabel ![m, n, cm, cn, f, g] isStepF

private theorem realize_isStepF {M : Type} [LSet.Structure M] (m n cm cn f g : M) :
    isStepF.Realize ![m, n, cm, cn, f, g] ↔ isStepM m n cm cn f g := by
  change BoundedFormula.Realize isStepF ![m, n, cm, cn, f, g] default ↔ _
  simp only [isStepF, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    active, diffDom, diffRan, pairMem, orderedPair, realize_three,
    realize_activeF, realize_diffDomF, realize_diffRanF,
    realize_pairMemF, realize_orderedPairF, realize_mem, realize_equal,
    bv, fv, Sum.elim_inr, Sum.elim_inl,
    snoc_0, snoc_1, snoc_2, snoc_3, snoc_4, snoc_5,
    vcons_0, vcons_1, vcons_2, vcons_3, vcons_4, vcons_5, isStepM]

private def isTowerM {M : Type} [LSet.Structure M] (m n cm cn C : M) : Prop :=
  ((∃ e : M, (∀ z : M, ¬ memM z e) ∧ memM e C) ∧
   (∀ f g : M, (memM f C ∧ isStepM m n cm cn f g) → memM g C)) ∧
  (∀ S : M, subM S C → ∃ u : M, isUnionM u S ∧ memM u C)

private def isTowerF : LSet.Formula (Fin 5) :=
  ((∃' (isEmpty (bv 0) ⊓ mem (bv 0) (fv 4))) ⊓
   (∀' ∀' ((mem (bv 0) (fv 4) ⊓ isStep (fv 0) (fv 1) (fv 2) (fv 3) (bv 0) (bv 1)) ⟹
     mem (bv 1) (fv 4)))) ⊓
  (∀' (subset (bv 0) (fv 4) ⟹ ∃' (isUnion (bv 1) (bv 0) ⊓ mem (bv 1) (fv 4))))

private def isTower {α : Type*} {k : ℕ} (m n cm cn C : α ⊕ Fin k) :
    LSet.BoundedFormula α k :=
  BoundedFormula.relabel ![m, n, cm, cn, C] isTowerF

private theorem realize_isTowerF {M : Type} [LSet.Structure M] (m n cm cn C : M) :
    isTowerF.Realize ![m, n, cm, cn, C] ↔ isTowerM m n cm cn C := by
  change BoundedFormula.Realize isTowerF ![m, n, cm, cn, C] default ↔ _
  simp only [isTowerF, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp,
    isEmpty, isStep, subset, isUnion, realize_one, realize_two, realize_six,
    realize_isEmptyF, realize_isStepF, realize_subsetF, realize_isUnionF, realize_mem,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1,
    vcons_0, vcons_1, vcons_2, vcons_3, vcons_4, isTowerM]

private def towerSepF : LSet.Formula (Fin 6) :=
  ∀' ((mem (bv 0) (fv 4) ⊓ isTower (fv 0) (fv 1) (fv 2) (fv 3) (bv 0)) ⟹ mem (fv 5) (bv 0))

private def normalSepF : LSet.Formula (Fin 6) :=
  ∀' ((mem (bv 0) (fv 4) ⊓ (subset (bv 0) (fv 5) ⊓ ∼(equal (bv 0) (fv 5)))) ⟹
    ∀' (isStep (fv 0) (fv 1) (fv 2) (fv 3) (bv 0) (bv 1) ⟹ subset (bv 1) (fv 5)))

private def uSepF : LSet.Formula (Fin 3) :=
  subset (fv 2) (fv 0) ⊔ subset (fv 1) (fv 2)

private def isPartialBijM {M : Type} [LSet.Structure M] (m n f : M) : Prop :=
  ((∀ p : M, memM p f → ∃ x y : M, (memM x m ∧ memM y n) ∧ kpairM p x y) ∧
   (∀ x y₁ y₂ : M, (pairMemM f x y₁ ∧ pairMemM f x y₂) → y₁ = y₂)) ∧
  (∀ x₁ x₂ y : M, (pairMemM f x₁ y ∧ pairMemM f x₂ y) → x₁ = x₂)

private def isPartialBijF : LSet.Formula (Fin 3) :=
  ((∀' (mem (bv 0) (fv 2) ⟹ ∃' ∃' ((mem (bv 1) (fv 0) ⊓ mem (bv 2) (fv 1)) ⊓
      orderedPair (bv 0) (bv 1) (bv 2)))) ⊓
   (∀' ∀' ∀' ((pairMem (fv 2) (bv 0) (bv 1) ⊓ pairMem (fv 2) (bv 0) (bv 2)) ⟹
      equal (bv 1) (bv 2)))) ⊓
  (∀' ∀' ∀' ((pairMem (fv 2) (bv 0) (bv 2) ⊓ pairMem (fv 2) (bv 1) (bv 2)) ⟹
      equal (bv 0) (bv 1)))

private theorem realize_isPartialBijF {M : Type} [LSet.Structure M] (m n f : M) :
    isPartialBijF.Realize ![m, n, f] ↔ isPartialBijM m n f := by
  change BoundedFormula.Realize isPartialBijF ![m, n, f] default ↔ _
  simp only [isPartialBijF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    orderedPair, pairMem, realize_three, realize_orderedPairF, realize_pairMemF,
    realize_mem, realize_equal,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1, snoc_2,
    vcons_0, vcons_1, vcons_2, isPartialBijM]

private def nonemptyPowSepF : LSet.Formula (Fin 1) :=
  isNonempty (fv 0)

private def notInDomF : LSet.Formula (Fin 2) :=
  ∼(∃' pairMem (fv 0) (fv 1) (bv 0))

private def notInRanF : LSet.Formula (Fin 2) :=
  ∼(∃' pairMem (fv 0) (bv 0) (fv 1))

private def invSepF : LSet.Formula (Fin 2) :=
  ∃' ∃' (orderedPair (fv 1) (bv 0) (bv 1) ⊓ pairMem (fv 0) (bv 1) (bv 0))

private theorem exists_nonempty_pow {M : Type} [LSet.Structure M] [M ⊨ ZF] (a : M) :
    ∃ A : M, ∀ s : M, memM s A ↔ subM s a ∧ ∃ x : M, memM x s := by
  obtain ⟨pa, hpa⟩ := exists_pow a
  obtain ⟨A, hA⟩ := sep_exists nonemptyPowSepF (default : Fin 0 → M) pa
  refine ⟨A, fun s => ?_⟩
  rw [hA, hpa, Formula.Realize]
  simp only [snoc_0, nonemptyPowSepF, isNonempty, realize_one, realize_isNonemptyF,
    fv, Sum.elim_inl, vcons_0]

private theorem exists_diff_dom {M : Type} [LSet.Structure M] [M ⊨ ZF] (m f : M) :
    ∃ d : M, diffDomM m f d := by
  obtain ⟨d, hd⟩ := sep_exists notInDomF ![f] m
  refine ⟨d, fun x => ?_⟩
  rw [hd, Formula.Realize]
  simp only [snoc_1, notInDomF, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    pairMem, realize_three, realize_pairMemF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0, vcons_1]

private theorem exists_diff_ran {M : Type} [LSet.Structure M] [M ⊨ ZF] (n f : M) :
    ∃ r : M, diffRanM n f r := by
  obtain ⟨r, hr⟩ := sep_exists notInRanF ![f] n
  refine ⟨r, fun y => ?_⟩
  rw [hr, Formula.Realize]
  simp only [snoc_1, notInRanF, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    pairMem, realize_three, realize_pairMemF,
    bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, vcons_0, vcons_1]

private theorem isStep_exists {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {m n Am An cm cn : M}
    (hAm : ∀ s : M, memM s Am ↔ subM s m ∧ ∃ x : M, memM x s)
    (hAn : ∀ s : M, memM s An ↔ subM s n ∧ ∃ y : M, memM y s)
    (hcm : choiceOnM cm Am) (hcn : choiceOnM cn An) (f : M) :
    ∃ g : M, isStepM m n cm cn f g := by
  by_cases ha : activeM m n f
  · obtain ⟨⟨x₀, hx₀m, hx₀⟩, ⟨y₀, hy₀n, hy₀⟩⟩ := ha
    obtain ⟨d, hd⟩ := exists_diff_dom m f
    obtain ⟨r, hr⟩ := exists_diff_ran n f
    have hd_Am : memM d Am := (hAm d).mpr ⟨fun z hz => ((hd z).mp hz).1, ⟨x₀, (hd x₀).mpr ⟨hx₀m, hx₀⟩⟩⟩
    have hr_An : memM r An := (hAn r).mpr ⟨fun z hz => ((hr z).mp hz).1, ⟨y₀, (hr y₀).mpr ⟨hy₀n, hy₀⟩⟩⟩
    obtain ⟨x, hcmx, _⟩ := hcm.2 d hd_Am
    obtain ⟨y, hcny, _⟩ := hcn.2 r hr_An
    obtain ⟨p, hk⟩ := exists_kpair x y
    obtain ⟨g, hg⟩ := exists_insert f p
    exact ⟨g, ⟨fun _ => ⟨d, r, x, y, p, ⟨⟨⟨⟨hd, hr⟩, hcmx⟩, hcny⟩, hk⟩, hg⟩,
      fun hna => absurd ⟨⟨x₀, hx₀m, hx₀⟩, ⟨y₀, hy₀n, hy₀⟩⟩ hna⟩⟩
  · exact ⟨f, ⟨fun h => absurd h ha, fun _ => rfl⟩⟩

private theorem isStep_uniq {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {m n Am An cm cn f g₁ g₂ : M}
    (hAm : ∀ s : M, memM s Am ↔ subM s m ∧ ∃ x : M, memM x s)
    (hAn : ∀ s : M, memM s An ↔ subM s n ∧ ∃ y : M, memM y s)
    (hcm : choiceOnM cm Am) (hcn : choiceOnM cn An)
    (h1 : isStepM m n cm cn f g₁) (h2 : isStepM m n cm cn f g₂) : g₁ = g₂ := by
  by_cases ha : activeM m n f
  · obtain ⟨d₁, r₁, x₁, y₁, p₁, ⟨⟨⟨⟨hd₁, hr₁⟩, hcmx₁⟩, hcny₁⟩, hk₁⟩, hg₁⟩ := h1.1 ha
    obtain ⟨d₂, r₂, x₂, y₂, p₂, ⟨⟨⟨⟨hd₂, hr₂⟩, hcmx₂⟩, hcny₂⟩, hk₂⟩, hg₂⟩ := h2.1 ha
    have hd_eq : d₁ = d₂ := mem_ext fun z => (hd₁ z).trans (hd₂ z).symm
    have hr_eq : r₁ = r₂ := mem_ext fun z => (hr₁ z).trans (hr₂ z).symm
    subst hd_eq; subst hr_eq
    obtain ⟨⟨x₀, hx₀m, hx₀⟩, ⟨y₀, hy₀n, hy₀⟩⟩ := ha
    have hd_Am : memM d₁ Am := (hAm d₁).mpr ⟨fun z hz => ((hd₁ z).mp hz).1, ⟨x₀, (hd₁ x₀).mpr ⟨hx₀m, hx₀⟩⟩⟩
    have hr_An : memM r₁ An := (hAn r₁).mpr ⟨fun z hz => ((hr₁ z).mp hz).1, ⟨y₀, (hr₁ y₀).mpr ⟨hy₀n, hy₀⟩⟩⟩
    obtain ⟨_, _, huniq_m⟩ := hcm.1.2 d₁ hd_Am
    obtain ⟨_, _, huniq_n⟩ := hcn.1.2 r₁ hr_An
    have hx_eq : x₁ = x₂ := (huniq_m x₁ hcmx₁).trans (huniq_m x₂ hcmx₂).symm
    have hy_eq : y₁ = y₂ := (huniq_n y₁ hcny₁).trans (huniq_n y₂ hcny₂).symm
    subst hx_eq; subst hy_eq
    have hp_eq : p₁ = p₂ := kpairM_uniq hk₁ hk₂
    subst hp_eq
    exact mem_ext fun z => (hg₁ z).trans (hg₂ z).symm
  · exact (h1.2 ha).trans (h2.2 ha).symm

private theorem isStep_sub {M : Type} [LSet.Structure M]
    {m n cm cn f g : M} (h : isStepM m n cm cn f g) : subM f g := by
  by_cases ha : activeM m n f
  · obtain ⟨_, _, _, _, _, _, hg⟩ := h.1 ha
    exact fun z hz => (hg z).mpr (Or.inl hz)
  · rw [h.2 ha]
    exact fun _ hz => hz

private theorem choice_mem_of_pair {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {A c s x : M} (hc : choiceOnM c A) (hs : memM s A) (hp : pairMemM c s x) :
    memM x s := by
  obtain ⟨y, hcy, hys⟩ := hc.2 s hs
  obtain ⟨_, _, huniq⟩ := hc.1.2 s hs
  have heq : x = y := (huniq x hp).trans (huniq y hcy).symm
  exact heq ▸ hys

private theorem isStep_sub_prod {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {m n Am An cm cn prod f g : M}
    (hAm : ∀ s : M, memM s Am ↔ subM s m ∧ ∃ x : M, memM x s)
    (hAn : ∀ s : M, memM s An ↔ subM s n ∧ ∃ y : M, memM y s)
    (hcm : choiceOnM cm Am) (hcn : choiceOnM cn An)
    (hprod : ∀ p : M, memM p prod ↔ ∃ x y : M, (memM x m ∧ memM y n) ∧ kpairM p x y)
    (hf : subM f prod) (hstep : isStepM m n cm cn f g) : subM g prod := by
  by_cases ha : activeM m n f
  · obtain ⟨d, r, x, y, p, ⟨⟨⟨⟨hd, hr⟩, hcmx⟩, hcny⟩, hk⟩, hg⟩ := hstep.1 ha
    obtain ⟨⟨x₀, hx₀m, hx₀⟩, ⟨y₀, hy₀n, hy₀⟩⟩ := ha
    have hd_Am : memM d Am := (hAm d).mpr ⟨fun z hz => ((hd z).mp hz).1, ⟨x₀, (hd x₀).mpr ⟨hx₀m, hx₀⟩⟩⟩
    have hr_An : memM r An := (hAn r).mpr ⟨fun z hz => ((hr z).mp hz).1, ⟨y₀, (hr y₀).mpr ⟨hy₀n, hy₀⟩⟩⟩
    have hxm : memM x m := ((hd x).mp (choice_mem_of_pair hcm hd_Am hcmx)).1
    have hyn : memM y n := ((hr y).mp (choice_mem_of_pair hcn hr_An hcny)).1
    intro z hz
    rcases (hg z).mp hz with hzf | rfl
    · exact hf z hzf
    · exact (hprod z).mpr ⟨x, y, ⟨hxm, hyn⟩, hk⟩
  · rw [hstep.2 ha]
    exact hf

private theorem exists_inv_inj {M : Type} [LSet.Structure M] [M ⊨ ZF]
    {m n F : M} (hB : isPartialBijM m n F)
    (htot : ∀ y : M, memM y n → ∃ x : M, pairMemM F x y) :
    ∃ G : M, injM G n m := by
  obtain ⟨prod, hprod⟩ := exists_prod n m
  obtain ⟨G, hG⟩ := sep_exists invSepF ![F] prod
  have hG_iff : ∀ p : M, memM p G ↔ memM p prod ∧ ∃ y x : M, kpairM p y x ∧ pairMemM F x y := by
    intro p
    rw [hG, Formula.Realize]
    simp only [snoc_1, invSepF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      orderedPair, pairMem, realize_three, realize_orderedPairF, realize_pairMemF,
      bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1, vcons_0, vcons_1]
  have hmem_dom : ∀ x y : M, pairMemM F x y → memM x m ∧ memM y n := by
    rintro x y ⟨p, hpF, hk⟩
    obtain ⟨x', y', hxy', hk'⟩ := hB.1.1 p hpF
    obtain ⟨rfl, rfl⟩ := kpairM_inj hk hk'
    exact hxy'
  have hpair_iff : ∀ y x : M, pairMemM G y x ↔ pairMemM F x y := by
    intro y x
    constructor
    · rintro ⟨p, hpG, hk⟩
      obtain ⟨_, y', x', hk', hF⟩ := (hG_iff p).mp hpG
      obtain ⟨rfl, rfl⟩ := kpairM_inj hk hk'
      exact hF
    · intro hF
      obtain ⟨hxm, hyn⟩ := hmem_dom x y hF
      obtain ⟨p, hk⟩ := exists_kpair y x
      exact ⟨p, (hG_iff p).mpr ⟨(hprod p).mpr ⟨y, x, ⟨hyn, hxm⟩, hk⟩, y, x, hk, hF⟩, hk⟩
  refine ⟨G, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · intro p hpG
    obtain ⟨hp_prod, y, x, hk, _⟩ := (hG_iff p).mp hpG
    obtain ⟨y', x', ⟨hy'n, _⟩, hk'⟩ := (hprod p).mp hp_prod
    obtain ⟨rfl, rfl⟩ := kpairM_inj hk hk'
    exact ⟨y, x, hy'n, hk⟩
  · intro y hyn
    obtain ⟨x, hF⟩ := htot y hyn
    refine ⟨x, (hpair_iff y x).mpr hF, ?_⟩
    intro x' hx'
    exact hB.2 x' x y ⟨(hpair_iff y x').mp hx', hF⟩
  · rintro y x ⟨_, hG'⟩
    exact (hmem_dom x y ((hpair_iff y x).mp hG')).1
  · rintro y₁ y₂ x ⟨⟨⟨_, _⟩, h₁⟩, h₂⟩
    exact hB.1.2 x y₁ y₂ ⟨(hpair_iff y₁ x).mp h₁, (hpair_iff y₂ x).mp h₂⟩

private theorem ac_comparable {M : Type} [LSet.Structure M] [M ⊨ ZF]
    (hAC : M ⊨ AC) (m n : M) :
    (∃ f : M, injM f m n) ∨ (∃ f : M, injM f n m) := by
  obtain ⟨Am, hAm⟩ := exists_nonempty_pow m
  obtain ⟨An, hAn⟩ := exists_nonempty_pow n
  obtain ⟨cm, hcm⟩ := ac_exists hAC Am (fun s hs => ((hAm s).mp hs).2)
  obtain ⟨cn, hcn⟩ := ac_exists hAC An (fun s hs => ((hAn s).mp hs).2)
  obtain ⟨prod, hprod⟩ := exists_prod m n
  obtain ⟨pprod, hpprod⟩ := exists_pow prod
  obtain ⟨ppprod, hppprod⟩ := exists_pow pprod
  obtain ⟨W, hW_raw⟩ := sep_exists towerSepF ![m, n, cm, cn, ppprod] pprod
  have hW : ∀ f : M, memM f W ↔
      memM f pprod ∧ ∀ C : M, (memM C ppprod ∧ isTowerM m n cm cn C) → memM f C := by
    intro f
    rw [hW_raw, Formula.Realize]
    simp only [snoc_5, towerSepF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, isTower, realize_five, realize_isTowerF, realize_mem,
      bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0,
      vcons_0, vcons_1, vcons_2, vcons_3, vcons_4, vcons_5]
  have hW_sub : subM W pprod := fun f hf => ((hW f).mp hf).1
  have hW_ind : ∀ D : M, subM D W → isTowerM m n cm cn D → subM W D := by
    intro D hDW hDT f hf
    have hD_pp : memM D ppprod := (hppprod D).mpr fun x hx => hW_sub x (hDW x hx)
    exact ((hW f).mp hf).2 D ⟨hD_pp, hDT⟩
  have hW_tower : isTowerM m n cm cn W := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨e, he⟩ := exists_empty (M := M)
      have he_p : memM e pprod := (hpprod e).mpr fun z hz => absurd hz (he z)
      refine ⟨e, he, (hW e).mpr ⟨he_p, fun C hC => ?_⟩⟩
      obtain ⟨e', he', he'C⟩ := hC.2.1.1
      have heq : e = e' := mem_ext fun z =>
        ⟨fun hz => absurd hz (he z), fun hz => absurd hz (he' z)⟩
      exact heq ▸ he'C
    · rintro f g ⟨hfW, hstep⟩
      have hf_p : subM f prod := (hpprod f).mp (hW_sub f hfW)
      have hg_p : memM g pprod :=
        (hpprod g).mpr (isStep_sub_prod hAm hAn hcm hcn hprod hf_p hstep)
      exact (hW g).mpr ⟨hg_p, fun C hC => hC.2.1.2 f g ⟨((hW f).mp hfW).2 C hC, hstep⟩⟩
    · intro S hSW
      obtain ⟨u, hu⟩ := exists_sUnion S
      have hu_p : memM u pprod := (hpprod u).mpr fun z hz => by
        obtain ⟨f, hfS, hzf⟩ := (hu z).mp hz
        exact (hpprod f).mp (hW_sub f (hSW f hfS)) z hzf
      refine ⟨u, hu, (hW u).mpr ⟨hu_p, fun C hC => ?_⟩⟩
      have hSC : subM S C := fun f hfS => ((hW f).mp (hSW f hfS)).2 C hC
      obtain ⟨u', hu', hu'C⟩ := hC.2.2 S hSC
      have heq : u = u' := mem_ext fun z => (hu z).trans (hu' z).symm
      exact heq ▸ hu'C
  let normalM : M → Prop := fun f =>
    ∀ h : M, (memM h W ∧ (subM h f ∧ h ≠ f)) →
      ∀ g : M, isStepM m n cm cn h g → subM g f
  have hU_sub : ∀ f g₀ : M, memM f W → normalM f → isStepM m n cm cn f g₀ →
      ∀ h : M, memM h W → subM h f ∨ subM g₀ h := by
    intro f g₀ hfW hnf hfg₀
    obtain ⟨U, hU_raw⟩ := sep_exists uSepF ![f, g₀] W
    have hU : ∀ h : M, memM h U ↔ memM h W ∧ (subM h f ∨ subM g₀ h) := by
      intro h
      rw [hU_raw, Formula.Realize]
      simp only [snoc_2, uSepF, BoundedFormula.realize_sup, subset, realize_two,
        realize_subsetF, fv, Sum.elim_inl, vcons_0, vcons_1, vcons_2]
    have hU_tower : isTowerM m n cm cn U := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · obtain ⟨e, he, heW⟩ := hW_tower.1.1
        exact ⟨e, he, (hU e).mpr ⟨heW, Or.inl fun z hz => absurd hz (he z)⟩⟩
      · rintro h h' ⟨hhU, hstep⟩
        obtain ⟨hhW, hcase⟩ := (hU h).mp hhU
        have hh'W : memM h' W := hW_tower.1.2 h h' ⟨hhW, hstep⟩
        refine (hU h').mpr ⟨hh'W, ?_⟩
        rcases hcase with hhf | hg₀h
        · by_cases heq : h = f
          · subst heq
            have hh' : g₀ = h' := isStep_uniq hAm hAn hcm hcn hfg₀ hstep
            rw [← hh']
            exact Or.inr fun _ hz => hz
          · exact Or.inl (hnf h ⟨hhW, ⟨hhf, heq⟩⟩ h' hstep)
        · exact Or.inr fun z hz => isStep_sub hstep z (hg₀h z hz)
      · intro S hSU
        have hSW : subM S W := fun h hh => ((hU h).mp (hSU h hh)).1
        obtain ⟨u, hu, huW⟩ := hW_tower.2 S hSW
        refine ⟨u, hu, (hU u).mpr ⟨huW, ?_⟩⟩
        by_cases hex : ∃ h : M, memM h S ∧ subM g₀ h
        · obtain ⟨h, hhS, hg₀h⟩ := hex
          exact Or.inr fun z hz => (hu z).mpr ⟨h, hhS, hg₀h z hz⟩
        · refine Or.inl fun z hz => ?_
          obtain ⟨h, hhS, hzh⟩ := (hu z).mp hz
          rcases ((hU h).mp (hSU h hhS)).2 with hhf | hg₀h
          · exact hhf z hzh
          · exact absurd ⟨h, hhS, hg₀h⟩ hex
    have hWU : subM W U := hW_ind U (fun h hh => ((hU h).mp hh).1) hU_tower
    exact fun h hhW => ((hU h).mp (hWU h hhW)).2

  obtain ⟨N, hN_raw⟩ := sep_exists normalSepF ![m, n, cm, cn, W] W
  have hN : ∀ f : M, memM f N ↔ memM f W ∧ normalM f := by
    intro f
    rw [hN_raw, Formula.Realize]
    simp only [snoc_5, normalSepF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, BoundedFormula.realize_not,
      subset, isStep, realize_two, realize_six,
      realize_subsetF, realize_isStepF, realize_mem, realize_equal,
      bv, fv, Sum.elim_inr, Sum.elim_inl, snoc_0, snoc_1,
      vcons_0, vcons_1, vcons_2, vcons_3, vcons_4, vcons_5, normalM]
  have hN_tower : isTowerM m n cm cn N := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨e, he, heW⟩ := hW_tower.1.1
      refine ⟨e, he, (hN e).mpr ⟨heW, ?_⟩⟩
      rintro h ⟨_, hhe, hne⟩ _ _
      exact absurd (mem_ext fun z =>
        ⟨fun hz => hhe z hz, fun hz => absurd hz (he z)⟩) hne
    · rintro f g₀ ⟨hfN, hfg₀⟩
      obtain ⟨hfW, hnf⟩ := (hN f).mp hfN
      refine (hN g₀).mpr ⟨hW_tower.1.2 f g₀ ⟨hfW, hfg₀⟩, ?_⟩
      rintro h ⟨hhW, hhg₀, hne⟩ h' hstep
      rcases hU_sub f g₀ hfW hnf hfg₀ h hhW with hhf | hg₀h
      · by_cases heq : h = f
        · subst heq
          have hh' : g₀ = h' := isStep_uniq hAm hAn hcm hcn hfg₀ hstep
          rw [← hh']
          exact fun _ hz => hz
        · exact fun z hz => isStep_sub hfg₀ z (hnf h ⟨hhW, ⟨hhf, heq⟩⟩ h' hstep z hz)
      · exact absurd (mem_ext fun z => ⟨fun hz => hhg₀ z hz, fun hz => hg₀h z hz⟩) hne
    · intro S hSN
      have hSW : subM S W := fun f hf => ((hN f).mp (hSN f hf)).1
      obtain ⟨u, hu, huW⟩ := hW_tower.2 S hSW
      refine ⟨u, hu, (hN u).mpr ⟨huW, ?_⟩⟩
      rintro h ⟨hhW, hhu, hne⟩ h' hstep
      have hex : ∃ z : M, memM z u ∧ ¬ memM z h := by
        apply Classical.byContradiction
        intro hall
        apply hne
        apply mem_ext; intro z
        refine ⟨fun hz => hhu z hz, fun hz => ?_⟩
        apply Classical.byContradiction
        intro hnh
        exact hall ⟨z, hz, hnh⟩
      obtain ⟨z, hzu, hzh⟩ := hex
      obtain ⟨f, hfS, hzf⟩ := (hu z).mp hzu
      obtain ⟨hfW, hnf⟩ := (hN f).mp (hSN f hfS)
      obtain ⟨gf, hfgf⟩ := isStep_exists hAm hAn hcm hcn f
      rcases hU_sub f gf hfW hnf hfgf h hhW with hhf | hgfh
      · have hne_hf : h ≠ f := fun heq => hzh (heq.symm ▸ hzf)
        exact fun w hw => (hu w).mpr ⟨f, hfS, hnf h ⟨hhW, ⟨hhf, hne_hf⟩⟩ h' hstep w hw⟩
      · exact absurd (hgfh z (isStep_sub hfgf z hzf)) hzh
  have hWN : subM W N := hW_ind N (fun f hf => ((hN f).mp hf).1) hN_tower
  have hW_linear : ∀ f h : M, memM f W → memM h W → subM h f ∨ subM f h := by
    intro f h hfW hhW
    obtain ⟨g₀, hfg₀⟩ := isStep_exists hAm hAn hcm hcn f
    rcases hU_sub f g₀ hfW ((hN f).mp (hWN f hfW)).2 hfg₀ h hhW with hhf | hg₀h
    · exact Or.inl hhf
    · exact Or.inr fun z hz => hg₀h z (isStep_sub hfg₀ z hz)
  obtain ⟨B, hB_raw⟩ := sep_exists isPartialBijF ![m, n] W
  have hB : ∀ f : M, memM f B ↔ memM f W ∧ isPartialBijM m n f := by
    intro f
    rw [hB_raw, snoc_2, vcons_0, vcons_1, realize_isPartialBijF]
  have hB_tower : isTowerM m n cm cn B := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨e, he, heW⟩ := hW_tower.1.1
      refine ⟨e, he, (hB e).mpr ⟨heW, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
      · exact fun p hp => absurd hp (he p)
      · rintro _ _ _ ⟨⟨p, hp, _⟩, _⟩; exact absurd hp (he p)
      · rintro _ _ _ ⟨⟨p, hp, _⟩, _⟩; exact absurd hp (he p)
    · rintro f g ⟨hfB, hstep⟩
      obtain ⟨hfW, hfb⟩ := (hB f).mp hfB
      refine (hB g).mpr ⟨hW_tower.1.2 f g ⟨hfW, hstep⟩, ?_⟩
      by_cases ha : activeM m n f
      · obtain ⟨d, r, x, y, p, ⟨⟨⟨⟨hd, hr⟩, hcmx⟩, hcny⟩, hk⟩, hg⟩ := hstep.1 ha
        obtain ⟨⟨x₀, hx₀m, hx₀⟩, ⟨y₀, hy₀n, hy₀⟩⟩ := ha
        have hd_Am : memM d Am :=
          (hAm d).mpr ⟨fun z hz => ((hd z).mp hz).1, ⟨x₀, (hd x₀).mpr ⟨hx₀m, hx₀⟩⟩⟩
        have hr_An : memM r An :=
          (hAn r).mpr ⟨fun z hz => ((hr z).mp hz).1, ⟨y₀, (hr y₀).mpr ⟨hy₀n, hy₀⟩⟩⟩
        obtain ⟨hxm, hx_no⟩ := (hd x).mp (choice_mem_of_pair hcm hd_Am hcmx)
        obtain ⟨hyn, hy_no⟩ := (hr y).mp (choice_mem_of_pair hcn hr_An hcny)
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro q hqg
          rcases (hg q).mp hqg with hqf | rfl
          · exact hfb.1.1 q hqf
          · exact ⟨x, y, ⟨hxm, hyn⟩, hk⟩
        · rintro x' y₁ y₂ ⟨⟨p₁, hp₁g, hk₁⟩, ⟨p₂, hp₂g, hk₂⟩⟩
          rcases (hg p₁).mp hp₁g with hp₁f | rfl
          · rcases (hg p₂).mp hp₂g with hp₂f | rfl
            · exact hfb.1.2 x' y₁ y₂ ⟨⟨p₁, hp₁f, hk₁⟩, ⟨p₂, hp₂f, hk₂⟩⟩
            · obtain ⟨rfl, rfl⟩ := kpairM_inj hk₂ hk
              exact absurd ⟨y₁, p₁, hp₁f, hk₁⟩ hx_no
          · rcases (hg p₂).mp hp₂g with hp₂f | rfl
            · obtain ⟨rfl, rfl⟩ := kpairM_inj hk₁ hk
              exact absurd ⟨y₂, p₂, hp₂f, hk₂⟩ hx_no
            · exact (kpairM_inj hk₁ hk₂).2
        · rintro x₁ x₂ y' ⟨⟨p₁, hp₁g, hk₁⟩, ⟨p₂, hp₂g, hk₂⟩⟩
          rcases (hg p₁).mp hp₁g with hp₁f | rfl
          · rcases (hg p₂).mp hp₂g with hp₂f | rfl
            · exact hfb.2 x₁ x₂ y' ⟨⟨p₁, hp₁f, hk₁⟩, ⟨p₂, hp₂f, hk₂⟩⟩
            · obtain ⟨rfl, rfl⟩ := kpairM_inj hk₂ hk
              exact absurd ⟨x₁, p₁, hp₁f, hk₁⟩ hy_no
          · rcases (hg p₂).mp hp₂g with hp₂f | rfl
            · obtain ⟨rfl, rfl⟩ := kpairM_inj hk₁ hk
              exact absurd ⟨x₂, p₂, hp₂f, hk₂⟩ hy_no
            · exact (kpairM_inj hk₁ hk₂).1
      · rw [hstep.2 ha]
        exact hfb
    · intro S hSB
      have hSW : subM S W := fun f hf => ((hB f).mp (hSB f hf)).1
      obtain ⟨u, hu, huW⟩ := hW_tower.2 S hSW
      refine ⟨u, hu, (hB u).mpr ⟨huW, ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
      · intro p hpu
        obtain ⟨f, hfS, hpf⟩ := (hu p).mp hpu
        exact ((hB f).mp (hSB f hfS)).2.1.1 p hpf
      · rintro x y₁ y₂ ⟨⟨p₁, hp₁u, hk₁⟩, ⟨p₂, hp₂u, hk₂⟩⟩
        obtain ⟨f₁, hf₁S, hp₁⟩ := (hu p₁).mp hp₁u
        obtain ⟨f₂, hf₂S, hp₂⟩ := (hu p₂).mp hp₂u
        obtain ⟨hf₁W, hf₁b⟩ := (hB f₁).mp (hSB f₁ hf₁S)
        obtain ⟨hf₂W, hf₂b⟩ := (hB f₂).mp (hSB f₂ hf₂S)
        rcases hW_linear f₁ f₂ hf₁W hf₂W with h21 | h12
        · exact hf₁b.1.2 x y₁ y₂ ⟨⟨p₁, hp₁, hk₁⟩, ⟨p₂, h21 p₂ hp₂, hk₂⟩⟩
        · exact hf₂b.1.2 x y₁ y₂ ⟨⟨p₁, h12 p₁ hp₁, hk₁⟩, ⟨p₂, hp₂, hk₂⟩⟩
      · rintro x₁ x₂ y ⟨⟨p₁, hp₁u, hk₁⟩, ⟨p₂, hp₂u, hk₂⟩⟩
        obtain ⟨f₁, hf₁S, hp₁⟩ := (hu p₁).mp hp₁u
        obtain ⟨f₂, hf₂S, hp₂⟩ := (hu p₂).mp hp₂u
        obtain ⟨hf₁W, hf₁b⟩ := (hB f₁).mp (hSB f₁ hf₁S)
        obtain ⟨hf₂W, hf₂b⟩ := (hB f₂).mp (hSB f₂ hf₂S)
        rcases hW_linear f₁ f₂ hf₁W hf₂W with h21 | h12
        · exact hf₁b.2 x₁ x₂ y ⟨⟨p₁, hp₁, hk₁⟩, ⟨p₂, h21 p₂ hp₂, hk₂⟩⟩
        · exact hf₂b.2 x₁ x₂ y ⟨⟨p₁, h12 p₁ hp₁, hk₁⟩, ⟨p₂, hp₂, hk₂⟩⟩
  have hWB : subM W B := hW_ind B (fun f hf => ((hB f).mp hf).1) hB_tower
  obtain ⟨F, hF_u, hF_W⟩ := hW_tower.2 W (fun _ h => h)
  have hF_bij : isPartialBijM m n F := ((hB F).mp (hWB F hF_W)).2
  have hnot_act : ¬ activeM m n F := by
    intro ha
    obtain ⟨G, hFG⟩ := isStep_exists hAm hAn hcm hcn F
    have hG_W : memM G W := hW_tower.1.2 F G ⟨hF_W, hFG⟩
    obtain ⟨d, r, x, y, p, ⟨⟨⟨⟨hd, _⟩, hcmx⟩, _⟩, hk⟩, hG⟩ := hFG.1 ha
    obtain ⟨⟨x₀, hx₀m, hx₀⟩, _⟩ := ha
    have hd_Am : memM d Am :=
      (hAm d).mpr ⟨fun z hz => ((hd z).mp hz).1, ⟨x₀, (hd x₀).mpr ⟨hx₀m, hx₀⟩⟩⟩
    have hx_no : ¬ ∃ y' : M, pairMemM F x y' :=
      ((hd x).mp (choice_mem_of_pair hcm hd_Am hcmx)).2
    have hp_G : memM p G := (hG p).mpr (Or.inr rfl)
    have hp_F : memM p F := (hF_u p).mpr ⟨G, hG_W, hp_G⟩
    exact hx_no ⟨y, p, hp_F, hk⟩
  by_cases hdom : ∀ x : M, memM x m → ∃ y : M, pairMemM F x y
  · left
    refine ⟨F, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · intro p hpF
      obtain ⟨x, y, ⟨hxm, _⟩, hk⟩ := hF_bij.1.1 p hpF
      exact ⟨x, y, hxm, hk⟩
    · intro x hxm
      obtain ⟨y, hxy⟩ := hdom x hxm
      exact ⟨y, hxy, fun y' hy' => hF_bij.1.2 x y' y ⟨hy', hxy⟩⟩
    · rintro x y ⟨_, ⟨p, hpF, hk⟩⟩
      obtain ⟨x', y', ⟨_, hy'n⟩, hk'⟩ := hF_bij.1.1 p hpF
      obtain ⟨rfl, rfl⟩ := kpairM_inj hk hk'
      exact hy'n
    · rintro x₁ x₂ y ⟨⟨_, h₁⟩, h₂⟩
      exact hF_bij.2 x₁ x₂ y ⟨h₁, h₂⟩
  · right
    have htot_n : ∀ y : M, memM y n → ∃ x : M, pairMemM F x y := by
      intro y hyn
      apply Classical.byContradiction
      intro hno
      apply hnot_act
      refine ⟨?_, ⟨y, hyn, hno⟩⟩
      apply Classical.byContradiction
      intro hno_x
      exact hdom fun x hxm => Classical.byContradiction fun hno_y => hno_x ⟨x, hxm, hno_y⟩
    exact exists_inv_inj hF_bij htot_n

end OMA.Mo401912H1Proof

theorem OMA.solution : OMA.R_mo_401912_R1.H1 := by
  intro M _ _ _ m n pm pn hcomp hpm hpn hlt
  have hpm' : OMA.Mo401912H1Proof.powM pm m :=
    (OMA.Mo401912H1Proof.realize_isPowerSetF pm m).mp hpm
  have hpn' : OMA.Mo401912H1Proof.powM pn n :=
    (OMA.Mo401912H1Proof.realize_isPowerSetF pn n).mp hpn
  have hlt' : OMA.Mo401912H1Proof.cardLtM pm pn :=
    (OMA.Mo401912H1Proof.realize_cardLtF pm pn).mp hlt
  have hno : ¬ ∃ f : M, OMA.Mo401912H1Proof.injM f n m := by
    rintro ⟨f, hf⟩
    exact hlt'.2 (OMA.Mo401912H1Proof.pow_mono hf hpm' hpn')
  have hyes : ∃ f : M, OMA.Mo401912H1Proof.injM f m n := by
    rcases hcomp with hAC | hmn | hnm
    · rcases OMA.Mo401912H1Proof.ac_comparable hAC m n with hmn | hnm
      · exact hmn
      · exact absurd hnm hno
    · obtain ⟨f, hf⟩ := hmn
      exact ⟨f, (OMA.Mo401912H1Proof.realize_injectionF f m n).mp hf⟩
    · obtain ⟨f, hf⟩ := hnm
      exact absurd ⟨f, (OMA.Mo401912H1Proof.realize_injectionF f n m).mp hf⟩ hno
  exact (OMA.Mo401912H1Proof.realize_cardLtF m n).mpr ⟨hyes, hno⟩
