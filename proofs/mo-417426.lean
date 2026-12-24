import OMAStatements.S_mo_417426

/-!
# Proof of MathOverflow 417426

We construct a single parameter-free first-order `{∈, =}`-interpretation `bisimInterp`
based on set-sized membership bisimulations `SetBisim` and their predicative extension
`ClassEq` / `ClassMem` to all classes, and prove:

1. Over any model `M` of `NBG⁻ - Ext` (with Collection, without Power Set or Choice),
   every set lies in a transitive set (proved without Extensionality via `IsNat`,
   class induction from Foundation, unique predecessors, and exact union chains),
   `SetBisim` is an extensional equivalence relation on sets, `bisimInterp` defines a
   congruence on `M`, and the quotient `bisimInterp.quotStruct M h` models full `NBG⁻`
   (including Extensionality, Collection, and Replacement) with exact syntactic formula
   translation.
2. Over any model `M` of `NBG⁻(Replacement) + GlobalWO - Ext`, `HasGlobalWO` +
   `HasReplacement` implies `HasCollection` (by selecting the `W`-least witness), so the
   same interpretation yields `ModelsNBGMinus` and also lifts `HasGlobalWO` via
   `W`-minimal representatives of bisimulation classes.
-/

namespace OMA_mo_417426_proof

open OMA.S_mo_417426

/-! ## Section 1: Formula and PredFormula combinators -/

private def fNot (φ : Formula) : Formula := .imp φ .falsum
private def fEx (φ : Formula) : Formula := fNot (.all (fNot φ))

private def pNot (φ : PredFormula) : PredFormula := .imp φ .falsum
private def pOr (φ ψ : PredFormula) : PredFormula := .imp (pNot φ) ψ
private def pAnd (φ ψ : PredFormula) : PredFormula := pNot (.imp φ (pNot ψ))
private def pIff (φ ψ : PredFormula) : PredFormula := pAnd (.imp φ ψ) (.imp ψ φ)
private def pExSet (φ : PredFormula) : PredFormula := pNot (.allSet (pNot φ))

private theorem eval_pNot (M : ClassStruct) (ρ : ℕ → M.C) (φ : PredFormula) :
    (pNot φ).eval M ρ ↔ ¬ φ.eval M ρ := Iff.rfl

private theorem eval_pOr (M : ClassStruct) (ρ : ℕ → M.C) (φ ψ : PredFormula) :
    (pOr φ ψ).eval M ρ ↔ φ.eval M ρ ∨ ψ.eval M ρ := by
  change (¬ φ.eval M ρ → ψ.eval M ρ) ↔ _
  tauto

private theorem eval_pAnd (M : ClassStruct) (ρ : ℕ → M.C) (φ ψ : PredFormula) :
    (pAnd φ ψ).eval M ρ ↔ φ.eval M ρ ∧ ψ.eval M ρ := by
  change ¬ (φ.eval M ρ → ¬ ψ.eval M ρ) ↔ _
  tauto

private theorem eval_pIff (M : ClassStruct) (ρ : ℕ → M.C) (φ ψ : PredFormula) :
    (pIff φ ψ).eval M ρ ↔ (φ.eval M ρ ↔ ψ.eval M ρ) := by
  rw [pIff, eval_pAnd]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem eval_pExSet (M : ClassStruct) (ρ : ℕ → M.C) (φ : PredFormula) :
    (pExSet φ).eval M ρ ↔ ∃ a : M.C, M.IsSet a ∧ φ.eval M (consEnv a ρ) := by
  change ¬ (∀ a : M.C, M.IsSet a → ¬ φ.eval M (consEnv a ρ)) ↔ _
  constructor
  · intro h
    by_contra h'
    exact h fun a ha hφ => h' ⟨a, ha, hφ⟩
  · rintro ⟨a, ha, hφ⟩ h
    exact h a ha hφ

private theorem eval_fEx (M : ClassStruct) (ρ : ℕ → M.C) (φ : Formula) :
    (fEx φ).eval M ρ ↔ ∃ a : M.C, φ.eval M (consEnv a ρ) := by
  change ¬ (∀ a : M.C, ¬ φ.eval M (consEnv a ρ)) ↔ _
  constructor
  · intro h
    by_contra h'
    exact h fun a hφ => h' ⟨a, hφ⟩
  · rintro ⟨a, hφ⟩ h
    exact h a hφ

private def liftRen (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f n + 1

private def pRename (f : ℕ → ℕ) : PredFormula → PredFormula
  | .mem x y => .mem (f x) (f y)
  | .eq x y => .eq (f x) (f y)
  | .falsum => .falsum
  | .imp φ ψ => .imp (pRename f φ) (pRename f ψ)
  | .allSet φ => .allSet (pRename (liftRen f) φ)

private theorem consEnv_comp_liftRen {α : Type*} (a : α) (ρ : ℕ → α) (f : ℕ → ℕ) :
    (fun n => consEnv a ρ (liftRen f n)) = consEnv a (fun n => ρ (f n)) := by
  funext n
  cases n <;> rfl

private theorem eval_rename (M : ClassStruct) (f : ℕ → ℕ) (φ : PredFormula) :
    ∀ ρ : ℕ → M.C, (pRename f φ).eval M ρ ↔ φ.eval M (fun n => ρ (f n)) := by
  induction φ generalizing f with
  | mem _ _ => intro _; rfl
  | eq _ _ => intro _; rfl
  | falsum => intro _; rfl
  | imp φ ψ ihφ ihψ =>
      intro ρ
      simp only [pRename, PredFormula.eval, ihφ, ihψ]
  | allSet φ ih =>
      intro ρ
      simp only [pRename, PredFormula.eval]
      constructor <;> intro h a ha
      · rw [← consEnv_comp_liftRen]; exact (ih (liftRen f) (consEnv a ρ)).mp (h a ha)
      · exact (ih (liftRen f) (consEnv a ρ)).mpr (by rw [consEnv_comp_liftRen]; exact h a ha)

private def pClosedAt (k : ℕ) : PredFormula → Prop
  | .mem x y => x < k ∧ y < k
  | .eq x y => x < k ∧ y < k
  | .falsum => True
  | .imp φ ψ => pClosedAt k φ ∧ pClosedAt k ψ
  | .allSet φ => pClosedAt (k + 1) φ

private def pSubst2 (d x y : ℕ) : PredFormula → PredFormula
  | .mem u v => .mem (mapVar2 d x y u) (mapVar2 d x y v)
  | .eq u v => .eq (mapVar2 d x y u) (mapVar2 d x y v)
  | .falsum => .falsum
  | .imp φ ψ => .imp (pSubst2 d x y φ) (pSubst2 d x y ψ)
  | .allSet φ => .allSet (pSubst2 (d + 1) x y φ)

private def pToFormula : PredFormula → Formula
  | .mem x y => .mem x y
  | .eq x y => .eq x y
  | .falsum => .falsum
  | .imp φ ψ => .imp (pToFormula φ) (pToFormula ψ)
  | .allSet φ => .all (.imp (fEx (.mem 1 0)) (pToFormula φ))

private theorem eval_toFormula (M : ClassStruct) (φ : PredFormula) :
    ∀ ρ : ℕ → M.C, (pToFormula φ).eval M ρ ↔ φ.eval M ρ := by
  induction φ with
  | mem _ _ => intro _; rfl
  | eq _ _ => intro _; rfl
  | falsum => intro _; rfl
  | imp φ ψ ihφ ihψ =>
      intro ρ
      simp only [pToFormula, Formula.eval, PredFormula.eval, ihφ, ihψ]
  | allSet φ ih =>
      intro ρ
      simp only [pToFormula, Formula.eval, PredFormula.eval]
      constructor <;> intro h a ha
      · exact (ih (consEnv a ρ)).mp (h a ((eval_fEx M (consEnv a ρ) (.mem 1 0)).mpr ha))
      · exact (ih (consEnv a ρ)).mpr (h a ((eval_fEx M (consEnv a ρ) (.mem 1 0)).mp ha))

private theorem closedAt_toFormula {k : ℕ} {φ : PredFormula} (h : pClosedAt k φ) :
    (pToFormula φ).ClosedAt k := by
  induction φ generalizing k with
  | mem _ _ => exact h
  | eq _ _ => exact h
  | falsum => trivial
  | imp φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | allSet φ ih =>
      refine ⟨⟨⟨⟨by omega, by omega⟩, trivial⟩, trivial⟩, ih h⟩

private def pushList {α : Type*} : List α → (ℕ → α) → (ℕ → α)
  | [], ρ => ρ
  | a :: l, ρ => consEnv a (pushList l ρ)

private theorem pushList_lt {α : Type*} (l : List α) (ρ₁ ρ₂ : ℕ → α) {v : ℕ}
    (hv : v < l.length) : pushList l ρ₁ v = pushList l ρ₂ v := by
  induction l generalizing v with
  | nil => simp at hv
  | cons a l ih =>
      cases v with
      | zero => rfl
      | succ v =>
          simp only [pushList, consEnv]
          exact ih (by simp at hv; omega)

private theorem pushList_add {α : Type*} (l : List α) (ρ : ℕ → α) (k : ℕ) :
    pushList l ρ (k + l.length) = ρ k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.length_cons, pushList]
      have : k + (l.length + 1) = (k + l.length) + 1 := by omega
      rw [this, consEnv, ih]

private theorem mapVar2_pushList {α : Type*} (l : List α) (ρ σ : ℕ → α) (x y v : ℕ)
    (hv : v < l.length + 2) :
    pushList l ρ (mapVar2 l.length x y v) =
      pushList l (consEnv (ρ x) (consEnv (ρ y) σ)) v := by
  unfold mapVar2
  split_ifs with h1 h2 h3
  · exact pushList_lt l ρ _ h1
  · subst h2
    rw [pushList_add]
    have h0 : l.length = 0 + l.length := by omega
    rw [h0, pushList_add, consEnv]
  · subst h3
    rw [pushList_add]
    have h1' : l.length + 1 = 1 + l.length := by omega
    rw [h1', pushList_add, consEnv, consEnv]
  · omega

private theorem formula_eval_subst2_aux (M : ClassStruct) (x y : ℕ) (ρ σ : ℕ → M.C)
    (φ : Formula) :
    ∀ (l : List M.C), φ.ClosedAt (l.length + 2) →
      ((φ.subst2 l.length x y).eval M (pushList l ρ) ↔
        φ.eval M (pushList l (consEnv (ρ x) (consEnv (ρ y) σ)))) := by
  induction φ with
  | mem u v =>
      intro l hc
      simp only [Formula.subst2, Formula.eval,
        mapVar2_pushList l ρ σ x y u hc.1, mapVar2_pushList l ρ σ x y v hc.2]
  | eq u v =>
      intro l hc
      simp only [Formula.subst2, Formula.eval,
        mapVar2_pushList l ρ σ x y u hc.1, mapVar2_pushList l ρ σ x y v hc.2]
  | falsum => intro _ _; rfl
  | imp φ ψ ihφ ihψ =>
      intro l hc
      simp only [Formula.subst2, Formula.eval, ihφ l hc.1, ihψ l hc.2]
  | all φ ih =>
      intro l hc
      simp only [Formula.subst2, Formula.eval]
      constructor <;> intro h a
      · have hca : φ.ClosedAt ((a :: l).length + 2) := by
          simpa [Formula.ClosedAt, List.length_cons, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using hc
        exact (ih (a :: l) hca).mp (h a)
      · have hca : φ.ClosedAt ((a :: l).length + 2) := by
          simpa [Formula.ClosedAt, List.length_cons, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using hc
        exact (ih (a :: l) hca).mpr (h a)

private theorem pred_eval_subst2_aux (M : ClassStruct) (x y : ℕ) (ρ σ : ℕ → M.C)
    (φ : PredFormula) :
    ∀ (l : List M.C), pClosedAt (l.length + 2) φ →
      ((pSubst2 l.length x y φ).eval M (pushList l ρ) ↔
        φ.eval M (pushList l (consEnv (ρ x) (consEnv (ρ y) σ)))) := by
  induction φ with
  | mem u v =>
      intro l hc
      simp only [pSubst2, PredFormula.eval,
        mapVar2_pushList l ρ σ x y u hc.1, mapVar2_pushList l ρ σ x y v hc.2]
  | eq u v =>
      intro l hc
      simp only [pSubst2, PredFormula.eval,
        mapVar2_pushList l ρ σ x y u hc.1, mapVar2_pushList l ρ σ x y v hc.2]
  | falsum => intro _ _; rfl
  | imp φ ψ ihφ ihψ =>
      intro l hc
      simp only [pSubst2, PredFormula.eval, ihφ l hc.1, ihψ l hc.2]
  | allSet φ ih =>
      intro l hc
      simp only [pSubst2, PredFormula.eval]
      constructor <;> intro h a ha
      · have hca : pClosedAt ((a :: l).length + 2) φ := by
          simpa [pClosedAt, List.length_cons, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using hc
        exact (ih (a :: l) hca).mp (h a ha)
      · have hca : pClosedAt ((a :: l).length + 2) φ := by
          simpa [pClosedAt, List.length_cons, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using hc
        exact (ih (a :: l) hca).mpr (h a ha)

private theorem formula_eval_subst2 (M : ClassStruct) {φ : Formula} (hc : φ.ClosedAt 2)
    (x y : ℕ) (ρ : ℕ → M.C) :
    (φ.subst2 0 x y).eval M ρ ↔ φ.eval M (consEnv (ρ x) (consEnv (ρ y) (fun _ => ρ x))) :=
  formula_eval_subst2_aux M x y ρ (fun _ => ρ x) φ [] hc

private theorem pred_eval_subst2 (M : ClassStruct) {φ : PredFormula} (hc : pClosedAt 2 φ)
    (x y : ℕ) (ρ : ℕ → M.C) :
    (pSubst2 0 x y φ).eval M ρ ↔ φ.eval M (consEnv (ρ x) (consEnv (ρ y) (fun _ => ρ x))) :=
  pred_eval_subst2_aux M x y ρ (fun _ => ρ x) φ [] hc

/-! ## Section 2: Concrete predicative formulas for pairs and bisimulation -/

private def isSingP (u a : ℕ) : PredFormula :=
  .allSet (pIff (.mem 0 (u + 1)) (.eq 0 (a + 1)))

private def isUPairP (v a b : ℕ) : PredFormula :=
  .allSet (pIff (.mem 0 (v + 1)) (pOr (.eq 0 (a + 1)) (.eq 0 (b + 1))))

private def isKPairP (p a b : ℕ) : PredFormula :=
  pExSet (pExSet (pAnd (isUPairP (p + 2) 1 0)
    (pAnd (isSingP 1 (a + 2)) (isUPairP 0 (a + 2) (b + 2)))))

private def isBisimP (r : ℕ) : PredFormula :=
  .allSet (.imp (.mem 0 (r + 1))
    (pExSet (pExSet (pAnd (isKPairP 2 1 0)
      (pAnd
        (.allSet (.imp (.mem 0 2)
          (pExSet (pAnd (.mem 0 2) (pExSet (pAnd (.mem 0 (r + 6)) (isKPairP 0 2 1)))))))
        (.allSet (.imp (.mem 0 1)
          (pExSet (pAnd (.mem 0 3) (pExSet (pAnd (.mem 0 (r + 6)) (isKPairP 0 1 2))))))))))))

private def bisimP (x y : ℕ) : PredFormula :=
  pExSet (pAnd (isBisimP 0) (pExSet (pAnd (.mem 0 1) (isKPairP 0 (x + 2) (y + 2)))))

private def eqP : PredFormula :=
  .allSet (pIff
    (pExSet (pAnd (.mem 0 2) (bisimP 1 0)))
    (pExSet (pAnd (.mem 0 3) (bisimP 1 0))))

private def memP : PredFormula :=
  pExSet (pAnd (.mem 0 2) (pSubst2 0 1 0 eqP))

private def bisimInterp : Interpretation :=
  ⟨pToFormula eqP, pToFormula memP⟩

private def IsBisim (M : ClassStruct) (r : M.C) : Prop :=
  M.IsSet r ∧ ∀ p : M.C, M.mem p r →
    ∃ u v : M.C, M.IsKPair p u v ∧
      (∀ u' : M.C, M.mem u' u → ∃ v' q : M.C, M.mem v' v ∧ M.mem q r ∧ M.IsKPair q u' v') ∧
      (∀ v' : M.C, M.mem v' v → ∃ u' q : M.C, M.mem u' u ∧ M.mem q r ∧ M.IsKPair q u' v')

private def SetBisim (M : ClassStruct) (x y : M.C) : Prop :=
  M.IsSet x ∧ M.IsSet y ∧ ∃ r : M.C, IsBisim M r ∧ ∃ p : M.C, M.mem p r ∧ M.IsKPair p x y

private def ClassEq (M : ClassStruct) (X Y : M.C) : Prop :=
  ∀ z : M.C, M.IsSet z →
    ((∃ w : M.C, M.mem w X ∧ SetBisim M z w) ↔ (∃ w : M.C, M.mem w Y ∧ SetBisim M z w))

private def ClassMem (M : ClassStruct) (X Y : M.C) : Prop :=
  ∃ w : M.C, M.IsSet w ∧ M.mem w Y ∧ ClassEq M X w

private theorem closedAt_pNot {k : ℕ} {φ : PredFormula} (h : pClosedAt k φ) :
    pClosedAt k (pNot φ) := ⟨h, trivial⟩

private theorem closedAt_pOr {k : ℕ} {φ ψ : PredFormula} (h1 : pClosedAt k φ)
    (h2 : pClosedAt k ψ) : pClosedAt k (pOr φ ψ) := ⟨closedAt_pNot h1, h2⟩

private theorem closedAt_pAnd {k : ℕ} {φ ψ : PredFormula} (h1 : pClosedAt k φ)
    (h2 : pClosedAt k ψ) : pClosedAt k (pAnd φ ψ) :=
  closedAt_pNot ⟨h1, closedAt_pNot h2⟩

private theorem closedAt_pIff {k : ℕ} {φ ψ : PredFormula} (h1 : pClosedAt k φ)
    (h2 : pClosedAt k ψ) : pClosedAt k (pIff φ ψ) :=
  closedAt_pAnd ⟨h1, h2⟩ ⟨h2, h1⟩

private theorem closedAt_pExSet {k : ℕ} {φ : PredFormula} (h : pClosedAt (k + 1) φ) :
    pClosedAt k (pExSet φ) := closedAt_pNot (closedAt_pNot h)

private theorem closedAt_isSingP {k u a : ℕ} (hu : u < k) (ha : a < k) :
    pClosedAt k (isSingP u a) :=
  closedAt_pIff ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

private theorem closedAt_isUPairP {k v a b : ℕ} (hv : v < k) (ha : a < k) (hb : b < k) :
    pClosedAt k (isUPairP v a b) :=
  closedAt_pIff ⟨by omega, by omega⟩
    (closedAt_pOr ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)

private theorem closedAt_isKPairP {k p a b : ℕ} (hp : p < k) (ha : a < k) (hb : b < k) :
    pClosedAt k (isKPairP p a b) :=
  closedAt_pExSet (closedAt_pExSet (closedAt_pAnd
    (closedAt_isUPairP (by omega) (by omega) (by omega))
    (closedAt_pAnd
      (closedAt_isSingP (by omega) (by omega))
      (closedAt_isUPairP (by omega) (by omega) (by omega)))))

private theorem closedAt_isBisimP {k r : ℕ} (hr : r < k) :
    pClosedAt k (isBisimP r) := by
  refine ⟨⟨by omega, by omega⟩, closedAt_pExSet (closedAt_pExSet (closedAt_pAnd
    (closedAt_isKPairP (by omega) (by omega) (by omega))
    (closedAt_pAnd ?_ ?_)))⟩
  · refine ⟨⟨by omega, by omega⟩, closedAt_pExSet (closedAt_pAnd ⟨by omega, by omega⟩
      (closedAt_pExSet (closedAt_pAnd ⟨by omega, by omega⟩
        (closedAt_isKPairP (by omega) (by omega) (by omega)))))⟩
  · refine ⟨⟨by omega, by omega⟩, closedAt_pExSet (closedAt_pAnd ⟨by omega, by omega⟩
      (closedAt_pExSet (closedAt_pAnd ⟨by omega, by omega⟩
        (closedAt_isKPairP (by omega) (by omega) (by omega)))))⟩

private theorem closedAt_bisimP {k x y : ℕ} (hx : x < k) (hy : y < k) :
    pClosedAt k (bisimP x y) :=
  closedAt_pExSet (closedAt_pAnd (closedAt_isBisimP (by omega))
    (closedAt_pExSet (closedAt_pAnd ⟨by omega, by omega⟩
      (closedAt_isKPairP (by omega) (by omega) (by omega)))))

private theorem closedAt_eqP : pClosedAt 2 eqP :=
  closedAt_pIff
    (closedAt_pExSet (closedAt_pAnd ⟨by omega, by omega⟩ (closedAt_bisimP (by omega) (by omega))))
    (closedAt_pExSet (closedAt_pAnd ⟨by omega, by omega⟩ (closedAt_bisimP (by omega) (by omega))))

private theorem closedAt_subst2_pred {k x y : ℕ} {φ : PredFormula} :
    ∀ {d : ℕ}, x < k → y < k → pClosedAt (d + 2) φ → pClosedAt (d + k) (pSubst2 d x y φ) := by
  induction φ with
  | mem u v =>
      intro d hx hy hc
      rcases hc with ⟨hu, hv⟩
      unfold pSubst2 pClosedAt mapVar2
      constructor <;> (split_ifs <;> omega)
  | eq u v =>
      intro d hx hy hc
      rcases hc with ⟨hu, hv⟩
      unfold pSubst2 pClosedAt mapVar2
      constructor <;> (split_ifs <;> omega)
  | falsum => intro _ _ _ _; trivial
  | imp φ ψ ihφ ihψ =>
      intro d hx hy hc
      exact ⟨ihφ hx hy hc.1, ihψ hx hy hc.2⟩
  | allSet φ ih =>
      intro d hx hy hc
      have h' := ih (d := d + 1) hx hy (by
        simpa [pClosedAt, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc)
      simpa [pSubst2, pClosedAt, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'

private theorem closedAt_memP : pClosedAt 2 memP :=
  closedAt_pExSet (closedAt_pAnd ⟨by omega, by omega⟩
    (by simpa using closedAt_subst2_pred (k := 3) (d := 0) (by omega) (by omega) closedAt_eqP))

private theorem isSet_of_mem {M : ClassStruct} {x Y : M.C} (h : M.mem x Y) : M.IsSet x :=
  ⟨Y, h⟩

private theorem kpair_isSet_left {M : ClassStruct} {p a b : M.C} (h : M.IsKPair p a b) :
    M.IsSet a := by
  rcases h with ⟨_, u, _, _, ⟨_, hu⟩, _⟩
  exact isSet_of_mem ((hu a).mpr rfl)

private theorem kpair_isSet_right {M : ClassStruct} {p a b : M.C} (h : M.IsKPair p a b) :
    M.IsSet b := by
  rcases h with ⟨_, _, v, _, _, ⟨_, hv⟩⟩
  exact isSet_of_mem ((hv b).mpr (Or.inr rfl))

private theorem eval_isSingP (M : ClassStruct) (ρ : ℕ → M.C) (u a : ℕ) (ha : M.IsSet (ρ a)) :
    (isSingP u a).eval M ρ ↔ ∀ z : M.C, M.mem z (ρ u) ↔ z = ρ a := by
  simp only [isSingP, PredFormula.eval, eval_pIff, consEnv]
  constructor
  · intro h z
    constructor
    · intro hz; exact (h z (isSet_of_mem hz)).mp hz
    · rintro rfl; exact (h (ρ a) ha).mpr rfl
  · intro h z _; exact h z

private theorem eval_isUPairP (M : ClassStruct) (ρ : ℕ → M.C) (v a b : ℕ)
    (ha : M.IsSet (ρ a)) (hb : M.IsSet (ρ b)) :
    (isUPairP v a b).eval M ρ ↔ ∀ z : M.C, M.mem z (ρ v) ↔ z = ρ a ∨ z = ρ b := by
  simp only [isUPairP, PredFormula.eval, eval_pIff, eval_pOr, consEnv]
  constructor
  · intro h z
    constructor
    · intro hz; exact (h z (isSet_of_mem hz)).mp hz
    · rintro (rfl | rfl)
      · exact (h (ρ a) ha).mpr (Or.inl rfl)
      · exact (h (ρ b) hb).mpr (Or.inr rfl)
  · intro h z _; exact h z

private theorem eval_isKPairP (M : ClassStruct) (ρ : ℕ → M.C) (p a b : ℕ)
    (hp : M.IsSet (ρ p)) (ha : M.IsSet (ρ a)) (hb : M.IsSet (ρ b)) :
    (isKPairP p a b).eval M ρ ↔ M.IsKPair (ρ p) (ρ a) (ρ b) := by
  simp only [isKPairP, eval_pExSet, eval_pAnd]
  constructor
  · rintro ⟨u, hu, v, hv, hpuv, hua, hvab⟩
    have h1 := (eval_isUPairP M (consEnv v (consEnv u ρ)) (p + 2) 1 0 hu hv).mp hpuv
    have h2 := (eval_isSingP M (consEnv v (consEnv u ρ)) 1 (a + 2) ha).mp hua
    have h3 := (eval_isUPairP M (consEnv v (consEnv u ρ)) 0 (a + 2) (b + 2) ha hb).mp hvab
    exact ⟨hp, u, v, ⟨hp, h1⟩, ⟨hu, h2⟩, ⟨hv, h3⟩⟩
  · rintro ⟨_, u, v, ⟨_, h1⟩, ⟨hu, h2⟩, ⟨hv, h3⟩⟩
    refine ⟨u, hu, v, hv, ?_, ?_, ?_⟩
    · exact (eval_isUPairP M (consEnv v (consEnv u ρ)) (p + 2) 1 0 hu hv).mpr h1
    · exact (eval_isSingP M (consEnv v (consEnv u ρ)) 1 (a + 2) ha).mpr h2
    · exact (eval_isUPairP M (consEnv v (consEnv u ρ)) 0 (a + 2) (b + 2) ha hb).mpr h3

private theorem eval_isBisimP (M : ClassStruct) (ρ : ℕ → M.C) (r : ℕ) (hr : M.IsSet (ρ r)) :
    (isBisimP r).eval M ρ ↔ IsBisim M (ρ r) := by
  simp only [isBisimP, PredFormula.eval, eval_pExSet, eval_pAnd, consEnv]
  constructor
  · intro h
    refine ⟨hr, fun p hp => ?_⟩
    rcases h p (isSet_of_mem hp) hp with ⟨u, hu, v, hv, hkp, hfor, hback⟩
    have hkp' : M.IsKPair p u v :=
      (eval_isKPairP M (consEnv v (consEnv u (consEnv p ρ))) 2 1 0
        (isSet_of_mem hp) hu hv).mp hkp
    refine ⟨u, v, hkp', ?_, ?_⟩
    · intro u' hu'
      rcases hfor u' (isSet_of_mem hu') hu' with ⟨v', hv', hv'v, q, hq, hqr, hqkp⟩
      have hqkp' := (eval_isKPairP M
        (consEnv q (consEnv v' (consEnv u' (consEnv v (consEnv u (consEnv p ρ))))))
        0 2 1 hq (isSet_of_mem hu') hv').mp hqkp
      exact ⟨v', q, hv'v, hqr, hqkp'⟩
    · intro v' hv'
      rcases hback v' (isSet_of_mem hv') hv' with ⟨u', hu', hu'u, q, hq, hqr, hqkp⟩
      have hqkp' := (eval_isKPairP M
        (consEnv q (consEnv u' (consEnv v' (consEnv v (consEnv u (consEnv p ρ))))))
        0 1 2 hq hu' (isSet_of_mem hv')).mp hqkp
      exact ⟨u', q, hu'u, hqr, hqkp'⟩
  · rintro ⟨_, h⟩ p hp hpr
    rcases h p hpr with ⟨u, v, hkp, hfor, hback⟩
    have hu : M.IsSet u := kpair_isSet_left hkp
    have hv : M.IsSet v := kpair_isSet_right hkp
    refine ⟨u, hu, v, hv, ?_, ?_, ?_⟩
    · exact (eval_isKPairP M (consEnv v (consEnv u (consEnv p ρ))) 2 1 0 hp hu hv).mpr hkp
    · intro u' hu' hu'u
      rcases hfor u' hu'u with ⟨v', q, hv'v, hqr, hqkp⟩
      refine ⟨v', isSet_of_mem hv'v, hv'v, q, isSet_of_mem hqr, hqr, ?_⟩
      exact (eval_isKPairP M
        (consEnv q (consEnv v' (consEnv u' (consEnv v (consEnv u (consEnv p ρ))))))
        0 2 1 (isSet_of_mem hqr) hu' (isSet_of_mem hv'v)).mpr hqkp
    · intro v' hv' hv'v
      rcases hback v' hv'v with ⟨u', q, hu'u, hqr, hqkp⟩
      refine ⟨u', isSet_of_mem hu'u, hu'u, q, isSet_of_mem hqr, hqr, ?_⟩
      exact (eval_isKPairP M
        (consEnv q (consEnv u' (consEnv v' (consEnv v (consEnv u (consEnv p ρ))))))
        0 1 2 (isSet_of_mem hqr) (isSet_of_mem hu'u) hv').mpr hqkp

private theorem eval_bisimP (M : ClassStruct) (ρ : ℕ → M.C) (x y : ℕ)
    (hx : M.IsSet (ρ x)) (hy : M.IsSet (ρ y)) :
    (bisimP x y).eval M ρ ↔ SetBisim M (ρ x) (ρ y) := by
  simp only [bisimP, eval_pExSet, eval_pAnd, SetBisim]
  constructor
  · rintro ⟨r, hr, hrb, p, hp, hpr, hkp⟩
    have hrb' := (eval_isBisimP M (consEnv r ρ) 0 hr).mp hrb
    have hkp' := (eval_isKPairP M (consEnv p (consEnv r ρ)) 0 (x + 2) (y + 2) hp hx hy).mp hkp
    exact ⟨hx, hy, r, hrb', p, hpr, hkp'⟩
  · rintro ⟨_, _, r, hrb, p, hpr, hkp⟩
    refine ⟨r, hrb.1, (eval_isBisimP M (consEnv r ρ) 0 hrb.1).mpr hrb, p, isSet_of_mem hpr, hpr, ?_⟩
    exact (eval_isKPairP M (consEnv p (consEnv r ρ)) 0 (x + 2) (y + 2)
      (isSet_of_mem hpr) hx hy).mpr hkp

private theorem eval_eqP (M : ClassStruct) (X Y : M.C) (ρ : ℕ → M.C) :
    eqP.eval M (consEnv X (consEnv Y ρ)) ↔ ClassEq M X Y := by
  simp only [eqP, PredFormula.eval, eval_pIff, eval_pExSet, eval_pAnd, ClassEq]
  constructor <;> intro h z hz
  · have hz' := h z hz
    constructor
    · rintro ⟨w, hwX, hzw⟩
      have : ∃ w, M.IsSet w ∧ M.mem w X ∧ (bisimP 1 0).eval M
          (consEnv w (consEnv z (consEnv X (consEnv Y ρ)))) :=
        ⟨w, isSet_of_mem hwX, hwX,
          (eval_bisimP M _ 1 0 hz (isSet_of_mem hwX)).mpr hzw⟩
      rcases hz'.mp this with ⟨w', hw', hw'Y, hbw⟩
      exact ⟨w', hw'Y, (eval_bisimP M _ 1 0 hz hw').mp hbw⟩
    · rintro ⟨w, hwY, hzw⟩
      have : ∃ w, M.IsSet w ∧ M.mem w Y ∧ (bisimP 1 0).eval M
          (consEnv w (consEnv z (consEnv X (consEnv Y ρ)))) :=
        ⟨w, isSet_of_mem hwY, hwY,
          (eval_bisimP M _ 1 0 hz (isSet_of_mem hwY)).mpr hzw⟩
      rcases hz'.mpr this with ⟨w', hw', hw'X, hbw⟩
      exact ⟨w', hw'X, (eval_bisimP M _ 1 0 hz hw').mp hbw⟩
  · constructor
    · rintro ⟨w, hw, hwX, hbw⟩
      have hzw := (eval_bisimP M _ 1 0 hz hw).mp hbw
      rcases (h z hz).mp ⟨w, hwX, hzw⟩ with ⟨w', hw'Y, hzw'⟩
      exact ⟨w', isSet_of_mem hw'Y, hw'Y,
        (eval_bisimP M _ 1 0 hz (isSet_of_mem hw'Y)).mpr hzw'⟩
    · rintro ⟨w, hw, hwY, hbw⟩
      have hzw := (eval_bisimP M _ 1 0 hz hw).mp hbw
      rcases (h z hz).mpr ⟨w, hwY, hzw⟩ with ⟨w', hw'X, hzw'⟩
      exact ⟨w', isSet_of_mem hw'X, hw'X,
        (eval_bisimP M _ 1 0 hz (isSet_of_mem hw'X)).mpr hzw'⟩

private theorem eval_memP (M : ClassStruct) (X Y : M.C) (ρ : ℕ → M.C) :
    memP.eval M (consEnv X (consEnv Y ρ)) ↔ ClassMem M X Y := by
  simp only [memP, eval_pExSet, eval_pAnd, ClassMem]
  constructor
  · rintro ⟨w, hw, hwY, heq⟩
    have heq' := (pred_eval_subst2 M closedAt_eqP 1 0
      (consEnv w (consEnv X (consEnv Y ρ)))).mp heq
    exact ⟨w, hw, hwY, (eval_eqP M X w _).mp heq'⟩
  · rintro ⟨w, hw, hwY, heq⟩
    refine ⟨w, hw, hwY, ?_⟩
    exact (pred_eval_subst2 M closedAt_eqP 1 0
      (consEnv w (consEnv X (consEnv Y ρ)))).mpr ((eval_eqP M X w _).mpr heq)

private theorem bisimInterp_eqRel (M : ClassStruct) (X Y : M.C) :
    bisimInterp.eqRel M X Y ↔ ClassEq M X Y := by
  simp only [Interpretation.eqRel, bisimInterp, eval_toFormula, eval_eqP]

private theorem bisimInterp_memRel (M : ClassStruct) (X Y : M.C) :
    bisimInterp.memRel M X Y ↔ ClassMem M X Y := by
  simp only [Interpretation.memRel, bisimInterp, eval_toFormula, eval_memP]

/-! ## Section 3: Pairs, natural numbers, induction, and transitive sets without Extensionality -/

private theorem kpair_unique {M : ClassStruct} {p a b a' b' : M.C}
    (h1 : M.IsKPair p a b) (h2 : M.IsKPair p a' b') : a = a' ∧ b = b' := by
  rcases h1 with ⟨_, u, v, ⟨_, hp⟩, ⟨_, hu⟩, ⟨_, hv⟩⟩
  rcases h2 with ⟨_, u', v', ⟨_, hp'⟩, ⟨_, hu'⟩, ⟨_, hv'⟩⟩
  have hu_mem : u = u' ∨ u = v' := (hp' u).mp ((hp u).mpr (Or.inl rfl))
  have hv_mem : v = u' ∨ v = v' := (hp' v).mp ((hp v).mpr (Or.inr rfl))
  have hv'_mem : v' = u ∨ v' = v := (hp v').mp ((hp' v').mpr (Or.inr rfl))
  rcases hu_mem with rfl | rfl
  · have ha : a = a' := (hu' a).mp ((hu a).mpr rfl)
    subst ha
    rcases hv_mem with rfl | rfl
    · have hb : b = a := (hu' b).mp ((hv b).mpr (Or.inr rfl))
      have hb' : b' = a := by
        rcases hv'_mem with h | h
        · exact (hu' b').mp (h ▸ (hv' b').mpr (Or.inr rfl))
        · exact (hu' b').mp (h ▸ (hv' b').mpr (Or.inr rfl))
      exact ⟨rfl, hb.trans hb'.symm⟩
    · have hb : b = a ∨ b = b' := (hv' b).mp ((hv b).mpr (Or.inr rfl))
      have hb' : b' = a ∨ b' = b := (hv b').mp ((hv' b').mpr (Or.inr rfl))
      rcases hb with hba | rfl
      · rcases hb' with hb'a | hbb'
        · exact ⟨rfl, hba.trans hb'a.symm⟩
        · exact ⟨rfl, hbb'.symm⟩
      · exact ⟨rfl, rfl⟩
  · have ha' : a' = a := (hu a').mp ((hv' a').mpr (Or.inl rfl))
    have hb' : b' = a := (hu b').mp ((hv' b').mpr (Or.inr rfl))
    rcases hv_mem with rfl | rfl
    · have hb : b = a' := (hu' b).mp ((hv b).mpr (Or.inr rfl))
      exact ⟨ha'.symm, hb.trans (ha'.trans hb'.symm)⟩
    · have hb : b = a := (hu b).mp ((hv b).mpr (Or.inr rfl))
      exact ⟨ha'.symm, hb.trans hb'.symm⟩

private theorem exists_kpair {M : ClassStruct} (hPair : HasPairing M) {a b : M.C}
    (ha : M.IsSet a) (hb : M.IsSet b) : ∃ p : M.C, M.IsKPair p a b := by
  rcases hPair a a ha ha with ⟨u, hu, hu_mem⟩
  rcases hPair a b ha hb with ⟨v, hv, hv_mem⟩
  rcases hPair u v hu hv with ⟨p, hp, hp_mem⟩
  exact ⟨p, hp, u, v, ⟨hp, hp_mem⟩, ⟨hu, fun z => by simpa using hu_mem z⟩, ⟨hv, hv_mem⟩⟩

private theorem exists_binUnion {M : ClassStruct} (hPair : HasPairing M) (hUnion : HasUnion M)
    {a b : M.C} (ha : M.IsSet a) (hb : M.IsSet b) :
    ∃ c : M.C, M.IsSet c ∧ ∀ z : M.C, M.mem z c ↔ M.mem z a ∨ M.mem z b := by
  rcases hPair a b ha hb with ⟨p, hp, hp_mem⟩
  rcases hUnion p hp with ⟨c, hc, hc_mem⟩
  refine ⟨c, hc, fun z => ?_⟩
  rw [hc_mem z]
  constructor
  · rintro ⟨y, hy, hzy⟩
    rcases (hp_mem y).mp hy with rfl | rfl
    · exact Or.inl hzy
    · exact Or.inr hzy
  · rintro (hza | hzb)
    · exact ⟨a, (hp_mem a).mpr (Or.inl rfl), hza⟩
    · exact ⟨b, (hp_mem b).mpr (Or.inr rfl), hzb⟩

private theorem exists_pairCover {M : ClassStruct} (hM : ModelsNBGMinusNoExt M) {A B : M.C}
    (hA : M.IsSet A) (hB : M.IsSet B) :
    ∃ W : M.C, M.IsSet W ∧
      (∀ p : M.C, M.mem p W → ∃ a b : M.C, M.mem a A ∧ M.mem b B ∧ M.IsKPair p a b) ∧
      (∀ a b : M.C, M.mem a A → M.mem b B → ∃ p : M.C, M.mem p W ∧ M.IsKPair p a b) := by
  rcases hM with ⟨hPair, hUnion, _, _, hComp, hSep, hColl⟩
  have hrow : ∀ a : M.C, M.mem a A →
      ∃ P : M.C, M.IsSet P ∧ ∀ b : M.C, M.mem b B → ∃ p : M.C, M.mem p P ∧ M.IsKPair p a b := by
    intro a ha
    have h1 : ∀ b : M.C, M.mem b B →
        ∃ p : M.C, M.IsSet p ∧ (isKPairP 0 2 1).eval M (consEnv p (consEnv b (fun _ => a))) := by
      intro b hb
      rcases exists_kpair hPair (isSet_of_mem ha) (isSet_of_mem hb) with ⟨p, hp⟩
      exact ⟨p, hp.1,
        (eval_isKPairP M (consEnv p (consEnv b (fun _ => a))) 0 2 1
          hp.1 (isSet_of_mem ha) (isSet_of_mem hb)).mpr hp⟩
    rcases hColl (isKPairP 0 2 1) (fun _ => a) B hB h1 with ⟨P, hP, hPb⟩
    refine ⟨P, hP, fun b hb => ?_⟩
    rcases hPb b hb with ⟨p, hpP, hkp⟩
    exact ⟨p, hpP, (eval_isKPairP M (consEnv p (consEnv b (fun _ => a))) 0 2 1
      (isSet_of_mem hpP) (isSet_of_mem ha) (isSet_of_mem hb)).mp hkp⟩
  let φ₂ : PredFormula :=
    .allSet (.imp (.mem 0 3) (pExSet (pAnd (.mem 0 2) (isKPairP 0 3 1))))
  have h2 : ∀ a : M.C, M.mem a A →
      ∃ P : M.C, M.IsSet P ∧ φ₂.eval M (consEnv P (consEnv a (fun _ => B))) := by
    intro a ha
    rcases hrow a ha with ⟨P, hP, hPb⟩
    refine ⟨P, hP, fun b hb hbB => ?_⟩
    rcases hPb b hbB with ⟨p, hpP, hkp⟩
    refine (eval_pExSet M _ _).mpr ⟨p, isSet_of_mem hpP, (eval_pAnd M _ _ _).mpr ⟨hpP, ?_⟩⟩
    exact (eval_isKPairP M _ 0 3 1 (isSet_of_mem hpP) (isSet_of_mem ha) hb).mpr hkp
  rcases hColl φ₂ (fun _ => B) A hA h2 with ⟨Q, hQ, hQa⟩
  rcases hUnion Q hQ with ⟨U, hU, hU_mem⟩
  let φ₃ : PredFormula :=
    pExSet (pAnd (.mem 0 2) (pExSet (pAnd (.mem 0 4) (isKPairP 2 1 0))))
  rcases hComp φ₃ (consEnv A (fun _ => B)) with ⟨C, hC⟩
  rcases hSep U C hU with ⟨W, hW, hW_mem⟩
  refine ⟨W, hW, ?_, ?_⟩
  · intro p hpW
    have hpC : M.mem p C := ((hW_mem p).mp hpW).2
    have hφ := ((hC p).mp hpC).2
    simp only [φ₃, eval_pExSet, eval_pAnd] at hφ
    rcases hφ with ⟨a, ha, haA, b, hb, hbB, hkp⟩
    exact ⟨a, b, haA, hbB,
      (eval_isKPairP M _ 2 1 0 (isSet_of_mem hpW) ha hb).mp hkp⟩
  · intro a b haA hbB
    rcases hQa a haA with ⟨P, hPQ, hPφ⟩
    have hPb := (eval_pExSet M _ _).mp (hPφ b (isSet_of_mem hbB) hbB)
    rcases hPb with ⟨p, hp, hpair⟩
    rcases (eval_pAnd M _ _ _).mp hpair with ⟨hpP, hkp⟩
    have hkp' : M.IsKPair p a b :=
      (eval_isKPairP M _ 0 3 1 hp (isSet_of_mem haA) (isSet_of_mem hbB)).mp hkp
    have hpU : M.mem p U := (hU_mem p).mpr ⟨P, hPQ, hpP⟩
    have hpC : M.mem p C := by
      refine (hC p).mpr ⟨hp, ?_⟩
      simp only [φ₃, eval_pExSet, eval_pAnd]
      exact ⟨a, isSet_of_mem haA, haA, b, isSet_of_mem hbB, hbB,
        (eval_isKPairP M _ 2 1 0 hp (isSet_of_mem haA) (isSet_of_mem hbB)).mpr hkp'⟩
    exact ⟨p, (hW_mem p).mpr ⟨hpU, hpC⟩, hkp'⟩

private def IsTrans (M : ClassStruct) (t : M.C) : Prop :=
  ∀ u v : M.C, M.mem u t → M.mem v u → M.mem v t

private def IsNat (M : ClassStruct) (n : M.C) : Prop :=
  M.IsSet n ∧ ∀ k : M.C, (M.mem k n ∨ k = n) →
    IsTrans M k ∧ (M.IsZero k ∨ ∃ m : M.C, M.mem m k ∧ M.IsSucc k m)

private theorem isNat_zero {M : ClassStruct} {e : M.C} (he : M.IsZero e) : IsNat M e := by
  refine ⟨he.1, fun k hk => ?_⟩
  rcases hk with hke | rfl
  · exact False.elim (he.2 k hke)
  · exact ⟨fun u _ hu => False.elim (he.2 u hu), Or.inl he⟩

private theorem isNat_succ {M : ClassStruct} {n n' : M.C} (hn : IsNat M n) (hs : M.IsSucc n' n) :
    IsNat M n' := by
  refine ⟨hs.1, fun k hk => ?_⟩
  rcases hk with hkn' | rfl
  · exact hn.2 k ((hs.2 k).mp hkn')
  · refine ⟨fun u v hu hv => ?_, Or.inr ⟨n, (hs.2 n).mpr (Or.inr rfl), hs⟩⟩
    rcases (hs.2 u).mp hu with hun | rfl
    · exact (hs.2 v).mpr (Or.inl ((hn.2 n (Or.inr rfl)).1 u v hun hv))
    · exact (hs.2 v).mpr (Or.inl hv)

private theorem isNat_of_mem {M : ClassStruct} {n m : M.C} (hn : IsNat M n) (hm : M.mem m n) :
    IsNat M m := by
  refine ⟨isSet_of_mem hm, fun k hk => ?_⟩
  rcases hk with hkm | rfl
  · exact hn.2 k (Or.inl ((hn.2 n (Or.inr rfl)).1 m k hm hkm))
  · exact hn.2 k (Or.inl hm)

private theorem not_mem_self {M : ClassStruct} (hPair : HasPairing M) (hFound : HasFoundation M)
    {x : M.C} (hx : M.IsSet x) : ¬ M.mem x x := by
  intro hxx
  rcases hPair x x hx hx with ⟨s, _, hs⟩
  rcases hFound s ⟨x, (hs x).mpr (Or.inl rfl)⟩ with ⟨z, hzs, hmin⟩
  rcases (hs z).mp hzs with hzx | hzx <;>
    (rw [hzx] at hmin; exact hmin x hxx ((hs x).mpr (Or.inl rfl)))

private theorem not_mem_cycle2 {M : ClassStruct} (hPair : HasPairing M) (hFound : HasFoundation M)
    {x y : M.C} (hxy : M.mem x y) (hyx : M.mem y x) : False := by
  rcases hPair x y (isSet_of_mem hxy) (isSet_of_mem hyx) with ⟨p, _, hp⟩
  rcases hFound p ⟨x, (hp x).mpr (Or.inl rfl)⟩ with ⟨z, hzp, hmin⟩
  rcases (hp z).mp hzp with rfl | rfl
  · exact hmin y hyx ((hp y).mpr (Or.inr rfl))
  · exact hmin x hxy ((hp x).mpr (Or.inl rfl))

private theorem succ_pred_unique {M : ClassStruct} (hPair : HasPairing M)
    (hFound : HasFoundation M) {n' n k : M.C}
    (h1 : M.IsSucc n' n) (h2 : M.IsSucc n' k) : k = n := by
  have hkn : M.mem k n ∨ k = n := (h1.2 k).mp ((h2.2 k).mpr (Or.inr rfl))
  have hnk : M.mem n k ∨ n = k := (h2.2 n).mp ((h1.2 n).mpr (Or.inr rfl))
  rcases hkn with hkn | rfl
  · rcases hnk with hnk | hnk
    · exact False.elim (not_mem_cycle2 hPair hFound hkn hnk)
    · exact hnk.symm
  · rfl

private def isZeroP (e : ℕ) : PredFormula :=
  .allSet (pNot (.mem 0 (e + 1)))

private def isSuccP (y x : ℕ) : PredFormula :=
  .allSet (pIff (.mem 0 (y + 1)) (pOr (.mem 0 (x + 1)) (.eq 0 (x + 1))))

private def isTransP (t : ℕ) : PredFormula :=
  .allSet (.imp (.mem 0 (t + 1)) (.allSet (.imp (.mem 0 1) (.mem 0 (t + 2)))))

private def isNatP (n : ℕ) : PredFormula :=
  .allSet (.imp (pOr (.mem 0 (n + 1)) (.eq 0 (n + 1)))
    (pAnd (isTransP 0) (pOr (isZeroP 0) (pExSet (pAnd (.mem 0 1) (isSuccP 1 0))))))

private theorem eval_isZeroP (M : ClassStruct) (ρ : ℕ → M.C) (e : ℕ) (he : M.IsSet (ρ e)) :
    (isZeroP e).eval M ρ ↔ M.IsZero (ρ e) := by
  simp only [isZeroP, PredFormula.eval, eval_pNot, consEnv, ClassStruct.IsZero]
  exact ⟨fun h => ⟨he, fun z hz => h z (isSet_of_mem hz) hz⟩, fun h z _ => h.2 z⟩

private theorem eval_isSuccP (M : ClassStruct) (ρ : ℕ → M.C) (y x : ℕ)
    (hy : M.IsSet (ρ y)) (hx : M.IsSet (ρ x)) :
    (isSuccP y x).eval M ρ ↔ M.IsSucc (ρ y) (ρ x) := by
  simp only [isSuccP, PredFormula.eval, eval_pIff, eval_pOr, consEnv, ClassStruct.IsSucc]
  constructor
  · intro h
    refine ⟨hy, fun z => ?_⟩
    constructor
    · intro hz; exact (h z (isSet_of_mem hz)).mp hz
    · rintro (hz | rfl)
      · exact (h z (isSet_of_mem hz)).mpr (Or.inl hz)
      · exact (h (ρ x) hx).mpr (Or.inr rfl)
  · rintro ⟨_, h⟩ z _; exact h z

private theorem eval_isTransP (M : ClassStruct) (ρ : ℕ → M.C) (t : ℕ) :
    (isTransP t).eval M ρ ↔ IsTrans M (ρ t) := by
  simp only [isTransP, PredFormula.eval, consEnv, IsTrans]
  exact ⟨fun h u v hu hv => h u (isSet_of_mem hu) hu v (isSet_of_mem hv) hv,
    fun h u _ hu v _ hv => h u v hu hv⟩

private theorem eval_isNatP (M : ClassStruct) (ρ : ℕ → M.C) (n : ℕ) (hn : M.IsSet (ρ n)) :
    (isNatP n).eval M ρ ↔ IsNat M (ρ n) := by
  simp only [isNatP, PredFormula.eval, eval_pOr, eval_pAnd, eval_pExSet, consEnv, IsNat]
  constructor
  · intro h
    refine ⟨hn, fun k hk => ?_⟩
    have hks : M.IsSet k := by rcases hk with hkn | rfl; exact isSet_of_mem hkn; exact hn
    rcases h k hks hk with ⟨htr, hz | ⟨m, hm, hmk, hsucc⟩⟩
    · exact ⟨(eval_isTransP M (consEnv k ρ) 0).mp htr,
        Or.inl ((eval_isZeroP M (consEnv k ρ) 0 hks).mp hz)⟩
    · exact ⟨(eval_isTransP M (consEnv k ρ) 0).mp htr,
        Or.inr ⟨m, hmk, (eval_isSuccP M (consEnv m (consEnv k ρ)) 1 0 hks hm).mp hsucc⟩⟩
  · rintro ⟨_, h⟩ k hks hk
    rcases h k hk with ⟨htr, hz | ⟨m, hmk, hsucc⟩⟩
    · exact ⟨(eval_isTransP M (consEnv k ρ) 0).mpr htr,
        Or.inl ((eval_isZeroP M (consEnv k ρ) 0 hks).mpr hz)⟩
    · exact ⟨(eval_isTransP M (consEnv k ρ) 0).mpr htr,
        Or.inr ⟨m, isSet_of_mem hmk, hmk,
          (eval_isSuccP M (consEnv m (consEnv k ρ)) 1 0 hks (isSet_of_mem hmk)).mpr hsucc⟩⟩

private theorem nat_induction {M : ClassStruct} (hFound : HasFoundation M)
    (hComp : HasPredComp M) (C : M.C)
    (hbase : ∀ e : M.C, M.IsZero e → M.mem e C)
    (hstep : ∀ n n' : M.C, IsNat M n → M.mem n C → M.IsSucc n' n → M.mem n' C) :
    ∀ n : M.C, IsNat M n → M.mem n C := by
  intro n hn
  by_contra hnC
  rcases hComp (pAnd (isNatP 0) (pNot (.mem 0 1))) (fun _ => C) with ⟨D, hD⟩
  have hnD : M.mem n D := (hD n).mpr ⟨hn.1, (eval_pAnd M _ _ _).mpr
    ⟨(eval_isNatP M _ 0 hn.1).mpr hn, hnC⟩⟩
  rcases hFound D ⟨n, hnD⟩ with ⟨n₀, hn₀D, hmin⟩
  have h1 := (hD n₀).mp hn₀D
  rcases (eval_pAnd M _ _ _).mp h1.2 with ⟨hn₀nat', hn₀C⟩
  have hn₀nat : IsNat M n₀ := (eval_isNatP M _ 0 h1.1).mp hn₀nat'
  rcases (hn₀nat.2 n₀ (Or.inr rfl)).2 with hz | ⟨m, hmn₀, hsucc⟩
  · exact hn₀C (hbase n₀ hz)
  · have hm_nat : IsNat M m := isNat_of_mem hn₀nat hmn₀
    have hmC : M.mem m C := by
      by_contra hmnotC
      exact hmin m hmn₀ ((hD m).mpr ⟨hm_nat.1, (eval_pAnd M _ _ _).mpr
        ⟨(eval_isNatP M _ 0 hm_nat.1).mpr hm_nat, hmnotC⟩⟩)
    exact hn₀C (hstep m n₀ hm_nat hmC hsucc)

private def isUnionOfP (v u : ℕ) : PredFormula :=
  .allSet (pIff (.mem 0 (v + 1)) (pExSet (pAnd (.mem 0 (u + 2)) (.mem 1 0))))

private theorem eval_isUnionOfP (M : ClassStruct) (ρ : ℕ → M.C) (v u : ℕ) :
    (isUnionOfP v u).eval M ρ ↔
      ∀ z : M.C, M.mem z (ρ v) ↔ ∃ y : M.C, M.mem y (ρ u) ∧ M.mem z y := by
  simp only [isUnionOfP, PredFormula.eval, eval_pIff, eval_pExSet, eval_pAnd, consEnv]
  constructor
  · intro h z
    constructor
    · intro hz
      rcases (h z (isSet_of_mem hz)).mp hz with ⟨y, _, hyu, hzy⟩
      exact ⟨y, hyu, hzy⟩
    · rintro ⟨y, hyu, hzy⟩
      exact (h z (isSet_of_mem hzy)).mpr ⟨y, isSet_of_mem hyu, hyu, hzy⟩
  · intro h z _
    rw [h z]
    exact ⟨fun ⟨y, hyu, hzy⟩ => ⟨y, isSet_of_mem hyu, hyu, hzy⟩,
      fun ⟨y, _, hyu, hzy⟩ => ⟨y, hyu, hzy⟩⟩

private def IsExactChain (M : ClassStruct) (f n x : M.C) : Prop :=
  M.IsSet f ∧
  (∀ p : M.C, M.mem p f → ∃ k u : M.C, M.IsKPair p k u ∧ (M.mem k n ∨ k = n)) ∧
  (∀ k : M.C, (M.mem k n ∨ k = n) → ∃ u p : M.C, M.mem p f ∧ M.IsKPair p k u) ∧
  (∀ e u p : M.C, M.IsZero e → M.mem p f → M.IsKPair p e u →
    ∀ z : M.C, M.mem z u ↔ z = x) ∧
  (∀ k k' v p' : M.C, M.IsSucc k' k → (M.mem k' n ∨ k' = n) → M.mem p' f → M.IsKPair p' k' v →
    ∃ u p : M.C, M.mem p f ∧ M.IsKPair p k u ∧
      ∀ z : M.C, M.mem z v ↔ ∃ y : M.C, M.mem y u ∧ M.mem z y)

private def isExactChainP (f n x : ℕ) : PredFormula :=
  pAnd
    (.allSet (.imp (.mem 0 (f + 1))
      (pExSet (pExSet (pAnd (isKPairP 2 1 0) (pOr (.mem 1 (n + 3)) (.eq 1 (n + 3))))))))
  (pAnd
    (.allSet (.imp (pOr (.mem 0 (n + 1)) (.eq 0 (n + 1)))
      (pExSet (pExSet (pAnd (.mem 0 (f + 3)) (isKPairP 0 2 1))))))
  (pAnd
    (.allSet (.allSet (.allSet
      (.imp (isZeroP 2) (.imp (.mem 0 (f + 3)) (.imp (isKPairP 0 2 1) (isSingP 1 (x + 3))))))))
    (.allSet (.allSet (.allSet (.allSet
      (.imp (isSuccP 2 3) (.imp (pOr (.mem 2 (n + 4)) (.eq 2 (n + 4)))
        (.imp (.mem 0 (f + 4)) (.imp (isKPairP 0 2 1)
          (pExSet (pExSet (pAnd (.mem 0 (f + 6))
            (pAnd (isKPairP 0 5 1) (isUnionOfP 3 1)))))))))))))))

private theorem eval_isExactChainP (M : ClassStruct) (ρ : ℕ → M.C) (f n x : ℕ)
    (hf : M.IsSet (ρ f)) (hn : M.IsSet (ρ n)) (hx : M.IsSet (ρ x)) :
    (isExactChainP f n x).eval M ρ ↔ IsExactChain M (ρ f) (ρ n) (ρ x) := by
  simp only [isExactChainP, eval_pAnd, PredFormula.eval, eval_pExSet, eval_pOr, consEnv,
    IsExactChain]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨hf, ?_, ?_, ?_, ?_⟩
    · intro p hpf
      rcases h1 p (isSet_of_mem hpf) hpf with ⟨k, hk, u, hu, hkp, hkn⟩
      exact ⟨k, u, (eval_isKPairP M _ 2 1 0 (isSet_of_mem hpf) hk hu).mp hkp, hkn⟩
    · intro k hkn
      have hk : M.IsSet k := by rcases hkn with h | rfl; exact isSet_of_mem h; exact hn
      rcases h2 k hk hkn with ⟨u, hu, p, hp, hpf, hkp⟩
      exact ⟨u, p, hpf, (eval_isKPairP M _ 0 2 1 hp hk hu).mp hkp⟩
    · intro e u p he hpf hkp
      have hu : M.IsSet u := kpair_isSet_right hkp
      have hp : M.IsSet p := isSet_of_mem hpf
      have hsing := h3 e he.1 u hu p hp
        ((eval_isZeroP M _ 2 he.1).mpr he) hpf
        ((eval_isKPairP M _ 0 2 1 hp he.1 hu).mpr hkp)
      exact (eval_isSingP M _ 1 (x + 3) hx).mp hsing
    · intro k k' v p' hsucc hk'n hp'f hkp'
      have hk : M.IsSet k := isSet_of_mem ((hsucc.2 k).mpr (Or.inr rfl))
      have hk' : M.IsSet k' := hsucc.1
      have hv : M.IsSet v := kpair_isSet_right hkp'
      have hp' : M.IsSet p' := isSet_of_mem hp'f
      rcases h4 k hk k' hk' v hv p' hp'
        ((eval_isSuccP M _ 2 3 hk' hk).mpr hsucc) hk'n hp'f
        ((eval_isKPairP M _ 0 2 1 hp' hk' hv).mpr hkp') with ⟨u, hu, p, hp, hpf, hkp, hun⟩
      exact ⟨u, p, hpf, (eval_isKPairP M _ 0 5 1 hp hk hu).mp hkp,
        (eval_isUnionOfP M _ 3 1).mp hun⟩
  · rintro ⟨_, h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp hpf
      rcases h1 p hpf with ⟨k, u, hkp, hkn⟩
      exact ⟨k, kpair_isSet_left hkp, u, kpair_isSet_right hkp,
        (eval_isKPairP M _ 2 1 0 hp (kpair_isSet_left hkp) (kpair_isSet_right hkp)).mpr hkp, hkn⟩
    · intro k hk hkn
      rcases h2 k hkn with ⟨u, p, hpf, hkp⟩
      exact ⟨u, kpair_isSet_right hkp, p, isSet_of_mem hpf, hpf,
        (eval_isKPairP M _ 0 2 1 (isSet_of_mem hpf) hk (kpair_isSet_right hkp)).mpr hkp⟩
    · intro e he u hu p hp hez hpf hkp
      have he' := (eval_isZeroP M _ 2 he).mp hez
      have hkp' := (eval_isKPairP M _ 0 2 1 hp he hu).mp hkp
      exact (eval_isSingP M _ 1 (x + 3) hx).mpr (h3 e u p he' hpf hkp')
    · intro k hk k' hk' v hv p' hp' hsucc hk'n hp'f hkp'
      have hsucc' := (eval_isSuccP M _ 2 3 hk' hk).mp hsucc
      have hkp'' := (eval_isKPairP M _ 0 2 1 hp' hk' hv).mp hkp'
      rcases h4 k k' v p' hsucc' hk'n hp'f hkp'' with ⟨u, p, hpf, hkp, hun⟩
      exact ⟨u, kpair_isSet_right hkp, p, isSet_of_mem hpf, hpf,
        (eval_isKPairP M _ 0 5 1 (isSet_of_mem hpf) hk (kpair_isSet_right hkp)).mpr hkp,
        (eval_isUnionOfP M _ 3 1).mpr hun⟩

private theorem exists_exactChain {M : ClassStruct} (hM : ModelsNBGMinusNoExt M) {x : M.C}
    (hx : M.IsSet x) : ∀ n : M.C, IsNat M n → ∃ f : M.C, IsExactChain M f n x := by
  rcases hM with ⟨hPair, hUnion, _, hFound, hComp, _, _⟩
  rcases hComp (pExSet (isExactChainP 0 1 2)) (fun _ => x) with ⟨C, hC⟩
  have hmemC : ∀ n : M.C, IsNat M n → M.mem n C := by
    refine nat_induction hFound hComp C ?_ ?_
    · intro e he
      rcases hPair x x hx hx with ⟨s, hs, hs_mem⟩
      rcases exists_kpair hPair he.1 hs with ⟨p, hp⟩
      rcases hPair p p hp.1 hp.1 with ⟨f, hf, hf_mem⟩
      refine (hC e).mpr ⟨he.1, (eval_pExSet M _ _).mpr ⟨f, hf, ?_⟩⟩
      refine (eval_isExactChainP M _ 0 1 2 hf he.1 hx).mpr ⟨hf, ?_, ?_, ?_, ?_⟩
      · intro q hqf
        rcases (hf_mem q).mp hqf with rfl | rfl <;> exact ⟨e, s, hp, Or.inr rfl⟩
      · intro k hk
        rcases hk with hke | rfl
        · exact False.elim (he.2 k hke)
        · exact ⟨s, p, (hf_mem p).mpr (Or.inl rfl), hp⟩
      · intro e' u q _ hqf hkq
        have hqp : q = p := by rcases (hf_mem q).mp hqf with rfl | rfl <;> rfl
        subst hqp
        have hu : u = s := (kpair_unique hkq hp).2
        subst hu
        intro z; simpa [consEnv] using hs_mem z
      · intro k k' v q hsucc hk'e _ _
        rcases hk'e with hk' | rfl
        · exact False.elim (he.2 k' hk')
        · exact False.elim (he.2 k ((hsucc.2 k).mpr (Or.inr rfl)))
    · intro n n' hn hnC hsucc
      have h1 := ((hC n).mp hnC).2
      rcases (eval_pExSet M _ _).mp h1 with ⟨f, hf, hch'⟩
      have hch : IsExactChain M f n x := (eval_isExactChainP M _ 0 1 2 hf hn.1 hx).mp hch'
      rcases hch with ⟨_, hdom, htot, hbase, hstep⟩
      rcases htot n (Or.inr rfl) with ⟨u, p, hpf, hkp⟩
      rcases hUnion u (kpair_isSet_right hkp) with ⟨v, hv, hv_mem⟩
      rcases exists_kpair hPair hsucc.1 hv with ⟨p', hp'⟩
      rcases hPair p' p' hp'.1 hp'.1 with ⟨sp', hsp', hsp'_mem⟩
      rcases exists_binUnion hPair hUnion hf hsp' with ⟨f', hf', hf'_mem⟩
      have hnn' : M.mem n n' := (hsucc.2 n).mpr (Or.inr rfl)
      have hn'_not_le : ¬ (M.mem n' n ∨ n' = n) := by
        rintro (h | rfl)
        · exact not_mem_cycle2 hPair hFound h hnn'
        · exact not_mem_self hPair hFound hn.1 hnn'
      refine (hC n').mpr ⟨hsucc.1, (eval_pExSet M _ _).mpr ⟨f', hf', ?_⟩⟩
      refine (eval_isExactChainP M _ 0 1 2 hf' hsucc.1 hx).mpr ⟨hf', ?_, ?_, ?_, ?_⟩
      · intro q hqf'
        rcases (hf'_mem q).mp hqf' with hqf | hqsp
        · rcases hdom q hqf with ⟨k, w, hkq, hkn⟩
          exact ⟨k, w, hkq, Or.inl ((hsucc.2 k).mpr hkn)⟩
        · have hqp : q = p' := by rcases (hsp'_mem q).mp hqsp with rfl | rfl <;> rfl
          subst hqp
          exact ⟨n', v, hp', Or.inr rfl⟩
      · intro k hkn'
        rcases hkn' with hkn' | rfl
        · rcases htot k ((hsucc.2 k).mp hkn') with ⟨w, q, hqf, hkq⟩
          exact ⟨w, q, (hf'_mem q).mpr (Or.inl hqf), hkq⟩
        · exact ⟨v, p', (hf'_mem p').mpr (Or.inr ((hsp'_mem p').mpr (Or.inl rfl))), hp'⟩
      · intro e w q he hqf' hkq
        rcases (hf'_mem q).mp hqf' with hqf | hqsp
        · exact hbase e w q he hqf hkq
        · have hqp : q = p' := by rcases (hsp'_mem q).mp hqsp with rfl | rfl <;> rfl
          subst hqp
          have hen' : e = n' := (kpair_unique hkq hp').1
          subst hen'
          exact False.elim (he.2 n hnn')
      · intro k k' w q hsk hk'n' hqf' hkq
        rcases (hf'_mem q).mp hqf' with hqf | hqsp
        · rcases hdom q hqf with ⟨k₁, w₁, hkq₁, hk₁n⟩
          have hk'1 : k' = k₁ := (kpair_unique hkq hkq₁).1
          subst hk'1
          rcases hstep k k' w q hsk hk₁n hqf hkq with ⟨u₀, p₀, hp₀f, hkp₀, hu₀⟩
          exact ⟨u₀, p₀, (hf'_mem p₀).mpr (Or.inl hp₀f), hkp₀, hu₀⟩
        · have hqp : q = p' := by rcases (hsp'_mem q).mp hqsp with rfl | rfl <;> rfl
          subst hqp
          rcases kpair_unique hkq hp' with ⟨rfl, rfl⟩
          have hkn : k = n := succ_pred_unique hPair hFound hsucc hsk
          subst hkn
          exact ⟨u, p, (hf'_mem p).mpr (Or.inl hpf), hkp, hv_mem⟩
  intro n hn
  have h1 := ((hC n).mp (hmemC n hn)).2
  rcases (eval_pExSet M _ _).mp h1 with ⟨f, hf, hch'⟩
  exact ⟨f, (eval_isExactChainP M _ 0 1 2 hf hn.1 hx).mp hch'⟩

private theorem exactChain_ext {M : ClassStruct} (hM : ModelsNBGMinusNoExt M)
    {x f₁ f₂ n₁ n₂ : M.C} (h1 : IsExactChain M f₁ n₁ x) (h2 : IsExactChain M f₂ n₂ x) :
    ∀ k : M.C, IsNat M k →
      ∀ u₁ u₂ p₁ p₂ : M.C, M.mem p₁ f₁ → M.IsKPair p₁ k u₁ →
        M.mem p₂ f₂ → M.IsKPair p₂ k u₂ → ∀ z : M.C, M.mem z u₁ ↔ M.mem z u₂ := by
  rcases hM with ⟨hPair, _, _, hFound, hComp, _, _⟩
  let φ : PredFormula :=
    .allSet (.allSet (.allSet (.allSet
      (.imp (.mem 1 5) (.imp (isKPairP 1 4 3)
        (.imp (.mem 0 6) (.imp (isKPairP 0 4 2)
          (.allSet (pIff (.mem 0 4) (.mem 0 3))))))))))
  rcases hComp φ (consEnv f₁ (fun _ => f₂)) with ⟨C, hC⟩
  have hmemC : ∀ k : M.C, IsNat M k → M.mem k C := by
    refine nat_induction hFound hComp C ?_ ?_
    · intro e he
      refine (hC e).mpr ⟨he.1, fun u₁ hu₁ u₂ hu₂ p₁ hp₁ p₂ hp₂ hp₁f hkp₁ hp₂f hkp₂ z _ => ?_⟩
      have hkp₁' := (eval_isKPairP M _ 1 4 3 hp₁ he.1 hu₁).mp hkp₁
      have hkp₂' := (eval_isKPairP M _ 0 4 2 hp₂ he.1 hu₂).mp hkp₂
      exact (eval_pIff M _ _ _).mpr ((h1.2.2.2.1 e u₁ p₁ he hp₁f hkp₁' z).trans
        (h2.2.2.2.1 e u₂ p₂ he hp₂f hkp₂' z).symm)
    · intro k k' hk hkC hsucc
      refine (hC k').mpr ⟨hsucc.1, fun v₁ hv₁ v₂ hv₂ p₁ hp₁ p₂ hp₂ hp₁f hkp₁ hp₂f hkp₂ z _ => ?_⟩
      have hkp₁' := (eval_isKPairP M _ 1 4 3 hp₁ hsucc.1 hv₁).mp hkp₁
      have hkp₂' := (eval_isKPairP M _ 0 4 2 hp₂ hsucc.1 hv₂).mp hkp₂
      rcases h1.2.1 p₁ hp₁f with ⟨k₁, _, hkp₁a, hk₁n₁⟩
      have hk'1 : k' = k₁ := (kpair_unique hkp₁' hkp₁a).1; subst hk'1
      rcases h2.2.1 p₂ hp₂f with ⟨k₂, _, hkp₂a, hk₂n₂⟩
      have hk'2 : k' = k₂ := (kpair_unique hkp₂' hkp₂a).1; subst hk'2
      rcases h1.2.2.2.2 k k' v₁ p₁ hsucc hk₁n₁ hp₁f hkp₁' with ⟨u₁, q₁, hq₁f, hkq₁, hv₁u₁⟩
      rcases h2.2.2.2.2 k k' v₂ p₂ hsucc hk₂n₂ hp₂f hkp₂' with ⟨u₂, q₂, hq₂f, hkq₂, hv₂u₂⟩
      have hk_ext := ((hC k).mp hkC).2 u₁ (kpair_isSet_right hkq₁) u₂ (kpair_isSet_right hkq₂)
        q₁ (isSet_of_mem hq₁f) q₂ (isSet_of_mem hq₂f) hq₁f
        ((eval_isKPairP M _ 1 4 3 (isSet_of_mem hq₁f) hk.1 (kpair_isSet_right hkq₁)).mpr hkq₁)
        hq₂f
        ((eval_isKPairP M _ 0 4 2 (isSet_of_mem hq₂f) hk.1 (kpair_isSet_right hkq₂)).mpr hkq₂)
      refine (eval_pIff M _ _ _).mpr ?_
      change M.mem z v₁ ↔ M.mem z v₂
      rw [hv₁u₁ z, hv₂u₂ z]
      constructor
      · rintro ⟨y, hyu₁, hzy⟩
        exact ⟨y, ((eval_pIff M _ _ _).mp (hk_ext y (isSet_of_mem hyu₁))).mp hyu₁, hzy⟩
      · rintro ⟨y, hyu₂, hzy⟩
        exact ⟨y, ((eval_pIff M _ _ _).mp (hk_ext y (isSet_of_mem hyu₂))).mpr hyu₂, hzy⟩
  intro k hk u₁ u₂ p₁ p₂ hp₁f hkp₁ hp₂f hkp₂ z
  have hk_ext := ((hC k).mp (hmemC k hk)).2 u₁ (kpair_isSet_right hkp₁) u₂ (kpair_isSet_right hkp₂)
    p₁ (isSet_of_mem hp₁f) p₂ (isSet_of_mem hp₂f) hp₁f
    ((eval_isKPairP M _ 1 4 3 (isSet_of_mem hp₁f) hk.1 (kpair_isSet_right hkp₁)).mpr hkp₁)
    hp₂f
    ((eval_isKPairP M _ 0 4 2 (isSet_of_mem hp₂f) hk.1 (kpair_isSet_right hkp₂)).mpr hkp₂)
  constructor
  · intro hz; exact ((eval_pIff M _ _ _).mp (hk_ext z (isSet_of_mem hz))).mp hz
  · intro hz; exact ((eval_pIff M _ _ _).mp (hk_ext z (isSet_of_mem hz))).mpr hz

private theorem exists_trans_set {M : ClassStruct} (hM : ModelsNBGMinusNoExt M) {x : M.C}
    (hx : M.IsSet x) : ∃ T : M.C, M.IsSet T ∧ M.mem x T ∧ IsTrans M T := by
  rcases hM with ⟨hPair, hUnion, hInf, hFound, hComp, hSep, hColl⟩
  have hM' : ModelsNBGMinusNoExt M := ⟨hPair, hUnion, hInf, hFound, hComp, hSep, hColl⟩
  rcases hInf with ⟨I, hI, ⟨e₀, he₀I, he₀z⟩, hIsucc⟩
  rcases hComp (isNatP 0) (fun _ => x) with ⟨NatC, hNatC⟩
  rcases hSep I NatC hI with ⟨NI, hNI, hNI_mem⟩
  have hNI_nat : ∀ n : M.C, M.mem n NI → IsNat M n := fun n hn =>
    (eval_isNatP M _ 0 (isSet_of_mem hn)).mp ((hNatC n).mp ((hNI_mem n).mp hn).2).2
  have he₀NI : M.mem e₀ NI :=
    (hNI_mem e₀).mpr ⟨he₀I,
      (hNatC e₀).mpr ⟨he₀z.1, (eval_isNatP M _ 0 he₀z.1).mpr (isNat_zero he₀z)⟩⟩
  have hNI_succ : ∀ n : M.C, M.mem n NI → ∃ n' : M.C, M.mem n' NI ∧ M.IsSucc n' n := by
    intro n hn
    rcases hIsucc n ((hNI_mem n).mp hn).1 with ⟨n', hn'I, hsucc⟩
    have hn'nat : IsNat M n' := isNat_succ (hNI_nat n hn) hsucc
    exact ⟨n', (hNI_mem n').mpr ⟨hn'I, (hNatC n').mpr ⟨hsucc.1,
      (eval_isNatP M _ 0 hsucc.1).mpr hn'nat⟩⟩, hsucc⟩
  have hcoll_prem : ∀ n : M.C, M.mem n NI →
      ∃ f : M.C, M.IsSet f ∧ (isExactChainP 0 1 2).eval M (consEnv f (consEnv n (fun _ => x))) := by
    intro n hn
    rcases exists_exactChain hM' hx n (hNI_nat n hn) with ⟨f, hf⟩
    exact ⟨f, hf.1, (eval_isExactChainP M _ 0 1 2 hf.1 (isSet_of_mem hn) hx).mpr hf⟩
  rcases hColl (isExactChainP 0 1 2) (fun _ => x) NI hNI hcoll_prem with ⟨F, hF, hFn⟩
  rcases hUnion F hF with ⟨U₁, hU₁, hU₁_mem⟩
  rcases hUnion U₁ hU₁ with ⟨U₂, hU₂, hU₂_mem⟩
  rcases hUnion U₂ hU₂ with ⟨U₃, hU₃, hU₃_mem⟩
  rcases hUnion U₃ hU₃ with ⟨U₄, hU₄, hU₄_mem⟩
  let φT : PredFormula :=
    pExSet (pAnd (.mem 0 2) (pExSet (pAnd (.mem 0 4) (pAnd (isExactChainP 0 1 5)
      (pExSet (pExSet (pAnd (.mem 0 2) (pAnd (isKPairP 0 3 1) (.mem 4 1)))))))))
  rcases hComp φT (consEnv NI (consEnv F (fun _ => x))) with ⟨TC, hTC⟩
  rcases hSep U₄ TC hU₄ with ⟨T, hT, hT_mem⟩
  have hmemT_iff : ∀ z : M.C, M.mem z T ↔
      ∃ n f u p : M.C, M.mem n NI ∧ M.mem f F ∧ IsExactChain M f n x ∧
        M.mem p f ∧ M.IsKPair p n u ∧ M.mem z u := by
    intro z
    constructor
    · intro hzT
      have hzTC := ((hT_mem z).mp hzT).2
      have hφ := ((hTC z).mp hzTC).2
      simp only [φT, eval_pExSet, eval_pAnd] at hφ
      rcases hφ with ⟨n, hn, hnNI, f, hf, hfF, hch, u, hu, p, hp, hpf, hkp, hzu⟩
      exact ⟨n, f, u, p, hnNI, hfF, (eval_isExactChainP M _ 0 1 5 hf hn hx).mp hch,
        hpf, (eval_isKPairP M _ 0 3 1 hp hn hu).mp hkp, hzu⟩
    · rintro ⟨n, f, u, p, hnNI, hfF, hch, hpf, hkp, hzu⟩
      have ⟨hp, u₀, v₀, ⟨_, hp_mem⟩, _, ⟨_, hv₀_mem⟩⟩ := hkp
      have hzU₄ : M.mem z U₄ :=
        (hU₄_mem z).mpr ⟨u, (hU₃_mem u).mpr ⟨v₀, (hU₂_mem v₀).mpr ⟨p,
          (hU₁_mem p).mpr ⟨f, hfF, hpf⟩, (hp_mem v₀).mpr (Or.inr rfl)⟩,
          (hv₀_mem u).mpr (Or.inr rfl)⟩, hzu⟩
      have hzTC : M.mem z TC := by
        refine (hTC z).mpr ⟨isSet_of_mem hzu, ?_⟩
        simp only [φT, eval_pExSet, eval_pAnd]
        exact ⟨n, isSet_of_mem hnNI, hnNI, f, hch.1, hfF,
          (eval_isExactChainP M _ 0 1 5 hch.1 (isSet_of_mem hnNI) hx).mpr hch,
          u, kpair_isSet_right hkp, p, hp, hpf,
          (eval_isKPairP M _ 0 3 1 hp (isSet_of_mem hnNI) (kpair_isSet_right hkp)).mpr hkp, hzu⟩
      exact (hT_mem z).mpr ⟨hzU₄, hzTC⟩
  refine ⟨T, hT, ?_, ?_⟩
  · rcases hFn e₀ he₀NI with ⟨f, hfF, hch'⟩
    have hch : IsExactChain M f e₀ x :=
      (eval_isExactChainP M _ 0 1 2 (isSet_of_mem hfF) he₀z.1 hx).mp hch'
    rcases hch.2.2.1 e₀ (Or.inr rfl) with ⟨u, p, hpf, hkp⟩
    exact (hmemT_iff x).mpr ⟨e₀, f, u, p, he₀NI, hfF, hch, hpf, hkp,
      (hch.2.2.2.1 e₀ u p he₀z hpf hkp x).mpr rfl⟩
  · intro y z hyT hzy
    rcases (hmemT_iff y).mp hyT with ⟨n, f, u, p, hnNI, hfF, hch, hpf, hkp, hyu⟩
    rcases hNI_succ n hnNI with ⟨n', hn'NI, hsucc⟩
    rcases hFn n' hn'NI with ⟨f', hf'F, hch''⟩
    have hch' : IsExactChain M f' n' x :=
      (eval_isExactChainP M _ 0 1 2 (isSet_of_mem hf'F) hsucc.1 hx).mp hch''
    rcases hch'.2.2.1 n' (Or.inr rfl) with ⟨v', p', hp'f', hkp'⟩
    rcases hch'.2.2.2.2 n n' v' p' hsucc (Or.inr rfl) hp'f' hkp' with ⟨u', q', hq'f', hkq', hv'⟩
    have hyu' : M.mem y u' :=
      (exactChain_ext hM' hch hch' n (hNI_nat n hnNI) u u' p q' hpf hkp hq'f' hkq' y).mp hyu
    exact (hmemT_iff z).mpr ⟨n', f', v', p', hn'NI, hf'F, hch', hp'f', hkp',
      (hv' z).mpr ⟨y, hyu', hzy⟩⟩

/-! ## Section 4: Bisimulation equivalence, congruence, and NBG⁻ in the quotient -/

private theorem exists_pairElements_set {M : ClassStruct} (hUnion : HasUnion M) {r : M.C}
    (hr : M.IsSet r) :
    ∃ U : M.C, M.IsSet U ∧ ∀ p u v : M.C, M.mem p r → M.IsKPair p u v →
      M.mem u U ∧ M.mem v U := by
  rcases hUnion r hr with ⟨U₁, hU₁, hU₁_mem⟩
  rcases hUnion U₁ hU₁ with ⟨U₂, hU₂, hU₂_mem⟩
  refine ⟨U₂, hU₂, fun p u v hpr hkp => ?_⟩
  rcases hkp with ⟨_, u₀, v₀, ⟨_, hp⟩, ⟨_, hu₀⟩, ⟨_, hv₀⟩⟩
  exact ⟨(hU₂_mem u).mpr ⟨u₀, (hU₁_mem u₀).mpr ⟨p, hpr, (hp u₀).mpr (Or.inl rfl)⟩,
      (hu₀ u).mpr rfl⟩,
    (hU₂_mem v).mpr ⟨v₀, (hU₁_mem v₀).mpr ⟨p, hpr, (hp v₀).mpr (Or.inr rfl)⟩,
      (hv₀ v).mpr (Or.inr rfl)⟩⟩

private theorem setBisim_refl {M : ClassStruct} (hM : ModelsNBGMinusNoExt M) {x : M.C}
    (hx : M.IsSet x) : SetBisim M x x := by
  rcases exists_trans_set hM hx with ⟨T, hT, hxT, hTtr⟩
  rcases exists_pairCover hM hT hT with ⟨W, hW, _, hWcov⟩
  let φ : PredFormula := pExSet (pAnd (.mem 0 2) (isKPairP 1 0 0))
  rcases hM.2.2.2.2.1 φ (fun _ => T) with ⟨C, hC⟩
  rcases hM.2.2.2.2.2.1 W C hW with ⟨r, hr, hr_mem⟩
  have hrb : IsBisim M r := by
    refine ⟨hr, fun p hpr => ?_⟩
    have hφ := ((hC p).mp ((hr_mem p).mp hpr).2).2
    rcases (eval_pExSet M _ _).mp hφ with ⟨u, hu, hpair⟩
    rcases (eval_pAnd M _ _ _).mp hpair with ⟨huT, hkp⟩
    have hkp' : M.IsKPair p u u := (eval_isKPairP M _ 1 0 0 (isSet_of_mem hpr) hu hu).mp hkp
    refine ⟨u, u, hkp', ?_, ?_⟩
    · intro u' hu'
      have hu'T : M.mem u' T := hTtr u u' huT hu'
      rcases hWcov u' u' hu'T hu'T with ⟨q, hqW, hkq⟩
      have hqC : M.mem q C := (hC q).mpr ⟨hkq.1, (eval_pExSet M _ _).mpr ⟨u', isSet_of_mem hu',
        (eval_pAnd M _ _ _).mpr ⟨hu'T,
          (eval_isKPairP M _ 1 0 0 hkq.1 (isSet_of_mem hu') (isSet_of_mem hu')).mpr hkq⟩⟩⟩
      exact ⟨u', q, hu', (hr_mem q).mpr ⟨hqW, hqC⟩, hkq⟩
    · intro u' hu'
      have hu'T : M.mem u' T := hTtr u u' huT hu'
      rcases hWcov u' u' hu'T hu'T with ⟨q, hqW, hkq⟩
      have hqC : M.mem q C := (hC q).mpr ⟨hkq.1, (eval_pExSet M _ _).mpr ⟨u', isSet_of_mem hu',
        (eval_pAnd M _ _ _).mpr ⟨hu'T,
          (eval_isKPairP M _ 1 0 0 hkq.1 (isSet_of_mem hu') (isSet_of_mem hu')).mpr hkq⟩⟩⟩
      exact ⟨u', q, hu', (hr_mem q).mpr ⟨hqW, hqC⟩, hkq⟩
  rcases hWcov x x hxT hxT with ⟨p, hpW, hkp⟩
  have hpC : M.mem p C := (hC p).mpr ⟨hkp.1, (eval_pExSet M _ _).mpr ⟨x, hx,
    (eval_pAnd M _ _ _).mpr ⟨hxT, (eval_isKPairP M _ 1 0 0 hkp.1 hx hx).mpr hkp⟩⟩⟩
  exact ⟨hx, hx, r, hrb, p, (hr_mem p).mpr ⟨hpW, hpC⟩, hkp⟩

private theorem setBisim_symm {M : ClassStruct} (hM : ModelsNBGMinusNoExt M) {x y : M.C}
    (hxy : SetBisim M x y) : SetBisim M y x := by
  rcases hxy with ⟨hx, hy, r, hrb, p₀, hp₀r, hkp₀⟩
  rcases exists_pairElements_set hM.2.1 hrb.1 with ⟨U, hU, hU_mem⟩
  rcases exists_pairCover hM hU hU with ⟨W, hW, _, hWcov⟩
  let φ : PredFormula :=
    pExSet (pExSet (pAnd (isKPairP 2 0 1)
      (pExSet (pAnd (.mem 0 4) (isKPairP 0 2 1)))))
  rcases hM.2.2.2.2.1 φ (fun _ => r) with ⟨C, hC⟩
  rcases hM.2.2.2.2.2.1 W C hW with ⟨r', hr', hr'_mem⟩
  have hmem_r' : ∀ u v : M.C, (∃ p : M.C, M.mem p r ∧ M.IsKPair p u v) →
      ∃ q : M.C, M.mem q r' ∧ M.IsKPair q v u := by
    rintro u v ⟨p, hpr, hkp⟩
    rcases hU_mem p u v hpr hkp with ⟨huU, hvU⟩
    rcases hWcov v u hvU huU with ⟨q, hqW, hkq⟩
    have hqC : M.mem q C := by
      refine (hC q).mpr ⟨hkq.1, ?_⟩
      simp only [φ, eval_pExSet, eval_pAnd]
      exact ⟨u, kpair_isSet_left hkp, v, kpair_isSet_right hkp,
        (eval_isKPairP M _ 2 0 1 hkq.1 (kpair_isSet_right hkp) (kpair_isSet_left hkp)).mpr hkq,
        p, hkp.1, hpr,
        (eval_isKPairP M _ 0 2 1 hkp.1 (kpair_isSet_left hkp) (kpair_isSet_right hkp)).mpr hkp⟩
    exact ⟨q, (hr'_mem q).mpr ⟨hqW, hqC⟩, hkq⟩
  have hr'b : IsBisim M r' := by
    refine ⟨hr', fun q hqr' => ?_⟩
    have hφ := ((hC q).mp ((hr'_mem q).mp hqr').2).2
    simp only [φ, eval_pExSet, eval_pAnd] at hφ
    rcases hφ with ⟨u, hu, v, hv, hkq, p, hp, hpr, hkp⟩
    have hkq' : M.IsKPair q v u := (eval_isKPairP M _ 2 0 1 (isSet_of_mem hqr') hv hu).mp hkq
    have hkp' : M.IsKPair p u v := (eval_isKPairP M _ 0 2 1 hp hu hv).mp hkp
    rcases hrb.2 p hpr with ⟨u₁, v₁, hkp₁, hfor, hback⟩
    rcases kpair_unique hkp' hkp₁ with ⟨rfl, rfl⟩
    refine ⟨v, u, hkq', ?_, ?_⟩
    · intro v' hv'
      rcases hback v' hv' with ⟨u', p', hu'u, hp'r, hkp'⟩
      rcases hmem_r' u' v' ⟨p', hp'r, hkp'⟩ with ⟨q', hq'r', hkq'⟩
      exact ⟨u', q', hu'u, hq'r', hkq'⟩
    · intro u' hu'
      rcases hfor u' hu' with ⟨v', p', hv'v, hp'r, hkp'⟩
      rcases hmem_r' u' v' ⟨p', hp'r, hkp'⟩ with ⟨q', hq'r', hkq'⟩
      exact ⟨v', q', hv'v, hq'r', hkq'⟩
  rcases hmem_r' x y ⟨p₀, hp₀r, hkp₀⟩ with ⟨q₀, hq₀r', hkq₀⟩
  exact ⟨hy, hx, r', hr'b, q₀, hq₀r', hkq₀⟩

private theorem setBisim_trans {M : ClassStruct} (hM : ModelsNBGMinusNoExt M) {x y z : M.C}
    (hxy : SetBisim M x y) (hyz : SetBisim M y z) : SetBisim M x z := by
  rcases hxy with ⟨hx, _, r₁, hr₁b, p₁, hp₁r₁, hkp₁⟩
  rcases hyz with ⟨_, hz, r₂, hr₂b, p₂, hp₂r₂, hkp₂⟩
  rcases exists_pairElements_set hM.2.1 hr₁b.1 with ⟨U₁, hU₁, hU₁_mem⟩
  rcases exists_pairElements_set hM.2.1 hr₂b.1 with ⟨U₂, hU₂, hU₂_mem⟩
  rcases exists_pairCover hM hU₁ hU₂ with ⟨W, hW, _, hWcov⟩
  let φ : PredFormula :=
    pExSet (pExSet (pExSet (pAnd (isKPairP 3 2 0)
      (pAnd
        (pExSet (pAnd (.mem 0 5) (isKPairP 0 3 2)))
        (pExSet (pAnd (.mem 0 6) (isKPairP 0 2 1)))))))
  rcases hM.2.2.2.2.1 φ (consEnv r₁ (fun _ => r₂)) with ⟨C, hC⟩
  rcases hM.2.2.2.2.2.1 W C hW with ⟨r, hr, hr_mem⟩
  have hmem_r : ∀ u v w : M.C,
      (∃ a : M.C, M.mem a r₁ ∧ M.IsKPair a u v) →
      (∃ b : M.C, M.mem b r₂ ∧ M.IsKPair b v w) →
      ∃ q : M.C, M.mem q r ∧ M.IsKPair q u w := by
    rintro u v w ⟨a, har₁, hka⟩ ⟨b, hbr₂, hkb⟩
    have huU₁ := (hU₁_mem a u v har₁ hka).1
    have hwU₂ := (hU₂_mem b v w hbr₂ hkb).2
    rcases hWcov u w huU₁ hwU₂ with ⟨q, hqW, hkq⟩
    have hqC : M.mem q C := by
      refine (hC q).mpr ⟨hkq.1, ?_⟩
      simp only [φ, eval_pExSet, eval_pAnd]
      exact ⟨u, kpair_isSet_left hka, v, kpair_isSet_right hka, w, kpair_isSet_right hkb,
        (eval_isKPairP M _ 3 2 0 hkq.1 (kpair_isSet_left hka) (kpair_isSet_right hkb)).mpr hkq,
        ⟨a, hka.1, har₁,
          (eval_isKPairP M _ 0 3 2 hka.1 (kpair_isSet_left hka) (kpair_isSet_right hka)).mpr hka⟩,
        ⟨b, hkb.1, hbr₂,
          (eval_isKPairP M _ 0 2 1 hkb.1 (kpair_isSet_left hkb) (kpair_isSet_right hkb)).mpr hkb⟩⟩
    exact ⟨q, (hr_mem q).mpr ⟨hqW, hqC⟩, hkq⟩
  have hrb : IsBisim M r := by
    refine ⟨hr, fun q hqr => ?_⟩
    have hφ := ((hC q).mp ((hr_mem q).mp hqr).2).2
    simp only [φ, eval_pExSet, eval_pAnd] at hφ
    rcases hφ with ⟨u, hu, v, hv, w, hw, hkq, ⟨a, ha, har₁, hka⟩, ⟨b, hb, hbr₂, hkb⟩⟩
    have hkq' : M.IsKPair q u w := (eval_isKPairP M _ 3 2 0 (isSet_of_mem hqr) hu hw).mp hkq
    have hka' : M.IsKPair a u v := (eval_isKPairP M _ 0 3 2 ha hu hv).mp hka
    have hkb' : M.IsKPair b v w := (eval_isKPairP M _ 0 2 1 hb hv hw).mp hkb
    rcases hr₁b.2 a har₁ with ⟨u₁, v₁, hka₁, hfor₁, hback₁⟩
    rcases kpair_unique hka' hka₁ with ⟨rfl, rfl⟩
    rcases hr₂b.2 b hbr₂ with ⟨v₂, w₂, hkb₂, hfor₂, hback₂⟩
    rcases kpair_unique hkb' hkb₂ with ⟨rfl, rfl⟩
    refine ⟨u, w, hkq', ?_, ?_⟩
    · intro u' hu'
      rcases hfor₁ u' hu' with ⟨v', a', hv'v, ha'r₁, hka'⟩
      rcases hfor₂ v' hv'v with ⟨w', b', hw'w, hb'r₂, hkb'⟩
      rcases hmem_r u' v' w' ⟨a', ha'r₁, hka'⟩ ⟨b', hb'r₂, hkb'⟩ with ⟨q', hq'r, hkq'⟩
      exact ⟨w', q', hw'w, hq'r, hkq'⟩
    · intro w' hw'
      rcases hback₂ w' hw' with ⟨v', b', hv'v, hb'r₂, hkb'⟩
      rcases hback₁ v' hv'v with ⟨u', a', hu'u, ha'r₁, hka'⟩
      rcases hmem_r u' v' w' ⟨a', ha'r₁, hka'⟩ ⟨b', hb'r₂, hkb'⟩ with ⟨q', hq'r, hkq'⟩
      exact ⟨u', q', hu'u, hq'r, hkq'⟩
  rcases hmem_r x y z ⟨p₁, hp₁r₁, hkp₁⟩ ⟨p₂, hp₂r₂, hkp₂⟩ with ⟨q₀, hq₀r, hkq₀⟩
  exact ⟨hx, hz, r, hrb, q₀, hq₀r, hkq₀⟩

private theorem setBisim_ext {M : ClassStruct} (hM : ModelsNBGMinusNoExt M) {x y : M.C}
    (hx : M.IsSet x) (hy : M.IsSet y)
    (hfor : ∀ u : M.C, M.mem u x → ∃ v : M.C, M.mem v y ∧ SetBisim M u v)
    (hback : ∀ v : M.C, M.mem v y → ∃ u : M.C, M.mem u x ∧ SetBisim M u v) :
    SetBisim M x y := by
  rcases exists_trans_set hM hx with ⟨Tx, hTx, hxTx, hTxtr⟩
  rcases exists_trans_set hM hy with ⟨Ty, hTy, hyTy, hTytr⟩
  rcases exists_pairCover hM hTx hTy with ⟨W, hW, _, hWcov⟩
  let φ : PredFormula :=
    pExSet (pAnd (.mem 0 2) (pExSet (pAnd (.mem 0 4)
      (pAnd (isKPairP 2 1 0) (pOr (bisimP 1 0) (pAnd (.eq 1 5) (.eq 0 6)))))))
  rcases hM.2.2.2.2.1 φ (consEnv Tx (consEnv Ty (consEnv x (fun _ => y)))) with ⟨C, hC⟩
  rcases hM.2.2.2.2.2.1 W C hW with ⟨r, hr, hr_mem⟩
  have hmem_r : ∀ u v : M.C, M.mem u Tx → M.mem v Ty →
      (SetBisim M u v ∨ (u = x ∧ v = y)) → ∃ q : M.C, M.mem q r ∧ M.IsKPair q u v := by
    intro u v huTx hvTy huv
    rcases hWcov u v huTx hvTy with ⟨q, hqW, hkq⟩
    have hqC : M.mem q C := by
      refine (hC q).mpr ⟨hkq.1, ?_⟩
      simp only [φ, eval_pExSet, eval_pAnd, eval_pOr]
      refine ⟨u, isSet_of_mem huTx, huTx, v, isSet_of_mem hvTy, hvTy,
        (eval_isKPairP M _ 2 1 0 hkq.1 (isSet_of_mem huTx) (isSet_of_mem hvTy)).mpr hkq, ?_⟩
      rcases huv with hb | ⟨rfl, rfl⟩
      · exact Or.inl ((eval_bisimP M _ 1 0 (isSet_of_mem huTx) (isSet_of_mem hvTy)).mpr hb)
      · exact Or.inr ⟨rfl, rfl⟩
    exact ⟨q, (hr_mem q).mpr ⟨hqW, hqC⟩, hkq⟩
  have hrb : IsBisim M r := by
    refine ⟨hr, fun p hpr => ?_⟩
    have hφ := ((hC p).mp ((hr_mem p).mp hpr).2).2
    simp only [φ, eval_pExSet, eval_pAnd, eval_pOr] at hφ
    rcases hφ with ⟨u, hu, huTx, v, hv, hvTy, hkp, huv⟩
    have hkp' : M.IsKPair p u v := (eval_isKPairP M _ 2 1 0 (isSet_of_mem hpr) hu hv).mp hkp
    refine ⟨u, v, hkp', ?_, ?_⟩
    · intro u' hu'
      have hu'Tx : M.mem u' Tx := hTxtr u u' huTx hu'
      rcases huv with hb | ⟨hux, hvy⟩
      · rcases (eval_bisimP M _ 1 0 hu hv).mp hb with ⟨_, _, s, hsb, p₀, hp₀s, hkp₀⟩
        rcases hsb.2 p₀ hp₀s with ⟨u₁, v₁, hkp₁, hsfor, _⟩
        rcases kpair_unique hkp₀ hkp₁ with ⟨rfl, rfl⟩
        rcases hsfor u' hu' with ⟨v', q₀, hv'v, hq₀s, hkq₀⟩
        have hv'Ty : M.mem v' Ty := hTytr v v' hvTy hv'v
        rcases hmem_r u' v' hu'Tx hv'Ty
          (Or.inl ⟨isSet_of_mem hu', isSet_of_mem hv'v, s, hsb, q₀, hq₀s, hkq₀⟩) with ⟨q, hqr, hkq⟩
        exact ⟨v', q, hv'v, hqr, hkq⟩
      · change u = x at hux; change v = y at hvy; subst hux; subst hvy
        rcases hfor u' hu' with ⟨v', hv'y, huv'⟩
        have hv'Ty : M.mem v' Ty := hTytr v v' hyTy hv'y
        rcases hmem_r u' v' hu'Tx hv'Ty (Or.inl huv') with ⟨q, hqr, hkq⟩
        exact ⟨v', q, hv'y, hqr, hkq⟩
    · intro v' hv'
      have hv'Ty : M.mem v' Ty := hTytr v v' hvTy hv'
      rcases huv with hb | ⟨hux, hvy⟩
      · rcases (eval_bisimP M _ 1 0 hu hv).mp hb with ⟨_, _, s, hsb, p₀, hp₀s, hkp₀⟩
        rcases hsb.2 p₀ hp₀s with ⟨u₁, v₁, hkp₁, _, hsback⟩
        rcases kpair_unique hkp₀ hkp₁ with ⟨rfl, rfl⟩
        rcases hsback v' hv' with ⟨u', q₀, hu'u, hq₀s, hkq₀⟩
        have hu'Tx : M.mem u' Tx := hTxtr u u' huTx hu'u
        rcases hmem_r u' v' hu'Tx hv'Ty
          (Or.inl ⟨isSet_of_mem hu'u, isSet_of_mem hv', s, hsb, q₀, hq₀s, hkq₀⟩) with ⟨q, hqr, hkq⟩
        exact ⟨u', q, hu'u, hqr, hkq⟩
      · change u = x at hux; change v = y at hvy; subst hux; subst hvy
        rcases hback v' hv' with ⟨u', hu'x, huv'⟩
        have hu'Tx : M.mem u' Tx := hTxtr u u' hxTx hu'x
        rcases hmem_r u' v' hu'Tx hv'Ty (Or.inl huv') with ⟨q, hqr, hkq⟩
        exact ⟨u', q, hu'x, hqr, hkq⟩
  rcases hmem_r x y hxTx hyTy (Or.inr ⟨rfl, rfl⟩) with ⟨p, hpr, hkp⟩
  exact ⟨hx, hy, r, hrb, p, hpr, hkp⟩

private theorem classEq_equiv (M : ClassStruct) : Equivalence (ClassEq M) :=
  ⟨fun _ _ _ => Iff.rfl, fun h z hz => (h z hz).symm,
    fun h1 h2 z hz => (h1 z hz).trans (h2 z hz)⟩

private theorem classEq_iff_setBisim {M : ClassStruct} (hM : ModelsNBGMinusNoExt M)
    {x y : M.C} (hx : M.IsSet x) (hy : M.IsSet y) : ClassEq M x y ↔ SetBisim M x y := by
  constructor
  · intro heq
    refine setBisim_ext hM hx hy ?_ ?_
    · intro u hux
      exact (heq u (isSet_of_mem hux)).mp ⟨u, hux, setBisim_refl hM (isSet_of_mem hux)⟩
    · intro v hvy
      rcases (heq v (isSet_of_mem hvy)).mpr ⟨v, hvy, setBisim_refl hM (isSet_of_mem hvy)⟩ with
        ⟨u, hux, hvu⟩
      exact ⟨u, hux, setBisim_symm hM hvu⟩
  · intro hxy z hz
    rcases hxy with ⟨_, _, r, hrb, p, hpr, hkp⟩
    rcases hrb.2 p hpr with ⟨x₁, y₁, hkp₁, hfor, hback⟩
    rcases kpair_unique hkp hkp₁ with ⟨rfl, rfl⟩
    constructor
    · rintro ⟨u, hux, hzu⟩
      rcases hfor u hux with ⟨v, q, hvy, hqr, hkq⟩
      exact ⟨v, hvy, setBisim_trans hM hzu
        ⟨isSet_of_mem hux, isSet_of_mem hvy, r, hrb, q, hqr, hkq⟩⟩
    · rintro ⟨v, hvy, hzv⟩
      rcases hback v hvy with ⟨u, q, hux, hqr, hkq⟩
      exact ⟨u, hux, setBisim_trans hM hzv
        (setBisim_symm hM ⟨isSet_of_mem hux, isSet_of_mem hvy, r, hrb, q, hqr, hkq⟩)⟩

private theorem bisimInterp_isCongruence {M : ClassStruct} (hM : ModelsNBGMinusNoExt M) :
    bisimInterp.IsCongruence M := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro X; exact (bisimInterp_eqRel M X X).mpr ((classEq_equiv M).refl X)
  · intro X Y h
    exact (bisimInterp_eqRel M Y X).mpr ((classEq_equiv M).symm ((bisimInterp_eqRel M X Y).mp h))
  · intro X Y Z h1 h2
    exact (bisimInterp_eqRel M X Z).mpr
      ((classEq_equiv M).trans ((bisimInterp_eqRel M X Y).mp h1) ((bisimInterp_eqRel M Y Z).mp h2))
  · intro X₁ X₂ Y₁ Y₂ hX hY
    rw [bisimInterp_memRel, bisimInterp_memRel]
    have hX' := (bisimInterp_eqRel M X₁ X₂).mp hX
    have hY' := (bisimInterp_eqRel M Y₁ Y₂).mp hY
    constructor
    · rintro ⟨w, hw, hwY₁, hX₁w⟩
      rcases (hY' w hw).mp ⟨w, hwY₁, setBisim_refl hM hw⟩ with ⟨w', hw'Y₂, hww'⟩
      exact ⟨w', isSet_of_mem hw'Y₂, hw'Y₂,
        (classEq_equiv M).trans ((classEq_equiv M).symm hX')
          ((classEq_equiv M).trans hX₁w
            ((classEq_iff_setBisim hM hw (isSet_of_mem hw'Y₂)).mpr hww'))⟩
    · rintro ⟨w, hw, hwY₂, hX₂w⟩
      rcases (hY' w hw).mpr ⟨w, hwY₂, setBisim_refl hM hw⟩ with ⟨w', hw'Y₁, hww'⟩
      exact ⟨w', isSet_of_mem hw'Y₁, hw'Y₁,
        (classEq_equiv M).trans hX'
          ((classEq_equiv M).trans hX₂w
            ((classEq_iff_setBisim hM hw (isSet_of_mem hw'Y₁)).mpr hww'))⟩

private theorem quot_eq_iff {M : ClassStruct} (h : bisimInterp.IsCongruence M) (X Y : M.C) :
    @Eq (bisimInterp.quotStruct M h).C
      (Quot.mk (bisimInterp.eqRel M) X) (Quot.mk (bisimInterp.eqRel M) Y) ↔ ClassEq M X Y := by
  change Quot.mk (bisimInterp.eqRel M) X = Quot.mk (bisimInterp.eqRel M) Y ↔ ClassEq M X Y
  rw [Quot.eq, ← bisimInterp_eqRel M X Y]
  constructor
  · intro hgen
    induction hgen with
    | rel _ _ hr => exact hr
    | refl a => exact h.1.refl a
    | symm _ _ _ ih => exact h.1.symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact h.1.trans ih1 ih2
  · exact Relation.EqvGen.rel X Y

private theorem quot_mem_iff {M : ClassStruct} (h : bisimInterp.IsCongruence M) (X Y : M.C) :
    (bisimInterp.quotStruct M h).mem (Quot.mk (bisimInterp.eqRel M) X)
      (Quot.mk (bisimInterp.eqRel M) Y) ↔ ClassMem M X Y :=
  bisimInterp_memRel M X Y

private theorem quot_isSet_iff {M : ClassStruct} (hM : ModelsNBGMinusNoExt M)
    (h : bisimInterp.IsCongruence M) (X : M.C) :
    (bisimInterp.quotStruct M h).IsSet (Quot.mk (bisimInterp.eqRel M) X) ↔
      ∃ x : M.C, M.IsSet x ∧ ClassEq M X x := by
  constructor
  · rintro ⟨qY, hmem⟩
    rcases Quot.exists_rep qY with ⟨Y, rfl⟩
    rcases (quot_mem_iff h X Y).mp hmem with ⟨w, hw, _, hXw⟩
    exact ⟨w, hw, hXw⟩
  · rintro ⟨x, hx, hXx⟩
    rcases hM.1 x x hx hx with ⟨p, _, hp⟩
    refine ⟨Quot.mk _ p, (quot_mem_iff h X p).mpr ⟨x, hx, (hp x).mpr (Or.inl rfl), hXx⟩⟩

private theorem translate_eval {M : ClassStruct} (h : bisimInterp.IsCongruence M)
    (φ : Formula) :
    ∀ ρ : ℕ → M.C,
      φ.eval (bisimInterp.quotStruct M h) (fun n => Quot.mk (bisimInterp.eqRel M) (ρ n)) ↔
      (bisimInterp.translate φ).eval M ρ := by
  induction φ with
  | mem x y =>
      intro ρ
      simp only [Formula.eval, Interpretation.translate, bisimInterp]
      rw [formula_eval_subst2 M (closedAt_toFormula closedAt_memP) x y ρ]
      exact (quot_mem_iff h (ρ x) (ρ y)).trans (bisimInterp_memRel M (ρ x) (ρ y)).symm
  | eq x y =>
      intro ρ
      simp only [Formula.eval, Interpretation.translate, bisimInterp]
      rw [formula_eval_subst2 M (closedAt_toFormula closedAt_eqP) x y ρ]
      exact (quot_eq_iff h (ρ x) (ρ y)).trans (bisimInterp_eqRel M (ρ x) (ρ y)).symm
  | falsum => intro _; rfl
  | imp φ ψ ihφ ihψ =>
      intro ρ
      simp only [Formula.eval, Interpretation.translate, ihφ, ihψ]
  | all φ ih =>
      intro ρ
      simp only [Formula.eval, Interpretation.translate]
      constructor
      · intro hall a
        have hcomp : consEnv (Quot.mk (bisimInterp.eqRel M) a)
            (fun n => Quot.mk (bisimInterp.eqRel M) (ρ n)) =
            (fun n => Quot.mk (bisimInterp.eqRel M) (consEnv a ρ n)) := by
          funext n; cases n <;> rfl
        exact (ih (consEnv a ρ)).mp (hcomp ▸ hall (Quot.mk _ a))
      · intro hall q
        rcases Quot.exists_rep q with ⟨a, rfl⟩
        have hcomp : consEnv (Quot.mk (bisimInterp.eqRel M) a)
            (fun n => Quot.mk (bisimInterp.eqRel M) (ρ n)) =
            (fun n => Quot.mk (bisimInterp.eqRel M) (consEnv a ρ n)) := by
          funext n; cases n <;> rfl
        exact hcomp.symm ▸ (ih (consEnv a ρ)).mpr (hall a)

private def translatePred : PredFormula → PredFormula
  | .mem x y => pSubst2 0 x y memP
  | .eq x y => pSubst2 0 x y eqP
  | .falsum => .falsum
  | .imp φ ψ => .imp (translatePred φ) (translatePred ψ)
  | .allSet φ => .allSet (translatePred φ)

private theorem translatePred_eval {M : ClassStruct} (hM : ModelsNBGMinusNoExt M)
    (h : bisimInterp.IsCongruence M) (φ : PredFormula) :
    ∀ ρ : ℕ → M.C,
      φ.eval (bisimInterp.quotStruct M h) (fun n => Quot.mk (bisimInterp.eqRel M) (ρ n)) ↔
      (translatePred φ).eval M ρ := by
  induction φ with
  | mem x y =>
      intro ρ
      simp only [PredFormula.eval, translatePred]
      rw [pred_eval_subst2 M closedAt_memP x y ρ, eval_memP]
      exact quot_mem_iff h (ρ x) (ρ y)
  | eq x y =>
      intro ρ
      simp only [PredFormula.eval, translatePred]
      rw [pred_eval_subst2 M closedAt_eqP x y ρ, eval_eqP]
      exact quot_eq_iff h (ρ x) (ρ y)
  | falsum => intro _; rfl
  | imp φ ψ ihφ ihψ =>
      intro ρ
      simp only [PredFormula.eval, translatePred, ihφ, ihψ]
  | allSet φ ih =>
      intro ρ
      simp only [PredFormula.eval, translatePred]
      constructor
      · intro hall a ha
        have hcomp : consEnv (Quot.mk (bisimInterp.eqRel M) a)
            (fun n => Quot.mk (bisimInterp.eqRel M) (ρ n)) =
            (fun n => Quot.mk (bisimInterp.eqRel M) (consEnv a ρ n)) := by
          funext n; cases n <;> rfl
        have ha' : (bisimInterp.quotStruct M h).IsSet (Quot.mk _ a) :=
          (quot_isSet_iff hM h a).mpr ⟨a, ha, (classEq_equiv M).refl a⟩
        exact (ih (consEnv a ρ)).mp (hcomp ▸ hall (Quot.mk _ a) ha')
      · intro hall q hq
        rcases Quot.exists_rep q with ⟨X, rfl⟩
        rcases (quot_isSet_iff hM h X).mp hq with ⟨a, ha, hXa⟩
        have hqeq : Quot.mk (bisimInterp.eqRel M) X = Quot.mk (bisimInterp.eqRel M) a :=
          (quot_eq_iff h X a).mpr hXa
        rw [hqeq]
        have hcomp : consEnv (Quot.mk (bisimInterp.eqRel M) a)
            (fun n => Quot.mk (bisimInterp.eqRel M) (ρ n)) =
            (fun n => Quot.mk (bisimInterp.eqRel M) (consEnv a ρ n)) := by
          funext n; cases n <;> rfl
        exact hcomp.symm ▸ (ih (consEnv a ρ)).mpr (hall a ha)

private theorem hasReplacement_of_collection {M : ClassStruct} (hComp : HasPredComp M)
    (hSep : HasSeparation M) (hColl : HasCollection M) : HasReplacement M := by
  intro φ ρ a ha hfun
  rcases hComp (pExSet φ) ρ with ⟨DomC, hDomC⟩
  rcases hSep a DomC ha with ⟨a', ha', ha'_mem⟩
  have hprem : ∀ u : M.C, M.mem u a' →
      ∃ v : M.C, M.IsSet v ∧ φ.eval M (consEnv v (consEnv u ρ)) := by
    intro u hu
    exact (eval_pExSet M _ _).mp ((hDomC u).mp ((ha'_mem u).mp hu).2).2
  rcases hColl φ ρ a' ha' hprem with ⟨b₀, hb₀, hb₀_cov⟩
  let ren : ℕ → ℕ := fun i => if i = 0 then 1 else if i = 1 then 0 else i + 1
  let ψ : PredFormula := pExSet (pAnd (.mem 0 2) (pRename ren φ))
  rcases hComp ψ (consEnv a' ρ) with ⟨ImgC, hImgC⟩
  rcases hSep b₀ ImgC hb₀ with ⟨b, hb, hb_mem⟩
  refine ⟨b, hb, fun v => ?_⟩
  constructor
  · intro hvb
    have hvC := ((hb_mem v).mp hvb).2
    rcases (eval_pExSet M _ _).mp ((hImgC v).mp hvC).2 with ⟨u, _, hpair⟩
    rcases (eval_pAnd M _ _ _).mp hpair with ⟨hua', hφ⟩
    have hren : (fun n => consEnv u (consEnv v (consEnv a' ρ)) (ren n)) =
        consEnv v (consEnv u ρ) := by
      funext n; cases n with
      | zero => rfl
      | succ n => cases n <;> rfl
    exact ⟨u, ((ha'_mem u).mp hua').1, isSet_of_mem hvb,
      hren ▸ (eval_rename M ren φ _).mp hφ⟩
  · rintro ⟨u, hua, hv, hφ⟩
    have hua' : M.mem u a' :=
      (ha'_mem u).mpr ⟨hua, (hDomC u).mpr ⟨isSet_of_mem hua, (eval_pExSet M _ _).mpr ⟨v, hv, hφ⟩⟩⟩
    rcases hb₀_cov u hua' with ⟨v₀, hv₀b₀, hφ₀⟩
    have hveq : v = v₀ := hfun u hua v v₀ hv (isSet_of_mem hv₀b₀) hφ hφ₀
    subst hveq
    have hvC : M.mem v ImgC := by
      refine (hImgC v).mpr ⟨hv, (eval_pExSet M _ _).mpr ⟨u, isSet_of_mem hua,
        (eval_pAnd M _ _ _).mpr ⟨hua', ?_⟩⟩⟩
      have hren : (fun n => consEnv u (consEnv v (consEnv a' ρ)) (ren n)) =
          consEnv v (consEnv u ρ) := by
        funext n; cases n with
        | zero => rfl
        | succ n => cases n <;> rfl
      exact (eval_rename M ren φ _).mpr (hren.symm ▸ hφ)
    exact (hb_mem v).mpr ⟨hv₀b₀, hvC⟩

private theorem quot_modelsNBGMinus {M : ClassStruct} (hM : ModelsNBGMinusNoExt M)
    (h : bisimInterp.IsCongruence M) : ModelsNBGMinus (bisimInterp.quotStruct M h) := by
  let Q := bisimInterp.quotStruct M h
  have hPairQ : HasPairing Q := by
    intro qA qB hA hB
    rcases Quot.exists_rep qA with ⟨A, rfl⟩
    rcases Quot.exists_rep qB with ⟨B, rfl⟩
    rcases (quot_isSet_iff hM h A).mp hA with ⟨a, ha, hAa⟩
    rcases (quot_isSet_iff hM h B).mp hB with ⟨b, hb, hBb⟩
    rcases hM.1 a b ha hb with ⟨p, hp, hp_mem⟩
    refine ⟨Quot.mk _ p, (quot_isSet_iff hM h p).mpr ⟨p, hp, (classEq_equiv M).refl p⟩,
      fun qZ => ?_⟩
    rcases Quot.exists_rep qZ with ⟨Z, rfl⟩
    rw [quot_mem_iff h Z p, quot_eq_iff h Z A, quot_eq_iff h Z B]
    constructor
    · rintro ⟨w, _, hwp, hZw⟩
      rcases (hp_mem w).mp hwp with rfl | rfl
      · exact Or.inl ((classEq_equiv M).trans hZw ((classEq_equiv M).symm hAa))
      · exact Or.inr ((classEq_equiv M).trans hZw ((classEq_equiv M).symm hBb))
    · rintro (hZA | hZB)
      · exact ⟨a, ha, (hp_mem a).mpr (Or.inl rfl), (classEq_equiv M).trans hZA hAa⟩
      · exact ⟨b, hb, (hp_mem b).mpr (Or.inr rfl), (classEq_equiv M).trans hZB hBb⟩
  have hUnionQ : HasUnion Q := by
    intro qA hA
    rcases Quot.exists_rep qA with ⟨A, rfl⟩
    rcases (quot_isSet_iff hM h A).mp hA with ⟨a, ha, hAa⟩
    rcases hM.2.1 a ha with ⟨u, hu, hu_mem⟩
    refine ⟨Quot.mk _ u, (quot_isSet_iff hM h u).mpr ⟨u, hu, (classEq_equiv M).refl u⟩,
      fun qZ => ?_⟩
    rcases Quot.exists_rep qZ with ⟨Z, rfl⟩
    rw [quot_mem_iff h Z u]
    constructor
    · rintro ⟨w, hw, hwu, hZw⟩
      rcases (hu_mem w).mp hwu with ⟨y, hya, hwy⟩
      refine ⟨Quot.mk _ y, ?_, ?_⟩
      · rw [quot_mem_iff h y A]
        rcases (hAa y (isSet_of_mem hya)).mpr ⟨y, hya, setBisim_refl hM (isSet_of_mem hya)⟩ with
          ⟨y', hy'A, hyy'⟩
        exact ⟨y', isSet_of_mem hy'A, hy'A,
          (classEq_iff_setBisim hM (isSet_of_mem hya) (isSet_of_mem hy'A)).mpr hyy'⟩
      · exact (quot_mem_iff h Z y).mpr ⟨w, hw, hwy, hZw⟩
    · rintro ⟨qY, hYA, hZY⟩
      rcases Quot.exists_rep qY with ⟨Y, rfl⟩
      rcases (quot_mem_iff h Y A).mp hYA with ⟨y, hy, hyA, hYy⟩
      rcases (hAa y hy).mp ⟨y, hyA, setBisim_refl hM hy⟩ with ⟨y', hy'a, hyy'⟩
      have hYy' : ClassEq M Y y' :=
        (classEq_equiv M).trans hYy ((classEq_iff_setBisim hM hy (isSet_of_mem hy'a)).mpr hyy')
      have hZY' : ClassMem M Z y' :=
        (bisimInterp_memRel M Z y').mp
          ((h.2 Z Z Y y' (h.1.refl Z) ((bisimInterp_eqRel M Y y').mpr hYy')).mp
            ((bisimInterp_memRel M Z Y).mpr ((quot_mem_iff h Z Y).mp hZY)))
      rcases hZY' with ⟨w, hw, hwy', hZw⟩
      exact ⟨w, hw, (hu_mem w).mpr ⟨y', hy'a, hwy'⟩, hZw⟩
  have hInfQ : HasInfinity Q := by
    rcases hM.2.2.1 with ⟨I, hI, ⟨e, heI, hez⟩, hIsucc⟩
    refine ⟨Quot.mk _ I, (quot_isSet_iff hM h I).mpr ⟨I, hI, (classEq_equiv M).refl I⟩, ?_, ?_⟩
    · refine ⟨Quot.mk _ e, (quot_mem_iff h e I).mpr ⟨e, hez.1, heI, (classEq_equiv M).refl e⟩,
        (quot_isSet_iff hM h e).mpr ⟨e, hez.1, (classEq_equiv M).refl e⟩, fun qZ hZe => ?_⟩
      rcases Quot.exists_rep qZ with ⟨Z, rfl⟩
      rcases (quot_mem_iff h Z e).mp hZe with ⟨w, _, hwe, _⟩
      exact hez.2 w hwe
    · intro qX hXI
      rcases Quot.exists_rep qX with ⟨X, rfl⟩
      rcases (quot_mem_iff h X I).mp hXI with ⟨x, hx, hxI, hXx⟩
      rcases hIsucc x hxI with ⟨y, hyI, hys⟩
      refine ⟨Quot.mk _ y,
        (quot_mem_iff h y I).mpr ⟨y, hys.1, hyI, (classEq_equiv M).refl y⟩,
        (quot_isSet_iff hM h y).mpr ⟨y, hys.1, (classEq_equiv M).refl y⟩, fun qZ => ?_⟩
      rcases Quot.exists_rep qZ with ⟨Z, rfl⟩
      rw [quot_mem_iff h Z y, quot_mem_iff h Z X, quot_eq_iff h Z X]
      constructor
      · rintro ⟨w, hw, hwy, hZw⟩
        rcases (hys.2 w).mp hwy with hwx | rfl
        · left
          exact (bisimInterp_memRel M Z X).mp
            ((h.2 Z Z x X (h.1.refl Z)
              ((bisimInterp_eqRel M x X).mpr ((classEq_equiv M).symm hXx))).mp
              ((bisimInterp_memRel M Z x).mpr ⟨w, hw, hwx, hZw⟩))
        · right; exact (classEq_equiv M).trans hZw ((classEq_equiv M).symm hXx)
      · rintro (hZX | hZX)
        · have hZx : ClassMem M Z x :=
            (bisimInterp_memRel M Z x).mp
              ((h.2 Z Z X x (h.1.refl Z) ((bisimInterp_eqRel M X x).mpr hXx)).mp
                ((bisimInterp_memRel M Z X).mpr hZX))
          rcases hZx with ⟨w, hw, hwx, hZw⟩
          exact ⟨w, hw, (hys.2 w).mpr (Or.inl hwx), hZw⟩
        · exact ⟨x, hx, (hys.2 x).mpr (Or.inr rfl), (classEq_equiv M).trans hZX hXx⟩
  have hFoundQ : HasFoundation Q := by
    intro qC ⟨qX, hXC⟩
    rcases Quot.exists_rep qC with ⟨C, rfl⟩
    rcases Quot.exists_rep qX with ⟨X, rfl⟩
    rcases (quot_mem_iff h X C).mp hXC with ⟨x₀, hx₀, hx₀C, _⟩
    let φSat : PredFormula := pExSet (pAnd (.mem 0 2) (bisimP 1 0))
    rcases hM.2.2.2.2.1 φSat (fun _ => C) with ⟨SatC, hSatC⟩
    have hSat_iff : ∀ z : M.C, M.mem z SatC ↔
        M.IsSet z ∧ ∃ w : M.C, M.mem w C ∧ SetBisim M z w := by
      intro z
      rw [hSatC z]
      constructor
      · rintro ⟨hz, hφ⟩
        rcases (eval_pExSet M _ _).mp hφ with ⟨w, hw, hpair⟩
        rcases (eval_pAnd M _ _ _).mp hpair with ⟨hwC, hbw⟩
        exact ⟨hz, w, hwC, (eval_bisimP M _ 1 0 hz hw).mp hbw⟩
      · rintro ⟨hz, w, hwC, hzw⟩
        exact ⟨hz, (eval_pExSet M _ _).mpr ⟨w, isSet_of_mem hwC,
          (eval_pAnd M _ _ _).mpr ⟨hwC, (eval_bisimP M _ 1 0 hz (isSet_of_mem hwC)).mpr hzw⟩⟩⟩
    have hx₀Sat : M.mem x₀ SatC := (hSat_iff x₀).mpr ⟨hx₀, x₀, hx₀C, setBisim_refl hM hx₀⟩
    rcases hM.2.2.2.1 SatC ⟨x₀, hx₀Sat⟩ with ⟨m, hmSat, hmin⟩
    rcases (hSat_iff m).mp hmSat with ⟨hm, w₀, hw₀C, hmw₀⟩
    refine ⟨Quot.mk _ m, (quot_mem_iff h m C).mpr
      ⟨w₀, isSet_of_mem hw₀C, hw₀C,
        (classEq_iff_setBisim hM hm (isSet_of_mem hw₀C)).mpr hmw₀⟩, fun qY hYm hYC => ?_⟩
    rcases Quot.exists_rep qY with ⟨Y, rfl⟩
    rcases (quot_mem_iff h Y m).mp hYm with ⟨y, hy, hym, hYy⟩
    rcases (quot_mem_iff h Y C).mp hYC with ⟨w, hw, hwC, hYw⟩
    have hyw : SetBisim M y w :=
      (classEq_iff_setBisim hM hy hw).mp
        ((classEq_equiv M).trans ((classEq_equiv M).symm hYy) hYw)
    exact hmin y hym ((hSat_iff y).mpr ⟨hy, w, hwC, hyw⟩)
  have hCompQ : HasPredComp Q := by
    intro φ ρQ
    let ρ : ℕ → M.C := fun n => Classical.choose (Quot.exists_rep (ρQ n))
    have hρ : ∀ n : ℕ, Quot.mk (bisimInterp.eqRel M) (ρ n) = ρQ n :=
      fun n => Classical.choose_spec (Quot.exists_rep (ρQ n))
    rcases hM.2.2.2.2.1 (translatePred φ) ρ with ⟨Y, hY⟩
    refine ⟨Quot.mk _ Y, fun qA => ?_⟩
    rcases Quot.exists_rep qA with ⟨A, rfl⟩
    have hLift : ∀ a : M.C,
        consEnv (Quot.mk (bisimInterp.eqRel M) a) ρQ =
        (fun n => Quot.mk (bisimInterp.eqRel M) (consEnv a ρ n)) := by
      intro a; funext n; cases n with
      | zero => rfl
      | succ n => exact (hρ n).symm
    constructor
    · intro hAY
      rcases (quot_mem_iff h A Y).mp hAY with ⟨a, ha, haY, hAa⟩
      have hφa := ((hY a).mp haY).2
      have hqeq : Quot.mk (bisimInterp.eqRel M) A = Quot.mk (bisimInterp.eqRel M) a :=
        (quot_eq_iff h A a).mpr hAa
      refine ⟨(quot_isSet_iff hM h A).mpr ⟨a, ha, hAa⟩, ?_⟩
      rw [hqeq]
      exact (hLift a).symm ▸ (translatePred_eval hM h φ (consEnv a ρ)).mpr hφa
    · rintro ⟨hAs, hφA⟩
      rcases (quot_isSet_iff hM h A).mp hAs with ⟨a, ha, hAa⟩
      have hqeq : Quot.mk (bisimInterp.eqRel M) A = Quot.mk (bisimInterp.eqRel M) a :=
        (quot_eq_iff h A a).mpr hAa
      rw [hqeq] at hφA
      have haY : M.mem a Y :=
        (hY a).mpr ⟨ha, (translatePred_eval hM h φ (consEnv a ρ)).mp (hLift a ▸ hφA)⟩
      exact (quot_mem_iff h A Y).mpr ⟨a, ha, haY, hAa⟩
  have hSepQ : HasSeparation Q := by
    intro qA qX hA
    rcases Quot.exists_rep qA with ⟨A, rfl⟩
    rcases Quot.exists_rep qX with ⟨X, rfl⟩
    rcases (quot_isSet_iff hM h A).mp hA with ⟨a, ha, hAa⟩
    let φSat : PredFormula := pExSet (pAnd (.mem 0 2) (bisimP 1 0))
    rcases hM.2.2.2.2.1 φSat (fun _ => X) with ⟨SatX, hSatX⟩
    rcases hM.2.2.2.2.2.1 a SatX ha with ⟨b, hb, hb_mem⟩
    refine ⟨Quot.mk _ b, (quot_isSet_iff hM h b).mpr ⟨b, hb, (classEq_equiv M).refl b⟩,
      fun qZ => ?_⟩
    rcases Quot.exists_rep qZ with ⟨Z, rfl⟩
    rw [quot_mem_iff h Z b, quot_mem_iff h Z A, quot_mem_iff h Z X]
    constructor
    · rintro ⟨z, hz, hzb, hZz⟩
      rcases (hb_mem z).mp hzb with ⟨hza, hzSat⟩
      rcases (eval_pExSet M _ _).mp ((hSatX z).mp hzSat).2 with ⟨w, hw, hpair⟩
      rcases (eval_pAnd M _ _ _).mp hpair with ⟨hwX, hzw⟩
      have hZA : ClassMem M Z A :=
        (bisimInterp_memRel M Z A).mp
          ((h.2 Z Z a A (h.1.refl Z)
            ((bisimInterp_eqRel M a A).mpr ((classEq_equiv M).symm hAa))).mp
            ((bisimInterp_memRel M Z a).mpr ⟨z, hz, hza, hZz⟩))
      have hZX : ClassMem M Z X :=
        ⟨w, hw, hwX, (classEq_equiv M).trans hZz
          ((classEq_iff_setBisim hM hz hw).mpr ((eval_bisimP M _ 1 0 hz hw).mp hzw))⟩
      exact ⟨hZA, hZX⟩
    · rintro ⟨hZA, hZX⟩
      have hZa : ClassMem M Z a :=
        (bisimInterp_memRel M Z a).mp
          ((h.2 Z Z A a (h.1.refl Z) ((bisimInterp_eqRel M A a).mpr hAa)).mp
            ((bisimInterp_memRel M Z A).mpr hZA))
      rcases hZa with ⟨z, hz, hza, hZz⟩
      rcases hZX with ⟨w, hw, hwX, hZw⟩
      have hzw : SetBisim M z w :=
        (classEq_iff_setBisim hM hz hw).mp
          ((classEq_equiv M).trans ((classEq_equiv M).symm hZz) hZw)
      have hzSat : M.mem z SatX := (hSatX z).mpr ⟨hz, (eval_pExSet M _ _).mpr ⟨w, hw,
        (eval_pAnd M _ _ _).mpr ⟨hwX, (eval_bisimP M _ 1 0 hz hw).mpr hzw⟩⟩⟩
      exact ⟨z, hz, (hb_mem z).mpr ⟨hza, hzSat⟩, hZz⟩
  have hCollQ : HasCollection Q := by
    intro φ ρQ qA hA hprem
    rcases Quot.exists_rep qA with ⟨A, rfl⟩
    rcases (quot_isSet_iff hM h A).mp hA with ⟨a, ha, hAa⟩
    let ρ : ℕ → M.C := fun n => Classical.choose (Quot.exists_rep (ρQ n))
    have hρ : ∀ n : ℕ, Quot.mk (bisimInterp.eqRel M) (ρ n) = ρQ n :=
      fun n => Classical.choose_spec (Quot.exists_rep (ρQ n))
    have hLift2 : ∀ v u : M.C,
        consEnv (Quot.mk (bisimInterp.eqRel M) v) (consEnv (Quot.mk (bisimInterp.eqRel M) u) ρQ) =
        (fun n => Quot.mk (bisimInterp.eqRel M) (consEnv v (consEnv u ρ) n)) := by
      intro v u; funext n; cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => exact (hρ n).symm
    have hpremM : ∀ u : M.C, M.mem u a →
        ∃ v : M.C, M.IsSet v ∧ (translatePred φ).eval M (consEnv v (consEnv u ρ)) := by
      intro u hua
      have huA : Q.mem (Quot.mk _ u) (Quot.mk _ A) := by
        have hqeq : Quot.mk (bisimInterp.eqRel M) A = Quot.mk (bisimInterp.eqRel M) a :=
          (quot_eq_iff h A a).mpr hAa
        rw [hqeq]
        exact (quot_mem_iff h u a).mpr ⟨u, isSet_of_mem hua, hua, (classEq_equiv M).refl u⟩
      rcases hprem (Quot.mk _ u) huA with ⟨qV, hVs, hφV⟩
      rcases Quot.exists_rep qV with ⟨V, rfl⟩
      rcases (quot_isSet_iff hM h V).mp hVs with ⟨v, hv, hVv⟩
      have hqV : Quot.mk (bisimInterp.eqRel M) V = Quot.mk (bisimInterp.eqRel M) v :=
        (quot_eq_iff h V v).mpr hVv
      rw [hqV] at hφV
      exact ⟨v, hv, (translatePred_eval hM h φ (consEnv v (consEnv u ρ))).mp (hLift2 v u ▸ hφV)⟩
    rcases hM.2.2.2.2.2.2 (translatePred φ) ρ a ha hpremM with ⟨b, hb, hbcov⟩
    refine ⟨Quot.mk _ b, (quot_isSet_iff hM h b).mpr ⟨b, hb, (classEq_equiv M).refl b⟩,
      fun qU hUA => ?_⟩
    rcases Quot.exists_rep qU with ⟨U, rfl⟩
    have hqA : Quot.mk (bisimInterp.eqRel M) A = Quot.mk (bisimInterp.eqRel M) a :=
      (quot_eq_iff h A a).mpr hAa
    rw [hqA] at hUA
    rcases (quot_mem_iff h U a).mp hUA with ⟨u, hu, hua, hUu⟩
    rcases hbcov u hua with ⟨v, hvb, hφv⟩
    have hqU : Quot.mk (bisimInterp.eqRel M) U = Quot.mk (bisimInterp.eqRel M) u :=
      (quot_eq_iff h U u).mpr hUu
    refine ⟨Quot.mk _ v, (quot_mem_iff h v b).mpr
      ⟨v, isSet_of_mem hvb, hvb, (classEq_equiv M).refl v⟩, ?_⟩
    rw [hqU]
    exact (hLift2 v u).symm ▸ (translatePred_eval hM h φ (consEnv v (consEnv u ρ))).mpr hφv
  have hExtQ : HasExtensionality Q := by
    intro qX qY hext
    rcases Quot.exists_rep qX with ⟨X, rfl⟩
    rcases Quot.exists_rep qY with ⟨Y, rfl⟩
    refine (quot_eq_iff h X Y).mpr fun z hz => ?_
    have hziff := hext (Quot.mk _ z)
    rw [quot_mem_iff h z X, quot_mem_iff h z Y] at hziff
    constructor
    · rintro ⟨w, hwX, hzw⟩
      rcases hziff.mp ⟨w, isSet_of_mem hwX, hwX,
        (classEq_iff_setBisim hM hz (isSet_of_mem hwX)).mpr hzw⟩ with ⟨w', hw', hw'Y, hzw'⟩
      exact ⟨w', hw'Y, (classEq_iff_setBisim hM hz hw').mp hzw'⟩
    · rintro ⟨w, hwY, hzw⟩
      rcases hziff.mpr ⟨w, isSet_of_mem hwY, hwY,
        (classEq_iff_setBisim hM hz (isSet_of_mem hwY)).mpr hzw⟩ with ⟨w', hw', hw'X, hzw'⟩
      exact ⟨w', hw'X, (classEq_iff_setBisim hM hz hw').mp hzw'⟩
  have hNoExtQ : ModelsNBGMinusNoExt Q :=
    ⟨hPairQ, hUnionQ, hInfQ, hFoundQ, hCompQ, hSepQ, hCollQ⟩
  exact ⟨hNoExtQ, hasReplacement_of_collection hCompQ hSepQ hCollQ, hExtQ⟩

/-! ## Section 5: Gödel's Replacement + Global Well-Ordering formulation -/

private theorem collection_of_repl_and_wo {M : ClassStruct}
    (hR : ModelsNBGMinusReplNoExt M) (hWO : HasGlobalWO M) : HasCollection M := by
  rcases hWO with ⟨W, hirr, htrans, htri, hwf⟩
  have hComp := hR.2.2.2.2.1
  have hRepl := hR.2.2.2.2.2.2
  intro φ ρ a ha hprem
  let r1 : ℕ → ℕ := fun i => if i < 2 then i else i + 1
  let r2 : ℕ → ℕ := fun i => if i = 0 then 0 else if i = 1 then 2 else i + 2
  let ψ : PredFormula :=
    pAnd (pRename r1 φ)
      (.allSet (.imp (pRename r2 φ)
        (pOr (pExSet (pAnd (.mem 0 4) (isKPairP 0 2 1))) (.eq 1 0))))
  have hψ_iff : ∀ u v : M.C, M.IsSet v →
      (ψ.eval M (consEnv v (consEnv u (consEnv W ρ))) ↔
        φ.eval M (consEnv v (consEnv u ρ)) ∧
        ∀ v' : M.C, M.IsSet v' → φ.eval M (consEnv v' (consEnv u ρ)) →
          (∃ p : M.C, M.mem p W ∧ M.IsKPair p v v') ∨ v = v') := by
    intro u v hv
    have hr1 : (fun n => consEnv v (consEnv u (consEnv W ρ)) (r1 n)) =
        consEnv v (consEnv u ρ) := by
      funext n; cases n with
      | zero => rfl
      | succ n => cases n <;> rfl
    have hr2 : ∀ v' : M.C,
        (fun n => consEnv v' (consEnv v (consEnv u (consEnv W ρ))) (r2 n)) =
        consEnv v' (consEnv u ρ) := by
      intro v'; funext n; cases n with
      | zero => rfl
      | succ n => cases n <;> rfl
    simp only [ψ, eval_pAnd, PredFormula.eval, eval_pOr, eval_pExSet, eval_rename, hr1]
    constructor
    · rintro ⟨hφ, hmin⟩
      refine ⟨hφ, fun v' hv' hφ' => ?_⟩
      rcases hmin v' hv' ((hr2 v').symm ▸ hφ') with ⟨p, hp, hpW, hkp⟩ | heq
      · exact Or.inl ⟨p, hpW, (eval_isKPairP M _ 0 2 1 hp hv hv').mp hkp⟩
      · exact Or.inr heq
    · rintro ⟨hφ, hmin⟩
      refine ⟨hφ, fun v' hv' hφ' => ?_⟩
      rcases hmin v' hv' ((hr2 v') ▸ hφ') with ⟨p, hpW, hkp⟩ | heq
      · exact Or.inl ⟨p, hkp.1, hpW, (eval_isKPairP M _ 0 2 1 hkp.1 hv hv').mpr hkp⟩
      · exact Or.inr heq
  have hfun : ∀ u : M.C, M.mem u a → ∀ v₁ v₂ : M.C, M.IsSet v₁ → M.IsSet v₂ →
      ψ.eval M (consEnv v₁ (consEnv u (consEnv W ρ))) →
      ψ.eval M (consEnv v₂ (consEnv u (consEnv W ρ))) → v₁ = v₂ := by
    intro u _ v₁ v₂ hv₁ hv₂ h1 h2
    rcases (hψ_iff u v₁ hv₁).mp h1 with ⟨hφ₁, hm₁⟩
    rcases (hψ_iff u v₂ hv₂).mp h2 with ⟨hφ₂, hm₂⟩
    rcases hm₁ v₂ hv₂ hφ₂ with hlt12 | heq
    · rcases hm₂ v₁ hv₁ hφ₁ with hlt21 | heq'
      · exact False.elim (hirr v₁ hv₁ (htrans v₁ v₂ v₁ hv₁ hv₂ hv₁ hlt12 hlt21))
      · exact heq'.symm
    · exact heq
  rcases hRepl ψ (consEnv W ρ) a ha hfun with ⟨b, hb, hb_mem⟩
  refine ⟨b, hb, fun u hua => ?_⟩
  rcases hComp φ (consEnv u ρ) with ⟨Cu, hCu⟩
  rcases hprem u hua with ⟨v₀, hv₀, hφ₀⟩
  rcases hwf Cu ⟨v₀, (hCu v₀).mpr ⟨hv₀, hφ₀⟩⟩ with ⟨v, hvCu, hvmin⟩
  rcases (hCu v).mp hvCu with ⟨hv, hφv⟩
  have hψv : ψ.eval M (consEnv v (consEnv u (consEnv W ρ))) := by
    refine (hψ_iff u v hv).mpr ⟨hφv, fun v' hv' hφ' => ?_⟩
    rcases htri v v' hv hv' with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr heq
    · exact False.elim (hvmin v' ((hCu v').mpr ⟨hv', hφ'⟩) hgt)
  exact ⟨v, (hb_mem v).mpr ⟨u, hua, hv, hψv⟩, hφv⟩

private theorem quot_isKPair_of_isKPair {M : ClassStruct} (hM : ModelsNBGMinusNoExt M)
    (h : bisimInterp.IsCongruence M) {p a b : M.C} (hkp : M.IsKPair p a b) :
    (bisimInterp.quotStruct M h).IsKPair (Quot.mk _ p) (Quot.mk _ a) (Quot.mk _ b) := by
  rcases hkp with ⟨hp, u, v, ⟨_, hp_mem⟩, ⟨hu, hu_mem⟩, ⟨hv, hv_mem⟩⟩
  refine ⟨(quot_isSet_iff hM h p).mpr ⟨p, hp, (classEq_equiv M).refl p⟩,
    Quot.mk _ u, Quot.mk _ v,
    ⟨(quot_isSet_iff hM h p).mpr ⟨p, hp, (classEq_equiv M).refl p⟩, fun qZ => ?_⟩,
    ⟨(quot_isSet_iff hM h u).mpr ⟨u, hu, (classEq_equiv M).refl u⟩, fun qZ => ?_⟩,
    ⟨(quot_isSet_iff hM h v).mpr ⟨v, hv, (classEq_equiv M).refl v⟩, fun qZ => ?_⟩⟩
  · rcases Quot.exists_rep qZ with ⟨Z, rfl⟩
    rw [quot_mem_iff h Z p, quot_eq_iff h Z u, quot_eq_iff h Z v]
    constructor
    · rintro ⟨w, _, hwp, hZw⟩
      rcases (hp_mem w).mp hwp with rfl | rfl
      · exact Or.inl hZw
      · exact Or.inr hZw
    · rintro (hZu | hZv)
      · exact ⟨u, hu, (hp_mem u).mpr (Or.inl rfl), hZu⟩
      · exact ⟨v, hv, (hp_mem v).mpr (Or.inr rfl), hZv⟩
  · rcases Quot.exists_rep qZ with ⟨Z, rfl⟩
    rw [quot_mem_iff h Z u, quot_eq_iff h Z a]
    constructor
    · rintro ⟨w, _, hwu, hZw⟩; rw [(hu_mem w).mp hwu] at hZw; exact hZw
    · intro hZa; exact ⟨a, isSet_of_mem ((hu_mem a).mpr rfl), (hu_mem a).mpr rfl, hZa⟩
  · rcases Quot.exists_rep qZ with ⟨Z, rfl⟩
    rw [quot_mem_iff h Z v, quot_eq_iff h Z a, quot_eq_iff h Z b]
    constructor
    · rintro ⟨w, _, hwv, hZw⟩
      rcases (hv_mem w).mp hwv with rfl | rfl
      · exact Or.inl hZw
      · exact Or.inr hZw
    · rintro (hZa | hZb)
      · exact ⟨a, isSet_of_mem ((hv_mem a).mpr (Or.inl rfl)), (hv_mem a).mpr (Or.inl rfl), hZa⟩
      · exact ⟨b, isSet_of_mem ((hv_mem b).mpr (Or.inr rfl)), (hv_mem b).mpr (Or.inr rfl), hZb⟩

private theorem quot_hasGlobalWO {M : ClassStruct} (hM : ModelsNBGMinusNoExt M)
    (h : bisimInterp.IsCongruence M) (hWO : HasGlobalWO M) :
    HasGlobalWO (bisimInterp.quotStruct M h) := by
  let Q := bisimInterp.quotStruct M h
  rcases hWO with ⟨W, hirr, htrans, htri, hwf⟩
  let ltM : M.C → M.C → Prop := fun x y => ∃ p : M.C, M.mem p W ∧ M.IsKPair p x y
  let isMinRep : M.C → M.C → Prop := fun x₀ x =>
    SetBisim M x₀ x ∧ ∀ x' : M.C, SetBisim M x' x → ltM x₀ x' ∨ x₀ = x'
  let ltStar : M.C → M.C → Prop := fun x y =>
    ∃ x₀ : M.C, M.IsSet x₀ ∧ isMinRep x₀ x ∧ ∀ y₀ : M.C, SetBisim M y₀ y → ltM x₀ y₀
  have hMinEx : ∀ x : M.C, M.IsSet x → ∃ x₀ : M.C, M.IsSet x₀ ∧ isMinRep x₀ x := by
    intro x hx
    rcases hM.2.2.2.2.1 (bisimP 0 1) (fun _ => x) with ⟨Cx, hCx⟩
    have hCx_iff : ∀ z : M.C, M.mem z Cx ↔ SetBisim M z x := fun z => by
      rw [hCx z]
      exact ⟨fun ⟨hz, hb⟩ => (eval_bisimP M _ 0 1 hz hx).mp hb,
        fun hb => ⟨hb.1, (eval_bisimP M _ 0 1 hb.1 hx).mpr hb⟩⟩
    rcases hwf Cx ⟨x, (hCx_iff x).mpr (setBisim_refl hM hx)⟩ with ⟨x₀, hx₀C, hmin⟩
    have hx₀b : SetBisim M x₀ x := (hCx_iff x₀).mp hx₀C
    refine ⟨x₀, hx₀b.1, hx₀b, fun x' hx' => ?_⟩
    rcases htri x₀ x' hx₀b.1 hx'.1 with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr heq
    · exact False.elim (hmin x' ((hCx_iff x').mpr hx') hgt)
  have hMinUniq : ∀ x x₁ x₂ : M.C, isMinRep x₁ x → isMinRep x₂ x → x₁ = x₂ := by
    intro x x₁ x₂ ⟨hb₁, hm₁⟩ ⟨hb₂, hm₂⟩
    rcases hm₁ x₂ hb₂ with h12 | heq
    · rcases hm₂ x₁ hb₁ with h21 | heq'
      · exact False.elim (hirr x₁ hb₁.1 (htrans x₁ x₂ x₁ hb₁.1 hb₂.1 hb₁.1 h12 h21))
      · exact heq'.symm
    · exact heq
  have hltStar_iff : ∀ x y x₀ y₀ : M.C, isMinRep x₀ x → isMinRep y₀ y →
      (ltStar x y ↔ ltM x₀ y₀) := by
    intro x y x₀ y₀ hx₀ hy₀
    constructor
    · rintro ⟨x₁, _, hx₁, hlt⟩
      rw [hMinUniq x x₁ x₀ hx₁ hx₀] at hlt
      exact hlt y₀ hy₀.1
    · intro hlt
      refine ⟨x₀, hx₀.1.1, hx₀, fun y₁ hy₁ => ?_⟩
      rcases hy₀.2 y₁ hy₁ with h01 | rfl
      · exact htrans x₀ y₀ y₁ hx₀.1.1 hy₀.1.1 hy₁.1 hlt h01
      · exact hlt
  have hltStar_congr : ∀ x x' y y' : M.C, SetBisim M x x' → SetBisim M y y' →
      ltStar x y → ltStar x' y' := by
    rintro x x' y y' hxx' hyy' ⟨x₀, hx₀s, ⟨hb₀, hm₀⟩, hlt⟩
    refine ⟨x₀, hx₀s, ⟨setBisim_trans hM hb₀ hxx',
      fun z hz => hm₀ z (setBisim_trans hM hz (setBisim_symm hM hxx'))⟩,
      fun y₀ hy₀ => hlt y₀ (setBisim_trans hM hy₀ (setBisim_symm hM hyy'))⟩
  let ltP (a b w : ℕ) : PredFormula := pExSet (pAnd (.mem 0 (w + 1)) (isKPairP 0 (a + 1) (b + 1)))
  let isMinP (x0 x w : ℕ) : PredFormula :=
    pAnd (bisimP x0 x) (.allSet (.imp (bisimP 0 (x + 1))
      (pOr (ltP (x0 + 1) 0 (w + 1)) (.eq (x0 + 1) 0))))
  let ltStarP (x y w : ℕ) : PredFormula :=
    pExSet (pAnd (isMinP 0 (x + 1) (w + 1))
      (.allSet (.imp (bisimP 0 (y + 2)) (ltP 1 0 (w + 2)))))
  let φW : PredFormula :=
    pExSet (pExSet (pAnd (isKPairP 2 1 0) (ltStarP 1 0 3)))
  rcases hM.2.2.2.2.1 φW (fun _ => W) with ⟨Wstar, hWstar⟩
  have hWstar_iff : ∀ p : M.C, M.mem p Wstar ↔
      ∃ x y : M.C, M.IsKPair p x y ∧ ltStar x y := by
    intro p
    rw [hWstar p]
    simp only [φW, ltStarP, isMinP, ltP, eval_pExSet, eval_pAnd, PredFormula.eval, eval_pOr]
    constructor
    · rintro ⟨hp, x, hx, y, hy, hkp, x₀, hx₀, ⟨hbx₀, hm₀⟩, hlt⟩
      refine ⟨x, y, (eval_isKPairP M _ 2 1 0 hp hx hy).mp hkp, x₀, hx₀,
        ⟨(eval_bisimP M _ 0 2 hx₀ hx).mp hbx₀, fun x' hx' => ?_⟩, fun y₀ hy₀ => ?_⟩
      · rcases hm₀ x' hx'.1 ((eval_bisimP M _ 0 3 hx'.1 hx).mpr hx') with ⟨q, hq, hqW, hkq⟩ | heq
        · exact Or.inl ⟨q, hqW, (eval_isKPairP M _ 0 2 1 hq hx₀ hx'.1).mp hkq⟩
        · exact Or.inr heq
      · rcases hlt y₀ hy₀.1 ((eval_bisimP M _ 0 2 hy₀.1 hy).mpr hy₀) with ⟨q, hq, hqW, hkq⟩
        exact ⟨q, hqW, (eval_isKPairP M _ 0 2 1 hq hx₀ hy₀.1).mp hkq⟩
    · rintro ⟨x, y, hkp, x₀, hx₀, ⟨hbx₀, hm₀⟩, hlt⟩
      have hx := kpair_isSet_left hkp
      have hy := kpair_isSet_right hkp
      refine ⟨hkp.1, x, hx, y, hy, (eval_isKPairP M _ 2 1 0 hkp.1 hx hy).mpr hkp,
        x₀, hx₀, ⟨(eval_bisimP M _ 0 2 hx₀ hx).mpr hbx₀, fun x' hx' hbx' => ?_⟩,
        fun y₀ hy₀ hby₀ => ?_⟩
      · rcases hm₀ x' ((eval_bisimP M _ 0 3 hx' hx).mp hbx') with ⟨q, hqW, hkq⟩ | heq
        · exact Or.inl ⟨q, hkq.1, hqW, (eval_isKPairP M _ 0 2 1 hkq.1 hx₀ hx').mpr hkq⟩
        · exact Or.inr heq
      · rcases hlt y₀ ((eval_bisimP M _ 0 2 hy₀ hy).mp hby₀) with ⟨q, hqW, hkq⟩
        exact ⟨q, hkq.1, hqW, (eval_isKPairP M _ 0 2 1 hkq.1 hx₀ hy₀).mpr hkq⟩
  have hltQ_iff : ∀ x y : M.C, M.IsSet x → M.IsSet y →
      ((∃ qP : Q.C, Q.mem qP (Quot.mk _ Wstar) ∧ Q.IsKPair qP (Quot.mk _ x) (Quot.mk _ y)) ↔
        ltStar x y) := by
    intro x y hx hy
    constructor
    · rintro ⟨qP, hPW, hkpQ⟩
      rcases Quot.exists_rep qP with ⟨P, rfl⟩
      rcases (quot_mem_iff h P Wstar).mp hPW with ⟨p, _, hpW, hPp⟩
      rcases (hWstar_iff p).mp hpW with ⟨x', y', hkp', hlt'⟩
      have hqP : Quot.mk (bisimInterp.eqRel M) P = Quot.mk (bisimInterp.eqRel M) p :=
        (quot_eq_iff h P p).mpr hPp
      rw [hqP] at hkpQ
      rcases kpair_unique hkpQ (quot_isKPair_of_isKPair hM h hkp') with ⟨hxQ, hyQ⟩
      have hxx' := (classEq_iff_setBisim hM hx (kpair_isSet_left hkp')).mp
        ((quot_eq_iff h x x').mp hxQ)
      have hyy' := (classEq_iff_setBisim hM hy (kpair_isSet_right hkp')).mp
        ((quot_eq_iff h y y').mp hyQ)
      exact hltStar_congr x' x y' y (setBisim_symm hM hxx') (setBisim_symm hM hyy') hlt'
    · intro hlt
      rcases exists_kpair hM.1 hx hy with ⟨p, hkp⟩
      have hpW : M.mem p Wstar := (hWstar_iff p).mpr ⟨x, y, hkp, hlt⟩
      exact ⟨Quot.mk _ p,
        (quot_mem_iff h p Wstar).mpr ⟨p, hkp.1, hpW, (classEq_equiv M).refl p⟩,
        quot_isKPair_of_isKPair hM h hkp⟩
  refine ⟨Quot.mk _ Wstar, ?_, ?_, ?_, ?_⟩
  · intro qX hX
    rcases Quot.exists_rep qX with ⟨X, rfl⟩
    rcases (quot_isSet_iff hM h X).mp hX with ⟨x, hx, hXx⟩
    have hqX : Quot.mk (bisimInterp.eqRel M) X = Quot.mk (bisimInterp.eqRel M) x :=
      (quot_eq_iff h X x).mpr hXx
    rw [hqX]
    intro hlt
    rcases hMinEx x hx with ⟨x₀, hx₀s, hx₀⟩
    exact hirr x₀ hx₀s ((hltStar_iff x x x₀ x₀ hx₀ hx₀).mp ((hltQ_iff x x hx hx).mp hlt))
  · intro qX qY qZ hX hY hZ hXY hYZ
    rcases Quot.exists_rep qX with ⟨X, rfl⟩
    rcases Quot.exists_rep qY with ⟨Y, rfl⟩
    rcases Quot.exists_rep qZ with ⟨Z, rfl⟩
    rcases (quot_isSet_iff hM h X).mp hX with ⟨x, hx, hXx⟩
    rcases (quot_isSet_iff hM h Y).mp hY with ⟨y, hy, hYy⟩
    rcases (quot_isSet_iff hM h Z).mp hZ with ⟨z, hz, hZz⟩
    rw [(quot_eq_iff h X x).mpr hXx, (quot_eq_iff h Y y).mpr hYy] at hXY
    rw [(quot_eq_iff h Y y).mpr hYy, (quot_eq_iff h Z z).mpr hZz] at hYZ
    rw [(quot_eq_iff h X x).mpr hXx, (quot_eq_iff h Z z).mpr hZz]
    rcases hMinEx x hx with ⟨x₀, hx₀s, hx₀⟩
    rcases hMinEx y hy with ⟨y₀, hy₀s, hy₀⟩
    rcases hMinEx z hz with ⟨z₀, hz₀s, hz₀⟩
    exact (hltQ_iff x z hx hz).mpr ((hltStar_iff x z x₀ z₀ hx₀ hz₀).mpr
      (htrans x₀ y₀ z₀ hx₀s hy₀s hz₀s
        ((hltStar_iff x y x₀ y₀ hx₀ hy₀).mp ((hltQ_iff x y hx hy).mp hXY))
        ((hltStar_iff y z y₀ z₀ hy₀ hz₀).mp ((hltQ_iff y z hy hz).mp hYZ))))
  · intro qX qY hX hY
    rcases Quot.exists_rep qX with ⟨X, rfl⟩
    rcases Quot.exists_rep qY with ⟨Y, rfl⟩
    rcases (quot_isSet_iff hM h X).mp hX with ⟨x, hx, hXx⟩
    rcases (quot_isSet_iff hM h Y).mp hY with ⟨y, hy, hYy⟩
    rw [(quot_eq_iff h X x).mpr hXx, (quot_eq_iff h Y y).mpr hYy]
    rcases hMinEx x hx with ⟨x₀, hx₀s, hx₀⟩
    rcases hMinEx y hy with ⟨y₀, hy₀s, hy₀⟩
    rcases htri x₀ y₀ hx₀s hy₀s with hlt | heq | hgt
    · exact Or.inl ((hltQ_iff x y hx hy).mpr ((hltStar_iff x y x₀ y₀ hx₀ hy₀).mpr hlt))
    · subst heq
      exact Or.inr (Or.inl ((quot_eq_iff h x y).mpr ((classEq_iff_setBisim hM hx hy).mpr
        (setBisim_trans hM (setBisim_symm hM hx₀.1) hy₀.1))))
    · exact Or.inr (Or.inr ((hltQ_iff y x hy hx).mpr ((hltStar_iff y x y₀ x₀ hy₀ hx₀).mpr hgt)))
  · intro qC ⟨qX, hXC⟩
    rcases Quot.exists_rep qC with ⟨C, rfl⟩
    rcases Quot.exists_rep qX with ⟨X, rfl⟩
    rcases (quot_mem_iff h X C).mp hXC with ⟨x₁, hx₁, hx₁C, _⟩
    let φD : PredFormula := pExSet (pAnd (.mem 0 2) (isMinP 1 0 3))
    rcases hM.2.2.2.2.1 φD (consEnv C (fun _ => W)) with ⟨D, hD⟩
    have hD_iff : ∀ z : M.C, M.mem z D ↔ M.IsSet z ∧ ∃ x : M.C, M.mem x C ∧ isMinRep z x := by
      intro z
      rw [hD z]
      simp only [φD, isMinP, ltP, eval_pExSet, eval_pAnd, PredFormula.eval, eval_pOr]
      constructor
      · rintro ⟨hz, x, hx, hxC, hbzx, hm⟩
        refine ⟨hz, x, hxC, (eval_bisimP M _ 1 0 hz hx).mp hbzx, fun x' hx' => ?_⟩
        rcases hm x' hx'.1 ((eval_bisimP M _ 0 1 hx'.1 hx).mpr hx') with ⟨q, hq, hqW, hkq⟩ | heq
        · exact Or.inl ⟨q, hqW, (eval_isKPairP M _ 0 3 1 hq hz hx'.1).mp hkq⟩
        · exact Or.inr heq
      · rintro ⟨hz, x, hxC, hbzx, hm⟩
        have hx := isSet_of_mem hxC
        refine ⟨hz, x, hx, hxC, (eval_bisimP M _ 1 0 hz hx).mpr hbzx, fun x' hx' hbx' => ?_⟩
        rcases hm x' ((eval_bisimP M _ 0 1 hx' hx).mp hbx') with ⟨q, hqW, hkq⟩ | heq
        · exact Or.inl ⟨q, hkq.1, hqW, (eval_isKPairP M _ 0 3 1 hkq.1 hz hx').mpr hkq⟩
        · exact Or.inr heq
    rcases hMinEx x₁ hx₁ with ⟨z₁, hz₁s, hz₁⟩
    rcases hwf D ⟨z₁, (hD_iff z₁).mpr ⟨hz₁s, x₁, hx₁C, hz₁⟩⟩ with ⟨z₀, hz₀D, hz₀min⟩
    rcases (hD_iff z₀).mp hz₀D with ⟨hz₀s, x₀, hx₀C, hx₀⟩
    refine ⟨Quot.mk _ x₀,
      (quot_mem_iff h x₀ C).mpr ⟨x₀, isSet_of_mem hx₀C, hx₀C, (classEq_equiv M).refl x₀⟩,
      fun qY hYC hlt => ?_⟩
    rcases Quot.exists_rep qY with ⟨Y, rfl⟩
    rcases (quot_mem_iff h Y C).mp hYC with ⟨y, hy, hyC, hYy⟩
    rw [(quot_eq_iff h Y y).mpr hYy] at hlt
    rcases hMinEx y hy with ⟨y₀, hy₀s, hy₀⟩
    exact hz₀min y₀ ((hD_iff y₀).mpr ⟨hy₀s, y, hyC, hy₀⟩)
      ((hltStar_iff y x₀ y₀ z₀ hy₀ hx₀).mp ((hltQ_iff y x₀ hy (isSet_of_mem hx₀C)).mp hlt))

end OMA_mo_417426_proof

/-! ## Section 6: Final theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_417426.main := by
  refine ⟨OMA_mo_417426_proof.bisimInterp,
    OMA_mo_417426_proof.closedAt_toFormula OMA_mo_417426_proof.closedAt_eqP,
    OMA_mo_417426_proof.closedAt_toFormula OMA_mo_417426_proof.closedAt_memP,
    ?_, ?_⟩
  · intro M hM
    let h := OMA_mo_417426_proof.bisimInterp_isCongruence hM
    exact ⟨h, OMA_mo_417426_proof.quot_modelsNBGMinus hM h,
      fun φ ρ => OMA_mo_417426_proof.translate_eval h φ ρ⟩
  · intro M hR hWO
    have hColl := OMA_mo_417426_proof.collection_of_repl_and_wo hR hWO
    have hM : OMA.S_mo_417426.ModelsNBGMinusNoExt M :=
      ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1, hColl⟩
    let h := OMA_mo_417426_proof.bisimInterp_isCongruence hM
    exact ⟨h, OMA_mo_417426_proof.quot_modelsNBGMinus hM h,
      OMA_mo_417426_proof.quot_hasGlobalWO hM h hWO,
      fun φ ρ => OMA_mo_417426_proof.translate_eval h φ ρ⟩
