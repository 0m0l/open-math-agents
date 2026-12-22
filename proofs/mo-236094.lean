import OMAStatements.S_mo_236094

/-!
# Disproof of MathOverflow 236094

We construct an infinite left `R'`-module `M' = (Fin 3 → ZMod 2) × (ℕ →₀ ZMod 2)` over the
64-element unital ring `R' = R₀ × ZMod 2`, where `R₀` is the 5-dimensional `ZMod 2`-subalgebra
of `Matrix (Fin 3) (Fin 3) (ZMod 2)` consisting of matrices with zero `(0,1)`, `(0,2)`, `(1,2)`,
and `(2,1)` entries (the path algebra of the quiver `1 ← 0 → 2` over `F₂`).

We show:
1. `M'` has full quantifier elimination in `moduleLanguage R'`: every `n`-tuple is determined
   up to an `R'`-module automorphism by a finite quantifier-free signature.
2. The 2-element subgroup `H = {0, ((![0, 1, 1]), 0)}` of `(M')^1` is pp-definable
   (as the image of the matrix `α + β` on the first factor and `0` on the second).
3. `H` is quantifier-free definable in `moduleLanguage R'`.
4. `H` is not definable by any finite conjunction of homogeneous `R'`-linear equations,
   because every `r ∈ R'` annihilating `((![0, 1, 1]), 0)` also annihilates `((![0, 1, 0]), 0) ∉ H`.
-/

namespace MO236094Proof

open OMA.S_mo_236094 FirstOrder Language

/-- The 5-dimensional `ZMod 2`-subalgebra of `3 × 3` matrices with zeros at
`(0,1)`, `(0,2)`, `(1,2)`, and `(2,1)`. -/
def R0Subring : Subring (Matrix (Fin 3) (Fin 3) (ZMod 2)) where
  carrier := { A | A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 2 = 0 ∧ A 2 1 = 0 }
  mul_mem' := by
    intro A B hA hB
    rcases hA with ⟨hA01, hA02, hA12, hA21⟩
    rcases hB with ⟨hB01, hB02, hB12, hB21⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA01, hA02, hA12, hA21, hB01, hB02, hB12, hB21]
  one_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  add_mem' := by
    intro A B hA hB
    rcases hA with ⟨hA01, hA02, hA12, hA21⟩
    rcases hB with ⟨hB01, hB02, hB12, hB21⟩
    exact ⟨by simp [hA01, hB01], by simp [hA02, hB02], by simp [hA12, hB12], by simp [hA21, hB21]⟩
  zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
  neg_mem' := by
    intro A hA
    rcases hA with ⟨hA01, hA02, hA12, hA21⟩
    exact ⟨by simp [hA01], by simp [hA02], by simp [hA12], by simp [hA21]⟩

abbrev R0 := R0Subring
abbrev R' := R0 × ZMod 2
abbrev M0 := Fin 3 → ZMod 2
abbrev V := ℕ →₀ ZMod 2
abbrev M' := M0 × V

instance instSMulR0M0 : SMul R0 M0 where
  smul r m := r.1.mulVec m

instance instModuleR0M0 : Module R0 M0 where
  one_smul m := by
    change (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec m = m
    simp
  mul_smul r s m := by
    change (r.1 * s.1).mulVec m = r.1.mulVec (s.1.mulVec m)
    rw [Matrix.mulVec_mulVec]
  smul_zero r := by
    change r.1.mulVec 0 = 0
    simp
  smul_add r m₁ m₂ := by
    change r.1.mulVec (m₁ + m₂) = r.1.mulVec m₁ + r.1.mulVec m₂
    rw [Matrix.mulVec_add]
  add_smul r s m := by
    change (r.1 + s.1).mulVec m = r.1.mulVec m + s.1.mulVec m
    rw [Matrix.add_mulVec]
  zero_smul m := by
    change (0 : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec m = 0
    simp

noncomputable instance instSMulR'M' : SMul R' M' where
  smul r x := (r.1 • x.1, r.2 • x.2)

noncomputable instance instModuleR'M' : Module R' M' where
  one_smul x := Prod.ext (one_smul R0 x.1) (one_smul (ZMod 2) x.2)
  mul_smul r s x := Prod.ext (mul_smul r.1 s.1 x.1) (mul_smul r.2 s.2 x.2)
  smul_zero r := Prod.ext (smul_zero r.1) (smul_zero r.2)
  smul_add r x y := Prod.ext (smul_add r.1 x.1 y.1) (smul_add r.2 x.2 y.2)
  add_smul r s x := Prod.ext (add_smul r.1 s.1 x.1) (add_smul r.2 s.2 x.2)
  zero_smul x := Prod.ext (zero_smul R0 x.1) (zero_smul (ZMod 2) x.2)

/-- `M'` is infinite (confirming the counterexample does not rely on finiteness). -/
lemma m'_infinite : Infinite M' := by
  refine Infinite.of_injective (fun k : ℕ => ((0 : M0), Finsupp.single k (1 : ZMod 2))) ?_
  intro a b h
  have h2 : Finsupp.single a (1 : ZMod 2) = Finsupp.single b (1 : ZMod 2) := congrArg Prod.snd h
  by_contra hab
  have h0 : (Finsupp.single a (1 : ZMod 2)) a = (Finsupp.single b (1 : ZMod 2)) a := by rw [h2]
  simp [Finsupp.single_eq_of_ne hab] at h0

/-- The diagonal idempotent matrix unit `E_k` in `R0`. -/
def diagR0 (k : Fin 3) : R0 :=
  ⟨Matrix.of fun i j => if i = k ∧ j = k then 1 else 0, by
    fin_cases k <;> exact ⟨by decide, by decide, by decide, by decide⟩⟩

/-- The diagonal idempotent `(E_k, 0)` in `R'`. -/
def diagR' (k : Fin 3) : R' := (diagR0 k, 0)

/-- The projection `(0, 1)` onto the infinite vector-space factor `V`. -/
def projV : R' := (0, 1)

/-- The arrow sum `α + β` in `R0`, sending `(x₀, x₁, x₂)` to `(0, x₀, x₀)`. -/
def abR0 : R0 :=
  ⟨Matrix.of fun i j => if (i = 1 ∨ i = 2) ∧ j = 0 then 1 else 0,
    ⟨by decide, by decide, by decide, by decide⟩⟩

/-- `(α + β, 0)` in `R'`. -/
def abR' : R' := (abR0, 0)

/-- The diagonal vector `(0, 1, 1)` in `M0`. -/
def u0 : M0 := fun i => if i = 0 then 0 else 1

/-- The vector `(0, 1, 0)` in `M0`, which lies outside `H` yet is killed by `Ann(H)`. -/
def w0 : M0 := fun i => if i = 1 then 1 else 0

private lemma diagR0_smul (k : Fin 3) (m : M0) (i : Fin 3) :
    (diagR0 k • m) i = if i = k then m k else 0 := by
  change (diagR0 k).1.mulVec m i = if i = k then m k else 0
  fin_cases k <;> fin_cases i <;>
    simp [diagR0, Matrix.mulVec, dotProduct]

private lemma diagR'_smul_eq_zero_iff (k : Fin 3) (x : M') :
    diagR' k • x = 0 ↔ x.1 k = 0 := by
  constructor
  · intro h
    have h1 : (diagR0 k • x.1) k = 0 := congrFun (congrArg Prod.fst h) k
    simpa [diagR0_smul] using h1
  · intro hk
    apply Prod.ext
    · funext i
      change (diagR0 k • x.1) i = 0
      rw [diagR0_smul]
      split_ifs with hi
      · exact hk
      · rfl
    · change (0 : ZMod 2) • x.2 = 0
      simp

private lemma projV_smul_eq_zero_iff (x : M') :
    projV • x = 0 ↔ x.2 = 0 := by
  constructor
  · intro h
    have h2 : (1 : ZMod 2) • x.2 = 0 := congrArg Prod.snd h
    simpa using h2
  · intro hx
    apply Prod.ext
    · change (0 : R0) • x.1 = 0
      simp
    · change (1 : ZMod 2) • x.2 = 0
      simp [hx]

private lemma abR0_smul (m : M0) (i : Fin 3) :
    (abR0 • m) i = if i = 0 then 0 else m 0 := by
  change abR0.1.mulVec m i = if i = 0 then 0 else m 0
  fin_cases i <;> simp [abR0, Matrix.mulVec, dotProduct]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma m0_add_self (m : M0) : m + m = 0 := by
  funext i
  exact zmod2_add_self (m i)

private lemma m0_add_eq_zero_iff (a b : M0) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a + b + b = 0 + b := congrArg (· + b) h
    rw [add_assoc, m0_add_self, add_zero, zero_add] at h1
    exact h1
  · intro h
    rw [h]
    exact m0_add_self b

/-- The 2-element subgroup `H = {0, (u0, 0)}` of `(M')^1`. -/
def targetH : AddSubgroup (Fin 1 → M') where
  carrier := { x | (x 0).2 = 0 ∧ ((x 0).1 = 0 ∨ (x 0).1 = u0) }
  zero_mem' := ⟨rfl, Or.inl rfl⟩
  add_mem' := by
    intro a b ha hb
    rcases ha with ⟨ha2, ha1⟩
    rcases hb with ⟨hb2, hb1⟩
    refine ⟨by simp [ha2, hb2], ?_⟩
    rcases ha1 with ha1 | ha1 <;> rcases hb1 with hb1 | hb1
    · left; simp [ha1, hb1]
    · right; simp [ha1, hb1]
    · right; simp [ha1, hb1]
    · left
      change (a 0).1 + (b 0).1 = 0
      rw [ha1, hb1]
      exact m0_add_self u0
  neg_mem' := by
    intro a ha
    rcases ha with ⟨ha2, ha1⟩
    refine ⟨by simp [ha2], ?_⟩
    rcases ha1 with ha1 | ha1
    · left; simp [ha1]
    · right
      change -((a 0).1) = u0
      rw [ha1]
      funext i
      change -(u0 i) = u0 i
      exact neg_eq_of_add_eq_zero_right (zmod2_add_self (u0 i))

/-- `targetH` is pp-definable in `M'` via `∃ y, 1 • x₀ + (α + β, 0) • y₀ = 0`. -/
private lemma targetH_isPP : IsPPDefinable R' M' 1 targetH := by
  refine ⟨1, 1, Matrix.of (fun _ _ => (1 : R')), Matrix.of (fun _ _ => abR'), ?_⟩
  intro x
  simp only [Fin.forall_fin_one, Fin.sum_univ_one, Matrix.of_apply, one_smul]
  constructor
  · intro hx
    rcases hx with ⟨hx2, hx1 | hx1⟩
    · refine ⟨0, ?_⟩
      apply Prod.ext
      · change (x 0).1 + (abR0 • (0 : M0)) = 0
        simp [hx1]
      · change (x 0).2 + (0 : ZMod 2) • (0 : V) = 0
        simp [hx2]
    · refine ⟨fun _ => (fun i => if i = 0 then 1 else 0, 0), ?_⟩
      apply Prod.ext
      · change (x 0).1 + abR0 • (fun i => if i = 0 then 1 else 0) = 0
        rw [hx1, m0_add_eq_zero_iff]
        funext i
        rw [abR0_smul]
        simp [u0]
      · change (x 0).2 + (0 : ZMod 2) • (0 : V) = 0
        simp [hx2]
  · rintro ⟨y, hy⟩
    have h2 : (x 0).2 = 0 := by
      have hy2 : (x 0).2 + (0 : ZMod 2) • (y 0).2 = 0 := congrArg Prod.snd hy
      simpa using hy2
    have h1 : (x 0).1 = abR0 • (y 0).1 := by
      have hy1 : (x 0).1 + abR0 • (y 0).1 = 0 := congrArg Prod.fst hy
      exact (m0_add_eq_zero_iff _ _).mp hy1
    refine ⟨h2, ?_⟩
    rcases zmod2_eq_zero_or_one ((y 0).1 0) with hy0 | hy0
    · left
      rw [h1]
      funext i
      rw [abR0_smul, hy0]
      split_ifs <;> rfl
    · right
      rw [h1]
      funext i
      rw [abR0_smul, hy0]
      rfl

/-- `targetH` is not definable by a finite conjunction of homogeneous `R'`-linear equations. -/
private lemma targetH_not_conjEq : ¬ IsConjunctionOfEquations R' M' 1 targetH := by
  rintro ⟨k, A, hA⟩
  let u : Fin 1 → M' := fun _ => (u0, 0)
  let w : Fin 1 → M' := fun _ => (w0, 0)
  have hu : u ∈ targetH := ⟨rfl, Or.inr rfl⟩
  have hAu : ∀ i : Fin k, A i 0 • (u0, (0 : V)) = 0 := by
    have h := (hA u).mp hu
    simpa [Fin.sum_univ_one, u] using h
  have hAw : ∀ i : Fin k, A i 0 • (w0, (0 : V)) = 0 := by
    intro i
    have hi := hAu i
    rcases hri : A i 0 with ⟨r, c⟩
    rw [hri] at hi
    have h1 : (r • u0) 1 = 0 := congrFun (congrArg Prod.fst hi) 1
    have hr12 : r.1 1 2 = 0 := r.2.2.2.1
    have hr01 : r.1 0 1 = 0 := r.2.1
    have hr21 : r.1 2 1 = 0 := r.2.2.2.2
    have hr11 : r.1 1 1 = 0 := by
      change r.1.mulVec u0 1 = 0 at h1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, u0, hr12] using h1
    apply Prod.ext
    · funext j
      change r.1.mulVec w0 j = 0
      fin_cases j <;>
        simp [Matrix.mulVec, dotProduct, w0, hr01, hr11, hr21]
    · change c • (0 : V) = 0
      simp
  have hw : w ∈ targetH := (hA w).mpr (by simpa [Fin.sum_univ_one, w] using hAw)
  have hw1 : w0 = 0 ∨ w0 = u0 := hw.2
  rcases hw1 with h0 | h1
  · have := congrFun h0 1
    simp [w0] at this
  · have := congrFun h1 2
    simp [w0, u0] at this

/-! ### Helper constructors for terms and quantifier-free formulas in `moduleLanguage R'` -/

section Formulas

noncomputable local instance : (moduleLanguage R').Structure M' := moduleStructure R' M'

/-- The nullary constant term `0` in `moduleLanguage R'`. -/
def zeroTerm {n : ℕ} : (moduleLanguage R').Term (Fin n ⊕ Fin 0) :=
  Term.func ModuleFunc.zero Fin.elim0

/-- The `i`-th free variable term in `moduleLanguage R'`. -/
def varTerm {n : ℕ} (i : Fin n) : (moduleLanguage R').Term (Fin n ⊕ Fin 0) :=
  Term.var (Sum.inl i)

/-- Scalar multiplication term `r • t` in `moduleLanguage R'`. -/
def smulTerm {n : ℕ} (r : R') (t : (moduleLanguage R').Term (Fin n ⊕ Fin 0)) :
    (moduleLanguage R').Term (Fin n ⊕ Fin 0) :=
  Term.func (ModuleFunc.smul r) ![t]

/-- Addition term `t₁ + t₂` in `moduleLanguage R'`. -/
def addTerm {n : ℕ} (t₁ t₂ : (moduleLanguage R').Term (Fin n ⊕ Fin 0)) :
    (moduleLanguage R').Term (Fin n ⊕ Fin 0) :=
  Term.func ModuleFunc.add ![t₁, t₂]

/-- Finite sum of variables over a list of indices. -/
def sumListTerm {n : ℕ} : List (Fin n) → (moduleLanguage R').Term (Fin n ⊕ Fin 0)
  | [] => zeroTerm
  | i :: is => addTerm (varTerm i) (sumListTerm is)

private lemma realize_zeroTerm {n : ℕ} (v : Fin n → M') :
    zeroTerm.realize (Sum.elim v Fin.elim0) = (0 : M') := by
  rfl

private lemma realize_varTerm {n : ℕ} (i : Fin n) (v : Fin n → M') :
    (varTerm i).realize (Sum.elim v Fin.elim0) = v i := by
  rfl

private lemma realize_smulTerm {n : ℕ} (r : R')
    (t : (moduleLanguage R').Term (Fin n ⊕ Fin 0)) (v : Fin n → M') :
    (smulTerm r t).realize (Sum.elim v Fin.elim0) = r • t.realize (Sum.elim v Fin.elim0) := by
  rfl

private lemma realize_addTerm {n : ℕ}
    (t₁ t₂ : (moduleLanguage R').Term (Fin n ⊕ Fin 0)) (v : Fin n → M') :
    (addTerm t₁ t₂).realize (Sum.elim v Fin.elim0) =
      t₁.realize (Sum.elim v Fin.elim0) + t₂.realize (Sum.elim v Fin.elim0) := by
  rfl

private lemma realize_sumListTerm {n : ℕ} (l : List (Fin n)) (v : Fin n → M') :
    (sumListTerm l).realize (Sum.elim v Fin.elim0) = (l.map v).sum := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    simp [sumListTerm, realize_addTerm, realize_varTerm, ih]

/-- Atomic equation `t = 0` as a formula in `Fin n`. -/
def eqZeroFormula {n : ℕ} (t : (moduleLanguage R').Term (Fin n ⊕ Fin 0)) :
    (moduleLanguage R').Formula (Fin n) :=
  Term.bdEqual t zeroTerm

private lemma eqZeroFormula_isQF {n : ℕ} (t : (moduleLanguage R').Term (Fin n ⊕ Fin 0)) :
    (eqZeroFormula t).IsQF :=
  (BoundedFormula.IsAtomic.equal t zeroTerm).isQF

private lemma realize_eqZeroFormula {n : ℕ} (t : (moduleLanguage R').Term (Fin n ⊕ Fin 0))
    (v : Fin n → M') :
    (eqZeroFormula t).Realize v ↔ t.realize (Sum.elim v Fin.elim0) = 0 := by
  rw [Formula.Realize, eqZeroFormula, BoundedFormula.realize_bdEqual]
  have hdef : ∀ f : Fin 0 → M', Sum.elim v f = Sum.elim v Fin.elim0 :=
    fun _ => funext fun s => by cases s with | inl _ => rfl | inr i => exact i.elim0
  rw [hdef _, realize_zeroTerm]

private lemma realize_sup_formula {n : ℕ}
    (φ₁ φ₂ : (moduleLanguage R').Formula (Fin n)) (v : Fin n → M') :
    Formula.Realize (φ₁ ⊔ φ₂) v ↔ φ₁.Realize v ∨ φ₂.Realize v :=
  BoundedFormula.realize_sup

private lemma realize_inf_formula {n : ℕ}
    (φ₁ φ₂ : (moduleLanguage R').Formula (Fin n)) (v : Fin n → M') :
    Formula.Realize (φ₁ ⊓ φ₂) v ↔ φ₁.Realize v ∧ φ₂.Realize v :=
  BoundedFormula.realize_inf

private lemma realize_not_formula {n : ℕ}
    (φ : (moduleLanguage R').Formula (Fin n)) (v : Fin n → M') :
    Formula.Realize (∼φ) v ↔ ¬ φ.Realize v :=
  BoundedFormula.realize_not

/-- Finite conjunction of formulas in a list. -/
def conjList {n : ℕ} : List ((moduleLanguage R').Formula (Fin n)) →
    (moduleLanguage R').Formula (Fin n)
  | [] => ⊤
  | φ :: φs => φ ⊓ conjList φs

/-- Finite disjunction of formulas in a list. -/
def disjList {n : ℕ} : List ((moduleLanguage R').Formula (Fin n)) →
    (moduleLanguage R').Formula (Fin n)
  | [] => ⊥
  | φ :: φs => φ ⊔ disjList φs

private lemma conjList_isQF {n : ℕ} (l : List ((moduleLanguage R').Formula (Fin n)))
    (hl : ∀ φ ∈ l, φ.IsQF) : (conjList l).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons φ φs ih =>
    exact (hl φ (by simp)).inf (ih fun ψ hψ => hl ψ (by simp [hψ]))

private lemma disjList_isQF {n : ℕ} (l : List ((moduleLanguage R').Formula (Fin n)))
    (hl : ∀ φ ∈ l, φ.IsQF) : (disjList l).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.falsum
  | cons φ φs ih =>
    exact (hl φ (by simp)).sup (ih fun ψ hψ => hl ψ (by simp [hψ]))

private lemma realize_conjList {n : ℕ} (l : List ((moduleLanguage R').Formula (Fin n)))
    (v : Fin n → M') :
    (conjList l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [conjList, Formula.Realize]
  | cons φ φs ih =>
    rw [conjList, Formula.Realize, BoundedFormula.realize_inf, ← Formula.Realize,
      ← Formula.Realize, ih]
    simp

private lemma realize_disjList {n : ℕ} (l : List ((moduleLanguage R').Formula (Fin n)))
    (v : Fin n → M') :
    (disjList l).Realize v ↔ ∃ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [disjList, Formula.Realize]
  | cons φ φs ih =>
    rw [disjList, Formula.Realize, BoundedFormula.realize_sup, ← Formula.Realize,
      ← Formula.Realize, ih]
    simp

/-- `targetH` is quantifier-free definable in `moduleLanguage R'`. -/
private lemma targetH_isQF : IsQFDefinable R' M' 1 targetH := by
  let ψ : (moduleLanguage R').Formula (Fin 1) :=
    eqZeroFormula (varTerm (0 : Fin 1)) ⊔
      (eqZeroFormula (smulTerm (diagR' 0) (varTerm (0 : Fin 1))) ⊓
       eqZeroFormula (smulTerm projV (varTerm (0 : Fin 1))) ⊓
       ∼(eqZeroFormula (smulTerm (diagR' 1) (varTerm (0 : Fin 1)))) ⊓
       ∼(eqZeroFormula (smulTerm (diagR' 2) (varTerm (0 : Fin 1)))))
  refine ⟨ψ, ?_, ?_⟩
  · exact (eqZeroFormula_isQF _).sup
      ((((eqZeroFormula_isQF _).inf (eqZeroFormula_isQF _)).inf
        (eqZeroFormula_isQF _).not).inf (eqZeroFormula_isQF _).not)
  · intro x
    have hψ : ψ.Realize x ↔
        x 0 = 0 ∨
          ((x 0).1 0 = 0 ∧ (x 0).2 = 0 ∧ (x 0).1 1 ≠ 0 ∧ (x 0).1 2 ≠ 0) := by
      simp only [ψ, realize_sup_formula, realize_inf_formula, realize_not_formula,
        realize_eqZeroFormula, realize_varTerm, realize_smulTerm,
        diagR'_smul_eq_zero_iff, projV_smul_eq_zero_iff]
      tauto
    rw [hψ]
    constructor
    · rintro ⟨hx2, hx1 | hx1⟩
      · left
        exact Prod.ext hx1 hx2
      · right
        refine ⟨?_, hx2, ?_, ?_⟩
        · simp [hx1, u0]
        · simp [hx1, u0]
        · simp [hx1, u0]
    · rintro (h0 | ⟨h0, hv, h1, h2⟩)
      · exact ⟨congrArg Prod.snd h0, Or.inl (congrArg Prod.fst h0)⟩
      · refine ⟨hv, Or.inr ?_⟩
        funext i
        fin_cases i
        · simpa [u0] using h0
        · rcases zmod2_eq_zero_or_one ((x 0).1 1) with hc | hc
          · exact absurd hc h1
          · simpa [u0] using hc
        · rcases zmod2_eq_zero_or_one ((x 0).1 2) with hc | hc
          · exact absurd hc h2
          · simpa [u0] using hc

/-! ### Full quantifier elimination for `M'` over `R'` -/

/-- Extending a relation-preserving correspondence between two `n`-tuples in `V = ℕ →₀ ZMod 2`
to a `ZMod 2`-linear automorphism of `V`. -/
private lemma exists_linearEquiv_V {n : ℕ} (v w : Fin n → V)
    (hrel : ∀ S : Finset (Fin n), ∑ i ∈ S, v i = 0 ↔ ∑ i ∈ S, w i = 0) :
    ∃ e : V ≃ₗ[ZMod 2] V, ∀ i : Fin n, e (v i) = w i := by
  classical
  have hlin : ∀ c : Fin n → ZMod 2,
      ∑ i : Fin n, c i • v i = 0 ↔ ∑ i : Fin n, c i • w i = 0 := by
    intro c
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => c i = 1)
    have hsum : ∀ (u : Fin n → V), ∑ i : Fin n, c i • u i = ∑ i ∈ S, u i := by
      intro u
      rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin n => c i = 1) Finset.univ)]
      · refine Finset.sum_congr rfl ?_
        intro i hi
        have hci : c i = 1 := (Finset.mem_filter.mp hi).2
        simp [hci]
      · intro i _ hi
        have hci : c i ≠ 1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        rcases zmod2_eq_zero_or_one (c i) with h0 | h1
        · simp [h0]
        · exact absurd h1 hci
    rw [hsum v, hsum w]
    exact hrel S
  let K : Finset ℕ := Finset.univ.biUnion (fun i => (v i).support ∪ (w i).support)
  let W := { k : ℕ // k ∈ K } → ZMod 2
  let vr : Fin n → W := fun i k => v i k.1
  let wr : Fin n → W := fun i k => w i k.1
  have hmem_v : ∀ i k, k ∉ K → v i k = 0 := by
    intro i k hk
    by_contra hne
    apply hk
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hne)⟩
  have hmem_w : ∀ i k, k ∉ K → w i k = 0 := by
    intro i k hk
    by_contra hne
    apply hk
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hne)⟩
  let f1 : (Fin n → ZMod 2) →ₗ[ZMod 2] W :=
    { toFun := fun c k => ∑ i : Fin n, c i * v i k.1
      map_add' := fun c₁ c₂ => by
        funext k
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rfl
      map_smul' := fun a c => by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        rw [← Finset.mul_sum]
        rfl }
  let f2 : (Fin n → ZMod 2) →ₗ[ZMod 2] W :=
    { toFun := fun c k => ∑ i : Fin n, c i * w i k.1
      map_add' := fun c₁ c₂ => by
        funext k
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rfl
      map_smul' := fun a c => by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        rw [← Finset.mul_sum]
        rfl }
  have hker : LinearMap.ker f1 = LinearMap.ker f2 := by
    ext c
    simp only [LinearMap.mem_ker]
    have h1 : f1 c = 0 ↔ ∑ i : Fin n, c i • v i = 0 := by
      constructor
      · intro h
        ext k
        rw [Finsupp.finsetSum_apply]
        simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply]
        by_cases hk : k ∈ K
        · exact congrFun h ⟨k, hk⟩
        · simp [hmem_v _ k hk]
      · intro h
        funext k
        have hk : (∑ i : Fin n, c i • v i) k.1 = 0 := by rw [h]; rfl
        rw [Finsupp.finsetSum_apply] at hk
        change ∑ i : Fin n, c i * v i k.1 = 0
        simpa [Finsupp.smul_apply, smul_eq_mul] using hk
    have h2 : f2 c = 0 ↔ ∑ i : Fin n, c i • w i = 0 := by
      constructor
      · intro h
        ext k
        rw [Finsupp.finsetSum_apply]
        simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply]
        by_cases hk : k ∈ K
        · exact congrFun h ⟨k, hk⟩
        · simp [hmem_w _ k hk]
      · intro h
        funext k
        have hk : (∑ i : Fin n, c i • w i) k.1 = 0 := by rw [h]; rfl
        rw [Finsupp.finsetSum_apply] at hk
        change ∑ i : Fin n, c i * w i k.1 = 0
        simpa [Finsupp.smul_apply, smul_eq_mul] using hk
    rw [h1, h2]
    exact hlin c
  let eU : LinearMap.range f1 ≃ₗ[ZMod 2] LinearMap.range f2 :=
    (LinearMap.quotKerEquivRange f1).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivRange f2))
  have heU_apply : ∀ c : Fin n → ZMod 2,
      (eU ⟨f1 c, ⟨c, rfl⟩⟩ : W) = f2 c := by
    intro c
    have hq : (LinearMap.quotKerEquivRange f1).symm ⟨f1 c, ⟨c, rfl⟩⟩ =
        Submodule.Quotient.mk c := by
      apply (LinearMap.quotKerEquivRange f1).injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      exact (LinearMap.quotKerEquivRange_apply_mk f1 c).symm
    change ((LinearMap.quotKerEquivRange f2)
      ((Submodule.quotEquivOfEq _ _ hker)
        ((LinearMap.quotKerEquivRange f1).symm ⟨f1 c, ⟨c, rfl⟩⟩)) : W) = f2 c
    rw [hq]
    exact LinearMap.quotKerEquivRange_apply_mk f2 c
  obtain ⟨C1, hC1⟩ := Submodule.exists_isCompl (LinearMap.range f1)
  obtain ⟨C2, hC2⟩ := Submodule.exists_isCompl (LinearMap.range f2)
  have hfin : Module.finrank (ZMod 2) C1 = Module.finrank (ZMod 2) C2 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC1
    have h2 := Submodule.finrank_add_eq_of_isCompl hC2
    have hU : Module.finrank (ZMod 2) (LinearMap.range f1) =
        Module.finrank (ZMod 2) (LinearMap.range f2) := eU.finrank_eq
    omega
  let eC : C1 ≃ₗ[ZMod 2] C2 := LinearEquiv.ofFinrankEq C1 C2 hfin
  let eW : W ≃ₗ[ZMod 2] W :=
    (Submodule.prodEquivOfIsCompl _ _ hC1).symm.trans
      ((LinearEquiv.prodCongr eU eC).trans (Submodule.prodEquivOfIsCompl _ _ hC2))
  have heW_apply : ∀ i : Fin n, eW (vr i) = wr i := by
    intro i
    have hvi : vr i = f1 (Pi.single i 1) := by
      funext k
      simp [f1, vr, Pi.single_apply]
    have hwi : wr i = f2 (Pi.single i 1) := by
      funext k
      simp [f2, wr, Pi.single_apply]
    have hmem : vr i ∈ LinearMap.range f1 := ⟨Pi.single i 1, hvi.symm⟩
    have hpre : (Submodule.prodEquivOfIsCompl _ _ hC1).symm (vr i) = (⟨vr i, hmem⟩, 0) := by
      apply (Submodule.prodEquivOfIsCompl _ _ hC1).injective
      rw [LinearEquiv.apply_symm_apply]
      change vr i = (vr i : W) + (0 : W)
      simp
    have hres : eW (vr i) = (eU ⟨vr i, hmem⟩ : W) := by
      change (Submodule.prodEquivOfIsCompl _ _ hC2)
        ((LinearEquiv.prodCongr eU eC)
          ((Submodule.prodEquivOfIsCompl _ _ hC1).symm (vr i))) = _
      rw [hpre]
      change (eU ⟨vr i, hmem⟩ : W) + (eC 0 : W) = (eU ⟨vr i, hmem⟩ : W)
      simp
    rw [hres, hwi]
    have heq : (⟨vr i, hmem⟩ : LinearMap.range f1) = ⟨f1 (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩ :=
      Subtype.ext hvi
    rw [heq]
    exact heU_apply (Pi.single i 1)
  let extend : (W ≃ₗ[ZMod 2] W) → V → V := fun g u =>
    Finsupp.onFinset (K ∪ u.support)
      (fun k => if hk : k ∈ K then g (fun j => u j.1) ⟨k, hk⟩ else u k)
      (by
        intro k hk
        by_cases hK : k ∈ K
        · exact Finset.mem_union_left _ hK
        · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by simpa [hK] using hk)))
  have hext_apply : ∀ (g : W ≃ₗ[ZMod 2] W) (u : V) (k : ℕ),
      extend g u k = if hk : k ∈ K then g (fun j => u j.1) ⟨k, hk⟩ else u k := by
    intro g u k
    simp [extend]
  let eV : V ≃ₗ[ZMod 2] V :=
    { toFun := extend eW
      invFun := extend eW.symm
      map_add' := fun u₁ u₂ => by
        ext k
        simp only [Finsupp.add_apply, hext_apply]
        split_ifs with hk
        · have hfun : (fun j : { k // k ∈ K } => u₁ j.1 + u₂ j.1) =
              (fun j => u₁ j.1) + (fun j => u₂ j.1) := rfl
          rw [hfun, map_add, Pi.add_apply]
        · rfl
      map_smul' := fun a u => by
        ext k
        simp only [RingHom.id_apply, Finsupp.smul_apply, hext_apply]
        split_ifs with hk
        · have hfun : (fun j : { k // k ∈ K } => a • u j.1) =
              a • (fun j => u j.1) := rfl
          rw [hfun, map_smul, Pi.smul_apply]
        · rfl
      left_inv := fun u => by
        ext k
        rw [hext_apply]
        split_ifs with hk
        · have hfun : (fun j : { k // k ∈ K } => extend eW u j.1) = eW (fun j => u j.1) := by
            funext j
            rw [hext_apply]
            simp [j.2]
          rw [hfun, eW.symm_apply_apply]
        · rw [hext_apply]
          simp [hk]
      right_inv := fun u => by
        ext k
        rw [hext_apply]
        split_ifs with hk
        · have hfun : (fun j : { k // k ∈ K } => extend eW.symm u j.1) =
              eW.symm (fun j => u j.1) := by
            funext j
            rw [hext_apply]
            simp [j.2]
          rw [hfun, eW.apply_symm_apply]
        · rw [hext_apply]
          simp [hk] }
  refine ⟨eV, fun i => ?_⟩
  ext k
  change extend eW (v i) k = w i k
  rw [hext_apply]
  split_ifs with hk
  · exact congrFun (heW_apply i) ⟨k, hk⟩
  · rw [hmem_v i k hk, hmem_w i k hk]

/-- Lifting a `ZMod 2`-linear automorphism of `V` to a `moduleLanguage R'` automorphism of `M'`. -/
noncomputable def liftAuto (eV : V ≃ₗ[ZMod 2] V) : (moduleLanguage R').Equiv M' M' where
  toEquiv := (Equiv.refl M0).prodCongr eV.toEquiv
  map_fun' := fun {_} f x => by
    cases f with
    | zero =>
      exact Prod.ext rfl (map_zero eV)
    | neg =>
      exact Prod.ext rfl (map_neg eV (x 0).2)
    | smul r =>
      exact Prod.ext rfl (map_smul eV r.2 (x 0).2)
    | add =>
      exact Prod.ext rfl (map_add eV (x 0).2 (x 1).2)
  map_rel' := fun r => Empty.elim r

/-- Finite quantifier-free signature of an `n`-tuple in `M'`. -/
abbrev Sig (n : ℕ) := (Fin n → M0) × (Finset (Fin n) → Bool)

/-- Signature map sending an `n`-tuple in `M'` to its `M0`-coordinates and its
`ZMod 2`-linear dependence pattern on `V`. -/
noncomputable def sigOf {n : ℕ} (x : Fin n → M') : Sig n :=
  letI := Classical.propDecidable
  (fun i => (x i).1, fun S => decide (∑ i ∈ S, (x i).2 = 0))

private lemma sigOf_eq_realize_iff {n : ℕ} (φ : (moduleLanguage R').Formula (Fin n))
    (x y : Fin n → M') (h : sigOf x = sigOf y) :
    φ.Realize x ↔ φ.Realize y := by
  have hm : ∀ i : Fin n, (x i).1 = (y i).1 := fun i => congrFun (congrArg Prod.fst h) i
  have hv : ∀ S : Finset (Fin n), ∑ i ∈ S, (x i).2 = 0 ↔ ∑ i ∈ S, (y i).2 = 0 := by
    intro S
    have hS : (sigOf x).2 S = (sigOf y).2 S := congrFun (congrArg Prod.snd h) S
    simp only [sigOf, decide_eq_decide] at hS
    exact hS
  obtain ⟨eV, heV⟩ := exists_linearEquiv_V (fun i => (x i).2) (fun i => (y i).2) hv
  let g := liftAuto eV
  have hgx : (⇑g ∘ x) = y := by
    funext i
    exact Prod.ext (hm i) (heV i)
  have hreal := FirstOrder.Language.StrongHomClass.realize_formula g φ (v := x)
  rw [hgx] at hreal
  exact hreal.symm

/-- Quantifier-free formula asserting `(x i).1 = m`. -/
def m0CoordFormula {n : ℕ} (i : Fin n) (m : M0) : (moduleLanguage R').Formula (Fin n) :=
  conjList ((List.finRange 3).map fun k =>
    if m k = 0 then eqZeroFormula (smulTerm (diagR' k) (varTerm i))
    else ∼(eqZeroFormula (smulTerm (diagR' k) (varTerm i))))

private lemma m0CoordFormula_isQF {n : ℕ} (i : Fin n) (m : M0) :
    (m0CoordFormula i m).IsQF := by
  apply conjList_isQF
  intro φ hφ
  simp only [List.mem_map] at hφ
  rcases hφ with ⟨k, _, rfl⟩
  split_ifs
  · exact eqZeroFormula_isQF _
  · exact (eqZeroFormula_isQF _).not

private lemma realize_m0CoordFormula {n : ℕ} (i : Fin n) (m : M0) (x : Fin n → M') :
    (m0CoordFormula i m).Realize x ↔ (x i).1 = m := by
  rw [m0CoordFormula, realize_conjList]
  constructor
  · intro h
    funext k
    have hk := h (if m k = 0 then eqZeroFormula (smulTerm (diagR' k) (varTerm i))
      else ∼(eqZeroFormula (smulTerm (diagR' k) (varTerm i))))
      (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    split_ifs at hk with hmk
    · rw [realize_eqZeroFormula, realize_smulTerm, realize_varTerm, diagR'_smul_eq_zero_iff] at hk
      rw [hk, hmk]
    · simp only [Formula.Realize, BoundedFormula.realize_not] at hk
      rw [← Formula.Realize, realize_eqZeroFormula, realize_smulTerm, realize_varTerm,
        diagR'_smul_eq_zero_iff] at hk
      rcases zmod2_eq_zero_or_one ((x i).1 k) with hx0 | hx1
      · exact absurd hx0 hk
      · rcases zmod2_eq_zero_or_one (m k) with hm0 | hm1
        · exact absurd hm0 hmk
        · rw [hx1, hm1]
  · intro hx φ hφ
    simp only [List.mem_map] at hφ
    rcases hφ with ⟨k, _, rfl⟩
    split_ifs with hmk
    · rw [realize_eqZeroFormula, realize_smulTerm, realize_varTerm, diagR'_smul_eq_zero_iff,
        hx, hmk]
    · simp only [Formula.Realize, BoundedFormula.realize_not]
      rw [← Formula.Realize, realize_eqZeroFormula, realize_smulTerm, realize_varTerm,
        diagR'_smul_eq_zero_iff, hx]
      exact hmk

/-- Quantifier-free formula asserting `decide (∑ i ∈ S, (x i).2 = 0) = b`. -/
noncomputable def vRelFormula {n : ℕ} (S : Finset (Fin n)) (b : Bool) :
    (moduleLanguage R').Formula (Fin n) :=
  let t := smulTerm projV (sumListTerm S.toList)
  if b then eqZeroFormula t else ∼(eqZeroFormula t)

private lemma vRelFormula_isQF {n : ℕ} (S : Finset (Fin n)) (b : Bool) :
    (vRelFormula S b).IsQF := by
  unfold vRelFormula
  split_ifs
  · exact eqZeroFormula_isQF _
  · exact (eqZeroFormula_isQF _).not

private lemma realize_vRelFormula {n : ℕ} (S : Finset (Fin n)) (b : Bool) (x : Fin n → M') :
    (vRelFormula S b).Realize x ↔
      (∑ i ∈ S, (x i).2 = 0 ↔ b = true) := by
  have hsum : ((sumListTerm S.toList).realize (Sum.elim x Fin.elim0)).2 = ∑ i ∈ S, (x i).2 := by
    rw [realize_sumListTerm]
    have h2 : ∀ l : List (Fin n), ((l.map x).sum).2 = (l.map (fun i => (x i).2)).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih => simp [ih]
    rw [h2]
    change (S.toList.map (fun i => (x i).2)).sum = (S.val.map (fun i => (x i).2)).sum
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  unfold vRelFormula
  cases b with
  | true =>
    simp only [↓reduceIte, iff_true]
    rw [realize_eqZeroFormula, realize_smulTerm, projV_smul_eq_zero_iff, hsum]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
    simp only [Formula.Realize, BoundedFormula.realize_not]
    rw [← Formula.Realize, realize_eqZeroFormula, realize_smulTerm, projV_smul_eq_zero_iff, hsum]

/-- Quantifier-free formula defining a single signature `s : Sig n`. -/
noncomputable def sigFormula {n : ℕ} (s : Sig n) : (moduleLanguage R').Formula (Fin n) :=
  conjList ((List.finRange n).map fun i => m0CoordFormula i (s.1 i)) ⊓
  conjList ((Finset.univ : Finset (Finset (Fin n))).toList.map fun S => vRelFormula S (s.2 S))

private lemma sigFormula_isQF {n : ℕ} (s : Sig n) : (sigFormula s).IsQF := by
  apply BoundedFormula.IsQF.inf
  · apply conjList_isQF
    intro φ hφ
    simp only [List.mem_map] at hφ
    rcases hφ with ⟨i, _, rfl⟩
    exact m0CoordFormula_isQF i (s.1 i)
  · apply conjList_isQF
    intro φ hφ
    simp only [List.mem_map] at hφ
    rcases hφ with ⟨S, _, rfl⟩
    exact vRelFormula_isQF S (s.2 S)

private lemma realize_sigFormula {n : ℕ} (s : Sig n) (x : Fin n → M') :
    (sigFormula s).Realize x ↔ sigOf x = s := by
  rw [sigFormula]
  simp only [Formula.Realize, BoundedFormula.realize_inf]
  rw [← Formula.Realize, ← Formula.Realize, realize_conjList, realize_conjList]
  constructor
  · rintro ⟨h1, h2⟩
    apply Prod.ext
    · funext i
      have hi := h1 (m0CoordFormula i (s.1 i))
        (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      exact (realize_m0CoordFormula i (s.1 i) x).mp hi
    · funext S
      have hS := h2 (vRelFormula S (s.2 S))
        (List.mem_map.mpr ⟨S, Finset.mem_toList.mpr (Finset.mem_univ S), rfl⟩)
      have hiff := (realize_vRelFormula S (s.2 S) x).mp hS
      simp only [sigOf]
      cases hb : s.2 S with
      | true =>
        rw [hb] at hiff
        simp only [iff_true] at hiff
        simp [hiff]
      | false =>
        rw [hb] at hiff
        simp only [Bool.false_eq_true, iff_false] at hiff
        simp [hiff]
  · intro hs
    constructor
    · intro φ hφ
      simp only [List.mem_map] at hφ
      rcases hφ with ⟨i, _, rfl⟩
      rw [realize_m0CoordFormula]
      exact congrFun (congrArg Prod.fst hs) i
    · intro φ hφ
      simp only [List.mem_map] at hφ
      rcases hφ with ⟨S, _, rfl⟩
      rw [realize_vRelFormula]
      have hS := congrFun (congrArg Prod.snd hs) S
      simp only [sigOf] at hS
      rw [← hS]
      simp

/-- `M'` has full quantifier elimination in `moduleLanguage R'`. -/
private lemma hasQE_R'_M' : HasQuantifierElimination R' M' := by
  classical
  intro n φ
  let goodSigs : Finset (Sig n) :=
    Finset.univ.filter fun s => ∃ x : Fin n → M', sigOf x = s ∧ φ.Realize x
  let ψ : (moduleLanguage R').Formula (Fin n) :=
    disjList (goodSigs.toList.map sigFormula)
  refine ⟨ψ, ?_, ?_⟩
  · apply disjList_isQF
    intro θ hθ
    simp only [List.mem_map] at hθ
    rcases hθ with ⟨s, _, rfl⟩
    exact sigFormula_isQF s
  · intro x
    rw [realize_disjList]
    constructor
    · intro hx
      refine ⟨sigFormula (sigOf x), ?_, (realize_sigFormula (sigOf x) x).mpr rfl⟩
      refine List.mem_map.mpr ⟨sigOf x, ?_, rfl⟩
      rw [Finset.mem_toList]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, rfl, hx⟩⟩
    · rintro ⟨θ, hθ, hxθ⟩
      simp only [List.mem_map] at hθ
      rcases hθ with ⟨s, hs, rfl⟩
      rw [Finset.mem_toList, Finset.mem_filter] at hs
      rcases hs.2 with ⟨y, hsy, hyφ⟩
      have hsx : sigOf x = s := (realize_sigFormula s x).mp hxθ
      exact (sigOf_eq_realize_iff φ y x (hsy.trans hsx.symm)).mp hyφ

end Formulas

end MO236094Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236094.main) := by
  intro h
  have hConj := h MO236094Proof.R' MO236094Proof.M' MO236094Proof.hasQE_R'_M'
    1 MO236094Proof.targetH MO236094Proof.targetH_isPP MO236094Proof.targetH_isQF
  exact MO236094Proof.targetH_not_conjEq hConj
