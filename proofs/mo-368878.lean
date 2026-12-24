import OMAStatements.S_mo_368878
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.Computability.PartrecCode
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Mo368878

open CategoryTheory Limits AlgebraicGeometry OMA.S_mo_368878

open OMA.S_mo_368878

section SparsePolyArith

private abbrev SPolyZ : Type := SparsePoly ℤ

private noncomputable def evalSP {R : Type} [CommRing R] (k : ℕ) (f : SPolyZ) :
    MvPolynomial (Fin k) R :=
  (f.map fun t =>
    MvPolynomial.C (algebraMap ℤ R t.2) *
      ∏ i : Fin k, MvPolynomial.X i ^ t.1.getD i.1 0).sum

private lemma evalSP_succ_eq_evalSparsePoly {R : Type} [CommRing R] (n : ℕ) (f : SPolyZ) :
    (evalSP (n + 1) f : MvPolynomial (Fin (n + 1)) R) =
      evalSparsePoly n (f.map fun t => (t.1, algebraMap ℤ R t.2)) := by
  simp [evalSP, evalSparsePoly, List.map_map, Function.comp_def]

private lemma evalSP_succ_int (n : ℕ) (f : SPolyZ) :
    (evalSP (n + 1) f : MvPolynomial (Fin (n + 1)) ℤ) = evalSparsePoly n f := by
  simp [evalSP, evalSparsePoly]

private lemma evalSP_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℕ) (f : SPolyZ) :
    MvPolynomial.map φ (evalSP k f : MvPolynomial (Fin k) R) =
      (evalSP k f : MvPolynomial (Fin k) S) := by
  induction f with
  | nil => simp [evalSP]
  | cons t ts ih =>
    simp only [evalSP, List.map_cons, List.sum_cons, map_add, map_mul, map_prod, map_pow,
      MvPolynomial.map_X, eq_intCast, map_intCast] at ih ⊢
    rw [ih]

private def normExp (k : ℕ) (e : List ℕ) : List ℕ :=
  (List.range k).map fun i => e.getD i 0

private def spZero : SPolyZ := []

private def spConst (k : ℕ) (c : ℤ) : SPolyZ :=
  [((List.range k).map fun _ => 0, c)]

private def spVar (k i : ℕ) : SPolyZ :=
  [((List.range k).map fun j => if j = i then 1 else 0, 1)]

private def spAdd (f g : SPolyZ) : SPolyZ := f ++ g

private def spNeg (f : SPolyZ) : SPolyZ := f.map fun t => (t.1, -t.2)

private def spSub (f g : SPolyZ) : SPolyZ := f ++ spNeg g

private def spScale (c : ℤ) (f : SPolyZ) : SPolyZ := f.map fun t => (t.1, c * t.2)

private def spMulTerm (k : ℕ) (t₁ t₂ : List ℕ × ℤ) : List ℕ × ℤ :=
  ((List.range k).map fun i => t₁.1.getD i 0 + t₂.1.getD i 0, t₁.2 * t₂.2)

private def spMul (k : ℕ) (f g : SPolyZ) : SPolyZ :=
  f.flatMap fun t₁ => g.map fun t₂ => spMulTerm k t₁ t₂

private def spPow (k : ℕ) (f : SPolyZ) (m : ℕ) : SPolyZ :=
  (List.range m).foldl (fun acc _ => spMul k acc f) (spConst k 1)

private def spCoeff (k : ℕ) (f : SPolyZ) (e : List ℕ) : ℤ :=
  f.foldl (fun acc t => if normExp k t.1 = normExp k e then acc + t.2 else acc) 0

private def spIsZero (k : ℕ) (f : SPolyZ) : Bool :=
  f.foldl (fun acc t => acc && decide (spCoeff k f t.1 = 0)) true

private def spEq (k : ℕ) (f g : SPolyZ) : Bool :=
  spIsZero k (spSub f g)

private def spLinComb (k : ℕ) (qs fs : List SPolyZ) : SPolyZ :=
  (List.range fs.length).foldl
    (fun acc i => spAdd acc (spMul k (qs.getD i []) (fs.getD i []))) spZero

private def spInIdealZLoc (p k : ℕ) (s : ℤ) (target : SPolyZ) (gens qs : List SPolyZ) : Bool :=
  decide (s % (p : ℤ) ≠ 0) && spEq k (spScale s target) (spLinComb k qs gens)

private def spInIdealQ (k : ℕ) (s : ℤ) (target : SPolyZ) (gens qs : List SPolyZ) : Bool :=
  decide (s ≠ 0) && spEq k (spScale s target) (spLinComb k qs gens)

private def spPderiv (k j : ℕ) (f : SPolyZ) : SPolyZ :=
  f.filterMap fun t =>
    let ej := t.1.getD j 0
    if ej = 0 then none
    else some ((List.range k).map fun i => if i = j then ej - 1 else t.1.getD i 0,
               (ej : ℤ) * t.2)

private def spTermDeg (a : ℕ) (e : List ℕ) : ℕ :=
  (List.range a).foldl (fun acc i => acc + e.getD i 0) 0

private def spMaxDeg (a : ℕ) (f : SPolyZ) : ℕ :=
  f.foldl (fun acc t => max acc (spTermDeg a t.1)) 0

private def spSubstMon (a k : ℕ) (Ps : List SPolyZ) (e : List ℕ) (init : SPolyZ) : SPolyZ :=
  (List.range a).foldl
    (fun m i => spMul k m (spPow k (Ps.getD i []) (e.getD i 0))) init

private def spSubst (a k : ℕ) (f : SPolyZ) (Ps : List SPolyZ) : SPolyZ :=
  f.foldl (fun acc t =>
    spAdd acc (spScale t.2 (spSubstMon a k Ps t.1 (spConst k 1)))) spZero

private def spSubstFrac (a k : ℕ) (f : SPolyZ) (Ps : List SPolyZ) (h : SPolyZ) (d : ℕ) :
    SPolyZ :=
  let D := spMaxDeg a f
  f.foldl (fun acc t =>
    spAdd acc (spScale t.2
      (spSubstMon a k Ps t.1 (spPow k h (d * (D - spTermDeg a t.1)))))) spZero

private def spDehomog (n idx : ℕ) (f : SPolyZ) : SPolyZ :=
  f.map fun t =>
    ((List.range n).map fun i => t.1.getD (if i < idx then i else i + 1) 0, t.2)

/-- Insert `x` at position `pos` in `l`. -/
private def insertAtNat (x pos : ℕ) (l : List ℕ) : List ℕ :=
  l.take pos ++ (x :: l.drop pos)

/-- All permutations of `[0, ..., b - 1]` (built by inserting `i` at all positions `0..i`). -/
private def allPerms (b : ℕ) : List (List ℕ) :=
  (List.range b).foldl
    (fun perms i => perms.flatMap fun σ => (List.range (i + 1)).map fun pos => insertAtNat i pos σ)
    [[]]

/-- Sign `(-1)^(inversions)` of a permutation `σ` of length `b`. -/
private def permSign (b : ℕ) (σ : List ℕ) : ℤ :=
  (List.range b).foldl (fun s i =>
    (List.range i).foldl (fun s' j =>
      if σ.getD i 0 < σ.getD j 0 then -s' else s') s) 1

/-- Determinant of a `b × b` matrix of sparse polynomials in `k` variables. -/
private def spDet (k b : ℕ) (mat : List (List SPolyZ)) : SPolyZ :=
  (allPerms b).foldl (fun acc σ =>
    let prod := (List.range b).foldl
      (fun p i => spMul k p ((mat.getD i []).getD (σ.getD i 0) [])) (spConst k 1)
    spAdd acc (spScale (permSign b σ) prod)) spZero

/-- Jacobian matrix `(∂ rel_i / ∂ u_j)_{i, j < b}` in `a` variables. -/
private def spJacMat (a b : ℕ) (rels : List SPolyZ) : List (List SPolyZ) :=
  (List.range b).map fun i => (List.range b).map fun j => spPderiv a j (rels.getD i [])

/-- Clear rational denominators of `f : SparsePoly ℚ` into `SPolyZ`
(multiplying by `∏ q.den > 0`). -/
private def clearRatPoly (f : SparsePoly ℚ) : SPolyZ :=
  let D : ℕ := f.foldl (fun acc t => acc * t.2.den) 1
  f.map fun t => (t.1, t.2.num * ((D / t.2.den : ℕ) : ℤ))

/-- Check that `M : ProjPresentation ℤ` satisfies `IsHomogeneousPres M`. -/
private def checkHomogPoly (n : ℕ) (f : SPolyZ) : Bool :=
  let lenOk := f.foldl (fun acc t => acc && decide (t.1.length = n + 1)) true
  let deg0 : ℕ :=
    f.foldl (fun acc t =>
      if spCoeff (n + 1) f t.1 ≠ 0 then spTermDeg (n + 1) t.1 else acc) 0
  let degOk := f.foldl (fun acc t =>
    acc && decide (spCoeff (n + 1) f t.1 = 0 ∨ spTermDeg (n + 1) t.1 = deg0)) true
  lenOk && degOk

private def checkHomogPres (M : ProjPresentation ℤ) : Bool :=
  M.2.foldl (fun acc f => acc && checkHomogPoly M.1 f) true

-- Evaluation lemmas

private lemma getD_map_range {α : Type} (k : ℕ) (g : ℕ → α) (d : α) (i : ℕ) (hi : i < k) :
    ((List.range k).map g).getD i d = g i := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma evalSP_zero {R : Type} [CommRing R] (k : ℕ) :
    (evalSP k spZero : MvPolynomial (Fin k) R) = 0 := rfl

private lemma evalSP_const {R : Type} [CommRing R] (k : ℕ) (c : ℤ) :
    (evalSP k (spConst k c) : MvPolynomial (Fin k) R) = MvPolynomial.C (algebraMap ℤ R c) := by
  simp only [evalSP, spConst, List.map_singleton, List.sum_singleton]
  have h1 : (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^
      ((List.range k).map fun _ => 0).getD i.1 0) = 1 :=
    Finset.prod_eq_one fun i _ => by rw [getD_map_range k _ 0 i.1 i.2, pow_zero]
  rw [h1, mul_one]

private lemma evalSP_var {R : Type} [CommRing R] (k : ℕ) (i : Fin k) :
    (evalSP k (spVar k i.1) : MvPolynomial (Fin k) R) = MvPolynomial.X i := by
  simp only [evalSP, spVar, List.map_singleton, List.sum_singleton, map_one, one_mul]
  rw [Finset.prod_eq_single i]
  · rw [getD_map_range k _ 0 i.1 i.2, if_pos rfl, pow_one]
  · intro j _ hji
    rw [getD_map_range k _ 0 j.1 j.2, if_neg (Fin.val_ne_of_ne hji), pow_zero]
  · intro h; exact (h (Finset.mem_univ i)).elim

private lemma evalSP_add {R : Type} [CommRing R] (k : ℕ) (f g : SPolyZ) :
    (evalSP k (spAdd f g) : MvPolynomial (Fin k) R) = evalSP k f + evalSP k g := by
  simp [evalSP, spAdd, List.map_append, List.sum_append]

private lemma evalSP_neg {R : Type} [CommRing R] (k : ℕ) (f : SPolyZ) :
    (evalSP k (spNeg f) : MvPolynomial (Fin k) R) = -evalSP k f := by
  induction f with
  | nil => simp [evalSP, spNeg]
  | cons t ts ih =>
    simp only [evalSP, spNeg, List.map_cons, List.sum_cons, map_neg, neg_mul] at ih ⊢
    rw [ih, neg_add]

private lemma evalSP_sub {R : Type} [CommRing R] (k : ℕ) (f g : SPolyZ) :
    (evalSP k (spSub f g) : MvPolynomial (Fin k) R) = evalSP k f - evalSP k g := by
  change evalSP k (spAdd f (spNeg g)) = _
  rw [evalSP_add, evalSP_neg, sub_eq_add_neg]

private lemma evalSP_scale {R : Type} [CommRing R] (k : ℕ) (c : ℤ) (f : SPolyZ) :
    (evalSP k (spScale c f) : MvPolynomial (Fin k) R) =
      MvPolynomial.C (algebraMap ℤ R c) * evalSP k f := by
  induction f with
  | nil => simp [evalSP, spScale]
  | cons t ts ih =>
    simp only [evalSP, spScale, List.map_cons, List.sum_cons, map_mul, mul_assoc] at ih ⊢
    rw [mul_add, ih]

private lemma evalSP_mul {R : Type} [CommRing R] (k : ℕ) (f g : SPolyZ) :
    (evalSP k (spMul k f g) : MvPolynomial (Fin k) R) = evalSP k f * evalSP k g := by
  induction f with
  | nil => simp [evalSP, spMul]
  | cons t₁ ts ih =>
    simp only [spMul, List.flatMap_cons]
    change evalSP k (spAdd (g.map fun t₂ => spMulTerm k t₁ t₂) (spMul k ts g)) = _
    rw [evalSP_add, ih]
    simp only [evalSP, List.map_cons, List.sum_cons, add_mul]
    congr 1
    clear ih ts
    induction g with
    | nil => simp
    | cons t₂ gs ihg =>
      simp only [List.map_cons, List.sum_cons, mul_add, ← ihg]
      congr 1
      simp only [spMulTerm, map_mul]
      have hprod : (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^
          ((List.range k).map fun j => t₁.1.getD j 0 + t₂.1.getD j 0).getD i.1 0) =
          (∏ i : Fin k, MvPolynomial.X i ^ t₁.1.getD i.1 0) *
          (∏ i : Fin k, MvPolynomial.X i ^ t₂.1.getD i.1 0) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [getD_map_range k _ 0 i.1 i.2, pow_add]
      rw [hprod]
      ring

private lemma foldl_range_succ {α : Type} (m : ℕ) (step : α → ℕ → α) (init : α) :
    (List.range (m + 1)).foldl step init = step ((List.range m).foldl step init) m := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma evalSP_pow {R : Type} [CommRing R] (k : ℕ) (f : SPolyZ) (m : ℕ) :
    (evalSP k (spPow k f m) : MvPolynomial (Fin k) R) = (evalSP k f) ^ m := by
  induction m with
  | zero => simp [spPow, evalSP_const, map_one]
  | succ m ih =>
    unfold spPow at ih ⊢
    rw [foldl_range_succ, evalSP_mul, ih, pow_succ]

private lemma normExp_eq_iff (k : ℕ) (e₁ e₂ : List ℕ) :
    normExp k e₁ = normExp k e₂ ↔ ∀ i : Fin k, e₁.getD i.1 0 = e₂.getD i.1 0 := by
  refine ⟨fun h i => ?_, fun h => List.ext_getElem (by simp [normExp]) fun i hi1 hi2 => ?_⟩
  · have := congr_arg (fun l => l.getD i.1 0) h
    simpa [normExp, getD_map_range k _ 0 i.1 i.2] using this
  · have hik : i < k := by simpa [normExp] using hi1
    simpa [normExp, hik] using h ⟨i, hik⟩

private lemma coeff_evalSP_int (k : ℕ) (f : SPolyZ) (s : Fin k →₀ ℕ) :
    MvPolynomial.coeff s (evalSP k f : MvPolynomial (Fin k) ℤ) =
      spCoeff k f ((List.range k).map fun i => if h : i < k then s ⟨i, h⟩ else 0) := by
  let es : List ℕ := (List.range k).map fun i => if h : i < k then s ⟨i, h⟩ else 0
  have hfold : ∀ (l : SPolyZ) (acc : ℤ),
      l.foldl (fun a t => if normExp k t.1 = normExp k es then a + t.2 else a) acc =
        acc + MvPolynomial.coeff s (evalSP k l : MvPolynomial (Fin k) ℤ) := by
    intro l
    induction l with
    | nil => intro acc; simp [evalSP]
    | cons t ts ih =>
      intro acc
      simp only [List.foldl_cons, ih, evalSP, List.map_cons, List.sum_cons,
        MvPolynomial.coeff_add]
      have hmon : MvPolynomial.C (algebraMap ℤ ℤ t.2) *
          (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ t.1.getD i.1 0) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : Fin k => t.1.getD i.1 0)
            t.2 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rfl
      rw [hmon, MvPolynomial.coeff_monomial]
      have hcond : (Finsupp.equivFunOnFinite.symm (fun i : Fin k => t.1.getD i.1 0) = s) ↔
          normExp k t.1 = normExp k es := by
        rw [normExp_eq_iff]
        refine ⟨fun h i => ?_, fun h => ?_⟩
        · have := DFunLike.congr_fun h i
          simpa [es, getD_map_range k _ 0 i.1 i.2, i.2] using this
        · ext i
          simpa [es, getD_map_range k _ 0 i.1 i.2, i.2] using h i
      by_cases hc : normExp k t.1 = normExp k es
      · rw [if_pos hc, if_pos (hcond.mpr hc), add_assoc]
      · rw [if_neg hc, if_neg (mt hcond.mp hc), zero_add]
  exact (by unfold spCoeff; rw [hfold, zero_add] : spCoeff k f es = _).symm

private lemma foldl_and_true {α : Type} (l : List α) (p : α → Bool) :
    l.foldl (fun acc x => acc && p x) true = true ↔ ∀ x ∈ l, p x = true := by
  have hgen : ∀ b : Bool, l.foldl (fun acc x => acc && p x) b = true ↔
      b = true ∧ ∀ x ∈ l, p x = true := by
    induction l with
    | nil => intro b; simp
    | cons x xs ih =>
      intro b
      simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      tauto
  simpa using hgen true

private lemma foldl2_and_true {α β : Type} (l₁ : List α) (l₂ : List β) (p : α → β → Bool) :
    l₁.foldl (fun ok a => l₂.foldl (fun ok2 b => ok2 && p a b) ok) true = true ↔
      ∀ a ∈ l₁, ∀ b ∈ l₂, p a b = true := by
  have hg1 : ∀ (l : List β) (q : β → Bool) (b : Bool),
      l.foldl (fun acc x => acc && q x) b = true ↔ b = true ∧ ∀ x ∈ l, q x = true := by
    intro l q; induction l with
    | nil => intro b; simp
    | cons x xs ih =>
      intro b; simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      tauto
  have hg2 : ∀ (b : Bool),
      l₁.foldl (fun ok a => l₂.foldl (fun ok2 y => ok2 && p a y) ok) b = true ↔
        b = true ∧ ∀ a ∈ l₁, ∀ y ∈ l₂, p a y = true := by
    induction l₁ with
    | nil => intro b; simp
    | cons x xs ih =>
      intro b; simp only [List.foldl_cons, ih, hg1, List.mem_cons, forall_eq_or_imp]; tauto
  simpa using hg2 true

private lemma spIsZero_iff (k : ℕ) (f : SPolyZ) :
    spIsZero k f = true ↔ (evalSP k f : MvPolynomial (Fin k) ℤ) = 0 := by
  unfold spIsZero
  rw [foldl_and_true]
  simp only [decide_eq_true_eq]
  refine ⟨fun h => ?_, fun h t _ => ?_⟩
  · ext s
    rw [MvPolynomial.coeff_zero, coeff_evalSP_int]
    let es : List ℕ := (List.range k).map fun i => if hi : i < k then s ⟨i, hi⟩ else 0
    by_cases hex : ∃ t ∈ f, normExp k t.1 = normExp k es
    · obtain ⟨t, htf, hte⟩ := hex
      have hsame : spCoeff k f es = spCoeff k f t.1 := by
        simp only [spCoeff, hte]
      rw [hsame, h t htf]
    · push Not at hex
      have hzero : ∀ (l : SPolyZ), (∀ t ∈ l, normExp k t.1 ≠ normExp k es) →
          ∀ acc : ℤ, l.foldl (fun a t => if normExp k t.1 = normExp k es then a + t.2 else a) acc =
            acc := by
        intro l
        induction l with
        | nil => simp
        | cons t ts ih =>
          intro hl acc
          rw [List.foldl_cons, if_neg (hl t List.mem_cons_self)]
          exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) acc
      exact hzero f hex 0
  · let s : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin k => t.1.getD i.1 0
    have hs := congr_arg (MvPolynomial.coeff s) h
    rw [MvPolynomial.coeff_zero, coeff_evalSP_int] at hs
    have hne : normExp k ((List.range k).map fun i => if hi : i < k then s ⟨i, hi⟩ else 0) =
        normExp k t.1 := by
      rw [normExp_eq_iff]
      intro i
      simp [s, i.2]
    simpa [spCoeff, hne] using hs

private lemma spEq_iff (k : ℕ) (f g : SPolyZ) :
    spEq k f g = true ↔
      (evalSP k f : MvPolynomial (Fin k) ℤ) = (evalSP k g : MvPolynomial (Fin k) ℤ) := by
  rw [spEq, spIsZero_iff, evalSP_sub, sub_eq_zero]

private lemma evalSP_linComb {R : Type} [CommRing R] (k : ℕ) (qs fs : List SPolyZ) :
    (evalSP k (spLinComb k qs fs) : MvPolynomial (Fin k) R) =
      ∑ i ∈ Finset.range fs.length,
        evalSP k (qs.getD i []) * evalSP k (fs.getD i []) := by
  have hstep : ∀ m : ℕ,
      (evalSP k ((List.range m).foldl
        (fun acc i => spAdd acc (spMul k (qs.getD i []) (fs.getD i []))) spZero) :
        MvPolynomial (Fin k) R) =
      ∑ i ∈ Finset.range m, evalSP k (qs.getD i []) * evalSP k (fs.getD i []) := by
    intro m
    induction m with
    | zero => simp [evalSP_zero]
    | succ m ih =>
      rw [foldl_range_succ, evalSP_add, evalSP_mul, ih, Finset.sum_range_succ]
  exact hstep fs.length

private lemma linComb_mem_span {R : Type} [CommRing R] (k : ℕ) (qs gens : List SPolyZ) :
    (evalSP k (spLinComb k qs gens) : MvPolynomial (Fin k) R) ∈
      Ideal.span { g | ∃ f ∈ gens, g = evalSP k f } := by
  rw [evalSP_linComb]
  refine sum_mem fun i hi => Ideal.mul_mem_left _ _ ?_
  have hilt : i < gens.length := Finset.mem_range.mp hi
  refine Ideal.subset_span ⟨gens[i], List.getElem_mem hilt, ?_⟩
  simp [List.getD_eq_getElem?_getD, hilt]

private lemma spInIdealZLoc_iff (p : ℕ) [Fact p.Prime] (k : ℕ) (target : SPolyZ)
    (gens : List SPolyZ) :
    (∃ (s : ℤ) (qs : List SPolyZ), spInIdealZLoc p k s target gens qs = true) ↔
      (evalSP k target : MvPolynomial (Fin k) (ZLoc p)) ∈
        Ideal.span { g | ∃ f ∈ gens, g = evalSP k f } := by
  have hmod : ∀ s : ℤ, s % (p : ℤ) ≠ 0 ↔ s ∉ Ideal.span {(p : ℤ)} := by
    intro s
    rw [Ideal.mem_span_singleton, Int.dvd_iff_emod_eq_zero]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, qs, h⟩
    simp only [spInIdealZLoc, Bool.and_eq_true, decide_eq_true_eq, spEq_iff] at h
    obtain ⟨hs, heq⟩ := h
    have heqR : (evalSP k (spScale s target) : MvPolynomial (Fin k) (ZLoc p)) =
        evalSP k (spLinComb k qs gens) := by
      rw [← evalSP_map (algebraMap ℤ (ZLoc p)), ← evalSP_map (algebraMap ℤ (ZLoc p)), heq]
    rw [evalSP_scale] at heqR
    have hmem : MvPolynomial.C (algebraMap ℤ (ZLoc p) s) *
        (evalSP k target : MvPolynomial (Fin k) (ZLoc p)) ∈
        Ideal.span { g | ∃ f ∈ gens, g = evalSP k f } := by
      have hl := linComb_mem_span (R := ZLoc p) k qs gens
      rw [← heqR] at hl
      simpa only [eq_intCast] using hl
    have hunit : IsUnit (algebraMap ℤ (ZLoc p) s) :=
      IsLocalization.map_units (ZLoc p) (⟨s, (hmod s).mp hs⟩ : (Ideal.span {(p : ℤ)}).primeCompl)
    obtain ⟨u, hu⟩ := hunit
    have hinv := Ideal.mul_mem_left _ (MvPolynomial.C (↑u⁻¹ : ZLoc p)) hmem
    rwa [← hu, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hinv
  · intro hmem
    -- Clear prime-to-p denominators from a linear combination in `ZLoc p[X]`
    have hclear : ∀ g ∈ Ideal.span ({ q : MvPolynomial (Fin k) (ZLoc p) |
        ∃ f ∈ gens, q = evalSP k f }),
        ∃ (s : (Ideal.span {(p : ℤ)}).primeCompl) (qs : Fin gens.length → MvPolynomial (Fin k) ℤ),
          MvPolynomial.C (algebraMap ℤ (ZLoc p) s.1) * g =
            ∑ i : Fin gens.length,
              MvPolynomial.map (algebraMap ℤ (ZLoc p)) (qs i) *
                evalSP k (gens[i.1]) := by
      intro g hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨f, hf, rfl⟩
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hf
        refine ⟨1, fun i => if i.1 = idx then 1 else 0, ?_⟩
        simp only [Submonoid.coe_one, map_one, one_mul]
        rw [Finset.sum_eq_single ⟨idx, hidx⟩]
        · simp
        · intro j _ hj; rw [if_neg (Fin.val_ne_of_ne hj)]; simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      · exact ⟨1, fun _ => 0, by simp⟩
      · rintro a b _ _ ⟨s₁, q₁, h₁⟩ ⟨s₂, q₂, h₂⟩
        refine ⟨s₁ * s₂, fun i => MvPolynomial.C s₂.1 * q₁ i + MvPolynomial.C s₁.1 * q₂ i, ?_⟩
        have ha : MvPolynomial.C (algebraMap ℤ (ZLoc p) (s₁ * s₂).1) * a =
            MvPolynomial.C (algebraMap ℤ (ZLoc p) s₂.1) *
              (MvPolynomial.C (algebraMap ℤ (ZLoc p) s₁.1) * a) := by
          simp only [Submonoid.coe_mul, map_mul]; ring
        have hb : MvPolynomial.C (algebraMap ℤ (ZLoc p) (s₁ * s₂).1) * b =
            MvPolynomial.C (algebraMap ℤ (ZLoc p) s₁.1) *
              (MvPolynomial.C (algebraMap ℤ (ZLoc p) s₂.1) * b) := by
          simp only [Submonoid.coe_mul, map_mul]; ring
        rw [mul_add, ha, hb, h₁, h₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_add, map_mul, MvPolynomial.map_C, add_mul, mul_assoc]
      · rintro a b _ ⟨s₁, q₁, h₁⟩
        classical
        have hden : ∀ m : Fin k →₀ ℕ,
            ∃ (num : ℤ) (den : (Ideal.span {(p : ℤ)}).primeCompl),
              IsLocalization.mk' (ZLoc p) num den = MvPolynomial.coeff m a :=
          fun m => IsLocalization.exists_mk'_eq _ _
        choose num den hnd using hden
        let D : (Ideal.span {(p : ℤ)}).primeCompl := ∏ m ∈ a.support, den m
        let aZ : MvPolynomial (Fin k) ℤ :=
          ∑ m ∈ a.support, MvPolynomial.monomial m
            (num m * ∏ m' ∈ a.support.erase m, (den m').1)
        have haZ : MvPolynomial.map (algebraMap ℤ (ZLoc p)) aZ =
            MvPolynomial.C (algebraMap ℤ (ZLoc p) D.1) * a := by
          conv_rhs => rw [a.as_sum]
          simp only [aZ, map_sum, MvPolynomial.map_monomial, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [MvPolynomial.C_mul_monomial]
          congr 1
          have hD : D.1 = (den m).1 * ∏ m' ∈ a.support.erase m, (den m').1 := by
            have hcoe : D.1 = ∏ m' ∈ a.support, (den m').1 :=
              map_prod (Ideal.span {(p : ℤ)}).primeCompl.subtype den a.support
            rw [hcoe, ← Finset.mul_prod_erase a.support (fun m' => (den m').1) hm]
          have hspec : algebraMap ℤ (ZLoc p) (num m) =
              MvPolynomial.coeff m a * algebraMap ℤ (ZLoc p) (den m).1 := by
            rw [← hnd m, mul_comm, IsLocalization.mk'_spec' (ZLoc p) (num m) (den m)]
          rw [map_mul, hspec, hD, map_mul]
          ring
        refine ⟨D * s₁, fun i => aZ * q₁ i, ?_⟩
        have hlhs : MvPolynomial.C (algebraMap ℤ (ZLoc p) (D * s₁).1) * (a * b) =
            MvPolynomial.map (algebraMap ℤ (ZLoc p)) aZ *
              (MvPolynomial.C (algebraMap ℤ (ZLoc p) s₁.1) * b) := by
          rw [haZ, Submonoid.coe_mul, map_mul, map_mul]; ring
        rw [smul_eq_mul, hlhs, h₁, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [map_mul, mul_assoc]
    obtain ⟨s, qpoly, hsq⟩ := hclear _ hmem
    classical
    let toSP : MvPolynomial (Fin k) ℤ → SPolyZ := fun q =>
      q.support.toList.map fun m =>
        ((List.range k).map fun i => if hi : i < k then m ⟨i, hi⟩ else 0,
         MvPolynomial.coeff m q)
    have hev_toSP : ∀ q : MvPolynomial (Fin k) ℤ, evalSP k (toSP q) = q := by
      intro q
      unfold evalSP toSP
      rw [List.map_map]
      have hlist : q.support.toList.map ((fun t : List ℕ × ℤ =>
          MvPolynomial.C (algebraMap ℤ ℤ t.2) *
            ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ t.1.getD i.1 0) ∘
          fun m : Fin k →₀ ℕ => ((List.range k).map fun i => if hi : i < k then m ⟨i, hi⟩ else 0,
            MvPolynomial.coeff m q)) =
          q.support.toList.map (fun m => MvPolynomial.monomial m (MvPolynomial.coeff m q)) := by
        refine List.map_congr_left fun m _ => ?_
        simp only [Function.comp_apply, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), eq_intCast, Int.cast_id]
        congr 1
        refine Finset.prod_congr rfl fun i _ => by
          congr 1; simp [List.getD_eq_getElem?_getD, i.2]
      rw [hlist]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      exact q.as_sum.symm
    let qs : List SPolyZ :=
      (List.range gens.length).map fun i =>
        if hi : i < gens.length then toSP (qpoly ⟨i, hi⟩) else []
    refine ⟨s.1, qs, ?_⟩
    simp only [spInIdealZLoc, Bool.and_eq_true, decide_eq_true_eq, spEq_iff]
    refine ⟨(hmod s.1).mpr s.2, ?_⟩
    have hinj : Function.Injective (algebraMap ℤ (ZLoc p)) :=
      IsLocalization.injective (ZLoc p) (M := (Ideal.span {(p : ℤ)}).primeCompl) (by
        intro x hx
        exact mem_nonZeroDivisors_of_ne_zero fun h0 => hx (h0 ▸ Ideal.zero_mem _))
    apply MvPolynomial.map_injective (algebraMap ℤ (ZLoc p)) hinj
    have h1 : MvPolynomial.map (algebraMap ℤ (ZLoc p)) (evalSP k (spScale s.1 target)) =
        MvPolynomial.C (algebraMap ℤ (ZLoc p) s.1) *
          (evalSP k target : MvPolynomial (Fin k) (ZLoc p)) := by
      rw [evalSP_map (algebraMap ℤ (ZLoc p)), evalSP_scale]
      simp only [eq_intCast]
    have h2 : MvPolynomial.map (algebraMap ℤ (ZLoc p)) (evalSP k (spLinComb k qs gens)) =
        ∑ i : Fin gens.length,
          (evalSP k (qs.getD i.1 []) : MvPolynomial (Fin k) (ZLoc p)) *
            evalSP k (gens.getD i.1 []) := by
      rw [evalSP_map (algebraMap ℤ (ZLoc p)), evalSP_linComb, ← Fin.sum_univ_eq_sum_range]
    rw [h1, h2]
    refine hsq.trans (Finset.sum_congr rfl fun i _ => ?_)
    have hq : qs.getD i.1 [] = toSP (qpoly i) := by
      simp [qs, List.getD_eq_getElem?_getD, i.2]
    have hg : gens.getD i.1 [] = gens[i.1] := by
      simp [List.getD_eq_getElem?_getD, i.2]
    rw [hq, hg, ← evalSP_map (algebraMap ℤ (ZLoc p)) k (toSP (qpoly i)),
      hev_toSP (qpoly i)]

private lemma evalSP_pderiv {R : Type} [CommRing R] (k : ℕ) (j : Fin k) (f : SPolyZ) :
    (evalSP k (spPderiv k j.1 f) : MvPolynomial (Fin k) R) =
      MvPolynomial.pderiv j (evalSP k f) := by
  induction f with
  | nil => simp [evalSP, spPderiv]
  | cons t ts ih =>
    simp only [spPderiv, List.filterMap_cons, evalSP, List.map_cons, List.sum_cons, map_add]
    have hmon : MvPolynomial.pderiv j
        (MvPolynomial.C (algebraMap ℤ R t.2) *
          ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ t.1.getD i.1 0) =
        if t.1.getD j.1 0 = 0 then 0
        else MvPolynomial.C (algebraMap ℤ R ((t.1.getD j.1 0 : ℤ) * t.2)) *
          ∏ i : Fin k, MvPolynomial.X i ^
            ((List.range k).map fun u =>
              if u = j.1 then t.1.getD j.1 0 - 1 else t.1.getD u 0).getD i.1 0 := by
      let m : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin k => t.1.getD i.1 0
      have hmeq : MvPolynomial.C (algebraMap ℤ R t.2) *
          (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ t.1.getD i.1 0) =
          MvPolynomial.monomial m (algebraMap ℤ R t.2) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; rfl
      rw [hmeq, MvPolynomial.pderiv_monomial]
      have hmj : m j = t.1.getD j.1 0 := rfl
      by_cases h0 : t.1.getD j.1 0 = 0
      · rw [if_pos h0, hmj, h0]; simp
      · rw [if_neg h0, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        congr 1
        · simp [hmj, mul_comm, eq_intCast]
        · refine Finset.prod_congr rfl fun i _ => ?_
          congr 1
          rw [getD_map_range k _ 0 i.1 i.2, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hij : i = j
          · subst hij; simp [hmj]
          · rw [if_neg (Ne.symm hij), if_neg (Fin.val_ne_of_ne hij), Nat.sub_zero]; rfl
    by_cases h0 : t.1.getD j.1 0 = 0
    · simp only [h0, ↓reduceIte, hmon, zero_add]
      exact ih
    · simp only [h0, ↓reduceIte, List.map_cons, List.sum_cons, hmon]
      congr 1

private lemma spTermDeg_eq_sum (a : ℕ) (e : List ℕ) :
    spTermDeg a e = ∑ i ∈ Finset.range a, e.getD i 0 := by
  have h : ∀ m : ℕ, (List.range m).foldl (fun acc i => acc + e.getD i 0) 0 =
      ∑ i ∈ Finset.range m, e.getD i 0 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [foldl_range_succ, ih, Finset.sum_range_succ]
  exact h a

private lemma spTermDeg_le_spMaxDeg (a : ℕ) (f : SPolyZ) (t : List ℕ × ℤ) (ht : t ∈ f) :
    spTermDeg a t.1 ≤ spMaxDeg a f := by
  have h : ∀ (l : SPolyZ) (init : ℕ),
      init ≤ l.foldl (fun acc x => max acc (spTermDeg a x.1)) init ∧
      ∀ x ∈ l, spTermDeg a x.1 ≤ l.foldl (fun acc y => max acc (spTermDeg a y.1)) init := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init (spTermDeg a x.1))
      refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_trans (le_max_right _ _) h1
      · exact h2 y hy
  exact (h f 0).2 t ht

private lemma evalSP_subst {R : Type} [CommRing R] (a k : ℕ) (f : SPolyZ) (Ps : List SPolyZ) :
    (evalSP k (spSubst a k f Ps) : MvPolynomial (Fin k) R) =
      MvPolynomial.aeval (fun i : Fin a => (evalSP k (Ps.getD i.1 []) : MvPolynomial (Fin k) R))
        (evalSP a f : MvPolynomial (Fin a) R) := by
  have hmon : ∀ (e : List ℕ) (m : ℕ),
      (evalSP k ((List.range m).foldl
        (fun acc i => spMul k acc (spPow k (Ps.getD i []) (e.getD i 0))) (spConst k 1)) :
        MvPolynomial (Fin k) R) =
      ∏ i ∈ Finset.range m, (evalSP k (Ps.getD i [])) ^ e.getD i 0 := by
    intro e m; induction m with
    | zero => simp [evalSP_const, map_one]
    | succ m ih => rw [foldl_range_succ, evalSP_mul, evalSP_pow, ih, Finset.prod_range_succ]
  have hfold : ∀ (l : SPolyZ) (init : SPolyZ),
      (evalSP k (l.foldl (fun acc t =>
        spAdd acc (spScale t.2 ((List.range a).foldl
          (fun m i => spMul k m (spPow k (Ps.getD i []) (t.1.getD i 0))) (spConst k 1)))) init) :
        MvPolynomial (Fin k) R) =
      evalSP k init + MvPolynomial.aeval
        (fun i : Fin a => (evalSP k (Ps.getD i.1 []) : MvPolynomial (Fin k) R))
        (evalSP a l : MvPolynomial (Fin a) R) := by
    intro l; induction l with
    | nil => intro init; simp [evalSP]
    | cons t ts ih =>
      intro init
      simp only [List.foldl_cons, ih, evalSP_add, evalSP_scale, hmon,
        ← Fin.prod_univ_eq_prod_range]
      simp only [evalSP, List.map_cons, List.sum_cons, map_add, map_mul, map_prod, map_pow,
        MvPolynomial.aeval_X, add_assoc]
      congr 2; congr 1
      change MvPolynomial.C (algebraMap ℤ R t.2) =
        (MvPolynomial.aeval _) (algebraMap R (MvPolynomial (Fin a) R) (algebraMap ℤ R t.2))
      exact (MvPolynomial.aeval_C _ (algebraMap ℤ R t.2)).symm
  dsimp only [spSubst, spSubstMon]
  rw [hfold, evalSP_zero, zero_add]

private lemma evalSP_substFrac {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    (a k : ℕ) (f : SPolyZ) (Ps : List SPolyZ) (h : SPolyZ) (d : ℕ)
    (φ : MvPolynomial (Fin k) R →ₐ[R] S) (u : Sˣ) (hu : φ (evalSP k h) = u.1) :
    φ (evalSP k (spSubstFrac a k f Ps h d)) =
      (u.1 ^ (d * spMaxDeg a f)) *
        MvPolynomial.aeval
          (fun i : Fin a => φ (evalSP k (Ps.getD i.1 [])) * (↑(u ^ d)⁻¹ : S))
          (evalSP a f : MvPolynomial (Fin a) R) := by
  let D := spMaxDeg a f
  have hmon : ∀ (e : List ℕ) (init : SPolyZ) (m : ℕ),
      (evalSP k ((List.range m).foldl
        (fun acc i => spMul k acc (spPow k (Ps.getD i []) (e.getD i 0))) init) :
        MvPolynomial (Fin k) R) =
      evalSP k init * ∏ i ∈ Finset.range m, (evalSP k (Ps.getD i [])) ^ e.getD i 0 := by
    intro e init m; induction m with
    | zero => simp
    | succ m ih =>
      rw [foldl_range_succ, evalSP_mul, evalSP_pow, ih, Finset.prod_range_succ, mul_assoc]
  have hfold : ∀ (l : SPolyZ), (∀ t ∈ l, spTermDeg a t.1 ≤ D) → ∀ init : SPolyZ,
      φ (evalSP k (l.foldl (fun acc t =>
        spAdd acc (spScale t.2 ((List.range a).foldl
          (fun m i => spMul k m (spPow k (Ps.getD i []) (t.1.getD i 0)))
          (spPow k h (d * (D - spTermDeg a t.1)))))) init)) =
      φ (evalSP k init) + u.1 ^ (d * D) *
        MvPolynomial.aeval
          (fun i : Fin a => φ (evalSP k (Ps.getD i.1 [])) * (↑(u ^ d)⁻¹ : S))
          (evalSP a l : MvPolynomial (Fin a) R) := by
    intro l; induction l with
    | nil => intro _ init; simp [evalSP]
    | cons t ts ih =>
      intro hl init
      have htD : spTermDeg a t.1 ≤ D := hl t List.mem_cons_self
      rw [List.foldl_cons, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      simp only [evalSP_add, evalSP_scale, hmon, evalSP_pow, ← Fin.prod_univ_eq_prod_range,
        map_add, map_mul, map_pow, map_prod, hu]
      have hts : evalSP a (t :: ts) =
          (MvPolynomial.C (algebraMap ℤ R t.2) *
            ∏ i : Fin a, (MvPolynomial.X i : MvPolynomial (Fin a) R) ^ t.1.getD i.1 0) +
          evalSP a ts := rfl
      rw [hts, map_add, mul_add, add_assoc]
      congr 2
      rw [map_mul, map_prod]
      have hc : φ (MvPolynomial.C (algebraMap ℤ R t.2)) =
          (MvPolynomial.aeval
            (fun i : Fin a => φ (evalSP k (Ps.getD i.1 [])) * (↑(u ^ d)⁻¹ : S)))
            (MvPolynomial.C (algebraMap ℤ R t.2)) := by
        exact (φ.commutes (algebraMap ℤ R t.2)).trans (MvPolynomial.aeval_C _ _).symm
      rw [hc]
      have hpr : (∏ i : Fin a, (MvPolynomial.aeval
          (fun i : Fin a => φ (evalSP k (Ps.getD i.1 [])) * (↑(u ^ d)⁻¹ : S)))
          (MvPolynomial.X i ^ t.1.getD i.1 0 : MvPolynomial (Fin a) R)) =
          (∏ i : Fin a, φ (evalSP k (Ps.getD i.1 [])) ^ t.1.getD i.1 0) *
          ((↑(u ^ d)⁻¹ : S) ^ spTermDeg a t.1) := by
        simp only [map_pow, MvPolynomial.aeval_X, mul_pow, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_pow_eq_pow_sum, spTermDeg_eq_sum, ← Fin.sum_univ_eq_sum_range]
      rw [hpr]
      have hu_can : u.1 ^ (d * D) * (↑(u ^ d)⁻¹ : S) ^ spTermDeg a t.1 =
          u.1 ^ (d * (D - spTermDeg a t.1)) := by
        have hsplit : d * D = d * (D - spTermDeg a t.1) + d * spTermDeg a t.1 := by
          rw [← mul_add, Nat.sub_add_cancel htD]
        rw [hsplit, pow_add, mul_assoc]
        have hinv : u.1 ^ (d * spTermDeg a t.1) * (↑(u ^ d)⁻¹ : S) ^ spTermDeg a t.1 = 1 := by
          rw [pow_mul, ← mul_pow]
          change ((u ^ d).1 * (↑(u ^ d)⁻¹ : S)) ^ spTermDeg a t.1 = 1
          rw [Units.mul_inv, one_pow]
        rw [hinv, mul_one]
      set cS := (MvPolynomial.aeval
        (fun i : Fin a => φ (evalSP k (Ps.getD i.1 [])) * (↑(u ^ d)⁻¹ : S)))
        (MvPolynomial.C (algebraMap ℤ R t.2))
      set pS := ∏ i : Fin a, φ (evalSP k (Ps.getD i.1 [])) ^ t.1.getD i.1 0
      calc cS * (u.1 ^ (d * (D - spTermDeg a t.1)) * pS)
          = cS * pS * (u.1 ^ (d * D) * (↑(u ^ d)⁻¹ : S) ^ spTermDeg a t.1) := by
            rw [hu_can]; ring
        _ = u.1 ^ (d * D) * (cS * (pS * (↑(u ^ d)⁻¹ : S) ^ spTermDeg a t.1)) := by ring
  dsimp only [spSubstFrac, spSubstMon]
  rw [hfold f (spTermDeg_le_spMaxDeg a f) spZero, evalSP_zero, map_zero, zero_add]

-- Permutation and determinant bridge

private lemma insertAtNat_length (x pos : ℕ) (l : List ℕ) :
    (insertAtNat x pos l).length = l.length + 1 := by
  simp only [insertAtNat, List.length_append, List.length_take, List.length_cons,
    List.length_drop]
  omega

private lemma insertAtNat_getD (x pos : ℕ) (l : List ℕ) (hp : pos ≤ l.length) (k : ℕ) :
    (insertAtNat x pos l).getD k 0 =
      if k < pos then l.getD k 0 else if k = pos then x else l.getD (k - 1) 0 := by
  unfold insertAtNat
  simp only [List.getD_eq_getElem?_getD]
  have htl : (l.take pos).length = pos := List.length_take_of_le hp
  by_cases hk1 : k < pos
  · rw [if_pos hk1, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hk1]
  · rw [if_neg hk1, List.getElem?_append_right (by omega), htl]
    by_cases hk2 : k = pos
    · subst hk2; simp
    · have hpos : k - pos = (k - 1 - pos) + 1 := by omega
      rw [if_neg hk2, hpos, List.getElem?_cons_succ, List.getElem?_drop]
      congr 2; omega

private lemma allPerms_eq_equiv (b : ℕ) :
    List.Perm (allPerms b)
      ((Finset.univ : Finset (Equiv.Perm (Fin b))).toList.map fun σ =>
        (List.range b).map fun i => if hi : i < b then (σ ⟨i, hi⟩).1 else 0) := by
  induction b with
  | zero =>
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))).toList = [Equiv.refl _] := by
      have hs : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {Equiv.refl _} := by
        ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext x; exact Fin.elim0 x
      rw [hs, Finset.toList_singleton]
    rw [huniv]; simp [allPerms]
  | succ b ih =>
    let enc : ∀ m, Equiv.Perm (Fin m) → List ℕ := fun m σ =>
      (List.range m).map fun i => if hi : i < m then (σ ⟨i, hi⟩).1 else 0
    have henc_inj : ∀ m, Function.Injective (enc m) := by
      intro m σ₁ σ₂ h
      ext ⟨i, hi⟩
      have := congr_arg (fun l => l.getD i 0) h
      simpa [enc, getD_map_range m _ 0 i hi, hi] using this
    have henc_len : ∀ m (σ : Equiv.Perm (Fin m)), (enc m σ).length = m := by
      intro m σ; simp [enc]
    have hstep : allPerms (b + 1) =
        (allPerms b).flatMap fun l =>
          (List.range (b + 1)).map fun pos => insertAtNat b pos l := by
      unfold allPerms; rw [foldl_range_succ]
    rw [hstep]
    have hnodup_lhs : (allPerms (b + 1)).Nodup := by
      have hnd_b : (allPerms b).Nodup :=
        ih.nodup_iff.mpr ((Finset.nodup_toList _).map (henc_inj b))
      rw [hstep, List.nodup_flatMap]
      refine ⟨fun l hl => ?_, ?_⟩
      · have hlen : l.length = b := by
          have hmem := ih.mem_iff.mp hl
          simp only [List.mem_map] at hmem
          obtain ⟨σ, _, rfl⟩ := hmem
          exact henc_len b σ
        have hlt_b : ∀ x ∈ l, x < b := by
          have hmem := ih.mem_iff.mp hl
          simp only [List.mem_map] at hmem
          obtain ⟨σ, _, rfl⟩ := hmem
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨i, hi, rfl⟩ := hx
          have hib : i < b := List.mem_range.mp hi
          exact (dif_pos hib).symm ▸ (σ ⟨i, hib⟩).2
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro p₁ hp₁ p₂ hp₂ heq
        simp only [List.mem_range] at hp₁ hp₂
        by_contra hne
        have hv := congr_arg (fun r => r.getD p₁ 0) heq
        rw [insertAtNat_getD b p₁ l (by omega) p₁, if_neg (lt_irrefl _), if_pos rfl,
            insertAtNat_getD b p₂ l (by omega) p₁] at hv
        by_cases h12 : p₁ < p₂
        · rw [if_pos h12] at hv
          have hmem_p1 : l.getD p₁ 0 ∈ l := by
            simp [List.getD_eq_getElem?_getD, show p₁ < l.length by omega]
          exact Nat.ne_of_gt (hlt_b _ hmem_p1) hv
        · rw [if_neg h12, if_neg hne] at hv
          have hmem_p1 : l.getD (p₁ - 1) 0 ∈ l := by
            simp [List.getD_eq_getElem?_getD, show p₁ - 1 < l.length by omega]
          exact Nat.ne_of_gt (hlt_b _ hmem_p1) hv
      · refine hnd_b.pairwise_of_forall_ne fun l₁ hl₁ l₂ hl₂ hne => ?_
        intro w hw1 hw2
        simp only [List.mem_map, List.mem_range] at hw1 hw2
        obtain ⟨p₁, hp₁, rfl⟩ := hw1
        obtain ⟨p₂, hp₂, heq⟩ := hw2
        have hinfo : ∀ l ∈ allPerms b, l.length = b ∧ ∀ x ∈ l, x < b := by
          intro l hl
          have hm := ih.mem_iff.mp hl
          simp only [List.mem_map] at hm
          obtain ⟨σ, _, rfl⟩ := hm
          refine ⟨henc_len b σ, fun x hx => ?_⟩
          rw [List.mem_map] at hx
          obtain ⟨i, hi, rfl⟩ := hx
          have hib : i < b := List.mem_range.mp hi
          exact (dif_pos hib).symm ▸ (σ ⟨i, hib⟩).2
        obtain ⟨hlen1, hlt1⟩ := hinfo l₁ hl₁
        obtain ⟨hlen2, hlt2⟩ := hinfo l₂ hl₂
        have hp_eq : p₁ = p₂ := by
          by_contra hpne
          have hv := congr_arg (fun r => r.getD p₂ 0) heq
          rw [insertAtNat_getD b p₂ l₂ (by omega) p₂, if_neg (lt_irrefl _), if_pos rfl,
              insertAtNat_getD b p₁ l₁ (by omega) p₂] at hv
          by_cases h21 : p₂ < p₁
          · rw [if_pos h21] at hv
            have : l₁.getD p₂ 0 ∈ l₁ := by
              simp [List.getD_eq_getElem?_getD, show p₂ < l₁.length by omega]
            exact Nat.ne_of_gt (hlt1 _ this) hv
          · rw [if_neg h21, if_neg (Ne.symm hpne)] at hv
            have : l₁.getD (p₂ - 1) 0 ∈ l₁ := by
              simp [List.getD_eq_getElem?_getD, show p₂ - 1 < l₁.length by omega]
            exact Nat.ne_of_gt (hlt1 _ this) hv
        subst hp_eq
        apply hne
        refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
        by_cases hip : i < p₁
        · have hv := congr_arg (fun r => r.getD i 0) heq
          rw [insertAtNat_getD b p₁ l₂ (by omega) i, if_pos hip,
              insertAtNat_getD b p₁ l₁ (by omega) i, if_pos hip] at hv
          simpa [List.getD_eq_getElem?_getD, hi1, hi2] using hv.symm
        · have hv := congr_arg (fun r => r.getD (i + 1) 0) heq
          have hnlt : ¬ i + 1 < p₁ := by omega
          have hnep : i + 1 ≠ p₁ := by omega
          rw [insertAtNat_getD b p₁ l₂ (by omega) (i + 1), if_neg hnlt, if_neg hnep,
              insertAtNat_getD b p₁ l₁ (by omega) (i + 1), if_neg hnlt, if_neg hnep] at hv
          simpa [List.getD_eq_getElem?_getD, hi1, hi2] using hv.symm
    have hnodup_rhs : ((Finset.univ : Finset (Equiv.Perm (Fin (b + 1)))).toList.map
        (enc (b + 1))).Nodup :=
      (Finset.nodup_toList _).map (henc_inj (b + 1))
    refine (List.perm_ext_iff_of_nodup (hstep ▸ hnodup_lhs) hnodup_rhs).mpr fun w => ?_
    rw [List.mem_flatMap]
    simp only [List.mem_map, List.mem_range, Finset.mem_toList, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨l, hl, pos, hpos, rfl⟩
      have hm := ih.mem_iff.mp hl
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hm
      obtain ⟨τ, rfl⟩ := hm
      let pFin : Fin (b + 1) := ⟨pos, hpos⟩
      let fn : Fin (b + 1) → Fin (b + 1) := fun k =>
        if hk : k.1 < pos then (τ ⟨k.1, by omega⟩).castSucc
        else if hk2 : k.1 = pos then Fin.last b
        else (τ ⟨k.1 - 1, by omega⟩).castSucc
      have hfn_inj : Function.Injective fn := by
        intro x y hxy
        have hlast : ∀ z : Fin b, z.castSucc ≠ Fin.last b := Fin.castSucc_ne_last
        dsimp only [fn] at hxy
        split_ifs at hxy with hx1 hx2 hy1 hy2 hy1 hy2
        · have := τ.injective (Fin.castSucc_injective b hxy)
          ext; simpa using congr_arg Fin.val this
        · exact (hlast _ hxy).elim
        · have := congr_arg Fin.val (τ.injective (Fin.castSucc_injective b hxy))
          dsimp at this; omega
        · exact (hlast _ hxy.symm).elim
        · ext; omega
        · exact (hlast _ hxy.symm).elim
        · have := congr_arg Fin.val (τ.injective (Fin.castSucc_injective b hxy))
          dsimp at this; omega
        · exact (hlast _ hxy).elim
        · have := congr_arg Fin.val (τ.injective (Fin.castSucc_injective b hxy))
          dsimp at this; omega
      let σ : Equiv.Perm (Fin (b + 1)) := Equiv.ofBijective fn
        ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hfn_inj, rfl⟩)
      refine ⟨σ, List.ext_getElem (by simp [enc, insertAtNat_length]) fun k hk1 hk2 => ?_⟩
      have hkb : k < b + 1 := by simpa [enc] using hk1
      have h1 : (enc (b + 1) σ)[k] = (fn ⟨k, hkb⟩).1 := by
        simp only [enc, List.getElem_map, List.getElem_range, dif_pos hkb]
        exact congr_arg Fin.val (Equiv.ofBijective_apply fn _ ⟨k, hkb⟩)
      have h2 : (insertAtNat b pos (enc b τ))[k] = (insertAtNat b pos (enc b τ)).getD k 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
      rw [h1, h2, insertAtNat_getD b pos (enc b τ) (by rw [henc_len]; omega) k]
      dsimp only [fn]
      split_ifs with c1 c2
      · have hkb' : k < b := by omega
        simp [enc, hkb']
      · rfl
      · have hkm : k - 1 < b := by omega
        simp [enc, hkm]
    · rintro ⟨σ, rfl⟩
      let pFin : Fin (b + 1) := σ.symm (Fin.last b)
      have hne_last : ∀ i : Fin b, σ (pFin.succAbove i) ≠ Fin.last b := by
        intro i h
        have := σ.injective (h.trans (σ.apply_symm_apply (Fin.last b)).symm)
        exact Fin.succAbove_ne pFin i this
      let tf : Fin b → Fin b := fun i =>
        ⟨(σ (pFin.succAbove i)).1,
         lt_of_le_of_ne (Nat.le_of_lt_succ (σ (pFin.succAbove i)).2)
           (fun h => hne_last i (Fin.ext h))⟩
      have htf_inj : Function.Injective tf := by
        intro i j hij
        have h1 : σ (pFin.succAbove i) = σ (pFin.succAbove j) :=
          Fin.ext (show (tf i).1 = (tf j).1 from congr_arg Fin.val hij)
        exact Fin.succAbove_right_injective (σ.injective h1)
      let τ : Equiv.Perm (Fin b) := Equiv.ofBijective tf
        ((Fintype.bijective_iff_injective_and_card tf).mpr ⟨htf_inj, rfl⟩)
      refine ⟨enc b τ, ih.mem_iff.mpr (List.mem_map.mpr ⟨τ, Finset.mem_toList.mpr
        (Finset.mem_univ τ), rfl⟩), ⟨pFin.1, pFin.2, ?_⟩⟩
      refine List.ext_getElem (by simp [insertAtNat_length, enc]) fun k hk1 hk2 => ?_
      have hkb : k < b + 1 := by simpa [enc] using hk2
      have h1 : (insertAtNat b pFin.1 (enc b τ))[k] =
          (insertAtNat b pFin.1 (enc b τ)).getD k 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]
      have h2 : (enc (b + 1) σ)[k] = (σ ⟨k, hkb⟩).1 := by
        simp only [enc, List.getElem_map, List.getElem_range, dif_pos hkb]
      rw [h1, h2, insertAtNat_getD b pFin.1 (enc b τ) (by rw [henc_len]; omega) k]
      split_ifs with c1 c2
      · have hkb' : k < b := by omega
        have hsucc : pFin.succAbove ⟨k, hkb'⟩ = ⟨k, hkb⟩ := by
          ext; simp [Fin.succAbove, Fin.lt_def, c1]
        simp [enc, hkb', τ, tf, hsucc]
      · have hk_eq : (⟨k, hkb⟩ : Fin (b + 1)) = pFin := Fin.ext c2
        rw [hk_eq]; simp [pFin, Fin.last]
      · have hkm : k - 1 < b := by omega
        have hsucc : pFin.succAbove ⟨k - 1, hkm⟩ = ⟨k, hkb⟩ := by
          have hnl : ¬ (⟨k - 1, hkm⟩ : Fin b).castSucc < pFin := by
            rw [Fin.lt_def]; change ¬ k - 1 < pFin.1; omega
          ext; simp only [Fin.succAbove, hnl, ↓reduceIte, Fin.val_succ]; omega
        simp [enc, hkm, τ, tf, hsucc]

private lemma permSign_eq (b : ℕ) (σ : Equiv.Perm (Fin b)) :
    permSign b ((List.range b).map fun i => if hi : i < b then (σ ⟨i, hi⟩).1 else 0) =
      (Equiv.Perm.sign σ : ℤ) := by
  let l := (List.range b).map fun i => if hi : i < b then (σ ⟨i, hi⟩).1 else 0
  have hinner : ∀ (i : ℕ) (hi : i < b) (m : ℕ) (hm : m ≤ i) (s : ℤ),
      (List.range m).foldl (fun s' j => if l.getD i 0 < l.getD j 0 then -s' else s') s =
        s * ∏ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j => j.1 < m),
          (if σ ⟨i, hi⟩ < σ j then (-1 : ℤ) else 1) := by
    intro i hi m hm
    induction m with
    | zero => intro s; simp
    | succ m ihm =>
      intro s
      rw [foldl_range_succ, ihm (by omega)]
      have hmb : m < b := by omega
      have hfilt : (Finset.univ : Finset (Fin b)).filter (fun j => j.1 < m + 1) =
          insert ⟨m, hmb⟩ ((Finset.univ : Finset (Fin b)).filter (fun j => j.1 < m)) := by
        ext ⟨j, hj⟩; simp [Fin.ext_iff]; omega
      have hnot : (⟨m, hmb⟩ : Fin b) ∉
          (Finset.univ : Finset (Fin b)).filter (fun j => j.1 < m) := by simp
      rw [hfilt, Finset.prod_insert hnot]
      have hli : l.getD i 0 = (σ ⟨i, hi⟩).1 := by simp [l, hi]
      have hlm : l.getD m 0 = (σ ⟨m, hmb⟩).1 := by simp [l, hmb]
      rw [hli, hlm]
      by_cases hc : σ ⟨i, hi⟩ < σ ⟨m, hmb⟩
      · have hcv : (σ ⟨i, hi⟩).1 < (σ ⟨m, hmb⟩).1 := hc
        rw [if_pos hcv, if_pos hc]; ring
      · have hcv : ¬ (σ ⟨i, hi⟩).1 < (σ ⟨m, hmb⟩).1 := hc
        rw [if_neg hcv, if_neg hc]; ring
  have houter : ∀ (m : ℕ) (hm : m ≤ b),
      (List.range m).foldl (fun s i =>
        (List.range i).foldl (fun s' j => if l.getD i 0 < l.getD j 0 then -s' else s') s) 1 =
      ∏ p ∈ (Finset.univ : Finset (Fin b × Fin b)).filter (fun p => p.1 < p.2 ∧ p.2.1 < m),
        (if σ p.2 < σ p.1 then (-1 : ℤ) else 1) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [foldl_range_succ, hinner m hm m le_rfl, ihm (by omega)]
      let S₁ := (Finset.univ : Finset (Fin b × Fin b)).filter (fun p => p.1 < p.2 ∧ p.2.1 < m)
      let S₂ := (Finset.univ : Finset (Fin b × Fin b)).filter
        (fun p => p.1.1 < m ∧ p.2 = ⟨m, hm⟩)
      have hunion : (Finset.univ : Finset (Fin b × Fin b)).filter
          (fun p => p.1 < p.2 ∧ p.2.1 < m + 1) = S₁ ∪ S₂ := by
        ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Fin.lt_def, Fin.ext_iff]
        omega
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [S₁, S₂, Finset.mem_filter, Fin.ext_iff] at h1 h2
        omega
      rw [hunion, Finset.prod_union hdisj]
      congr 1
      refine Finset.prod_bij (fun (j : Fin b) _ => (j, ⟨m, hm⟩)) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [S₂, hj]
      · intro j₁ _ j₂ _ h; exact (Prod.mk.inj h).1
      · rintro ⟨j, y⟩ hy
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨j, by simp [hy.1], by simp [hy.2]⟩
      · intro j _; rfl
  change (List.range b).foldl _ 1 = _
  have hsign_aux : Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
    by_cases hb : 2 ≤ b
    · have : Nontrivial (Fin b) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
      let sh : Equiv.Perm (Fin b) →* ℤˣ :=
        MonoidHom.mk' Equiv.Perm.signAux Equiv.Perm.signAux_mul
      have hsurj : Function.Surjective sh := fun u => by
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, Equiv.Perm.signAux_one b⟩
        · exact ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩,
            Equiv.Perm.signAux_swap (by simp [Fin.ext_iff])⟩
      have heq := Equiv.Perm.eq_sign_of_surjective_hom hsurj
      exact (DFunLike.congr_fun heq σ).symm
    · have : Subsingleton (Fin b) := ⟨fun x y => Fin.ext (by omega)⟩
      have hσ1 : σ = 1 := Subsingleton.elim σ 1
      rw [hσ1, map_one, Equiv.Perm.signAux_one]
  rw [houter b le_rfl, hsign_aux]
  unfold Equiv.Perm.signAux
  have hfilt_eq : (Finset.univ : Finset (Fin b × Fin b)).filter
      (fun p => p.1 < p.2 ∧ p.2.1 < b) =
      Finset.univ.offDiag.filter (fun p => p.1 < p.2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, y.2, and_true,
      Finset.mem_offDiag]
    exact ⟨fun h => ⟨ne_of_lt h, h⟩, fun h => h.2⟩
  rw [hfilt_eq]
  change _ = (Units.coeHom ℤ) (∏ x ∈ Equiv.Perm.finPairsLT b, _)
  rw [map_prod]
  refine (Finset.prod_bij (fun (p : Σ a : Fin b, Fin b) _ => (p.2, p.1)) ?_ ?_ ?_ ?_).symm
  · rintro ⟨x, y⟩ hp
    have hlt : y < x := by simpa [Equiv.Perm.mem_finPairsLT] using hp
    simp [Finset.mem_offDiag, ne_of_lt hlt, hlt]
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
    exact ⟨⟨y, x⟩, by simpa [Equiv.Perm.mem_finPairsLT] using hp.2, rfl⟩
  · rintro ⟨x, y⟩ hp
    have hlt : y < x := by simpa [Equiv.Perm.mem_finPairsLT] using hp
    change ((if σ x ≤ σ y then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) =
      if σ x < σ y then (-1 : ℤ) else 1
    by_cases hc : σ x ≤ σ y
    · have hlt' : σ x < σ y := lt_of_le_of_ne hc fun h => (ne_of_gt hlt) (σ.injective h)
      simp [hc, hlt']
    · have hnl : ¬ σ x < σ y := fun h => hc (le_of_lt h)
      simp [hc, hnl]

private lemma evalSP_det {R : Type} [CommRing R] (k b : ℕ) (mat : List (List SPolyZ)) :
    (evalSP k (spDet k b mat) : MvPolynomial (Fin k) R) =
      Matrix.det (Matrix.of fun i j : Fin b => evalSP k ((mat.getD i.1 []).getD j.1 [])) := by
  have hrow : ∀ (σ : List ℕ) (m : ℕ),
      (evalSP k ((List.range m).foldl
        (fun p i => spMul k p ((mat.getD i []).getD (σ.getD i 0) [])) (spConst k 1)) :
        MvPolynomial (Fin k) R) =
      ∏ i ∈ Finset.range m, evalSP k ((mat.getD i []).getD (σ.getD i 0) []) := by
    intro σ m; induction m with
    | zero => simp [evalSP_const, map_one]
    | succ m ih => rw [foldl_range_succ, evalSP_mul, ih, Finset.prod_range_succ]
  let termL : List ℕ → MvPolynomial (Fin k) R := fun σ =>
    MvPolynomial.C (algebraMap ℤ R (permSign b σ)) *
      ∏ i ∈ Finset.range b, evalSP k ((mat.getD i []).getD (σ.getD i 0) [])
  have hfold : ∀ (L : List (List ℕ)) (init : SPolyZ),
      (evalSP k (L.foldl (fun acc σ =>
        spAdd acc (spScale (permSign b σ) ((List.range b).foldl
          (fun p i => spMul k p ((mat.getD i []).getD (σ.getD i 0) [])) (spConst k 1)))) init) :
        MvPolynomial (Fin k) R) =
      evalSP k init + (L.map termL).sum := by
    intro L; induction L with
    | nil => intro init; simp
    | cons σ L ih =>
      intro init
      rw [List.foldl_cons, ih, evalSP_add, evalSP_scale, hrow, List.map_cons, List.sum_cons,
        add_assoc]
  unfold spDet
  rw [hfold, evalSP_zero, zero_add, ((allPerms_eq_equiv b).map termL).sum_eq,
    List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rw [← Matrix.det_transpose, Matrix.det_apply]
  change (∑ σ : Equiv.Perm (Fin b),
      termL ((List.range b).map fun i => if hi : i < b then (σ ⟨i, hi⟩).1 else 0)) = _
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [termL, permSign_eq, ← Fin.prod_univ_eq_prod_range, Matrix.transpose_apply,
    Matrix.of_apply]
  have hpr : (∏ i : Fin b,
      (evalSP k ((mat.getD i.1 []).getD
        (((List.range b).map fun u => if hu : u < b then (σ ⟨u, hu⟩).1 else 0).getD i.1 0) []) :
        MvPolynomial (Fin k) R)) =
      ∏ i : Fin b, evalSP k ((mat.getD i.1 []).getD (σ i).1 []) :=
    Finset.prod_congr rfl fun i _ => by simp [List.getD_eq_getElem?_getD, i.2]
  rw [hpr]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

private lemma checkHomogPres_iff (M : ProjPresentation ℤ) :
    checkHomogPres M = true ↔ IsHomogeneousPres M := by
  unfold checkHomogPres IsHomogeneousPres
  rw [foldl_and_true]
  refine forall₂_congr fun f _ => ?_
  unfold checkHomogPoly
  simp only [Bool.and_eq_true, foldl_and_true, decide_eq_true_eq]
  refine and_congr Iff.rfl ?_
  set deg0 : ℕ := f.foldl (fun acc t =>
    if spCoeff (M.1 + 1) f t.1 ≠ 0 then spTermDeg (M.1 + 1) t.1 else acc) 0
  rw [← evalSP_succ_int]
  refine ⟨fun h => ⟨deg0, ?_⟩, ?_⟩
  · intro s hs
    rw [coeff_evalSP_int] at hs
    let es := (List.range (M.1 + 1)).map fun i => if hi : i < M.1 + 1 then s ⟨i, hi⟩ else 0
    have hex : ∃ t ∈ f, normExp (M.1 + 1) t.1 = normExp (M.1 + 1) es := by
      by_contra hno; push Not at hno
      apply hs
      have hz : ∀ l : SPolyZ, (∀ t ∈ l, normExp (M.1 + 1) t.1 ≠ normExp (M.1 + 1) es) →
          ∀ acc : ℤ, l.foldl
            (fun a t => if normExp (M.1 + 1) t.1 = normExp (M.1 + 1) es then a + t.2 else a)
            acc = acc := by
        intro l; induction l with
        | nil => simp
        | cons t ts ih =>
          intro hl acc
          rw [List.foldl_cons, if_neg (hl t List.mem_cons_self)]
          exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) acc
      exact hz f hno 0
    obtain ⟨t, htf, hte⟩ := hex
    have hne_t : spCoeff (M.1 + 1) f t.1 ≠ 0 := by
      have heq_c : spCoeff (M.1 + 1) f t.1 = spCoeff (M.1 + 1) f es := by
        simp only [spCoeff, hte]
      exact heq_c.symm ▸ hs
    have hdeg_t : spTermDeg (M.1 + 1) t.1 = deg0 := (h t htf).resolve_left hne_t
    have hdeg_eq : (Finsupp.weight (1 : Fin (M.1 + 1) → ℕ)) s = spTermDeg (M.1 + 1) t.1 := by
      rw [Finsupp.weight_apply, Finsupp.sum, spTermDeg_eq_sum, ← Fin.sum_univ_eq_sum_range]
      have hsup : ∑ i ∈ s.support, s i • (1 : Fin (M.1 + 1) → ℕ) i =
          ∑ i : Fin (M.1 + 1), s i • (1 : Fin (M.1 + 1) → ℕ) i :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
      rw [hsup]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := (normExp_eq_iff (M.1 + 1) t.1 es).mp hte i
      simp only [Pi.one_apply, smul_eq_mul, mul_one]
      rw [getD_map_range (M.1 + 1) _ 0 i.1 i.2, dif_pos i.2] at hi
      exact hi.symm
    rw [hdeg_eq, hdeg_t]
  · rintro ⟨d, hd⟩
    have hcoeff_deg : ∀ t ∈ f, spCoeff (M.1 + 1) f t.1 ≠ 0 → spTermDeg (M.1 + 1) t.1 = d := by
      intro t _ hne
      let s : Fin (M.1 + 1) →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun i : Fin (M.1 + 1) => t.1.getD i.1 0
      have hs : MvPolynomial.coeff s (evalSP (M.1 + 1) f : MvPolynomial (Fin (M.1 + 1)) ℤ) ≠ 0 := by
        rw [coeff_evalSP_int]
        have hne_exp : normExp (M.1 + 1)
            ((List.range (M.1 + 1)).map fun i => if hi : i < M.1 + 1 then s ⟨i, hi⟩ else 0) =
            normExp (M.1 + 1) t.1 := by
          rw [normExp_eq_iff]; intro i
          rw [getD_map_range (M.1 + 1) _ 0 i.1 i.2, dif_pos i.2]
          rfl
        have heq_c : spCoeff (M.1 + 1) f
            ((List.range (M.1 + 1)).map fun i => if hi : i < M.1 + 1 then s ⟨i, hi⟩ else 0) =
            spCoeff (M.1 + 1) f t.1 := by simp only [spCoeff, hne_exp]
        exact heq_c.symm ▸ hne
      have hds := hd hs
      rw [Finsupp.weight_apply, Finsupp.sum] at hds
      have hsup : ∑ i ∈ s.support, s i • (1 : Fin (M.1 + 1) → ℕ) i =
          ∑ i : Fin (M.1 + 1), s i := by
        rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          rw [Finsupp.notMem_support_iff.mp hi, zero_smul]]
        simp
      rw [← hds, hsup, spTermDeg_eq_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => by simp [s]
    by_cases hany : ∃ t ∈ f, spCoeff (M.1 + 1) f t.1 ≠ 0
    · have hdeg0 : deg0 = d := by
        have hfl : ∀ (l : SPolyZ),
            (∀ t ∈ l, spCoeff (M.1 + 1) f t.1 ≠ 0 → spTermDeg (M.1 + 1) t.1 = d) →
            ∀ acc : ℕ, (acc = d ∨ ∃ t ∈ l, spCoeff (M.1 + 1) f t.1 ≠ 0) →
            l.foldl (fun a t =>
              if spCoeff (M.1 + 1) f t.1 ≠ 0 then spTermDeg (M.1 + 1) t.1 else a) acc = d := by
          intro l; induction l with
          | nil =>
            intro _ acc hacc
            rcases hacc with rfl | ⟨_, hm, _⟩
            · rfl
            · cases hm
          | cons t ts ih =>
            intro hl acc hacc
            rw [List.foldl_cons]
            by_cases hc : spCoeff (M.1 + 1) f t.1 ≠ 0
            · rw [if_pos hc, hl t List.mem_cons_self hc]
              exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) d (Or.inl rfl)
            · rw [if_neg hc]
              refine ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) acc ?_
              rcases hacc with rfl | ⟨x, hx, hxc⟩
              · exact Or.inl rfl
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact (hc hxc).elim
                · exact Or.inr ⟨x, hx, hxc⟩
        exact hfl f hcoeff_deg 0 (Or.inr hany)
      intro t htf
      by_cases hc : spCoeff (M.1 + 1) f t.1 = 0
      · exact Or.inl hc
      · exact Or.inr (by rw [hdeg0]; exact hcoeff_deg t htf hc)
    · push Not at hany
      exact fun t htf => Or.inl (hany t htf)

private lemma clearRatPoly_eval (n : ℕ) (f : SparsePoly ℚ) :
    ∃ D : ℕ, 0 < D ∧
      (evalSP n (clearRatPoly f) : MvPolynomial (Fin n) ℚ) =
        MvPolynomial.C (D : ℚ) *
          (f.map fun t =>
            MvPolynomial.C t.2 * ∏ i : Fin n, MvPolynomial.X i ^ t.1.getD i.1 0).sum := by
  let D : ℕ := f.foldl (fun acc t => acc * t.2.den) 1
  have hD : ∀ (l : SparsePoly ℚ) (init : ℕ), 0 < init →
      0 < l.foldl (fun acc t => acc * t.2.den) init ∧
      ∀ t ∈ l, t.2.den ∣ l.foldl (fun acc x => acc * x.2.den) init := by
    intro l; induction l with
    | nil => intro init hi; exact ⟨hi, by simp⟩
    | cons t ts ih =>
      intro init hi
      obtain ⟨hp, hd⟩ := ih (init * t.2.den) (Nat.mul_pos hi t.2.pos)
      have hdvd_init : ∀ (m : ℕ) (ys : SparsePoly ℚ) (a : ℕ), m ∣ a →
          m ∣ ys.foldl (fun acc y => acc * y.2.den) a := by
        intro m ys; induction ys with
        | nil => intro a ha; exact ha
        | cons y ys ihy => intro a ha; exact ihy _ (dvd_mul_of_dvd_left ha _)
      refine ⟨hp, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hdvd_init x.2.den ts _ (dvd_mul_left _ _)
      · exact hd x hx
  obtain ⟨hD_pos, hD_dvd⟩ := hD f 1 Nat.one_pos
  refine ⟨D, hD_pos, ?_⟩
  unfold clearRatPoly evalSP
  change (List.map _ (List.map _ f)).sum = MvPolynomial.C (D : ℚ) * _
  rw [List.map_map]
  have hsum : ∀ l : SparsePoly ℚ, (∀ t ∈ l, t.2.den ∣ D) →
      (l.map ((fun t : List ℕ × ℤ =>
        MvPolynomial.C (algebraMap ℤ ℚ t.2) *
          ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℚ) ^ t.1.getD i.1 0) ∘
        fun t : List ℕ × ℚ => (t.1, t.2.num * ((D / t.2.den : ℕ) : ℤ)))).sum =
      MvPolynomial.C (D : ℚ) *
        (l.map fun t => MvPolynomial.C t.2 *
          ∏ i : Fin n, MvPolynomial.X i ^ t.1.getD i.1 0).sum := by
    intro l; induction l with
    | nil => simp
    | cons t ts ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_add]
      rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      congr 1
      rw [← mul_assoc, ← map_mul]
      congr 2
      have hdt : t.2.den ∣ D := hl t List.mem_cons_self
      have hmul : t.2.den * (D / t.2.den) = D := Nat.mul_div_cancel' hdt
      have hq : (t.2.den : ℚ) * ((D / t.2.den : ℕ) : ℚ) = (D : ℚ) := by exact_mod_cast hmul
      have hden_ne : (t.2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.2.den_nz
      apply mul_left_cancel₀ hden_ne
      change (t.2.den : ℚ) * (((t.2.num * ((D / t.2.den : ℕ) : ℤ) : ℤ) : ℚ)) = _
      push_cast
      calc (t.2.den : ℚ) * ((t.2.num : ℚ) * ((D / t.2.den : ℕ) : ℚ))
          = (t.2.num : ℚ) * ((t.2.den : ℚ) * ((D / t.2.den : ℕ) : ℚ)) := by ring
        _ = (t.2.num : ℚ) * (D : ℚ) := by rw [hq]
        _ = (D : ℚ) * (t.2 * (t.2.den : ℚ)) := by rw [Rat.mul_den_eq_num, mul_comm]
        _ = (t.2.den : ℚ) * ((D : ℚ) * t.2) := by ring
  exact hsum f hD_dvd

private lemma spInIdealQ_iff (k : ℕ) (target : SPolyZ) (gens : List SPolyZ) :
    (∃ (s : ℤ) (qs : List SPolyZ), spInIdealQ k s target gens qs = true) ↔
      (evalSP k target : MvPolynomial (Fin k) ℚ) ∈
        Ideal.span { g | ∃ f ∈ gens, g = evalSP k f } := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, qs, h⟩
    simp only [spInIdealQ, Bool.and_eq_true, decide_eq_true_eq, spEq_iff] at h
    obtain ⟨hs, heq⟩ := h
    have heqQ := congr_arg (MvPolynomial.map (algebraMap ℤ ℚ)) heq
    rw [evalSP_map, evalSP_map, evalSP_scale] at heqQ
    have hmem : MvPolynomial.C (algebraMap ℤ ℚ s) *
        (evalSP k target : MvPolynomial (Fin k) ℚ) ∈
        Ideal.span { g | ∃ f ∈ gens, g = evalSP k f } := by
      have hl := linComb_mem_span (R := ℚ) k qs gens
      change _ = evalSP k (spLinComb k qs gens) at heqQ
      rwa [← heqQ] at hl
    have hsQ : (algebraMap ℤ ℚ s) ≠ 0 := Int.cast_ne_zero.mpr hs
    have hinv := Ideal.mul_mem_left _ (MvPolynomial.C (algebraMap ℤ ℚ s)⁻¹) hmem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsQ, map_one, one_mul] at hinv
  · intro hmem
    have hclear : ∀ g ∈ Ideal.span ({ q : MvPolynomial (Fin k) ℚ |
        ∃ f ∈ gens, q = evalSP k f }),
        ∃ (s : ℤ) (_ : s ≠ 0) (qs : Fin gens.length → MvPolynomial (Fin k) ℤ),
          MvPolynomial.C (algebraMap ℤ ℚ s) * g =
            ∑ i : Fin gens.length,
              MvPolynomial.map (algebraMap ℤ ℚ) (qs i) * evalSP k gens[i.1] := by
      intro g hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨f, hf, rfl⟩
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hf
        refine ⟨1, one_ne_zero, fun i => if i.1 = idx then 1 else 0, ?_⟩
        rw [map_one, map_one, one_mul, Finset.sum_eq_single ⟨idx, hidx⟩]
        · simp
        · intro j _ hj
          have hne : j.1 ≠ idx := fun h => hj (Fin.ext h)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · exact ⟨1, one_ne_zero, fun _ => 0, by simp⟩
      · intro x y _ _ ⟨s₁, hs₁, q₁, h₁⟩ ⟨s₂, hs₂, q₂, h₂⟩
        refine ⟨s₁ * s₂, mul_ne_zero hs₁ hs₂,
          fun i => MvPolynomial.C s₂ * q₁ i + MvPolynomial.C s₁ * q₂ i, ?_⟩
        have hl : MvPolynomial.C (algebraMap ℤ ℚ (s₁ * s₂)) * (x + y) =
            MvPolynomial.C (algebraMap ℤ ℚ s₂) * (MvPolynomial.C (algebraMap ℤ ℚ s₁) * x) +
            MvPolynomial.C (algebraMap ℤ ℚ s₁) * (MvPolynomial.C (algebraMap ℤ ℚ s₂) * y) := by
          rw [map_mul, map_mul]; ring
        rw [hl, h₁, h₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_add, map_mul, MvPolynomial.map_C]; ring
      · intro a b _ ⟨s₁, hs₁, q₁, h₁⟩
        let D : ℕ := ∏ m ∈ a.support, (MvPolynomial.coeff m a).den
        have hD_pos : 0 < D := Finset.prod_pos fun m _ => (MvPolynomial.coeff m a).pos
        have hD_ne : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
        let aZ : MvPolynomial (Fin k) ℤ :=
          ∑ m ∈ a.support, MvPolynomial.monomial m
            ((MvPolynomial.coeff m a).num * ((D / (MvPolynomial.coeff m a).den : ℕ) : ℤ))
        have haZ : MvPolynomial.map (algebraMap ℤ ℚ) aZ =
            MvPolynomial.C (algebraMap ℤ ℚ (D : ℤ)) * a := by
          conv_rhs => rw [a.as_sum]
          simp only [aZ, map_sum, MvPolynomial.map_monomial, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [MvPolynomial.C_mul_monomial]
          congr 1
          set qm := MvPolynomial.coeff m a
          have hdvd : qm.den ∣ D :=
            Finset.dvd_prod_of_mem (fun x => (MvPolynomial.coeff x a).den) hm
          have hmul : (qm.den : ℚ) * ((D / qm.den : ℕ) : ℚ) = (D : ℚ) := by
            exact_mod_cast Nat.mul_div_cancel' hdvd
          have hden_ne : (qm.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr qm.den_nz
          apply mul_left_cancel₀ hden_ne
          change (qm.den : ℚ) * ((qm.num * ((D / qm.den : ℕ) : ℤ) : ℤ) : ℚ) =
            (qm.den : ℚ) * (((D : ℤ) : ℚ) * qm)
          push_cast
          calc (qm.den : ℚ) * ((qm.num : ℚ) * ((D / qm.den : ℕ) : ℚ))
              = (qm.num : ℚ) * ((qm.den : ℚ) * ((D / qm.den : ℕ) : ℚ)) := by ring
            _ = (qm.num : ℚ) * (D : ℚ) := by rw [hmul]
            _ = (D : ℚ) * (qm * (qm.den : ℚ)) := by rw [Rat.mul_den_eq_num, mul_comm]
            _ = (qm.den : ℚ) * ((D : ℚ) * qm) := by ring
        refine ⟨(D : ℤ) * s₁, mul_ne_zero hD_ne hs₁, fun i => aZ * q₁ i, ?_⟩
        have hlhs : MvPolynomial.C (algebraMap ℤ ℚ ((D : ℤ) * s₁)) * (a * b) =
            MvPolynomial.map (algebraMap ℤ ℚ) aZ *
              (MvPolynomial.C (algebraMap ℤ ℚ s₁) * b) := by
          rw [haZ, map_mul, map_mul]; ring
        rw [smul_eq_mul, hlhs, h₁, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
    obtain ⟨s, hs, qpoly, hsq⟩ := hclear _ hmem
    let toSP : MvPolynomial (Fin k) ℤ → SPolyZ := fun q =>
      q.support.toList.map fun m =>
        ((List.range k).map fun i => if hi : i < k then m ⟨i, hi⟩ else 0,
         MvPolynomial.coeff m q)
    have hev_toSP : ∀ q : MvPolynomial (Fin k) ℤ,
        (evalSP k (toSP q) : MvPolynomial (Fin k) ℤ) = q := by
      intro q
      unfold evalSP toSP
      rw [List.map_map]
      have hlist : q.support.toList.map ((fun t : List ℕ × ℤ =>
          MvPolynomial.C (algebraMap ℤ ℤ t.2) *
            ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ t.1.getD i.1 0) ∘
          fun m : Fin k →₀ ℕ => ((List.range k).map fun i => if hi : i < k then m ⟨i, hi⟩ else 0,
            MvPolynomial.coeff m q)) =
          q.support.toList.map (fun m => MvPolynomial.monomial m (MvPolynomial.coeff m q)) := by
        refine List.map_congr_left fun m _ => ?_
        simp only [Function.comp_apply, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), eq_intCast, Int.cast_id]
        congr 1
        refine Finset.prod_congr rfl fun i _ => by
          congr 1; simp [List.getD_eq_getElem?_getD, i.2]
      rw [hlist]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      exact q.as_sum.symm
    let qs : List SPolyZ :=
      (List.range gens.length).map fun i =>
        if hi : i < gens.length then toSP (qpoly ⟨i, hi⟩) else []
    refine ⟨s, qs, ?_⟩
    simp only [spInIdealQ, Bool.and_eq_true, decide_eq_true_eq, spEq_iff]
    refine ⟨hs, ?_⟩
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    rw [evalSP_map, evalSP_map]
    have hlhs : (evalSP k (spScale s target) : MvPolynomial (Fin k) ℚ) =
        MvPolynomial.C (algebraMap ℤ ℚ s) * evalSP k target := evalSP_scale k s target
    have hrhs : (evalSP k (spLinComb k qs gens) : MvPolynomial (Fin k) ℚ) =
        ∑ i : Fin gens.length,
          (evalSP k (qs.getD i.1 []) : MvPolynomial (Fin k) ℚ) *
            evalSP k (gens.getD i.1 []) := by
      rw [evalSP_linComb, ← Fin.sum_univ_eq_sum_range]
    rw [hlhs, hrhs]
    refine hsq.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hq : qs.getD i.1 [] = toSP (qpoly i) := by
      simp [qs, List.getD_eq_getElem?_getD, i.2]
    have hg : gens.getD i.1 [] = gens[i.1] := by
      simp [List.getD_eq_getElem?_getD, i.2]
    rw [hq, hg, ← evalSP_map (R := ℤ) (S := ℚ) (algebraMap ℤ ℚ) k (toSP (qpoly i)),
      hev_toSP (qpoly i)]

end SparsePolyArith

section PrimrecHelpers

private lemma pfoldl {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α × (σ × β) → σ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => (f a).foldl (fun s b => h (a, (s, b))) (g a)) :=
  Primrec.list_foldl hf hg (show Primrec₂ fun a (p : σ × β) => h (a, p) from hh)

private lemma pmap {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α × β → σ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).map (fun b => g (a, b))) :=
  Primrec.list_map hf (Primrec₂.mk hg)

private lemma pflatMap {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α × β → List σ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).flatMap (fun b => g (a, b))) :=
  Primrec.list_flatMap hf (Primrec₂.mk hg)

private lemma pfilterMap {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α × β → Option σ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).filterMap (fun b => g (a, b))) :=
  Primrec.listFilterMap hf (Primrec₂.mk hg)

private lemma pdecide {α : Type} [Primcodable α] {p : α → Prop} [DecidablePred p]
    (hp : PrimrecPred p) : Primrec (fun a => decide (p a)) := hp.decide

-- Primitive recursiveness of basic `ℤ` and `ℚ` operations via `Encodable` on `ℤ ≃ ℕ ⊕ ℕ`
private lemma primrec_int_ofNat : Primrec (Int.ofNat : ℕ → ℤ) :=
  Primrec.encode_iff.mp <| (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun n => by
    change Nat.bit false n = 2 * n; simp [Nat.bit]

private lemma primrec_int_negSucc : Primrec (Int.negSucc : ℕ → ℤ) :=
  Primrec.encode_iff.mp <|
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).of_eq fun n => by
      change Nat.bit true n = (2 * n).succ; simp [Nat.bit]

private lemma primrec_int_cases {α σ : Type} [Primcodable α] [Primcodable σ]
    {f : α → ℤ} {g h : α × ℕ → σ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a : α =>
      match f a with | Int.ofNat n => g (a, n) | Int.negSucc n => h (a, n)) := by
  have he : Primrec (fun a : α => Encodable.encode (f a)) := Primrec.encode.comp hf
  have hq : Primrec (fun a : α => Encodable.encode (f a) / 2) :=
    Primrec.nat_div.comp he (Primrec.const 2)
  have hr : Primrec (fun a : α => Encodable.encode (f a) % 2) :=
    Primrec.nat_mod.comp he (Primrec.const 2)
  refine (Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
    (hg.comp (Primrec.pair Primrec.id hq))
    (hh.comp (Primrec.pair Primrec.id hq))).of_eq fun a => ?_
  cases z : f a with
  | ofNat n =>
    have hc : Encodable.encode (Int.ofNat n) = 2 * n := by
      change Nat.bit false n = 2 * n; simp [Nat.bit]
    rw [hc]; simp
  | negSucc n =>
    have hc : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
      change Nat.bit true n = 2 * n + 1; simp [Nat.bit]
    have hd : (2 * n + 1) / 2 = n := by omega
    rw [hc]; simp [hd]

private lemma primrec_int_neg : Primrec (fun z : ℤ => -z) := by
  refine (primrec_int_cases Primrec.id
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (Primrec.const (0 : ℤ))
      (primrec_int_negSucc.comp (Primrec.pred.comp Primrec.snd)))
    (primrec_int_ofNat.comp (Primrec.succ.comp Primrec.snd))).of_eq fun z => ?_
  rcases z with (_ | n) | n <;> rfl

private lemma primrec_subNatNat : Primrec₂ Int.subNatNat := by
  refine (Primrec.ite (Primrec.nat_lt.comp Primrec.fst Primrec.snd)
    (primrec_int_negSucc.comp
      (Primrec.pred.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)))
    (primrec_int_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))).of_eq ?_
  rintro ⟨m, n⟩
  simp only [Int.subNatNat]
  by_cases h : m < n
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n - m ≠ 0 by omega)
    simp [h, hk]
  · have h0 : n - m = 0 := by omega
    simp [h, h0]

private lemma primrec_int_add : Primrec₂ (fun x y : ℤ => x + y) := by
  refine (primrec_int_cases (f := fun p : ℤ × ℤ => p.1) Primrec.fst
    (primrec_int_cases (f := fun p : (ℤ × ℤ) × ℕ => p.1.2)
      (Primrec.snd.comp Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
      (primrec_subNatNat.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
    (primrec_int_cases (f := fun p : (ℤ × ℤ) × ℕ => p.1.2)
      (Primrec.snd.comp Primrec.fst)
      (primrec_subNatNat.comp Primrec.snd (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
      (primrec_int_negSucc.comp (Primrec.succ.comp
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))))).of_eq ?_
  rintro ⟨m | m, n | n⟩ <;> rfl

private lemma primrec_int_mul : Primrec₂ (fun x y : ℤ => x * y) := by
  refine (primrec_int_cases (f := fun p : ℤ × ℤ => p.1) Primrec.fst
    (primrec_int_cases (f := fun p : (ℤ × ℤ) × ℕ => p.1.2)
      (Primrec.snd.comp Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
      (primrec_int_neg.comp (primrec_int_ofNat.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))))
    (primrec_int_cases (f := fun p : (ℤ × ℤ) × ℕ => p.1.2)
      (Primrec.snd.comp Primrec.fst)
      (primrec_int_neg.comp (primrec_int_ofNat.comp
        (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))
      (primrec_int_ofNat.comp (Primrec.nat_mul.comp
        (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.succ.comp Primrec.snd))))).of_eq ?_
  rintro ⟨m | m, n | n⟩
  · rfl
  · change -(Int.ofNat (m * (n + 1))) = Int.ofNat m * Int.negSucc n
    cases m <;> rfl
  · change -(Int.ofNat ((m + 1) * n)) = Int.negSucc m * Int.ofNat n
    cases n <;> rfl
  · rfl

private lemma primrec_int_emod_nat : Primrec₂ (fun (s : ℤ) (p : ℕ) => s % (p : ℤ)) := by
  refine (primrec_int_cases (f := fun x : ℤ × ℕ => x.1) Primrec.fst
    (primrec_int_ofNat.comp
      (Primrec.nat_mod.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
    (Primrec.ite
      (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0))
      (primrec_int_negSucc.comp Primrec.snd)
      (primrec_subNatNat.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.nat_mod.comp Primrec.snd
          (Primrec.snd.comp Primrec.fst)))))).of_eq ?_
  rintro ⟨n | n, p⟩
  · rfl
  · cases p with
    | zero => simp
    | succ p => rfl

private def primrecCoprime (a d : ℕ) : Bool :=
  decide (0 < a ∨ 0 < d) &&
    (List.range (max a d + 1)).foldl
      (fun ok c => ok && decide (¬ (1 < c ∧ a % c = 0 ∧ d % c = 0))) true

private lemma primrecCoprime_iff (a d : ℕ) : primrecCoprime a d = true ↔ a.Coprime d := by
  unfold primrecCoprime
  simp only [Bool.and_eq_true, foldl_and_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun ⟨hpos, h⟩ => ?_, fun h => ⟨?_, fun c _ ⟨hc1, hca, hcd⟩ => ?_⟩⟩
  · by_contra hnc
    have hgne1 : Nat.gcd a d ≠ 1 := hnc
    have hgne0 : Nat.gcd a d ≠ 0 := by
      intro hg0
      rw [Nat.gcd_eq_zero_iff] at hg0
      omega
    have hgd : Nat.gcd a d ∣ d := Nat.gcd_dvd_right a d
    have hga : Nat.gcd a d ∣ a := Nat.gcd_dvd_left a d
    have hle : Nat.gcd a d ≤ max a d := by
      rcases hpos with ha | hd
      · exact le_trans (Nat.le_of_dvd ha hga) (le_max_left a d)
      · exact le_trans (Nat.le_of_dvd hd hgd) (le_max_right a d)
    exact h (Nat.gcd a d) (by omega)
      ⟨by omega, Nat.mod_eq_zero_of_dvd hga, Nat.mod_eq_zero_of_dvd hgd⟩
  · by_contra h0
    have ha0 : a = 0 := by omega
    have hd0 : d = 0 := by omega
    subst ha0; subst hd0
    exact absurd h.gcd_eq_one (by simp)
  · have hcg : c ∣ Nat.gcd a d :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hca) (Nat.dvd_of_mod_eq_zero hcd)
    have hc_le : c ≤ 1 := Nat.le_of_dvd Nat.one_pos (h.gcd_eq_one ▸ hcg)
    omega

private lemma primrec_int_natAbs : Primrec (Int.natAbs : ℤ → ℕ) := by
  refine (primrec_int_cases Primrec.id Primrec.snd
    (Primrec.succ.comp Primrec.snd)).of_eq fun z => ?_
  cases z <;> rfl

private def isRatRawCode (k : ℕ) : Bool :=
  let p := Nat.unpair k
  let n : ℤ := (Encodable.decode (α := ℤ) p.1).getD 0
  decide (0 < p.2) && primrecCoprime n.natAbs p.2

private lemma int_decode_surj (e : ℕ) :
    ∃ n : ℤ, Encodable.decode (α := ℤ) e = some n ∧ Encodable.encode n = e := by
  by_cases h : e % 2 = 0
  · have he : Encodable.encode (Int.ofNat (e / 2)) = e := by
      change Nat.bit false (e / 2) = e; simp [Nat.bit]; omega
    have hd := Encodable.encodek (Int.ofNat (e / 2))
    rw [he] at hd
    exact ⟨Int.ofNat (e / 2), hd, he⟩
  · have he : Encodable.encode (Int.negSucc (e / 2)) = e := by
      change Nat.bit true (e / 2) = e; simp [Nat.bit]; omega
    have hd := Encodable.encodek (Int.negSucc (e / 2))
    rw [he] at hd
    exact ⟨Int.negSucc (e / 2), hd, he⟩

private lemma rat_raw_encode (q : ℚ) :
    @Encodable.encode ℚ Rat.instEncodable q = Nat.pair (Encodable.encode q.num) q.den := rfl

private lemma isRatRawCode_iff (k : ℕ) :
    isRatRawCode k = true ↔ k ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable) := by
  unfold isRatRawCode
  simp only [Bool.and_eq_true, decide_eq_true_eq, primrecCoprime_iff, Set.mem_range]
  obtain ⟨n, hn, hne⟩ := int_decode_surj (Nat.unpair k).1
  rw [hn, Option.getD_some]
  refine ⟨fun ⟨hpos, hcop⟩ => ?_, fun ⟨q, hq⟩ => ?_⟩
  · refine ⟨⟨n, (Nat.unpair k).2, Nat.ne_of_gt hpos, hcop⟩, ?_⟩
    rw [rat_raw_encode, hne, Nat.pair_unpair]
  · rw [← hq, rat_raw_encode, Nat.unpair_pair] at hn ⊢
    rw [Encodable.encodek] at hn
    cases Option.some.inj hn
    exact ⟨q.pos, q.reduced⟩

private def countRatRawCodes (k : ℕ) : ℕ :=
  (List.range k).foldl (fun c i => if isRatRawCode i then c + 1 else c) 0

private lemma countRatRawCodes_eq (k : ℕ) :
    countRatRawCodes k =
      ((Finset.range k).filter fun i => isRatRawCode i = true).card := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold countRatRawCodes at ih ⊢
    rw [foldl_range_succ, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : isRatRawCode k = true
    · simp [h]
    · simp [h]

private def rawCodeOfDenumIdx (m : ℕ) : ℕ :=
  (List.range (Nat.pair (2 * m) 1 + 1)).foldl
    (fun ans j => if isRatRawCode j && decide (countRatRawCodes j = m) then j else ans) 0

private lemma rawCodeOfDenumIdx_encode (q : ℚ) :
    rawCodeOfDenumIdx (@Encodable.encode ℚ Primcodable.toEncodable q) =
      @Encodable.encode ℚ Rat.instEncodable q := by
  set k := @Encodable.encode ℚ Rat.instEncodable q
  set m := @Encodable.encode ℚ Primcodable.toEncodable q
  have hk_raw : isRatRawCode k = true := (isRatRawCode_iff k).mpr ⟨q, rfl⟩
  have hm_eq : m = countRatRawCodes k := by
    let : DecidablePred (· ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable)) :=
      @Encodable.decidableRangeEncode ℚ Rat.instEncodable
    rw [countRatRawCodes_eq]
    have hext : ((Finset.range k).filter fun i => isRatRawCode i = true) =
        (Finset.range k).filter (· ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable)) := by
      ext i; simp [isRatRawCode_iff]
    rw [hext]
    change (List.range k).countP
      (fun i => decide (i ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable))) = _
    rw [List.countP_eq_length_filter]
    rfl
  have huniq : ∀ j, isRatRawCode j = true → countRatRawCodes j = m → j = k := by
    intro j hj hjm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : insert j ((Finset.range j).filter fun i => isRatRawCode i = true) ⊆
          (Finset.range k).filter fun i => isRatRawCode i = true := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [hlt, hj]
        · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
          exact ⟨lt_trans hx.1 hlt, hx.2⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp), ← countRatRawCodes_eq, ← countRatRawCodes_eq]
        at hcard
      omega
    · have hsub : insert k ((Finset.range k).filter fun i => isRatRawCode i = true) ⊆
          (Finset.range j).filter fun i => isRatRawCode i = true := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [hgt, hk_raw]
        · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
          exact ⟨lt_trans hx.1 hgt, hx.2⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp), ← countRatRawCodes_eq, ← countRatRawCodes_eq]
        at hcard
      omega
  have hk_le : k < Nat.pair (2 * m) 1 + 1 := by
    by_contra hge
    have hlt_all : ∀ i ∈ Finset.range (m + 1), Nat.pair (2 * i) 1 < k := fun i hi => by
      simp only [Finset.mem_range] at hi
      by_cases him : i = m
      · subst him; omega
      · have h1 : Nat.pair (2 * i) 1 < Nat.pair (2 * m) 1 :=
          Nat.pair_lt_pair_left 1 (by omega)
        omega
    let S : Finset ℕ := (Finset.range (m + 1)).image fun i => Nat.pair (2 * i) 1
    have hS_sub : S ⊆ (Finset.range k).filter fun j => isRatRawCode j = true := by
      intro x hx
      simp only [S, Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hlt_all i hi, (isRatRawCode_iff _).mpr ⟨(i : ℚ), ?_⟩⟩
      rw [rat_raw_encode]
      have hnum : (i : ℚ).num = Int.ofNat i := rfl
      have hden : (i : ℚ).den = 1 := rfl
      have henc : Encodable.encode (Int.ofNat i) = 2 * i := by
        change Nat.bit false i = 2 * i; simp [Nat.bit]
      rw [hnum, hden, henc]
    have hS_card : S.card = m + 1 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range (m + 1)
      · intro i₁ i₂ h
        have := (Nat.pair_eq_pair.mp h).1
        omega
    have hcard := Finset.card_le_card hS_sub
    rw [hS_card, ← countRatRawCodes_eq] at hcard
    omega
  have hfl : ∀ N, (∀ j < N, isRatRawCode j = true → countRatRawCodes j = m → j = k) →
      k < N →
      (List.range N).foldl
        (fun ans j =>
          if isRatRawCode j && decide (countRatRawCodes j = m) then j else ans) 0 = k := by
    intro N hN hkN
    induction N with
    | zero => omega
    | succ N ih =>
      rw [foldl_range_succ]
      by_cases hkN' : N = k
      · subst hkN'
        simp [hk_raw, hm_eq]
      · have hcond : (isRatRawCode N && decide (countRatRawCodes N = m)) = false := by
          by_contra ht
          simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at ht
          exact hkN' (hN N (Nat.lt_succ_self N) ht.1 ht.2)
        rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (fun j hj => hN j (Nat.lt_succ_of_lt hj)) (by omega)
  exact hfl _ (fun j _ => huniq j) hk_le

private lemma primrec_isRatRawCode : Primrec isRatRawCode := by
  have hp : Primrec Nat.unpair := Primrec.unpair
  have hn : Primrec (fun k : ℕ => (Encodable.decode (α := ℤ) (Nat.unpair k).1).getD 0) :=
    Primrec.option_getD_default.comp (Primrec.decode.comp (Primrec.fst.comp hp))
  have hd : Primrec (fun k : ℕ => (Nat.unpair k).2) := Primrec.snd.comp hp
  have hcop : Primrec₂ primrecCoprime :=
    Primrec.and.comp
      (pdecide (PrimrecPred.or
        (Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst)
        (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd)))
      (pfoldl
        (Primrec.list_range.comp (Primrec.succ.comp
          (Primrec.nat_max.comp Primrec.fst Primrec.snd)))
        (Primrec.const true)
        (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
          (pdecide (PrimrecPred.not (PrimrecPred.and
            (Primrec.nat_lt.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd))
            (PrimrecPred.and
              (Primrec.eq.comp
                (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
                (Primrec.const 0))
              (Primrec.eq.comp
                (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
                (Primrec.const 0))))))))
  exact Primrec.and.comp
    (pdecide (Primrec.nat_lt.comp (Primrec.const 0) hd))
    (hcop.comp (primrec_int_natAbs.comp hn) hd)

private lemma primrec_ratRawEncode : Primrec (@Encodable.encode ℚ Rat.instEncodable) := by
  have hcnt : Primrec countRatRawCodes :=
    pfoldl (Primrec.list_range.comp Primrec.id) (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp (primrec_isRatRawCode.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.const true))
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd))
  have hraw : Primrec rawCodeOfDenumIdx :=
    pfoldl
      (Primrec.list_range.comp (Primrec.succ.comp
        (Primrec₂.comp Primrec₂.natPair (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
          (Primrec.const 1))))
      (Primrec.const 0)
      (Primrec.ite
        (Primrec.eq.comp
          (Primrec.and.comp (primrec_isRatRawCode.comp (Primrec.snd.comp Primrec.snd))
            (pdecide (Primrec.eq.comp (hcnt.comp (Primrec.snd.comp Primrec.snd))
              Primrec.fst)))
          (Primrec.const true))
        (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp Primrec.snd))
  exact (hraw.comp Primrec.encode).of_eq rawCodeOfDenumIdx_encode

private lemma primrec_rat_num : Primrec (Rat.num : ℚ → ℤ) := by
  have henc : Primrec (fun q : ℚ => (Nat.unpair (@Encodable.encode ℚ Rat.instEncodable q)).1) :=
    Primrec.fst.comp (Primrec.unpair.comp primrec_ratRawEncode)
  refine (Primrec.option_getD_default.comp (Primrec.decode.comp henc)).of_eq fun q => ?_
  rw [rat_raw_encode, Nat.unpair_pair, Encodable.encodek, Option.getD_some]

private lemma primrec_rat_den : Primrec (Rat.den : ℚ → ℕ) := by
  refine (Primrec.snd.comp (Primrec.unpair.comp primrec_ratRawEncode)).of_eq fun q => ?_
  rw [rat_raw_encode, Nat.unpair_pair]

-- Primitive recursiveness of all `SPolyZ` operations

private lemma primrec_normExp : Primrec₂ normExp :=
  pmap (Primrec.list_range.comp Primrec.fst)
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private lemma primrec_spConst : Primrec₂ spConst :=
  Primrec.list_cons.comp
    (Primrec.pair (pmap (Primrec.list_range.comp Primrec.fst) (Primrec.const 0)) Primrec.snd)
    (Primrec.const [])

private lemma primrec_spVar : Primrec₂ spVar :=
  Primrec.list_cons.comp
    (Primrec.pair
      (pmap (Primrec.list_range.comp Primrec.fst)
        (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
          (Primrec.const 1) (Primrec.const 0)))
      (Primrec.const (1 : ℤ)))
    (Primrec.const [])

private lemma primrec_spAdd : Primrec₂ spAdd := Primrec.list_append

private lemma primrec_spNeg : Primrec spNeg :=
  pmap Primrec.id
    (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (primrec_int_neg.comp (Primrec.snd.comp Primrec.snd)))

private lemma primrec_spSub : Primrec₂ spSub :=
  Primrec.list_append.comp Primrec.fst (primrec_spNeg.comp Primrec.snd)

private lemma primrec_spScale : Primrec₂ spScale :=
  pmap Primrec.snd
    (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))

private lemma primrec_spMulTerm :
    Primrec (fun x : ℕ × (List ℕ × ℤ) × (List ℕ × ℤ) => spMulTerm x.1 x.2.1 x.2.2) :=
  Primrec.pair
    (pmap (Primrec.list_range.comp Primrec.fst)
      (Primrec.nat_add.comp
        ((Primrec.list_getD 0).comp
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)
        ((Primrec.list_getD 0).comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)))
    (primrec_int_mul.comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

private lemma primrec_spMul : Primrec (fun x : ℕ × SPolyZ × SPolyZ => spMul x.1 x.2.1 x.2.2) :=
  pflatMap (Primrec.fst.comp Primrec.snd)
    (pmap (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (primrec_spMulTerm.comp (Primrec.pair
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))))

private lemma primrec_spPow : Primrec (fun x : ℕ × SPolyZ × ℕ => spPow x.1 x.2.1 x.2.2) :=
  pfoldl (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
    (primrec_spConst.comp Primrec.fst (Primrec.const (1 : ℤ)))
    (primrec_spMul.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))

private lemma primrec_spCoeff : Primrec (fun x : ℕ × SPolyZ × List ℕ => spCoeff x.1 x.2.1 x.2.2) :=
  pfoldl (Primrec.fst.comp Primrec.snd) (Primrec.const (0 : ℤ))
    (Primrec.ite
      (Primrec.eq.comp
        (primrec_normExp.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (primrec_normExp.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (primrec_int_add.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.snd))

private lemma primrec_spIsZero : Primrec₂ spIsZero :=
  pfoldl Primrec.snd (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (pdecide (Primrec.eq.comp
        (primrec_spCoeff.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (Primrec.snd.comp Primrec.fst)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
        (Primrec.const (0 : ℤ)))))

private lemma primrec_spEq : Primrec (fun x : ℕ × SPolyZ × SPolyZ => spEq x.1 x.2.1 x.2.2) :=
  primrec_spIsZero.comp Primrec.fst
    (primrec_spSub.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

private lemma primrec_spLinComb :
    Primrec (fun x : ℕ × List SPolyZ × List SPolyZ => spLinComb x.1 x.2.1 x.2.2) :=
  pfoldl
    (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.const spZero)
    (primrec_spAdd.comp (Primrec.fst.comp Primrec.snd)
      (primrec_spMul.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair
          ((Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.snd.comp Primrec.snd))
          ((Primrec.list_getD []).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.snd.comp Primrec.snd))))))

private lemma primrec_spInIdealZLoc :
    Primrec (fun x : ℕ × ℕ × ℤ × SPolyZ × List SPolyZ × List SPolyZ =>
      spInIdealZLoc x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  let T := ℕ × ℕ × ℤ × SPolyZ × List SPolyZ × List SPolyZ
  have hp : Primrec (fun x : T => x.1) := Primrec.fst
  have hk : Primrec (fun x : T => x.2.1) := Primrec.fst.comp Primrec.snd
  have hs : Primrec (fun x : T => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ht : Primrec (fun x : T => x.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hg : Primrec (fun x : T => x.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hq : Primrec (fun x : T => x.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.and.comp
    (pdecide (PrimrecPred.not (Primrec.eq.comp (primrec_int_emod_nat.comp hs hp)
      (Primrec.const (0 : ℤ)))))
    (primrec_spEq.comp (Primrec.pair hk
      (Primrec.pair (primrec_spScale.comp hs ht)
        (primrec_spLinComb.comp (Primrec.pair hk (Primrec.pair hq hg))))))

private lemma primrec_spInIdealQ :
    Primrec (fun x : ℕ × ℤ × SPolyZ × List SPolyZ × List SPolyZ =>
      spInIdealQ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let T := ℕ × ℤ × SPolyZ × List SPolyZ × List SPolyZ
  have hk : Primrec (fun x : T => x.1) := Primrec.fst
  have hs : Primrec (fun x : T => x.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun x : T => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hg : Primrec (fun x : T => x.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hq : Primrec (fun x : T => x.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.and.comp
    (pdecide (PrimrecPred.not (Primrec.eq.comp hs (Primrec.const (0 : ℤ)))))
    (primrec_spEq.comp (Primrec.pair hk
      (Primrec.pair (primrec_spScale.comp hs ht)
        (primrec_spLinComb.comp (Primrec.pair hk (Primrec.pair hq hg))))))

private lemma primrec_spPderiv :
    Primrec (fun x : ℕ × ℕ × SPolyZ => spPderiv x.1 x.2.1 x.2.2) := by
  let S := (ℕ × ℕ × SPolyZ) × (List ℕ × ℤ)
  have hk : Primrec (fun p : S => p.1.1) := Primrec.fst.comp Primrec.fst
  have hj : Primrec (fun p : S => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have ht : Primrec (fun p : S => p.2) := Primrec.snd
  have hej : Primrec (fun p : S => p.2.1.getD p.1.2.1 0) :=
    (Primrec.list_getD 0).comp (Primrec.fst.comp ht) hj
  exact pfilterMap (Primrec.snd.comp Primrec.snd)
    (Primrec.ite (Primrec.eq.comp hej (Primrec.const 0))
      (Primrec.const none)
      (Primrec.option_some.comp (Primrec.pair
        (pmap (Primrec.list_range.comp hk)
          (Primrec.ite (Primrec.eq.comp Primrec.snd (hj.comp Primrec.fst))
            (Primrec.nat_sub.comp (hej.comp Primrec.fst) (Primrec.const 1))
            ((Primrec.list_getD 0).comp (Primrec.fst.comp (ht.comp Primrec.fst)) Primrec.snd)))
        (primrec_int_mul.comp (primrec_int_ofNat.comp hej) (Primrec.snd.comp ht)))))

private lemma primrec_spTermDeg : Primrec₂ spTermDeg :=
  pfoldl (Primrec.list_range.comp Primrec.fst) (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd)))

private lemma primrec_spMaxDeg : Primrec₂ spMaxDeg :=
  pfoldl Primrec.snd (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (primrec_spTermDeg.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))

private lemma pcomp3 {α β₁ β₂ β₃ γ : Type}
    [Primcodable α] [Primcodable β₁] [Primcodable β₂] [Primcodable β₃] [Primcodable γ]
    {g : β₁ → β₂ → β₃ → γ} {f₁ : α → β₁} {f₂ : α → β₂} {f₃ : α → β₃}
    (hg : Primrec (fun x : β₁ × β₂ × β₃ => g x.1 x.2.1 x.2.2))
    (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) :
    Primrec (fun a => g (f₁ a) (f₂ a) (f₃ a)) :=
  Primrec.comp hg (Primrec.pair h₁ (Primrec.pair h₂ h₃))

private lemma pgetD {α β : Type} [Primcodable α] [Primcodable β] (d : β)
    {fl : α → List β} {fi : α → ℕ} (hl : Primrec fl) (hi : Primrec fi) :
    Primrec (fun a => (fl a).getD (fi a) d) :=
  (Primrec.list_getD d).comp hl hi

private lemma pfoldl_code {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α → σ → β → σ}
    (hf : Primrec f) (hg : Primrec g)
    (hh : ∀ {γ : Type} [Primcodable γ] {fa : γ → α} {fs : γ → σ} {fb : γ → β},
      Primrec fa → Primrec fs → Primrec fb → Primrec (fun c => h (fa c) (fs c) (fb c))) :
    Primrec (fun a => (f a).foldl (h a) (g a)) := by
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    let da : ℕ → α := fun n => (Encodable.decode (α := α) n).getD a₀
    have hda : Primrec da := Primrec₂.comp Primrec.option_getD Primrec.decode (Primrec.const a₀)
    have hda_eq : ∀ x : α, da (Encodable.encode x) = x := fun x => by
      simp only [da, Encodable.encodek, Option.getD_some]
    have hstep : Primrec (fun p : (ℕ × (List β × σ)) × (σ × β) => h (da p.1.1) p.2.1 p.2.2) :=
      hh (Primrec.comp hda (Primrec.comp Primrec.fst Primrec.fst))
        (Primrec.comp Primrec.fst Primrec.snd)
        (Primrec.comp Primrec.snd Primrec.snd)
    have hfl : Primrec (fun p : ℕ × (List β × σ) =>
        p.2.1.foldl (fun s b => h (da p.1) s b) p.2.2) :=
      pfoldl (Primrec.comp Primrec.fst Primrec.snd)
        (Primrec.comp Primrec.snd Primrec.snd) hstep
    exact (Primrec.comp hfl (Primrec.pair Primrec.encode (Primrec.pair hf hg))).of_eq
      fun a => by simp only [hda_eq]
  · exact Nat.Primrec.zero.of_eq fun n => by
      cases hd : Encodable.decode (α := α) n with
      | none => rfl
      | some a => exact (hne ⟨a⟩).elim

private lemma primrec_spSubstMon {γ : Type} [Primcodable γ]
    {fa fk : γ → ℕ} {fPs : γ → List SPolyZ} {fe : γ → List ℕ} {finit : γ → SPolyZ}
    (ha : Primrec fa) (hk : Primrec fk) (hPs : Primrec fPs)
    (he : Primrec fe) (hinit : Primrec finit) :
    Primrec (fun c => spSubstMon (fa c) (fk c) (fPs c) (fe c) (finit c)) :=
  pfoldl_code (Primrec.comp Primrec.list_range ha) hinit fun hc hm hi =>
    pcomp3 primrec_spMul (Primrec.comp hk hc) hm
      (pcomp3 primrec_spPow (Primrec.comp hk hc)
        (pgetD ([] : SPolyZ) (Primrec.comp hPs hc) hi)
        (pgetD (0 : ℕ) (Primrec.comp he hc) hi))

private lemma primrec_spSubst {γ : Type} [Primcodable γ]
    {fa fk : γ → ℕ} {ff : γ → SPolyZ} {fPs : γ → List SPolyZ}
    (ha : Primrec fa) (hk : Primrec fk) (hf : Primrec ff) (hPs : Primrec fPs) :
    Primrec (fun c => spSubst (fa c) (fk c) (ff c) (fPs c)) :=
  pfoldl_code hf (Primrec.const spZero) fun hc hacc ht =>
    Primrec₂.comp primrec_spAdd hacc
      (Primrec₂.comp primrec_spScale (Primrec.comp Primrec.snd ht)
        (primrec_spSubstMon (Primrec.comp ha hc) (Primrec.comp hk hc) (Primrec.comp hPs hc)
          (Primrec.comp Primrec.fst ht)
          (Primrec₂.comp primrec_spConst (Primrec.comp hk hc) (Primrec.const (1 : ℤ)))))

private lemma primrec_spSubstFrac {γ : Type} [Primcodable γ]
    {fa fk : γ → ℕ} {ff : γ → SPolyZ} {fPs : γ → List SPolyZ} {fh : γ → SPolyZ} {fd : γ → ℕ}
    (ha : Primrec fa) (hk : Primrec fk) (hf : Primrec ff)
    (hPs : Primrec fPs) (hh : Primrec fh) (hd : Primrec fd) :
    Primrec (fun c => spSubstFrac (fa c) (fk c) (ff c) (fPs c) (fh c) (fd c)) :=
  pfoldl_code hf (Primrec.const spZero) fun hc hacc ht =>
    Primrec₂.comp primrec_spAdd hacc
      (Primrec₂.comp primrec_spScale (Primrec.comp Primrec.snd ht)
        (primrec_spSubstMon (Primrec.comp ha hc) (Primrec.comp hk hc) (Primrec.comp hPs hc)
          (Primrec.comp Primrec.fst ht)
          (pcomp3 primrec_spPow (Primrec.comp hk hc) (Primrec.comp hh hc)
            (Primrec₂.comp Primrec.nat_mul (Primrec.comp hd hc)
              (Primrec₂.comp Primrec.nat_sub
                (Primrec₂.comp primrec_spMaxDeg (Primrec.comp ha hc) (Primrec.comp hf hc))
                (Primrec₂.comp primrec_spTermDeg (Primrec.comp ha hc)
                  (Primrec.comp Primrec.fst ht)))))))

private lemma primrec_spDehomog :
    Primrec (fun x : ℕ × ℕ × SPolyZ => spDehomog x.1 x.2.1 x.2.2) :=
  pmap (Primrec.snd.comp Primrec.snd)
    (Primrec.pair
      (pmap (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
        ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.ite
            (Primrec.nat_lt.comp Primrec.snd
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
            Primrec.snd (Primrec.succ.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd))

private lemma primrec_insertAtNat :
    Primrec (fun x : ℕ × ℕ × List ℕ => insertAtNat x.1 x.2.1 x.2.2) :=
  Primrec.list_append.comp
    (Primrec.list_take.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (Primrec.list_cons.comp Primrec.fst
      (Primrec.list_drop.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

private lemma primrec_allPerms : Primrec allPerms :=
  pfoldl (Primrec.list_range.comp Primrec.id) (Primrec.const [[]])
    (pflatMap (Primrec.fst.comp Primrec.snd)
      (pmap
        (Primrec.list_range.comp
          (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        (primrec_insertAtNat.comp (Primrec.pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))))))

private lemma primrec_permSign : Primrec₂ permSign :=
  pfoldl (Primrec.list_range.comp Primrec.fst) (Primrec.const (1 : ℤ))
    (pfoldl (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
      (Primrec.ite
        (Primrec.nat_lt.comp
          ((Primrec.list_getD 0).comp
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          ((Primrec.list_getD 0).comp
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.snd)))
        (primrec_int_neg.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)))

private lemma primrec_spDet :
    Primrec (fun x : ℕ × ℕ × List (List SPolyZ) => spDet x.1 x.2.1 x.2.2) := by
  let S := (ℕ × ℕ × List (List SPolyZ)) × (SPolyZ × List ℕ)
  have hk : Primrec (fun p : S => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : S => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hmat : Primrec (fun p : S => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hacc : Primrec (fun p : S => p.2.1) := Primrec.fst.comp Primrec.snd
  have hσ : Primrec (fun p : S => p.2.2) := Primrec.snd.comp Primrec.snd
  have hprod : Primrec (fun p : S => (List.range p.1.2.1).foldl
      (fun q i => spMul p.1.1 q ((p.1.2.2.getD i []).getD (p.2.2.getD i 0) []))
      (spConst p.1.1 1)) :=
    pfoldl (Primrec.list_range.comp hb)
      (primrec_spConst.comp hk (Primrec.const (1 : ℤ)))
    (primrec_spMul.comp (Primrec.pair (hk.comp Primrec.fst)
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        ((Primrec.list_getD []).comp
          ((Primrec.list_getD []).comp (hmat.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
          ((Primrec.list_getD 0).comp (hσ.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))))
  exact pfoldl (primrec_allPerms.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const spZero)
    (primrec_spAdd.comp hacc (primrec_spScale.comp (primrec_permSign.comp hb hσ) hprod))

private lemma primrec_spJacMat :
    Primrec (fun x : ℕ × ℕ × List SPolyZ => spJacMat x.1 x.2.1 x.2.2) :=
  pmap (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd))
    (pmap (Primrec.list_range.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (primrec_spPderiv.comp (Primrec.pair
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair Primrec.snd
          ((Primrec.list_getD []).comp
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.snd.comp Primrec.fst))))))

private lemma primrec_clearRatPoly : Primrec clearRatPoly := by
  have hD : Primrec (fun f : SparsePoly ℚ => f.foldl (fun acc t => acc * t.2.den) 1) :=
    pfoldl Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
        (primrec_rat_den.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact pmap Primrec.id
    (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (primrec_int_mul.comp
        (primrec_rat_num.comp (Primrec.snd.comp Primrec.snd))
        (primrec_int_ofNat.comp (Primrec.nat_div.comp
          (hD.comp Primrec.fst)
          (primrec_rat_den.comp (Primrec.snd.comp Primrec.snd))))))

private lemma primrec_checkHomogPoly : Primrec₂ checkHomogPoly := by
  let T := ℕ × SPolyZ
  have hn1 : Primrec (fun x : T => x.1 + 1) := Primrec.succ.comp Primrec.fst
  have hf : Primrec (fun x : T => x.2) := Primrec.snd
  have hlen := pfoldl hf (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (pdecide (Primrec.eq.comp
        (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (hn1.comp Primrec.fst))))
  have hdeg0 := pfoldl hf (Primrec.const 0)
    (Primrec.ite
      (PrimrecPred.not (Primrec.eq.comp
        (primrec_spCoeff.comp (Primrec.pair (hn1.comp Primrec.fst)
          (Primrec.pair (hf.comp Primrec.fst)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
        (Primrec.const (0 : ℤ))))
      (primrec_spTermDeg.comp (hn1.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.snd))
  have hdeg := pfoldl hf (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (pdecide (PrimrecPred.or
        (Primrec.eq.comp
          (primrec_spCoeff.comp (Primrec.pair (hn1.comp Primrec.fst)
            (Primrec.pair (hf.comp Primrec.fst)
              (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
          (Primrec.const (0 : ℤ)))
        (Primrec.eq.comp
          (primrec_spTermDeg.comp (hn1.comp Primrec.fst)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (hdeg0.comp Primrec.fst)))))
  exact Primrec.and.comp hlen hdeg

private lemma primrec_checkHomogPres : Primrec checkHomogPres :=
  pfoldl Primrec.snd (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (primrec_checkHomogPoly.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd)))

end PrimrecHelpers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_368878

section ChartAlgebra

/-- Unique index `i : Fin n` with `k.succAbove i = j` for `j ≠ k`. -/
private def chartIdx {n : ℕ} (k j : Fin (n + 1)) (h : j ≠ k) : Fin n :=
  if hj : j.1 < k.1 then
    ⟨j.1, lt_of_lt_of_le hj (Nat.le_of_lt_succ k.2)⟩
  else
    ⟨j.1 - 1, Nat.sub_lt_right_of_lt_add
      (Nat.one_le_of_lt (lt_of_le_of_ne (not_lt.mp hj) (Fin.val_ne_of_ne h.symm))) j.2⟩

private lemma succAbove_chartIdx {n : ℕ} (k j : Fin (n + 1)) (h : j ≠ k) :
    k.succAbove (chartIdx k j h) = j := by
  ext
  unfold chartIdx Fin.succAbove
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (Fin.lt_def.mpr h1)).elim
  · have hgt : k.1 < j.1 := lt_of_le_of_ne (not_lt.mp h1) (Fin.val_ne_of_ne h.symm)
    have h2' : j.1 - 1 < k.1 := h2
    omega
  · have hgt : k.1 < j.1 := lt_of_le_of_ne (not_lt.mp h1) (Fin.val_ne_of_ne h.symm)
    simp only [Fin.val_succ]
    omega

private lemma chartIdx_succAbove {n : ℕ} (k : Fin (n + 1)) (i : Fin n) :
    chartIdx k (k.succAbove i) (Fin.succAbove_ne k i) = i :=
  Fin.succAbove_right_injective (succAbove_chartIdx k (k.succAbove i) (Fin.succAbove_ne k i))

private lemma weight_one_eq_sum {ι : Type} [Fintype ι] (s : ι →₀ ℕ) :
    Finsupp.weight (1 : ι → ℕ) s = ∑ i : ι, s i := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype]

private noncomputable def dehomogAlgHom (R : Type) [CommRing R] (n : ℕ) (k : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval fun j : Fin (n + 1) =>
    if h : j = k then 1 else MvPolynomial.X (chartIdx k j h)

private lemma dehomogAlgHom_C (R : Type) [CommRing R] (n : ℕ) (k : Fin (n + 1)) (r : R) :
    dehomogAlgHom R n k (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [dehomogAlgHom]

private lemma dehomogAlgHom_X_self (R : Type) [CommRing R] (n : ℕ) (k : Fin (n + 1)) :
    dehomogAlgHom R n k (MvPolynomial.X k) = 1 := by
  simp [dehomogAlgHom]

private lemma dehomogAlgHom_X_ne (R : Type) [CommRing R] (n : ℕ) (k j : Fin (n + 1))
    (h : j ≠ k) :
    dehomogAlgHom R n k (MvPolynomial.X j) = MvPolynomial.X (chartIdx k j h) := by
  simp [dehomogAlgHom, h]

private lemma dehomogAlgHom_X_succAbove (R : Type) [CommRing R] (n : ℕ) (k : Fin (n + 1))
    (i : Fin n) :
    dehomogAlgHom R n k (MvPolynomial.X (k.succAbove i)) = MvPolynomial.X i := by
  rw [dehomogAlgHom_X_ne R n k _ (Fin.succAbove_ne k i), chartIdx_succAbove]

private lemma dehomogAlgHom_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (k : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) R) :
    dehomogAlgHom S n k (MvPolynomial.map φ f) =
      MvPolynomial.map φ (dehomogAlgHom R n k f) := by
  refine MvPolynomial.induction_on
    (motive := fun f => dehomogAlgHom S n k (MvPolynomial.map φ f) =
      MvPolynomial.map φ (dehomogAlgHom R n k f))
    f (fun r => ?_) (fun p q hp hq => ?_) (fun p j hp => ?_)
  · simp
  · simp [map_add, hp, hq]
  · by_cases h : j = k
    · subst h; simp [map_mul, hp, dehomogAlgHom_X_self]
    · simp [map_mul, hp, dehomogAlgHom_X_ne _ _ _ _ h]

/-- Rehomogenization of `g ∈ R[Y_0, ..., Y_{n-1}]` at degree `d` using `X_k`. -/
private noncomputable def homogenizeAt {R : Type} [CommRing R] {n : ℕ} (k : Fin (n + 1))
    (d : ℕ) (g : MvPolynomial (Fin n) R) : MvPolynomial (Fin (n + 1)) R :=
  ∑ m ∈ g.support,
    MvPolynomial.C (MvPolynomial.coeff m g) *
      (MvPolynomial.X k ^ (d - ∑ i : Fin n, m i) *
        ∏ i : Fin n, MvPolynomial.X (k.succAbove i) ^ m i)

private lemma homogenizeAt_isHomogeneous {R : Type} [CommRing R] {n : ℕ} (k : Fin (n + 1))
    (d : ℕ) (g : MvPolynomial (Fin n) R) (hd : g.totalDegree ≤ d) :
    (homogenizeAt k d g).IsHomogeneous d := by
  unfold homogenizeAt
  refine MvPolynomial.IsHomogeneous.sum _ _ d fun m hm => ?_
  have hmle : (∑ i : Fin n, m i) ≤ d := by
    refine le_trans ?_ hd
    rw [MvPolynomial.totalDegree]
    refine le_trans ?_ (Finset.le_sup hm)
    simp [Finsupp.sum_fintype]
  have h1 : (MvPolynomial.C (MvPolynomial.coeff m g) :
      MvPolynomial (Fin (n + 1)) R).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have h2 : ((MvPolynomial.X k : MvPolynomial (Fin (n + 1)) R) ^
      (d - ∑ i : Fin n, m i)).IsHomogeneous (d - ∑ i : Fin n, m i) := by
    simpa using (MvPolynomial.isHomogeneous_X R k).pow (d - ∑ i : Fin n, m i)
  have h3 : (∏ i : Fin n, (MvPolynomial.X (k.succAbove i) :
      MvPolynomial (Fin (n + 1)) R) ^ m i).IsHomogeneous (∑ i : Fin n, m i) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin n => (MvPolynomial.X (k.succAbove i) :
        MvPolynomial (Fin (n + 1)) R) ^ m i)
      (fun i => m i)
      (fun i _ => by simpa using (MvPolynomial.isHomogeneous_X R (k.succAbove i)).pow (m i))
  have h23 := h2.mul h3
  rw [Nat.sub_add_cancel hmle] at h23
  simpa using h1.mul h23

private lemma dehomog_homogenizeAt {R : Type} [CommRing R] {n : ℕ} (k : Fin (n + 1))
    (d : ℕ) (g : MvPolynomial (Fin n) R) :
    dehomogAlgHom R n k (homogenizeAt k d g) = g := by
  unfold homogenizeAt
  rw [map_sum]
  conv_rhs => rw [g.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_mul, map_pow, map_prod, dehomogAlgHom_C,
    dehomogAlgHom_X_self, dehomogAlgHom_X_succAbove, one_pow, one_mul,
    MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

private lemma homogenizeAt_dehomog {R : Type} [CommRing R] {n : ℕ} (k : Fin (n + 1))
    {d : ℕ} {f : MvPolynomial (Fin (n + 1)) R} (hf : f.IsHomogeneous d) :
    homogenizeAt k d (dehomogAlgHom R n k f) = f := by
  let ψ : MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin (n + 1)) R :=
    { toFun := homogenizeAt k d
      map_add' := fun p q => by
        classical
        have hsub : ∀ r : MvPolynomial (Fin n) R, r.support ⊆ p.support ∪ q.support →
            homogenizeAt k d r = ∑ m ∈ p.support ∪ q.support,
              MvPolynomial.C (MvPolynomial.coeff m r) *
                (MvPolynomial.X k ^ (d - ∑ i : Fin n, m i) *
                  ∏ i : Fin n, MvPolynomial.X (k.succAbove i) ^ m i) := fun r hr =>
          Finset.sum_subset hr fun m _ hmr => by
            rw [MvPolynomial.notMem_support_iff.mp hmr, map_zero, zero_mul]
        rw [hsub (p + q) MvPolynomial.support_add,
            hsub p Finset.subset_union_left,
            hsub q Finset.subset_union_right, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [MvPolynomial.coeff_add, map_add, add_mul]
      map_smul' := fun r p => by
        classical
        unfold homogenizeAt
        rw [Finset.sum_subset MvPolynomial.support_smul (fun m _ hm => by
          rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, zero_mul]),
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [Algebra.smul_def, mul_assoc] }
  change ψ (dehomogAlgHom R n k f) = f
  rw [f.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsd : (∑ j : Fin (n + 1), s j) = d := by
    rw [← weight_one_eq_sum]
    exact hf (MvPolynomial.mem_support_iff.mp hs)
  have hsum : s k + ∑ i : Fin n, s (k.succAbove i) = d := by
    rwa [← Fin.sum_univ_succAbove _ k]
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => s (k.succAbove i))
  have hdehom : dehomogAlgHom R n k (MvPolynomial.monomial s (MvPolynomial.coeff s f)) =
      MvPolynomial.monomial m (MvPolynomial.coeff s f) := by
    rw [MvPolynomial.monomial_eq, map_mul, dehomogAlgHom_C,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
      Fin.prod_univ_succAbove _ k, map_pow, dehomogAlgHom_X_self, one_pow, one_mul]
    simp only [map_pow, dehomogAlgHom_X_succAbove, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [hdehom]
  change homogenizeAt k d (MvPolynomial.monomial m (MvPolynomial.coeff s f)) = _
  unfold homogenizeAt
  classical
  rw [Finset.sum_subset MvPolynomial.support_monomial_subset (fun x _ hx => by
    rw [MvPolynomial.notMem_support_iff.mp hx, map_zero, zero_mul]), Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]
  have hsub : d - ∑ i : Fin n, m i = s k := by
    have hm_sum : (∑ i : Fin n, m i) = ∑ i : Fin n, s (k.succAbove i) := rfl
    omega
  rw [hsub, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_succAbove _ k]
  rfl

private noncomputable def awayValRingHom {R : Type} [CommRing R] {n : ℕ}
    (x : MvPolynomial (Fin (n + 1)) R) :
    let _inst : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
    HomogeneousLocalization.Away (projGrading R n) x →+* Localization.Away x :=
  let _inst : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
  { toFun := HomogeneousLocalization.val
    map_one' := HomogeneousLocalization.val_one
    map_mul' := fun _ _ => HomogeneousLocalization.val_mul _ _
    map_zero' := HomogeneousLocalization.val_zero
    map_add' := fun _ _ => HomogeneousLocalization.val_add _ _ }

private noncomputable def awayToMvPolyHom (R : Type) [CommRing R] (n : ℕ) (k : Fin (n + 1)) :
    let _inst : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
    HomogeneousLocalization.Away (projGrading R n) (MvPolynomial.X k) →+*
      MvPolynomial (Fin n) R :=
  let _inst : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
  (IsLocalization.lift (M := Submonoid.powers (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) R))
    (g := (dehomogAlgHom R n k).toRingHom) (by
      rintro ⟨_, m, rfl⟩
      change IsUnit (dehomogAlgHom R n k (MvPolynomial.X k ^ m))
      rw [map_pow, dehomogAlgHom_X_self, one_pow]
      exact isUnit_one)).comp (awayValRingHom (MvPolynomial.X k))

private lemma awayToMvPolyHom_mk (R : Type) [CommRing R] (n : ℕ) (k : Fin (n + 1))
    (d : ℕ) (f : MvPolynomial (Fin (n + 1)) R) (hf : f ∈ projGrading R n (d • 1)) :
    let _inst : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
    awayToMvPolyHom R n k (HomogeneousLocalization.Away.mk (projGrading R n)
      (MvPolynomial.isHomogeneous_X R k) d f hf) = dehomogAlgHom R n k f := by
  intro _inst
  let : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
  unfold awayToMvPolyHom
  rw [RingHom.coe_comp, Function.comp_apply]
  change IsLocalization.lift _ (HomogeneousLocalization.Away.mk (projGrading R n)
    (MvPolynomial.isHomogeneous_X R k) d f hf).val = _
  erw [HomogeneousLocalization.Away.val_mk]
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  change dehomogAlgHom R n k f = dehomogAlgHom R n k (MvPolynomial.X k ^ d) * _
  rw [map_pow, dehomogAlgHom_X_self, one_pow, one_mul]

/-- Canonical ring isomorphism `R[X_0, ..., X_n]_{(X_k)} ≃+* R[Y_0, ..., Y_{n-1}]`. -/
private noncomputable def awayRingEquiv (R : Type) [CommRing R] (n : ℕ) (k : Fin (n + 1)) :
    let _inst : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
    HomogeneousLocalization.Away (projGrading R n) (MvPolynomial.X k) ≃+*
      MvPolynomial (Fin n) R :=
  let _inst : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
  RingEquiv.ofBijective (awayToMvPolyHom R n k) <| by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨d, f, hf, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (projGrading R n)
        (MvPolynomial.isHomogeneous_X R k) z
      rw [awayToMvPolyHom_mk] at hz
      have hf' : f.IsHomogeneous d := by simpa using hf
      have h0 : f = 0 := by
        rw [← homogenizeAt_dehomog k hf', hz]
        simp [homogenizeAt]
      subst h0
      apply HomogeneousLocalization.val_injective
      erw [HomogeneousLocalization.Away.val_mk]
      rw [HomogeneousLocalization.val_zero, Localization.mk_zero]
    · intro g
      refine ⟨HomogeneousLocalization.Away.mk (projGrading R n)
        (MvPolynomial.isHomogeneous_X R k) g.totalDegree (homogenizeAt k g.totalDegree g)
        (by simpa using homogenizeAt_isHomogeneous k g.totalDegree g le_rfl), ?_⟩
      rw [awayToMvPolyHom_mk, dehomog_homogenizeAt]

private lemma awayRingEquiv_mk (R : Type) [CommRing R] (n : ℕ) (k : Fin (n + 1))
    (d : ℕ) (f : MvPolynomial (Fin (n + 1)) R) (hf : f ∈ projGrading R n (d • 1)) :
    let _inst : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
    awayRingEquiv R n k (HomogeneousLocalization.Away.mk (projGrading R n)
      (MvPolynomial.isHomogeneous_X R k) d f hf) = dehomogAlgHom R n k f :=
  awayToMvPolyHom_mk R n k d f hf

private lemma awayRingEquiv_fromZero (R : Type) [CommRing R] (n : ℕ) (k : Fin (n + 1))
    (r : R) :
    let _inst : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
    awayRingEquiv R n k
      (HomogeneousLocalization.fromZeroRingHom (projGrading R n) _ (toDegreeZero R n r)) =
      algebraMap R (MvPolynomial (Fin n) R) r := by
  intro _inst
  let : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
  have hmk : HomogeneousLocalization.fromZeroRingHom (projGrading R n)
      (Submonoid.powers (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) R))
      (toDegreeZero R n r) =
    HomogeneousLocalization.Away.mk (projGrading R n)
      (MvPolynomial.isHomogeneous_X R k) 0 (MvPolynomial.C r)
      (by simp) := by
    apply HomogeneousLocalization.val_injective
    erw [HomogeneousLocalization.Away.val_mk]
    rfl
  rw [hmk, awayRingEquiv_mk, dehomogAlgHom_C]
  rfl

private lemma awayRingEquiv_symm_X (R : Type) [CommRing R] (n : ℕ) (k : Fin (n + 1))
    (i : Fin n) :
    let _inst : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
    (awayRingEquiv R n k).symm (MvPolynomial.X i) =
      HomogeneousLocalization.Away.mk (projGrading R n)
        (MvPolynomial.isHomogeneous_X R k) 1 (MvPolynomial.X (k.succAbove i))
        (by simpa using MvPolynomial.isHomogeneous_X R (k.succAbove i)) := by
  intro _inst
  let : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
  apply (awayRingEquiv R n k).injective
  rw [RingEquiv.apply_symm_apply, awayRingEquiv_mk, dehomogAlgHom_X_succAbove]

private lemma map_chartIdeal_eq_span (R : Type) [CommRing R] (n : ℕ)
    (S : Set (MvPolynomial (Fin (n + 1)) R))
    (hS : ∀ g ∈ S, ∃ d : ℕ, g.IsHomogeneous d) (k : Fin (n + 1)) :
    let _inst : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
    (chartIdeal R n (Ideal.span S) k).map (awayRingEquiv R n k).toRingHom =
      Ideal.span (dehomogAlgHom R n k '' S) := by
  intro _inst
  let : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
  unfold chartIdeal
  rw [Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨d, f, hf, hfI, rfl⟩, rfl⟩
    change awayRingEquiv R n k _ ∈ _
    rw [awayRingEquiv_mk]
    exact Submodule.span_induction
      (fun g hg => Ideal.subset_span ⟨g, hg, rfl⟩)
      (by simp)
      (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
      (fun a g _ hg => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hg)
      hfI
  · rw [Ideal.span_le]
    rintro _ ⟨g, hgS, rfl⟩
    obtain ⟨d, hgd⟩ := hS g hgS
    have hgd' : g ∈ projGrading R n (d • 1) := by simpa using hgd
    refine Ideal.subset_span ⟨HomogeneousLocalization.Away.mk (projGrading R n)
      (MvPolynomial.isHomogeneous_X R k) d g hgd',
      ⟨d, g, hgd', Ideal.subset_span hgS, rfl⟩, ?_⟩
    exact awayRingEquiv_mk R n k d g hgd'

end ChartAlgebra

section ProjIdealSheafTheory

private noncomputable def stdOpen (R : Type) [CommRing R] (n : ℕ) (k : Fin (n + 1)) :
    (projSpace R n).affineOpens :=
  let _inst : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
  ⟨Proj.basicOpen (projGrading R n) (MvPolynomial.X k),
   Proj.isAffineOpen_basicOpen (projGrading R n) (MvPolynomial.X k)
     (MvPolynomial.isHomogeneous_X R k) Nat.one_pos⟩

private lemma iSup_stdOpen_eq_top (R : Type) [CommRing R] (n : ℕ) :
    (⨆ k : Fin (n + 1), (stdOpen R n k).1) = ⊤ := by
  let : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
  rw [eq_top_iff]
  intro x _
  rw [TopologicalSpace.Opens.mem_iSup]
  by_contra hall
  push Not at hall
  apply x.not_irrelevant_le
  rw [HomogeneousIdeal.irrelevant_le]
  intro d hd f hf
  have hfd : f.IsHomogeneous d := hf
  rw [f.as_sum]
  refine sum_mem fun s hs => ?_
  have hsd : (∑ j : Fin (n + 1), s j) = d := by
    rw [← weight_one_eq_sum]
    exact hfd (MvPolynomial.mem_support_iff.mp hs)
  have hex : ∃ k : Fin (n + 1), 0 < s k := by
    by_contra h0
    push Not at h0
    have : (∑ j : Fin (n + 1), s j) = 0 :=
      Finset.sum_eq_zero fun k _ => Nat.eq_zero_of_le_zero (h0 k)
    omega
  obtain ⟨k, hsk⟩ := hex
  have hxk : (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) R) ∈
      x.asHomogeneousIdeal.toIdeal := by
    have hk := hall k
    change x ∉ ProjectiveSpectrum.basicOpen (projGrading R n) (MvPolynomial.X k) at hk
    change ¬ MvPolynomial.X k ∉ x.asHomogeneousIdeal at hk
    exact not_not.mp hk
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Ideal.mul_mem_left _ _ ?_
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun i => MvPolynomial.X i ^ s i) (Finset.mem_univ k)]
  refine Ideal.mul_mem_right _ _ ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hsk)
  rw [hm, pow_succ]
  exact Ideal.mul_mem_left _ _ hxk

private lemma chartIdeal_map_overlap (R : Type) [CommRing R] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) R)) (k l : Fin (n + 1)) :
    let _inst : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
    (chartIdeal R n I k).map
      (HomogeneousLocalization.awayMap (projGrading R n)
        (MvPolynomial.isHomogeneous_X R l) (x := MvPolynomial.X k * MvPolynomial.X l) rfl) =
    (chartIdeal R n I l).map
      (HomogeneousLocalization.awayMap (projGrading R n)
        (MvPolynomial.isHomogeneous_X R k) (x := MvPolynomial.X k * MvPolynomial.X l)
        (mul_comm _ _)) := by
  intro _inst
  let : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
  suffices hle : ∀ (a b : Fin (n + 1)) (x : MvPolynomial (Fin (n + 1)) R)
      (h1 : x = MvPolynomial.X a * MvPolynomial.X b)
      (h2 : x = MvPolynomial.X b * MvPolynomial.X a),
      (chartIdeal R n I a).map
        (HomogeneousLocalization.awayMap (projGrading R n)
          (MvPolynomial.isHomogeneous_X R b) h1) ≤
      (chartIdeal R n I b).map
        (HomogeneousLocalization.awayMap (projGrading R n)
          (MvPolynomial.isHomogeneous_X R a) h2) from
    le_antisymm (hle k l _ rfl (mul_comm _ _)) (hle l k _ (mul_comm _ _) rfl)
  intro a b x h1 h2
  unfold chartIdeal
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨d, f, hf, hfI, rfl⟩, rfl⟩
  have hgen : HomogeneousLocalization.awayMap (projGrading R n)
      (MvPolynomial.isHomogeneous_X R a) h2
        (HomogeneousLocalization.Away.mk (projGrading R n)
          (MvPolynomial.isHomogeneous_X R b) d f hf) ∈
      (chartIdeal R n I b).map
        (HomogeneousLocalization.awayMap (projGrading R n)
          (MvPolynomial.isHomogeneous_X R a) h2) :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨d, f, hf, hfI, rfl⟩)
  have hx_mem : x ∈ projGrading R n (1 + 1) :=
    h1 ▸ SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X R a)
      (MvPolynomial.isHomogeneous_X R b)
  have hb2_mem : (MvPolynomial.X b : MvPolynomial (Fin (n + 1)) R) ^ (2 * d) ∈
      projGrading R n (d • (1 + 1)) := by
    have h0 : ((MvPolynomial.X b : MvPolynomial (Fin (n + 1)) R) ^ (2 * d)).IsHomogeneous
        (2 * d) := by simpa using (MvPolynomial.isHomogeneous_X R b).pow (2 * d)
    have he : d • (1 + 1) = 2 * d := by simp [mul_comm]
    exact he ▸ h0
  have heq : HomogeneousLocalization.awayMap (projGrading R n)
      (MvPolynomial.isHomogeneous_X R b) h1
        (HomogeneousLocalization.Away.mk (projGrading R n)
          (MvPolynomial.isHomogeneous_X R a) d f hf) =
      HomogeneousLocalization.awayMap (projGrading R n)
        (MvPolynomial.isHomogeneous_X R a) h2
          (HomogeneousLocalization.Away.mk (projGrading R n)
            (MvPolynomial.isHomogeneous_X R b) d f hf) *
      HomogeneousLocalization.Away.mk (projGrading R n) hx_mem d
        (MvPolynomial.X b ^ (2 * d)) hb2_mem := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul]
    erw [HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_awayMap_mk,
      HomogeneousLocalization.Away.val_mk]
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_mul, OneMemClass.coe_one, one_mul, h1]
    ring
  rw [heq]
  exact Ideal.mul_mem_right _ _ hgen

private noncomputable def stdSectionIdeal (R : Type) [CommRing R] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) R)) (k : Fin (n + 1)) :
    Ideal Γ(projSpace R n, (stdOpen R n k).1) :=
  let _inst : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
  (chartIdeal R n I k).map
    (Proj.awayToSection (projGrading R n) (MvPolynomial.X k)).hom

private lemma exists_idealSheafData_of_cover {X : Scheme} {ι : Type}
    (U : ι → X.affineOpens) (hU : (⨆ i, (U i).1) = ⊤)
    (J : ∀ i, Ideal Γ(X, (U i).1))
    (hcompat : ∀ (i j : ι) (W : X.affineOpens) (hi : W.1 ≤ (U i).1) (hj : W.1 ≤ (U j).1),
      (J i).map (X.presheaf.map (homOfLE hi).op).hom =
      (J j).map (X.presheaf.map (homOfLE hj).op).hom) :
    ∃ 𝒥 : X.IdealSheafData, ∀ i, 𝒥.ideal (U i) = J i := by
  let idl : ∀ V : X.affineOpens, Ideal Γ(X, V.1) := fun V =>
    { carrier := { s | ∀ (i : ι) (W : X.affineOpens) (hV : W.1 ≤ V.1) (hUi : W.1 ≤ (U i).1),
        (X.presheaf.map (homOfLE hV).op).hom s ∈
          (J i).map (X.presheaf.map (homOfLE hUi).op).hom }
      add_mem' := fun ha hb i W hV hUi => by
        rw [map_add]; exact add_mem (ha i W hV hUi) (hb i W hV hUi)
      zero_mem' := fun i W hV hUi => by rw [map_zero]; exact zero_mem _
      smul_mem' := fun c s hs i W hV hUi => by
        change (X.presheaf.map (homOfLE hV).op).hom (c * s) ∈ _
        rw [map_mul]; exact Ideal.mul_mem_left _ _ (hs i W hV hUi) }
  have hidl_U : ∀ k : ι, idl (U k) = J k := by
    intro k
    ext s
    refine ⟨fun hs => ?_, fun hs i W hV hUi => ?_⟩
    · have h0 := hs k (U k) le_rfl le_rfl
      have hid : (X.presheaf.map (homOfLE (le_rfl : (U k).1 ≤ (U k).1)).op).hom =
          RingHom.id _ := by
        change (X.presheaf.map (𝟙 _)).hom = _
        rw [X.presheaf.map_id]; rfl
      simpa [hid] using h0
    · rw [← hcompat k i W hV hUi]
      exact Ideal.mem_map_of_mem _ hs
  have hmap_bo : ∀ (V : X.affineOpens) (f : Γ(X, V.1)),
      (idl V).map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom =
        idl (X.affineBasicOpen f) := by
    intro V f
    apply le_antisymm
    · intro y hy
      refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ => add_mem)
        (fun c _ _ h => Ideal.mul_mem_left _ c h) hy
      rintro _ ⟨s, hs, rfl⟩ i W hWf hUi
      have hWV : W.1 ≤ V.1 := le_trans hWf (X.basicOpen_le f)
      have hcomp : (X.presheaf.map (homOfLE hWf).op).hom
          ((X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom s) =
          (X.presheaf.map (homOfLE hWV).op).hom s := by
        exact congr_arg (fun φ => φ.hom s)
          (X.presheaf.map_comp (homOfLE (X.basicOpen_le f)).op (homOfLE hWf).op).symm
      change (X.presheaf.map (homOfLE hWf).op).hom _ ∈ _
      rw [hcomp]
      exact hs i W hWV hUi
    · intro t ht
      have instLocV : IsLocalization.Away f Γ(X, X.basicOpen f) :=
        V.2.isLocalization_basicOpen f
      let algF : Γ(X, V.1) →+* Γ(X, X.basicOpen f) :=
        (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
      have halgF : algebraMap Γ(X, V.1) Γ(X, X.basicOpen f) = algF := rfl
      obtain ⟨a, sf, hta⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f) t
      obtain ⟨m, hsf⟩ := sf.2
      have hsf_eq : sf.1 = f ^ m := hsf.symm
      have ha_eq : algF a = algF (f ^ m) * t := by
        rw [← hsf_eq, ← hta, ← halgF]
        exact (IsLocalization.mk'_spec' Γ(X, X.basicOpen f) a sf).symm
      suffices hpow : ∃ N : ℕ, f ^ N * a ∈ idl V by
        obtain ⟨N, hN⟩ := hpow
        have hmem : algF (f ^ N * a) ∈ (idl V).map algF := Ideal.mem_map_of_mem algF hN
        have hunit : IsUnit (algF f) := by
          rw [← halgF]
          exact IsLocalization.map_units Γ(X, X.basicOpen f)
            (⟨f, ⟨1, pow_one f⟩⟩ : Submonoid.powers f)
        obtain ⟨u, hu⟩ := hunit.pow (N + m)
        have htu : algF (f ^ N * a) = u.1 * t := by
          rw [map_mul, ha_eq, ← mul_assoc, ← map_mul, ← pow_add, map_pow, ← hu]
        rw [htu] at hmem
        simpa using Ideal.mul_mem_left _ (↑u⁻¹ : Γ(X, X.basicOpen f)) hmem
      have ha_in : algF a ∈ idl (X.affineBasicOpen f) := by
        rw [ha_eq]; exact Ideal.mul_mem_left _ _ ht
      have hlocal : ∀ x : V.1, ∃ (r : Γ(X, V.1)) (i : ι) (hru : X.basicOpen r ≤ (U i).1),
          x.1 ∈ X.basicOpen r ∧
          ∃ N : ℕ, (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom (f ^ N * a) ∈
            (J i).map (X.presheaf.map (homOfLE hru).op).hom := by
        intro x
        have hxtop : x.1 ∈ (⨆ i, (U i).1) := hU.symm ▸ trivial
        obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxtop
        obtain ⟨r, u, hru_eq, hxr⟩ := exists_basicOpen_le_affine_inter V.2 (U i).2 x.1 ⟨x.2, hxi⟩
        have hru : X.basicOpen r ≤ (U i).1 := hru_eq.trans_le (X.basicOpen_le u)
        let resR := (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom
        let fr : Γ(X, X.basicOpen r) := resR f
        have instLocR : IsLocalization.Away fr Γ(X, X.basicOpen fr) :=
          (V.2.basicOpen r).isLocalization_basicOpen fr
        have hfr_le_f : X.basicOpen fr ≤ X.basicOpen f := by
          change X.basicOpen ((X.presheaf.map (homOfLE (X.basicOpen_le r)).op) f) ≤ _
          rw [X.basicOpen_res]
          exact inf_le_right
        have hfr_le_r : X.basicOpen fr ≤ X.basicOpen r := X.basicOpen_le fr
        have hfr_le_Ui : X.basicOpen fr ≤ (U i).1 := le_trans hfr_le_r hru
        have hmem_fr := ha_in i ⟨X.basicOpen fr, (V.2.basicOpen r).basicOpen fr⟩ hfr_le_f hfr_le_Ui
        have hcomp1 : (X.presheaf.map (homOfLE hfr_le_f).op).hom (algF a) =
            (X.presheaf.map (homOfLE hfr_le_r).op).hom (resR a) := by
          change (X.presheaf.map _ ≫ X.presheaf.map _).hom a =
            (X.presheaf.map _ ≫ X.presheaf.map _).hom a
          rw [← X.presheaf.map_comp, ← X.presheaf.map_comp]; rfl
        have hcomp2 : (J i).map (X.presheaf.map (homOfLE hfr_le_Ui).op).hom =
            ((J i).map (X.presheaf.map (homOfLE hru).op).hom).map
              (X.presheaf.map (homOfLE hfr_le_r).op).hom := by
          rw [Ideal.map_map]
          congr 1
          exact congr_arg CommRingCat.Hom.hom
            (X.presheaf.map_comp (homOfLE hru).op (homOfLE hfr_le_r).op)
        erw [hcomp1, hcomp2] at hmem_fr
        rcases (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers fr)
            Γ(X, X.basicOpen fr)).mp hmem_fr with ⟨⟨⟨b, hb⟩, sN⟩, hN⟩
        dsimp only at hN
        obtain ⟨N, hN_eq⟩ := sN.2
        have hN' : algebraMap Γ(X, X.basicOpen r) Γ(X, X.basicOpen fr) (sN.1 * resR a) =
            algebraMap Γ(X, X.basicOpen r) Γ(X, X.basicOpen fr) b := by
          rw [map_mul, mul_comm]; exact hN
        rcases (IsLocalization.eq_iff_exists (Submonoid.powers fr)
            Γ(X, X.basicOpen fr)).mp hN' with ⟨sK, hK⟩
        obtain ⟨K, hK_eq⟩ := sK.2
        refine ⟨r, i, hru, hxr, K + N, ?_⟩
        have hlhs : resR (f ^ (K + N) * a) = fr ^ K * b := by
          rw [map_mul, map_pow, pow_add, mul_assoc]
          change fr ^ K * (fr ^ N * resR a) = fr ^ K * b
          dsimp only at hK_eq hN_eq; rw [hK_eq, hN_eq]; exact hK
        rw [hlhs]
        exact Ideal.mul_mem_left _ _ hb
      choose r idx hru hxr N hN using hlocal
      have hspan : Ideal.span (Set.range r) = ⊤ := by
        rw [← V.2.self_le_iSup_basicOpen_iff]
        intro x hxV
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨r ⟨x, hxV⟩, ⟨x, hxV⟩, rfl⟩, hxr ⟨x, hxV⟩⟩
      rw [Ideal.eq_top_iff_one, Finsupp.mem_span_range_iff_exists_finsupp] at hspan
      obtain ⟨c, hc⟩ := hspan
      let Nmax : ℕ := c.support.sup N
      refine ⟨Nmax, fun i W hWV hWUi => ?_⟩
      let resW := (X.presheaf.map (homOfLE hWV).op).hom
      let JW : Ideal Γ(X, W.1) := (J i).map (X.presheaf.map (homOfLE hWUi).op).hom
      have hpow_mem : ∀ x ∈ c.support, ∃ K : ℕ, resW (r x) ^ K * resW (f ^ Nmax * a) ∈ JW := by
        intro x hx
        let sW : Γ(X, W.1) := resW (r x)
        have _ : IsLocalization.Away sW Γ(X, X.basicOpen sW) := W.2.isLocalization_basicOpen sW
        have hbo_le_W : X.basicOpen sW ≤ W.1 := X.basicOpen_le sW
        have hbo_le_r : X.basicOpen sW ≤ X.basicOpen (r x) := by
          change X.basicOpen ((X.presheaf.map (homOfLE hWV).op) (r x)) ≤ _
          rw [X.basicOpen_res]; exact inf_le_right
        have hbo_le_V : X.basicOpen sW ≤ V.1 := le_trans hbo_le_W hWV
        have hbo_le_Uidx : X.basicOpen sW ≤ (U (idx x)).1 := le_trans hbo_le_r (hru x)
        have hbo_le_Ui : X.basicOpen sW ≤ (U i).1 := le_trans hbo_le_W hWUi
        have hNx : N x ≤ Nmax := Finset.le_sup hx
        have h1 : (X.presheaf.map (homOfLE (X.basicOpen_le (r x))).op).hom (f ^ Nmax * a) ∈
            (J (idx x)).map (X.presheaf.map (homOfLE (hru x)).op).hom := by
          have hsp : f ^ Nmax * a = f ^ (Nmax - N x) * (f ^ N x * a) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hNx]
          rw [hsp, map_mul]
          exact Ideal.mul_mem_left _ _ (hN x)
        have h2 : (X.presheaf.map (homOfLE hbo_le_r).op).hom
            ((X.presheaf.map (homOfLE (X.basicOpen_le (r x))).op).hom (f ^ Nmax * a)) ∈
            (J (idx x)).map (X.presheaf.map (homOfLE hbo_le_Uidx).op).hom := by
          have hm := Ideal.mem_map_of_mem (X.presheaf.map (homOfLE hbo_le_r).op).hom h1
          rw [Ideal.map_map] at hm
          have hcr : (X.presheaf.map (homOfLE hbo_le_r).op).hom.comp
              (X.presheaf.map (homOfLE (hru x)).op).hom =
              (X.presheaf.map (homOfLE hbo_le_Uidx).op).hom :=
            congr_arg CommRingCat.Hom.hom (X.presheaf.map_comp _ _).symm
          rwa [hcr] at hm
        have h3 : (J (idx x)).map (X.presheaf.map (homOfLE hbo_le_Uidx).op).hom =
            JW.map (X.presheaf.map (homOfLE hbo_le_W).op).hom := by
          have hcc := hcompat (idx x) i (X.affineBasicOpen sW) hbo_le_Uidx hbo_le_Ui
          erw [hcc]
          dsimp only [JW]
          rw [Ideal.map_map]
          congr 1
          exact congr_arg CommRingCat.Hom.hom
            (X.presheaf.map_comp (homOfLE hWUi).op (homOfLE hbo_le_W).op)
        rw [h3] at h2
        have h4 : (X.presheaf.map (homOfLE hbo_le_r).op).hom
            ((X.presheaf.map (homOfLE (X.basicOpen_le (r x))).op).hom (f ^ Nmax * a)) =
            (X.presheaf.map (homOfLE hbo_le_W).op).hom (resW (f ^ Nmax * a)) := by
          have hl : (X.presheaf.map (homOfLE (X.basicOpen_le (r x))).op ≫
              X.presheaf.map (homOfLE hbo_le_r).op) = X.presheaf.map (homOfLE hbo_le_V).op :=
            (X.presheaf.map_comp _ _).symm
          have hr : (X.presheaf.map (homOfLE hWV).op ≫
              X.presheaf.map (homOfLE hbo_le_W).op) = X.presheaf.map (homOfLE hbo_le_V).op :=
            (X.presheaf.map_comp _ _).symm
          exact congr_arg (fun φ => φ.hom (f ^ Nmax * a)) (hl.trans hr.symm)
        rw [h4] at h2
        rcases (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers sW)
            Γ(X, X.basicOpen sW)).mp h2 with ⟨⟨⟨b, hb⟩, sK₁⟩, hK₁⟩
        dsimp only at hK₁
        obtain ⟨K₁, hK₁_eq⟩ := sK₁.2
        have hK₁' : algebraMap Γ(X, W.1) Γ(X, X.basicOpen sW) (sK₁.1 * resW (f ^ Nmax * a)) =
            algebraMap Γ(X, W.1) Γ(X, X.basicOpen sW) b := by
          rw [map_mul, mul_comm]; exact hK₁
        rcases (IsLocalization.eq_iff_exists (Submonoid.powers sW)
            Γ(X, X.basicOpen sW)).mp hK₁' with ⟨sK₂, hK₂⟩
        obtain ⟨K₂, hK₂_eq⟩ := sK₂.2
        refine ⟨K₂ + K₁, ?_⟩
        have heq : sW ^ K₂ * (sW ^ K₁ * resW (f ^ Nmax * a)) = sW ^ K₂ * b := by
          dsimp only at hK₂_eq hK₁_eq; rw [hK₂_eq, hK₁_eq]; exact hK₂
        rw [pow_add, mul_assoc, heq]
        exact Ideal.mul_mem_left _ _ hb
      have h1sum : (1 : Γ(X, W.1)) = ∑ x ∈ c.support, resW (c x) * resW (r x) := by
        rw [← map_one resW, ← hc, Finsupp.sum, map_sum]
        exact Finset.sum_congr rfl fun x _ => map_mul resW _ _
      have hrad : (1 : Γ(X, W.1)) ∈
          (JW.colon (Submodule.span Γ(X, W.1) {resW (f ^ Nmax * a)})).radical := by
        rw [h1sum]
        refine sum_mem fun x hx => Ideal.mul_mem_left _ _ ?_
        obtain ⟨K, hK⟩ := hpow_mem x hx
        refine ⟨K, Submodule.mem_colon.mpr fun z hz => ?_⟩
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
        change resW (r x) ^ K * (t * resW (f ^ Nmax * a)) ∈ JW
        rw [mul_left_comm]
        exact Ideal.mul_mem_left _ _ hK
      obtain ⟨M, hM⟩ := hrad
      rw [one_pow] at hM
      simpa using Submodule.mem_colon.mp hM (resW (f ^ Nmax * a))
        (Submodule.mem_span_singleton_self _)
  refine ⟨{
    ideal := idl
    map_ideal_basicOpen := hmap_bo
    supportSet := ⋂ V : X.affineOpens, X.zeroLocus (U := V.1) (idl V)
    supportSet_eq_iInter_zeroLocus := rfl
  }, hidl_U⟩

private lemma ideal_map_comp {A B C : Type} [CommSemiring A] [CommSemiring B] [CommSemiring C]
    (I : Ideal A) (f : A →+* B) (g : B →+* C) :
    (I.map f).map g = I.map (g.comp f) :=
  Ideal.map_map f g

private lemma stdSectionIdeal_compat (R : Type) [CommRing R] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) R)) :
    ∀ (i j : Fin (n + 1)) (W : (projSpace R n).affineOpens)
      (hi : W.1 ≤ (stdOpen R n i).1) (hj : W.1 ≤ (stdOpen R n j).1),
      (stdSectionIdeal R n I i).map ((projSpace R n).presheaf.map (homOfLE hi).op).hom =
      (stdSectionIdeal R n I j).map ((projSpace R n).presheaf.map (homOfLE hj).op).hom := by
  let : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
  let P := projSpace R n
  intro i j W hi hj
  let Uij : P.Opens :=
    Proj.basicOpen (projGrading R n) (MvPolynomial.X i * MvPolynomial.X j)
  have hUij_eq : Uij = (stdOpen R n i).1 ⊓ (stdOpen R n j).1 :=
    Proj.basicOpen_mul (projGrading R n) _ _
  have hWUij : W.1 ≤ Uij := hUij_eq.symm ▸ le_inf hi hj
  have hUij_i : Uij ≤ (stdOpen R n i).1 :=
    Proj.basicOpen_mono _ _ _ ⟨MvPolynomial.X j, rfl⟩
  have hUij_j : Uij ≤ (stdOpen R n j).1 :=
    Proj.basicOpen_mono _ _ _ ⟨MvPolynomial.X i, mul_comm _ _⟩
  suffices hmid : (stdSectionIdeal R n I i).map (P.presheaf.map (homOfLE hUij_i).op).hom =
      (stdSectionIdeal R n I j).map (P.presheaf.map (homOfLE hUij_j).op).hom by
    have hfi : (P.presheaf.map (homOfLE hi).op).hom =
        (P.presheaf.map (homOfLE hWUij).op).hom.comp
          (P.presheaf.map (homOfLE hUij_i).op).hom := by
      rw [← CommRingCat.hom_comp, ← P.presheaf.map_comp]; rfl
    have hfj : (P.presheaf.map (homOfLE hj).op).hom =
        (P.presheaf.map (homOfLE hWUij).op).hom.comp
          (P.presheaf.map (homOfLE hUij_j).op).hom := by
      rw [← CommRingCat.hom_comp, ← P.presheaf.map_comp]; rfl
    rw [hfi, hfj, ← Ideal.map_map, ← Ideal.map_map, hmid]
  rw [show (stdSectionIdeal R n I i).map (P.presheaf.map (homOfLE hUij_i).op).hom = _ from
    ideal_map_comp (chartIdeal R n I i) _ _,
    show (stdSectionIdeal R n I j).map (P.presheaf.map (homOfLE hUij_j).op).hom = _ from
    ideal_map_comp (chartIdeal R n I j) _ _]
  have h1 := Proj.awayMap_awayToSection (projGrading R n)
    (f := MvPolynomial.X i) (MvPolynomial.isHomogeneous_X R j)
    (x := MvPolynomial.X i * MvPolynomial.X j) rfl
  have h2 := Proj.awayMap_awayToSection (projGrading R n)
    (f := MvPolynomial.X j) (MvPolynomial.isHomogeneous_X R i)
    (x := MvPolynomial.X i * MvPolynomial.X j) (mul_comm _ _)
  have h1' : (P.presheaf.map (homOfLE hUij_i).op).hom.comp
      (Proj.awayToSection (projGrading R n) (MvPolynomial.X i)).hom =
      (Proj.awayToSection (projGrading R n) (MvPolynomial.X i * MvPolynomial.X j)).hom.comp
        (HomogeneousLocalization.awayMap (projGrading R n)
          (MvPolynomial.isHomogeneous_X R j) rfl) := congr_arg CommRingCat.Hom.hom h1.symm
  have h2' : (P.presheaf.map (homOfLE hUij_j).op).hom.comp
      (Proj.awayToSection (projGrading R n) (MvPolynomial.X j)).hom =
      (Proj.awayToSection (projGrading R n) (MvPolynomial.X i * MvPolynomial.X j)).hom.comp
        (HomogeneousLocalization.awayMap (projGrading R n)
          (MvPolynomial.isHomogeneous_X R i) (mul_comm _ _)) :=
    congr_arg CommRingCat.Hom.hom h2.symm
  let toI := (Proj.awayToSection (projGrading R n) (MvPolynomial.X i)).hom
  let toJ := (Proj.awayToSection (projGrading R n) (MvPolynomial.X j)).hom
  let toIJ := (Proj.awayToSection (projGrading R n) (MvPolynomial.X i * MvPolynomial.X j)).hom
  let resI := (P.presheaf.map (homOfLE hUij_i).op).hom
  let resJ := (P.presheaf.map (homOfLE hUij_j).op).hom
  let awI := HomogeneousLocalization.awayMap (projGrading R n)
    (f := MvPolynomial.X i) (MvPolynomial.isHomogeneous_X R j)
    (x := MvPolynomial.X i * MvPolynomial.X j) rfl
  let awJ := HomogeneousLocalization.awayMap (projGrading R n)
    (f := MvPolynomial.X j) (MvPolynomial.isHomogeneous_X R i)
    (x := MvPolynomial.X i * MvPolynomial.X j) (mul_comm _ _)
  exact (congr_arg (fun φ => (chartIdeal R n I i).map φ) h1').trans
    ((ideal_map_comp (chartIdeal R n I i) awI toIJ).symm.trans
      ((congr_arg (Ideal.map toIJ) (chartIdeal_map_overlap R n I i j)).trans
        ((ideal_map_comp (chartIdeal R n I j) awJ toIJ).trans
          (congr_arg (fun φ => (chartIdeal R n I j).map φ) h2'.symm))))

private lemma projIdealSheaf_stdOpen (R : Type) [CommRing R] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) R)) (k : Fin (n + 1)) :
    (projIdealSheaf R n I).ideal (stdOpen R n k) = stdSectionIdeal R n I k := by
  let : GradedAlgebra (projGrading R n) := MvPolynomial.gradedAlgebra
  obtain ⟨𝒥, h𝒥⟩ := exists_idealSheafData_of_cover (stdOpen R n)
    (iSup_stdOpen_eq_top R n) (stdSectionIdeal R n I) (stdSectionIdeal_compat R n I)
  suffices heq : projIdealSheaf R n I = 𝒥 by rw [heq, h𝒥]
  classical
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (stdOpen R n) (iSup_stdOpen_eq_top R n)
    fun i => le_antisymm ?_ ?_
  · have hle1 : projIdealSheaf R n I ≤ _ := iInf_le _ i
    have hle2 := (Scheme.IdealSheafData.ideal_mono hle1 (stdOpen R n i)).trans
      (Scheme.IdealSheafData.ideal_ofIdeals_le _ (stdOpen R n i))
    change (projIdealSheaf R n I).ideal (stdOpen R n i) ≤
      if h : (stdOpen R n i).1 ≤ (stdOpen R n i).1 then _ else ⊤ at hle2
    rw [dif_pos le_rfl] at hle2
    refine hle2.trans ?_
    have hid : (projSpace R n).presheaf.map
        (homOfLE (le_rfl : (stdOpen R n i).1 ≤ (stdOpen R n i).1)).op = 𝟙 _ :=
      (projSpace R n).presheaf.map_id _
    erw [hid, Category.comp_id]
    rw [h𝒥 i]
    exact le_rfl
  · have hle : 𝒥 ≤ projIdealSheaf R n I := by
      refine le_iInf fun l => Scheme.IdealSheafData.le_ofIdeals_iff.mpr fun U => ?_
      change 𝒥.ideal U ≤ if h : U.1 ≤ (stdOpen R n l).1 then _ else ⊤
      by_cases h : U.1 ≤ (stdOpen R n l).1
      · rw [dif_pos h]
        have hm := 𝒥.map_ideal (U := U) (V := stdOpen R n l) h
        rw [← hm, h𝒥 l]
        rw [show (stdSectionIdeal R n I l).map _ = _ from
          ideal_map_comp (chartIdeal R n I l) _ _]
        exact le_rfl
      · rw [dif_neg h]
        exact le_top
    exact Scheme.IdealSheafData.ideal_mono hle (stdOpen R n i)

private lemma exists_homog_gens_of_idealSheaf (R : Type) [CommRing R] [IsNoetherianRing R]
    (N : ℕ) (𝒦 : (projSpace R N).IdealSheafData) :
    ∃ fs : List (MvPolynomial (Fin (N + 1)) R),
      (∀ f ∈ fs, ∃ d : ℕ, f.IsHomogeneous d) ∧
      projIdealSheaf R N (Ideal.span {f | f ∈ fs}) = 𝒦 := by
  classical
  let : GradedAlgebra (projGrading R N) := MvPolynomial.gradedAlgebra
  let P := projSpace R N
  let Jk : ∀ k : Fin (N + 1),
      Ideal (HomogeneousLocalization.Away (projGrading R N) (MvPolynomial.X k)) :=
    fun k => (𝒦.ideal (stdOpen R N k)).comap
      (Proj.awayToSection (projGrading R N) (MvPolynomial.X k)).hom
  let I : Ideal (MvPolynomial (Fin (N + 1)) R) :=
    Ideal.span { f | ∃ (d : ℕ) (hf : f ∈ projGrading R N (d • 1)),
      ∀ k : Fin (N + 1),
        HomogeneousLocalization.Away.mk (projGrading R N)
          (MvPolynomial.isHomogeneous_X R k) d f hf ∈ Jk k }
  have hI_eq : projIdealSheaf R N I = 𝒦 := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top (stdOpen R N) (iSup_stdOpen_eq_top R N)
      fun k => ?_
    rw [projIdealSheaf_stdOpen, stdSectionIdeal]
    let iso := Proj.basicOpenIsoAway (projGrading R N) (MvPolynomial.X k)
      (MvPolynomial.isHomogeneous_X R k) Nat.one_pos
    have hiso : (Proj.awayToSection (projGrading R N) (MvPolynomial.X k)).hom = iso.hom.hom := rfl
    suffices hck : chartIdeal R N I k = Jk k by
      rw [hck]
      exact Ideal.map_comap_of_surjective
        (Proj.awayToSection (projGrading R N) (MvPolynomial.X k)).hom
        iso.commRingCatIsoToRingEquiv.surjective (𝒦.ideal (stdOpen R N k))
    apply le_antisymm
    · unfold chartIdeal
      rw [Ideal.span_le]
      rintro _ ⟨d, f, hf, hfI, rfl⟩
      have hmem : ∀ g ∈ I, ∀ (e : ℕ)
          (hge : GradedAlgebra.proj (projGrading R N) e g ∈ projGrading R N (e • 1)),
          HomogeneousLocalization.Away.mk (projGrading R N)
            (MvPolynomial.isHomogeneous_X R k) e
            (GradedAlgebra.proj (projGrading R N) e g) hge ∈ Jk k := by
        intro g hg
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
        · rintro x ⟨d₀, hxd₀, hxk⟩ e hge
          have hxd₀' : x ∈ projGrading R N d₀ := by simpa using hxd₀
          by_cases hed : e = d₀
          · subst hed
            have hx' : GradedAlgebra.proj (projGrading R N) e x = x := by
              change (DirectSum.decompose (projGrading R N) x e).1 = x
              rw [DirectSum.decompose_of_mem_same _ hxd₀']
            have hmk_eq : HomogeneousLocalization.Away.mk (projGrading R N)
                (MvPolynomial.isHomogeneous_X R k) e
                (GradedAlgebra.proj (projGrading R N) e x) hge =
              HomogeneousLocalization.Away.mk (projGrading R N)
                (MvPolynomial.isHomogeneous_X R k) e x hxd₀ := by
              apply HomogeneousLocalization.val_injective
              erw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
              simp only [hx']
            rw [hmk_eq]; exact hxk k
          · have hx' : GradedAlgebra.proj (projGrading R N) e x = 0 := by
              change (DirectSum.decompose (projGrading R N) x e).1 = 0
              exact DirectSum.decompose_of_mem_ne _ hxd₀' (Ne.symm hed)
            have hzero : HomogeneousLocalization.Away.mk (projGrading R N)
                (MvPolynomial.isHomogeneous_X R k) e
                (GradedAlgebra.proj (projGrading R N) e x) hge = 0 := by
              apply HomogeneousLocalization.val_injective
              erw [HomogeneousLocalization.Away.val_mk]
              rw [hx', HomogeneousLocalization.val_zero, Localization.mk_zero]
            rw [hzero]; exact zero_mem _
        · intro e hge
          have hzero : HomogeneousLocalization.Away.mk (projGrading R N)
              (MvPolynomial.isHomogeneous_X R k) e
              (GradedAlgebra.proj (projGrading R N) e 0) hge = 0 := by
            apply HomogeneousLocalization.val_injective
            erw [HomogeneousLocalization.Away.val_mk]
            rw [map_zero, HomogeneousLocalization.val_zero, Localization.mk_zero]
          rw [hzero]; exact zero_mem _
        · intro a b _ _ ha hb e hge
          have hae : GradedAlgebra.proj (projGrading R N) e a ∈ projGrading R N (e • 1) := by
            simp [(DirectSum.decompose (projGrading R N) a e).2]
          have hbe : GradedAlgebra.proj (projGrading R N) e b ∈ projGrading R N (e • 1) := by
            simp [(DirectSum.decompose (projGrading R N) b e).2]
          have hadd : HomogeneousLocalization.Away.mk (projGrading R N)
              (MvPolynomial.isHomogeneous_X R k) e
              (GradedAlgebra.proj (projGrading R N) e (a + b)) hge =
            HomogeneousLocalization.Away.mk (projGrading R N)
              (MvPolynomial.isHomogeneous_X R k) e
              (GradedAlgebra.proj (projGrading R N) e a) hae +
            HomogeneousLocalization.Away.mk (projGrading R N)
              (MvPolynomial.isHomogeneous_X R k) e
              (GradedAlgebra.proj (projGrading R N) e b) hbe := by
            apply HomogeneousLocalization.val_injective
            rw [HomogeneousLocalization.val_add]
            erw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
              HomogeneousLocalization.Away.val_mk]
            rw [Localization.add_mk_self, map_add]
          rw [hadd]
          exact add_mem (ha e hae) (hb e hbe)
        · intro a x _ hx e hge
          have hproj : GradedAlgebra.proj (projGrading R N) e (a * x) =
              ∑ m ∈ (DirectSum.decompose (projGrading R N) a).support,
                if m ≤ e then
                  (DirectSum.decompose (projGrading R N) a m).1 *
                    GradedAlgebra.proj (projGrading R N) (e - m) x
                else 0 := by
            conv_lhs => rw [← DirectSum.sum_support_decompose (projGrading R N) a,
              Finset.sum_mul, map_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            let am : MvPolynomial (Fin (N + 1)) R :=
              (DirectSum.decompose (projGrading R N) a m).1
            have ham : am ∈ projGrading R N m := (DirectSum.decompose (projGrading R N) a m).2
            conv_lhs => rw [← DirectSum.sum_support_decompose (projGrading R N) x,
              Finset.mul_sum, map_sum]
            by_cases hme : m ≤ e
            · rw [if_pos hme]
              by_cases hmem_s : e - m ∈ (DirectSum.decompose (projGrading R N) x).support
              · rw [Finset.sum_eq_single (e - m)]
                · have hmul : am * (DirectSum.decompose (projGrading R N) x (e - m)).1 ∈
                      projGrading R N e := by
                    have h0 := SetLike.mul_mem_graded ham
                      (DirectSum.decompose (projGrading R N) x (e - m)).2
                    rwa [Nat.add_sub_cancel' hme] at h0
                  change (DirectSum.decompose (projGrading R N) _ e).1 = _
                  rw [DirectSum.decompose_of_mem_same _ hmul]; rfl
                · intro q _ hq
                  have hmul : am * (DirectSum.decompose (projGrading R N) x q).1 ∈
                      projGrading R N (m + q) :=
                    SetLike.mul_mem_graded ham (DirectSum.decompose (projGrading R N) x q).2
                  change (DirectSum.decompose (projGrading R N) _ e).1 = 0
                  exact DirectSum.decompose_of_mem_ne _ hmul (by omega)
                · intro hnot; exact (hnot hmem_s).elim
              · rw [Finset.sum_eq_zero]
                · have hx0 : DirectSum.decompose (projGrading R N) x (e - m) = 0 :=
                    DFinsupp.notMem_support_iff.mp hmem_s
                  change 0 = am * (DirectSum.decompose (projGrading R N) x (e - m)).1
                  rw [hx0, ZeroMemClass.coe_zero, mul_zero]
                · intro q hq
                  have hne : q ≠ e - m := fun h => hmem_s (h ▸ hq)
                  have hmul : am * (DirectSum.decompose (projGrading R N) x q).1 ∈
                      projGrading R N (m + q) :=
                    SetLike.mul_mem_graded ham (DirectSum.decompose (projGrading R N) x q).2
                  change (DirectSum.decompose (projGrading R N) _ e).1 = 0
                  exact DirectSum.decompose_of_mem_ne _ hmul (by omega)
            · rw [if_neg hme, Finset.sum_eq_zero]
              intro q _
              have hmul : am * (DirectSum.decompose (projGrading R N) x q).1 ∈
                  projGrading R N (m + q) :=
                SetLike.mul_mem_graded ham (DirectSum.decompose (projGrading R N) x q).2
              change (DirectSum.decompose (projGrading R N) _ e).1 = 0
              exact DirectSum.decompose_of_mem_ne _ hmul (by omega)
          let termFn : ℕ → HomogeneousLocalization.Away (projGrading R N) (MvPolynomial.X k) :=
            fun m =>
              if hme : m ≤ e then
                HomogeneousLocalization.Away.mk (projGrading R N)
                  (MvPolynomial.isHomogeneous_X R k) m
                  (DirectSum.decompose (projGrading R N) a m).1
                  (by simp) *
                HomogeneousLocalization.Away.mk (projGrading R N)
                  (MvPolynomial.isHomogeneous_X R k) (e - m)
                  (GradedAlgebra.proj (projGrading R N) (e - m) x)
                  (by simp)
              else 0
          have hstep : ∀ S : Finset ℕ,
              Localization.mk
                (∑ m ∈ S, if m ≤ e then
                  (DirectSum.decompose (projGrading R N) a m).1 *
                    GradedAlgebra.proj (projGrading R N) (e - m) x
                else 0)
                (⟨MvPolynomial.X k ^ e, ⟨e, rfl⟩⟩ :
                  Submonoid.powers (MvPolynomial.X k : MvPolynomial (Fin (N + 1)) R)) =
              ∑ m ∈ S, awayValRingHom (MvPolynomial.X k) (termFn m) := by
            intro S
            refine Finset.induction_on S ?_ ?_
            · simp [Localization.mk_zero]
            · intro m S hm ih
              rw [Finset.sum_insert hm, Finset.sum_insert hm, ← Localization.add_mk_self, ih]
              congr 1
              by_cases hme : m ≤ e
              · simp only [termFn, hme, ↓reduceDIte, ↓reduceIte]
                dsimp only [awayValRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
                rw [HomogeneousLocalization.val_mul]
                erw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
                rw [Localization.mk_mul]
                congr 1; ext; simp [← pow_add, Nat.add_sub_cancel' hme]
              · simp [termFn, hme, awayValRingHom, HomogeneousLocalization.val_zero,
                  Localization.mk_zero]
          have hmk_eq : HomogeneousLocalization.Away.mk (projGrading R N)
              (MvPolynomial.isHomogeneous_X R k) e
              (GradedAlgebra.proj (projGrading R N) e (a * x)) hge =
              ∑ m ∈ (DirectSum.decompose (projGrading R N) a).support, termFn m := by
            apply HomogeneousLocalization.val_injective
            erw [HomogeneousLocalization.Away.val_mk]
            change Localization.mk _ _ = awayValRingHom (MvPolynomial.X k) (∑ m ∈ _, termFn m)
            rw [map_sum, ← hstep, hproj]
          simp only [smul_eq_mul] at hge ⊢
          rw [hmk_eq]
          refine sum_mem fun m _ => ?_
          dsimp only [termFn]
          split_ifs with hme
          · exact Ideal.mul_mem_left _ _ (hx (e - m) _)
          · exact zero_mem _
      have hf' : f ∈ projGrading R N d := by simpa using hf
      have hfd : GradedAlgebra.proj (projGrading R N) d f = f := by
        change (DirectSum.decompose (projGrading R N) f d).1 = f
        rw [DirectSum.decompose_of_mem_same _ hf']
      have hres := hmem f hfI d (by rw [hfd]; exact hf)
      have heq_mk : HomogeneousLocalization.Away.mk (projGrading R N)
          (MvPolynomial.isHomogeneous_X R k) d
          (GradedAlgebra.proj (projGrading R N) d f) (by rw [hfd]; exact hf) =
        HomogeneousLocalization.Away.mk (projGrading R N)
          (MvPolynomial.isHomogeneous_X R k) d f hf := by
        apply HomogeneousLocalization.val_injective
        erw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
        rw [hfd]
      rwa [heq_mk] at hres
    · intro z hz
      obtain ⟨d, f, hf, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (projGrading R N)
        (MvPolynomial.isHomogeneous_X R k) z
      have hfor_l : ∀ l : Fin (N + 1), ∃ e : ℕ,
          ∀ hfe : MvPolynomial.X k ^ e * f ∈ projGrading R N ((e + d) • 1),
          HomogeneousLocalization.Away.mk (projGrading R N)
            (MvPolynomial.isHomogeneous_X R l) (e + d) (MvPolynomial.X k ^ e * f) hfe ∈ Jk l := by
        intro l
        let x : MvPolynomial (Fin (N + 1)) R := MvPolynomial.X k * MvPolynomial.X l
        let Ukl : P.Opens := Proj.basicOpen (projGrading R N) x
        have hle_k : Ukl ≤ (stdOpen R N k).1 :=
          Proj.basicOpen_mono _ _ _ ⟨MvPolynomial.X l, rfl⟩
        have hle_l : Ukl ≤ (stdOpen R N l).1 :=
          Proj.basicOpen_mono _ _ _ ⟨MvPolynomial.X k, mul_comm _ _⟩
        have hx_deg : x ∈ projGrading R N (1 + 1) :=
          SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X R k)
            (MvPolynomial.isHomogeneous_X R l)
        have hUkl_aff : IsAffineOpen Ukl :=
          Proj.isAffineOpen_basicOpen (projGrading R N) x hx_deg (by omega)
        have hmap_k := 𝒦.map_ideal (U := ⟨Ukl, hUkl_aff⟩) (V := stdOpen R N k) hle_k
        have hmap_l := 𝒦.map_ideal (U := ⟨Ukl, hUkl_aff⟩) (V := stdOpen R N l) hle_l
        let awK := HomogeneousLocalization.awayMap (projGrading R N)
          (f := MvPolynomial.X k) (MvPolynomial.isHomogeneous_X R l) (x := x) rfl
        let awL := HomogeneousLocalization.awayMap (projGrading R N)
          (f := MvPolynomial.X l) (MvPolynomial.isHomogeneous_X R k) (x := x) (mul_comm _ _)
        let uk : HomogeneousLocalization.Away (projGrading R N) (MvPolynomial.X l) :=
          HomogeneousLocalization.Away.mk (projGrading R N)
            (MvPolynomial.isHomogeneous_X R l) 1 (MvPolynomial.X k)
            (by simpa using MvPolynomial.isHomogeneous_X R k)
        let algInst : Algebra (HomogeneousLocalization.Away (projGrading R N) (MvPolynomial.X l))
            (HomogeneousLocalization.Away (projGrading R N) x) := awL.toAlgebra
        have instLocX : @IsLocalization.Away _ _ uk _ _ algInst := by
          let : Algebra (HomogeneousLocalization.Away (projGrading R N) (MvPolynomial.X l))
              (HomogeneousLocalization.Away (projGrading R N) x) := algInst
          convert HomogeneousLocalization.Away.isLocalization_mul
            (𝒜 := projGrading R N)
            (MvPolynomial.isHomogeneous_X R l) (MvPolynomial.isHomogeneous_X R k)
            (mul_comm _ _) Nat.one_ne_zero using 1
          apply HomogeneousLocalization.val_injective
          erw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
          simp [pow_one]
        have hz_in_Ukl : (Proj.awayToSection (projGrading R N) x).hom
            (awK (HomogeneousLocalization.Away.mk (projGrading R N)
              (MvPolynomial.isHomogeneous_X R k) d f hf)) ∈ 𝒦.ideal ⟨Ukl, hUkl_aff⟩ := by
          have hcomm := Proj.awayMap_awayToSection (projGrading R N)
            (f := MvPolynomial.X k) (MvPolynomial.isHomogeneous_X R l) (x := x) rfl
          have heval : (Proj.awayToSection (projGrading R N) x).hom
              (awK (HomogeneousLocalization.Away.mk (projGrading R N)
                (MvPolynomial.isHomogeneous_X R k) d f hf)) =
              (P.presheaf.map (homOfLE hle_k).op).hom
                ((Proj.awayToSection (projGrading R N) (MvPolynomial.X k)).hom
                  (HomogeneousLocalization.Away.mk (projGrading R N)
                    (MvPolynomial.isHomogeneous_X R k) d f hf)) :=
            congr_arg (fun φ => φ.hom
              (HomogeneousLocalization.Away.mk (projGrading R N)
                (MvPolynomial.isHomogeneous_X R k) d f hf)) hcomm
          rw [heval, ← hmap_k]
          exact Ideal.mem_map_of_mem _ hz
        have hz_in_mapL : awK (HomogeneousLocalization.Away.mk (projGrading R N)
            (MvPolynomial.isHomogeneous_X R k) d f hf) ∈ (Jk l).map awL := by
          let isoX := Proj.basicOpenIsoAway (projGrading R N) x hx_deg (by omega)
          let isoL := Proj.basicOpenIsoAway (projGrading R N) (MvPolynomial.X l)
            (MvPolynomial.isHomogeneous_X R l) Nat.one_pos
          have hcommL := Proj.awayMap_awayToSection (projGrading R N)
            (f := MvPolynomial.X l) (MvPolynomial.isHomogeneous_X R k) (x := x) (mul_comm _ _)
          have hJk_map : (Jk l).map (Proj.awayToSection (projGrading R N) (MvPolynomial.X l)).hom =
              𝒦.ideal (stdOpen R N l) :=
            Ideal.map_comap_of_surjective
              (Proj.awayToSection (projGrading R N) (MvPolynomial.X l)).hom
              isoL.commRingCatIsoToRingEquiv.surjective (𝒦.ideal (stdOpen R N l))
          let toX := (Proj.awayToSection (projGrading R N) x).hom
          let toL := (Proj.awayToSection (projGrading R N) (MvPolynomial.X l)).hom
          let resL := (P.presheaf.map (homOfLE hle_l).op).hom
          have hcompL' : resL.comp toL = toX.comp awL :=
            congr_arg CommRingCat.Hom.hom hcommL.symm
          have hz1 : toX (awK (HomogeneousLocalization.Away.mk (projGrading R N)
              (MvPolynomial.isHomogeneous_X R k) d f hf)) ∈ ((Jk l).map toL).map resL := by
            have heq1 : ((Jk l).map toL).map resL = 𝒦.ideal ⟨Ukl, hUkl_aff⟩ :=
              (congr_arg (Ideal.map resL) hJk_map).trans hmap_l
            exact heq1.symm ▸ hz_in_Ukl
          have hz2 : toX (awK (HomogeneousLocalization.Away.mk (projGrading R N)
              (MvPolynomial.isHomogeneous_X R k) d f hf)) ∈ ((Jk l).map awL).map toX := by
            have heq2 : ((Jk l).map toL).map resL = ((Jk l).map awL).map toX :=
              (ideal_map_comp (Jk l) toL resL).trans
                ((congr_arg (fun φ => (Jk l).map φ) hcompL').trans
                  (ideal_map_comp (Jk l) awL toX).symm)
            exact heq2 ▸ hz1
          obtain ⟨w, hw, hw_eq⟩ := (Ideal.mem_map_iff_of_surjective toX
            isoX.commRingCatIsoToRingEquiv.surjective).mp hz2
          exact isoX.commRingCatIsoToRingEquiv.injective hw_eq ▸ hw
        rcases (@IsLocalization.mem_map_algebraMap_iff _ _ (Submonoid.powers uk) _ _
            algInst instLocX (Jk l) _).mp hz_in_mapL with ⟨⟨⟨b, hb⟩, sm⟩, hbm⟩
        dsimp only at hbm
        obtain ⟨m, hm_eq⟩ := sm.2
        have hbm' : awL (uk ^ m) * awK (HomogeneousLocalization.Away.mk (projGrading R N)
            (MvPolynomial.isHomogeneous_X R k) d f hf) = awL b := by
          have hbm0 : awK (HomogeneousLocalization.Away.mk (projGrading R N)
              (MvPolynomial.isHomogeneous_X R k) d f hf) * awL sm.1 = awL b := hbm
          dsimp only at hm_eq; rw [← hm_eq] at hbm0; rw [mul_comm]; exact hbm0
        have h2 : awL (HomogeneousLocalization.Away.mk (projGrading R N)
            (MvPolynomial.isHomogeneous_X R l) d f hf) =
            awL (uk ^ d) * awK (HomogeneousLocalization.Away.mk (projGrading R N)
              (MvPolynomial.isHomogeneous_X R k) d f hf) := by
          apply HomogeneousLocalization.val_injective
          have hXkd : (MvPolynomial.X k : MvPolynomial (Fin (N + 1)) R) ^ d ∈
              projGrading R N (d • 1) := by
            simpa using (MvPolynomial.isHomogeneous_X R k).pow d
          have hukd : uk ^ d = HomogeneousLocalization.Away.mk (projGrading R N)
              (MvPolynomial.isHomogeneous_X R l) d (MvPolynomial.X k ^ d) hXkd := by
            apply HomogeneousLocalization.val_injective
            rw [HomogeneousLocalization.val_pow]
            erw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
            rw [Localization.mk_pow]; congr 1
            exact Subtype.ext ((SubmonoidClass.coe_pow _ d).trans (by dsimp only; rw [pow_one]))
          rw [hukd, HomogeneousLocalization.val_mul]
          erw [HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_awayMap_mk,
            HomogeneousLocalization.val_awayMap_mk]
          rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          refine ⟨1, ?_⟩
          simp only [OneMemClass.coe_one, MulMemClass.coe_mul, one_mul, x]
          ring
        have hrel : awL (uk ^ m * HomogeneousLocalization.Away.mk (projGrading R N)
            (MvPolynomial.isHomogeneous_X R l) d f hf) = awL (uk ^ d * b) := by
          rw [map_mul, map_mul, h2, ← mul_assoc, mul_comm (awL (uk ^ m)) (awL (uk ^ d)),
            mul_assoc, hbm']
        obtain ⟨⟨_, K, rfl⟩, hK⟩ :=
          (@IsLocalization.eq_iff_exists _ _ (Submonoid.powers uk) _ _ algInst instLocX _ _).mp hrel
        refine ⟨K + m, fun hfe => ?_⟩
        have hmk : HomogeneousLocalization.Away.mk (projGrading R N)
            (MvPolynomial.isHomogeneous_X R l) (K + m + d)
            (MvPolynomial.X k ^ (K + m) * f) hfe =
            uk ^ K * (uk ^ m * HomogeneousLocalization.Away.mk (projGrading R N)
              (MvPolynomial.isHomogeneous_X R l) d f hf) := by
          rw [← mul_assoc, ← pow_add]
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow]
          erw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
            HomogeneousLocalization.Away.val_mk]
          rw [Localization.mk_pow, Localization.mk_mul]
          congr 1; ext; simp [pow_add]
        rw [hmk, hK, ← mul_assoc]
        exact Ideal.mul_mem_left _ _ hb
      choose e he using hfor_l
      let E : ℕ := Finset.univ.sup e
      have hfE : MvPolynomial.X k ^ E * f ∈ projGrading R N ((E + d) • 1) := by
        have h1 : ((MvPolynomial.X k : MvPolynomial (Fin (N + 1)) R) ^ E).IsHomogeneous E := by
          simpa using (MvPolynomial.isHomogeneous_X R k).pow E
        have h2 : f.IsHomogeneous d := by simpa using hf
        simpa using h1.mul h2
      have hmemI : MvPolynomial.X k ^ E * f ∈ I := by
        refine Ideal.subset_span ⟨E + d, hfE, fun l => ?_⟩
        have hle : e l ≤ E := Finset.le_sup (Finset.mem_univ l)
        have hfel : MvPolynomial.X k ^ e l * f ∈ projGrading R N ((e l + d) • 1) := by
          have h1 : ((MvPolynomial.X k : MvPolynomial (Fin (N + 1)) R) ^ e l).IsHomogeneous
              (e l) := by simpa using (MvPolynomial.isHomogeneous_X R k).pow (e l)
          have h2 : f.IsHomogeneous d := by simpa using hf
          simpa using h1.mul h2
        have hsplit : HomogeneousLocalization.Away.mk (projGrading R N)
            (MvPolynomial.isHomogeneous_X R l) (E + d) (MvPolynomial.X k ^ E * f) hfE =
          HomogeneousLocalization.Away.mk (projGrading R N)
            (MvPolynomial.isHomogeneous_X R l) (E - e l) (MvPolynomial.X k ^ (E - e l))
            (by simpa using (MvPolynomial.isHomogeneous_X R k).pow (E - e l)) *
          HomogeneousLocalization.Away.mk (projGrading R N)
            (MvPolynomial.isHomogeneous_X R l) (e l + d) (MvPolynomial.X k ^ e l * f) hfel := by
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_mul]
          erw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
            HomogeneousLocalization.Away.val_mk]
          rw [Localization.mk_mul]
          congr 1
          · rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
          · apply Subtype.ext
            simp only [Submonoid.coe_mul]
            rw [← pow_add]; congr 1; omega
        rw [hsplit]
        exact Ideal.mul_mem_left _ _ (he l hfel)
      have hsame : HomogeneousLocalization.Away.mk (projGrading R N)
          (MvPolynomial.isHomogeneous_X R k) d f hf =
        HomogeneousLocalization.Away.mk (projGrading R N)
          (MvPolynomial.isHomogeneous_X R k) (E + d) (MvPolynomial.X k ^ E * f) hfE := by
        apply HomogeneousLocalization.val_injective
        erw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, pow_add]
        ring
      rw [hsame]
      exact Ideal.subset_span ⟨E + d, MvPolynomial.X k ^ E * f, hfE, hmemI, rfl⟩
  obtain ⟨S, hSI⟩ := IsNoetherian.noetherian I
  let fs : List (MvPolynomial (Fin (N + 1)) R) :=
    S.toList.flatMap fun g =>
      (DirectSum.decompose (projGrading R N) g).support.toList.map fun d =>
        (DirectSum.decompose (projGrading R N) g d).1
  refine ⟨fs, ?_, ?_⟩
  · intro f hf
    simp only [fs, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hf
    obtain ⟨g, _, d, _, rfl⟩ := hf
    exact ⟨d, (DirectSum.decompose (projGrading R N) g d).2⟩
  · suffices hspan : Ideal.span {f | f ∈ fs} = I by rw [hspan, hI_eq]
    apply le_antisymm
    · rw [Ideal.span_le]
      have hI_hom : I.IsHomogeneous (projGrading R N) :=
        Ideal.homogeneous_span _ _ fun x hx => by
          obtain ⟨d₀, hxd₀, _⟩ := hx
          exact ⟨d₀, by simpa using hxd₀⟩
      intro f hf
      simp only [Set.mem_ofPred_eq, fs, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hf
      obtain ⟨g, hgS, d, _, rfl⟩ := hf
      exact hI_hom d (hSI ▸ Ideal.subset_span hgS)
    · rw [← hSI, Ideal.span_le]
      intro g hgS
      rw [← DirectSum.sum_support_decompose (projGrading R N) g]
      refine sum_mem fun d hd => Ideal.subset_span ?_
      simp only [Set.mem_ofPred_eq, fs, List.mem_flatMap, List.mem_map, Finset.mem_toList]
      exact ⟨g, hgS, d, hd, rfl⟩

end ProjIdealSheafTheory

section SubschemeCorollaries

/-- Dehomogenized ideal in `R[Y_0, ..., Y_{P.1 - 1}]` on chart `k` of `P`. -/
private noncomputable def dehomogPresIdeal {R : Type} [CommRing R] (P : ProjPresentation R)
    (k : Fin (P.1 + 1)) : Ideal (MvPolynomial (Fin P.1) R) :=
  Ideal.span (dehomogAlgHom R P.1 k ''
    Set.range (fun f : {g // g ∈ P.2} => evalSparsePoly P.1 f.1))

/-- Coordinate ring of the `k`-th standard affine chart of `projSubscheme P`. -/
private noncomputable abbrev chartQuot {R : Type} [CommRing R] (P : ProjPresentation R)
    (k : Fin (P.1 + 1)) : Type :=
  MvPolynomial (Fin P.1) R ⧸ dehomogPresIdeal P k

/-- Ring isomorphism `Γ(ℙ^n_R, D_+(X_k)) ⧸ I(D_+(X_k)) ≃+* chartQuot P k`. -/
private noncomputable def sectionQuotEquivChart {R : Type} [CommRing R]
    (P : ProjPresentation R) (hP : IsHomogeneousPres P) (k : Fin (P.1 + 1)) :
    (Γ(projSpace R P.1, (stdOpen R P.1 k).1) ⧸
      (projIdealSheaf R P.1 (presIdeal P)).ideal (stdOpen R P.1 k)) ≃+*
      chartQuot P k := by
  let _inst : GradedAlgebra (projGrading R P.1) := MvPolynomial.gradedAlgebra
  let isoA := (Proj.basicOpenIsoAway (projGrading R P.1) (MvPolynomial.X k)
    (MvPolynomial.isHomogeneous_X R k) Nat.one_pos).commRingCatIsoToRingEquiv
  let e : Γ(projSpace R P.1, (stdOpen R P.1 k).1) ≃+* MvPolynomial (Fin P.1) R :=
    isoA.symm.trans (awayRingEquiv R P.1 k)
  have hmap_eq : Ideal.map (e : _ →+* _) (stdSectionIdeal R P.1 (presIdeal P) k) =
      dehomogPresIdeal P k := by
    have h1 : (chartIdeal R P.1 (presIdeal P) k).map (awayRingEquiv R P.1 k).toRingHom =
        dehomogPresIdeal P k :=
      map_chartIdeal_eq_span R P.1 _ (by rintro _ ⟨⟨f, hf⟩, rfl⟩; exact (hP f hf).2) k
    rw [← h1]; ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hx
      obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ isoA.surjective).mp hy
      have hez : e (isoA z) = awayRingEquiv R P.1 k z :=
        (awayRingEquiv R P.1 k).congr_arg (isoA.symm_apply_apply z)
      rw [hez]; exact Ideal.mem_map_of_mem _ hz
    · obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
        (awayRingEquiv R P.1 k).surjective).mp hx
      have hmem : isoA z ∈ stdSectionIdeal R P.1 (presIdeal P) k := Ideal.mem_map_of_mem _ hz
      have hez : e (isoA z) = awayRingEquiv R P.1 k z :=
        (awayRingEquiv R P.1 k).congr_arg (isoA.symm_apply_apply z)
      rw [← hez]; exact Ideal.mem_map_of_mem _ hmem
  exact (Ideal.quotEquivOfEq (projIdealSheaf_stdOpen R P.1 (presIdeal P) k)).trans
    (Ideal.quotientEquiv (stdSectionIdeal R P.1 (presIdeal P) k) (dehomogPresIdeal P k) e
      hmap_eq.symm)

/-- Open immersion `Spec (chartQuot P k) ⟶ projSubscheme P`. -/
private noncomputable def chartOpenImm {R : Type} [CommRing R] (P : ProjPresentation R)
    (hP : IsHomogeneousPres P) (k : Fin (P.1 + 1)) :
    Spec (CommRingCat.of (chartQuot P k)) ⟶ projSubscheme P :=
  Spec.map (CommRingCat.ofHom (sectionQuotEquivChart P hP k).toRingHom) ≫
    (projIdealSheaf R P.1 (presIdeal P)).subschemeCover.f (stdOpen R P.1 k)

private lemma subscheme_helpers {X : Scheme} (ℐ : X.IdealSheafData) (U : X.affineOpens) :
    IsClosedImmersion ℐ.subschemeι ∧ IsOpenImmersion (ℐ.subschemeCover.f U) :=
  ⟨inferInstance, @IsOpenImmersion.comp _ _ _ (ℐ.glueData.toGlueData.ι U) ℐ.subschemeIso.inv
    (Scheme.GlueData.ι_isOpenImmersion ℐ.glueData U) inferInstance⟩

private instance chartOpenImm_isOpenImmersion {R : Type} [CommRing R] (P : ProjPresentation R)
    (hP : IsHomogeneousPres P) (k : Fin (P.1 + 1)) :
    IsOpenImmersion (chartOpenImm P hP k) := by
  have h1 : IsIso (Spec.map (CommRingCat.ofHom (sectionQuotEquivChart P hP k).toRingHom)) :=
    (inferInstance : IsIso (Spec.map (sectionQuotEquivChart P hP k).toCommRingCatIso.hom))
  have h2 : IsOpenImmersion
      ((projIdealSheaf R P.1 (presIdeal P)).subschemeCover.f (stdOpen R P.1 k)) :=
    (subscheme_helpers (projIdealSheaf R P.1 (presIdeal P)) (stdOpen R P.1 k)).2
  exact MorphismProperty.comp_mem _ _ _ (IsOpenImmersion.of_isIso _) h2

private lemma chartOpenImm_opensRange {R : Type} [CommRing R] (P : ProjPresentation R)
    (hP : IsHomogeneousPres P) (k : Fin (P.1 + 1)) :
    (chartOpenImm P hP k).opensRange =
      (projIdealSheaf R P.1 (presIdeal P)).subschemeι ⁻¹ᵁ (stdOpen R P.1 k).1 := by
  have h1 : IsIso (Spec.map (CommRingCat.ofHom (sectionQuotEquivChart P hP k).toRingHom)) :=
    (inferInstance : IsIso (Spec.map (sectionQuotEquivChart P hP k).toCommRingCatIso.hom))
  let f1 := Spec.map (CommRingCat.ofHom (sectionQuotEquivChart P hP k).toRingHom)
  let f2 := (projIdealSheaf R P.1 (presIdeal P)).subschemeCover.f (stdOpen R P.1 k)
  have h1' : IsIso f1 := h1
  have h2 : IsOpenImmersion f2 :=
    (subscheme_helpers (projIdealSheaf R P.1 (presIdeal P)) (stdOpen R P.1 k)).2
  exact (@Scheme.Hom.opensRange_comp_of_isIso _ _ _ f1 f2 h1' h2).trans
    ((projIdealSheaf R P.1 (presIdeal P)).opensRange_subschemeCover_map (stdOpen R P.1 k))

private lemma iSup_chartOpenImm_opensRange {R : Type} [CommRing R] (P : ProjPresentation R)
    (hP : IsHomogeneousPres P) :
    (⨆ k : Fin (P.1 + 1), (chartOpenImm P hP k).opensRange) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [TopologicalSpace.Opens.mem_iSup]
  have hx : (projIdealSheaf R P.1 (presIdeal P)).subschemeι x ∈
      (⨆ k : Fin (P.1 + 1), (stdOpen R P.1 k).1) :=
    (iSup_stdOpen_eq_top R P.1).symm ▸ trivial
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨k, by rw [chartOpenImm_opensRange]; exact hk⟩

private lemma chartOpenImm_comp_subschemeι {R : Type} [CommRing R] (P : ProjPresentation R)
    (hP : IsHomogeneousPres P) (k : Fin (P.1 + 1)) :
    let _inst : GradedAlgebra (projGrading R P.1) := MvPolynomial.gradedAlgebra
    chartOpenImm P hP k ≫ (projIdealSheaf R P.1 (presIdeal P)).subschemeι =
      Spec.map (CommRingCat.ofHom
        ((Ideal.Quotient.mk (dehomogPresIdeal P k)).comp (awayRingEquiv R P.1 k).toRingHom)) ≫
        Proj.awayι (projGrading R P.1) (MvPolynomial.X k)
          (MvPolynomial.isHomogeneous_X R k) Nat.one_pos := by
  let : GradedAlgebra (projGrading R P.1) := MvPolynomial.gradedAlgebra
  have hgen : ∀ {X : Scheme} (ℐ : X.IdealSheafData) (U : X.affineOpens) {R' : CommRingCat}
      (φ : CommRingCat.of (Γ(X, U.1) ⧸ ℐ.ideal U) ⟶ R'),
      Spec.map φ ≫ ℐ.subschemeCover.f U ≫ ℐ.subschemeι =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (ℐ.ideal U)) ≫ φ) ≫ U.2.fromSpec := by
    intro X ℐ U R' φ
    refine (congr_arg (Spec.map φ ≫ ·) (ℐ.subschemeCover_map_subschemeι U)).trans ?_
    rw [Scheme.IdealSheafData.glueDataObjι, Spec.map_comp, Category.assoc]
    rfl
  have hstep1 := (Category.assoc
    (Spec.map (CommRingCat.ofHom (sectionQuotEquivChart P hP k).toRingHom))
    ((projIdealSheaf R P.1 (presIdeal P)).subschemeCover.f (stdOpen R P.1 k))
    (projIdealSheaf R P.1 (presIdeal P)).subschemeι).trans
    (hgen (projIdealSheaf R P.1 (presIdeal P)) (stdOpen R P.1 k)
      (CommRingCat.ofHom (sectionQuotEquivChart P hP k).toRingHom))
  refine hstep1.trans ?_
  let isoA := Proj.basicOpenIsoAway (projGrading R P.1) (MvPolynomial.X k)
    (MvPolynomial.isHomogeneous_X R k) Nat.one_pos
  have haway : (stdOpen R P.1 k).2.fromSpec =
      Spec.map (Proj.awayToSection (projGrading R P.1) (MvPolynomial.X k)) ≫
        Proj.awayι (projGrading R P.1) (MvPolynomial.X k)
          (MvPolynomial.isHomogeneous_X R k) Nat.one_pos := by
    let U : (projSpace R P.1).Opens :=
      Proj.basicOpen (projGrading R P.1) (MvPolynomial.X k)
    have hU : IsAffineOpen U := (stdOpen R P.1 k).2
    let bIso := Proj.basicOpenIsoSpec (projGrading R P.1) (MvPolynomial.X k)
      (MvPolynomial.isHomogeneous_X R k) Nat.one_pos
    have htop : hU.isoSpec.hom ≫
        Spec.map (Proj.awayToSection (projGrading R P.1) (MvPolynomial.X k)) = bIso.hom := by
      change (U.toScheme.toSpecΓ ≫ Spec.map U.topIso.inv) ≫
          Spec.map (Proj.awayToSection (projGrading R P.1) (MvPolynomial.X k)) =
        (U.toScheme.toSpecΓ ≫ Spec.map U.topIso.inv) ≫
          Spec.map (Proj.awayToSection (projGrading R P.1) (MvPolynomial.X k))
      rfl
    have hinv : hU.isoSpec.inv =
        Spec.map (Proj.awayToSection (projGrading R P.1) (MvPolynomial.X k)) ≫ bIso.inv := by
      apply (cancel_epi hU.isoSpec.hom).mp
      rw [hU.isoSpec.hom_inv_id]
      exact ((Category.assoc _ _ _).symm.trans
        ((congr_arg (· ≫ bIso.inv) htop).trans bIso.hom_inv_id)).symm
    exact (congr_arg (· ≫ U.ι) hinv).trans (Category.assoc _ _ _)
  refine (congr_arg (_ ≫ ·) haway).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congr_arg (· ≫ _) (Spec.map_comp _ _).symm).trans ?_
  congr 1; congr 1
  ext z
  have hz : isoA.inv.hom ((Proj.awayToSection (projGrading R P.1) (MvPolynomial.X k)).hom z) = z :=
    congr_arg (fun φ => φ.hom z) isoA.hom_inv_id
  change Ideal.Quotient.mk (dehomogPresIdeal P k)
      ((awayRingEquiv R P.1 k)
        (isoA.inv.hom ((Proj.awayToSection (projGrading R P.1) (MvPolynomial.X k)).hom z))) =
    Ideal.Quotient.mk (dehomogPresIdeal P k) ((awayRingEquiv R P.1 k) z)
  rw [hz]

private lemma chartOpenImm_toSpec {R : Type} [CommRing R] (P : ProjPresentation R)
    (hP : IsHomogeneousPres P) (k : Fin (P.1 + 1)) :
    chartOpenImm P hP k ≫ projSubschemeToSpec P =
      Spec.map (CommRingCat.ofHom (algebraMap R (chartQuot P k))) := by
  let : GradedAlgebra (projGrading R P.1) := MvPolynomial.gradedAlgebra
  have hc : chartOpenImm P hP k ≫ (projIdealSheaf R P.1 (presIdeal P)).subschemeι = _ :=
    chartOpenImm_comp_subschemeι P hP k
  calc chartOpenImm P hP k ≫ projSubschemeToSpec P
      = (chartOpenImm P hP k ≫ (projIdealSheaf R P.1 (presIdeal P)).subschemeι) ≫
          projSpaceToSpec R P.1 := (Category.assoc _ _ _).symm
    _ = _ := by
        refine (congr_arg (· ≫ projSpaceToSpec R P.1) hc).trans ?_
        refine (Category.assoc _ _ (projSpaceToSpec R P.1)).trans ?_
        have htz : Proj.awayι (projGrading R P.1) (MvPolynomial.X k)
            (MvPolynomial.isHomogeneous_X R k) Nat.one_pos ≫ projSpaceToSpec R P.1 =
            Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom
              (projGrading R P.1) (Submonoid.powers (MvPolynomial.X k)))) ≫
              Spec.map (CommRingCat.ofHom (toDegreeZero R P.1)) := by
          exact Proj.awayι_toSpecZero_assoc (projGrading R P.1) (MvPolynomial.X k)
            (MvPolynomial.isHomogeneous_X R k) Nat.one_pos _
        refine (congr_arg (_ ≫ ·) htz).trans ?_
        rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
        congr 1; ext r
        exact congr_arg (Ideal.Quotient.mk (dehomogPresIdeal P k))
          (awayRingEquiv_fromZero R P.1 k r)

/-- Corollary 3a: `projSubschemeToSpec P` is smooth iff every standard chart algebra
`chartQuot P k` is smooth over `R`. -/
private lemma smooth_projSubschemeToSpec_iff {R : Type} [CommRing R] (P : ProjPresentation R)
    (hP : IsHomogeneousPres P) :
    Smooth (projSubschemeToSpec P) ↔
      ∀ k : Fin (P.1 + 1), Algebra.Smooth R (chartQuot P k) := by
  refine ⟨fun h k => ?_, fun h => ?_⟩
  · have hcomp : Smooth (chartOpenImm P hP k ≫ projSubschemeToSpec P) :=
      MorphismProperty.comp_mem _ _ _ inferInstance h
    rw [chartOpenImm_toSpec, HasRingHomProperty.Spec_iff (P := @Smooth)] at hcomp
    exact RingHom.smooth_algebraMap.mp hcomp
  · let 𝒰 : (projSubscheme P).OpenCover :=
      Scheme.Cover.mkOfCovers (Fin (P.1 + 1))
        (fun k => Spec (CommRingCat.of (chartQuot P k)))
        (fun k => chartOpenImm P hP k)
        (fun x => by
          have hx : x ∈ (⨆ k : Fin (P.1 + 1), (chartOpenImm P hP k).opensRange) :=
            (iSup_chartOpenImm_opensRange P hP).symm ▸ trivial
          obtain ⟨k, y, hy⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
          exact ⟨k, y, hy⟩)
    have hsm_k : ∀ k : Fin (P.1 + 1), Smooth (chartOpenImm P hP k ≫ projSubschemeToSpec P) :=
      fun k => by
        rw [chartOpenImm_toSpec P hP k]
        exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
          (RingHom.smooth_algebraMap.mpr (h k))
    have haff : ∀ i : 𝒰.I₀, IsAffine (𝒰.X i) := fun (k : Fin (P.1 + 1)) =>
      (inferInstance : IsAffine (Spec (CommRingCat.of (chartQuot P k))))
    exact (HasRingHomProperty.iff_of_source_openCover (P := @Smooth) 𝒰).mpr
      fun (k : Fin (P.1 + 1)) => by
        have hk : Smooth (𝒰.f k ≫ projSubschemeToSpec P) := hsm_k k
        have haffS : IsAffine (𝒰.X k) := haff k
        exact (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp hk

/-- Corollary 3b: `projSubschemeToSpec P` is projective over `Spec R`. -/
private lemma isProjectiveOverSpec_projSubschemeToSpec {R : Type} [CommRing R]
    (P : ProjPresentation R) :
    IsProjectiveOverSpec R (projSubschemeToSpec P) :=
  ⟨P.1, (projIdealSheaf R P.1 (presIdeal P)).subschemeι,
    (subscheme_helpers (projIdealSheaf R P.1 (presIdeal P)) (stdOpen R P.1 0)).1, rfl⟩

/-- Convert an `MvPolynomial (Fin (N + 1)) ℤ` to a `SparsePoly ℤ` with exact evaluation and
all exponent lists of length `N + 1`. -/
private noncomputable def mvPolyToSparse {R : Type} [CommSemiring R] (N : ℕ)
    (f : MvPolynomial (Fin (N + 1)) R) : SparsePoly R :=
  f.support.toList.map fun s =>
    ((List.range (N + 1)).map fun i => if h : i < N + 1 then s ⟨i, h⟩ else 0,
     MvPolynomial.coeff s f)

private lemma mvPolyToSparse_length {R : Type} [CommSemiring R] (N : ℕ)
    (f : MvPolynomial (Fin (N + 1)) R) :
    ∀ t ∈ mvPolyToSparse N f, t.1.length = N + 1 := by
  intro t ht
  simp only [mvPolyToSparse, List.mem_map] at ht
  obtain ⟨s, _, rfl⟩ := ht
  simp

private lemma evalSparsePoly_mvPolyToSparse {R : Type} [CommSemiring R] (N : ℕ)
    (f : MvPolynomial (Fin (N + 1)) R) :
    evalSparsePoly N (mvPolyToSparse N f) = f := by
  unfold evalSparsePoly mvPolyToSparse
  rw [List.map_map]
  have hl : f.support.toList.map ((fun t : List ℕ × R =>
      MvPolynomial.C t.2 * ∏ i : Fin (N + 1), MvPolynomial.X i ^ t.1.getD i.1 0) ∘
      fun s : Fin (N + 1) →₀ ℕ =>
        ((List.range (N + 1)).map fun i => if h : i < N + 1 then s ⟨i, h⟩ else 0,
         MvPolynomial.coeff s f)) =
      f.support.toList.map (fun s => MvPolynomial.monomial s (MvPolynomial.coeff s f)) := by
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => by
      have hi : ((List.range (N + 1)).map fun j =>
          if hj : j < N + 1 then s ⟨j, hj⟩ else 0).getD i.1 0 = s i := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range i.2, Option.map_some, Option.getD_some, dif_pos i.2]
      rw [hi]
  rw [hl, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  exact f.as_sum.symm

private lemma evalSparsePoly_map {R S : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (n : ℕ) (f : SparsePoly R) :
    evalSparsePoly n (f.map fun t => (t.1, φ t.2)) =
      MvPolynomial.map φ (evalSparsePoly n f) := by
  induction f with
  | nil => simp [evalSparsePoly]
  | cons t ts ih =>
    simp only [evalSparsePoly, List.map_cons, List.sum_cons, map_add, map_mul, map_prod,
      map_pow, MvPolynomial.map_C, MvPolynomial.map_X] at ih ⊢
    rw [ih]

/-- Clear prime-to-`p` denominators of a homogeneous polynomial over `ℤ_{(p)}` to obtain a
homogeneous polynomial over `ℤ` that differs by a unit of `ℤ_{(p)}`. -/
private lemma clear_zloc_denom (p : ℕ) [Fact p.Prime] {N d : ℕ}
    {f : MvPolynomial (Fin (N + 1)) (ZLoc p)} (hf : f.IsHomogeneous d) :
    ∃ (u : (ZLoc p)ˣ) (g : MvPolynomial (Fin (N + 1)) ℤ),
      g.IsHomogeneous d ∧ MvPolynomial.map (algebraMap ℤ (ZLoc p)) g = u.1 • f := by
  classical
  have hden : ∀ s : Fin (N + 1) →₀ ℕ,
      ∃ (a : ℤ) (b : (Ideal.span {(p : ℤ)}).primeCompl),
        IsLocalization.mk' (ZLoc p) a b = MvPolynomial.coeff s f :=
    fun s => IsLocalization.exists_mk'_eq _ (MvPolynomial.coeff s f)
  choose a b hab using hden
  let B : (Ideal.span {(p : ℤ)}).primeCompl := ∏ s ∈ f.support, b s
  have hB_unit : IsUnit (algebraMap ℤ (ZLoc p) B.1) := IsLocalization.map_units (ZLoc p) B
  obtain ⟨u, hu⟩ := hB_unit
  let g : MvPolynomial (Fin (N + 1)) ℤ :=
    ∑ s ∈ f.support,
      MvPolynomial.monomial s (a s * (∏ t ∈ f.support.erase s, (b t).1))
  refine ⟨u, g, ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ d fun s hs => ?_
    by_cases hc : a s * (∏ t ∈ f.support.erase s, (b t).1) = 0
    · rw [hc, MvPolynomial.monomial_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
    · intro t ht
      rw [MvPolynomial.coeff_monomial] at ht
      split_ifs at ht with hts
      · subst hts; exact hf (MvPolynomial.mem_support_iff.mp hs)
      · exact (ht rfl).elim
  · rw [show (u : ZLoc p) = algebraMap ℤ (ZLoc p) B.1 from hu]
    conv_rhs => rw [f.as_sum]
    simp only [g, map_sum, MvPolynomial.map_monomial, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial]
    congr 1
    have hB_eq : B.1 = (b s).1 * ∏ t ∈ f.support.erase s, (b t).1 := by
      have hc : B.1 = ∏ t ∈ f.support, (b t).1 :=
        map_prod (Ideal.span {(p : ℤ)}).primeCompl.subtype b f.support
      rw [hc, ← Finset.mul_prod_erase f.support (fun t => (b t).1) hs]
    have hsp : algebraMap ℤ (ZLoc p) (a s) =
        MvPolynomial.coeff s f * algebraMap ℤ (ZLoc p) (b s).1 := by
      rw [← hab s, mul_comm, IsLocalization.mk'_spec']
    rw [map_mul, hsp, hB_eq, map_mul]
    ring

/-- Corollary 3c: Every projective morphism `f : calX ⟶ Spec ℤ_{(p)}` is isomorphic over
`Spec ℤ_{(p)}` to `projSubschemeToSpec (mapPresentation (algebraMap ℤ (ZLoc p)) M)` for some
homogeneous integer presentation `M : ProjPresentation ℤ`. -/
private lemma exists_int_pres_of_projective (p : ℕ) [Fact p.Prime] {calX : Scheme}
    (f : calX ⟶ Spec (CommRingCat.of (ZLoc p)))
    (hproj : IsProjectiveOverSpec (ZLoc p) f) :
    ∃ (M : ProjPresentation ℤ),
      IsHomogeneousPres M ∧
      ∃ e : calX ≅ projSubscheme (mapPresentation (algebraMap ℤ (ZLoc p)) M),
        e.hom ≫ projSubschemeToSpec (mapPresentation (algebraMap ℤ (ZLoc p)) M) = f := by
  obtain ⟨N, ι, hι, hιf⟩ := hproj
  obtain ⟨fsR, hfsR_hom, hfsR_eq⟩ := exists_homog_gens_of_idealSheaf (ZLoc p) N ι.ker
  have hlift : ∀ g ∈ fsR, ∃ (d : ℕ) (u : (ZLoc p)ˣ) (gZ : MvPolynomial (Fin (N + 1)) ℤ),
      gZ.IsHomogeneous d ∧ MvPolynomial.map (algebraMap ℤ (ZLoc p)) gZ = u.1 • g := by
    intro g hg
    obtain ⟨d, hd⟩ := hfsR_hom g hg
    obtain ⟨u, gZ, hgZ, heq⟩ := clear_zloc_denom p hd
    exact ⟨d, u, gZ, hgZ, heq⟩
  choose d u gZ hgZ heq using hlift
  let M : ProjPresentation ℤ := (N, fsR.attach.map fun x => mvPolyToSparse N (gZ x.1 x.2))
  have hM : IsHomogeneousPres M := by
    intro sp hsp
    simp only [M, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hsp
    obtain ⟨g, hg, rfl⟩ := hsp
    refine ⟨mvPolyToSparse_length N _, d g hg, ?_⟩
    rw [evalSparsePoly_mvPolyToSparse]
    exact hgZ g hg
  let MR : ProjPresentation (ZLoc p) := mapPresentation (algebraMap ℤ (ZLoc p)) M
  have hspan_eq : (presIdeal MR : Ideal (MvPolynomial (Fin (N + 1)) (ZLoc p))) =
      Ideal.span {g | g ∈ fsR} := by
    change Ideal.span (Set.range fun f : {q // q ∈ MR.2} => evalSparsePoly N f.1) = _
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨⟨sp, hsp⟩, rfl⟩
      simp only [MR, mapPresentation, M, List.mem_map, List.mem_attach, true_and,
        Subtype.exists] at hsp
      obtain ⟨_, ⟨g, hg, rfl⟩, rfl⟩ := hsp
      have hev : evalSparsePoly N
          ((mvPolyToSparse N (gZ g hg)).map fun t => (t.1, algebraMap ℤ (ZLoc p) t.2)) =
          MvPolynomial.C (u g hg : ZLoc p) * g := by
        rw [evalSparsePoly_map (algebraMap ℤ (ZLoc p)), evalSparsePoly_mvPolyToSparse, heq g hg,
          Algebra.smul_def]; rfl
      dsimp only
      rw [hev]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span hg)
    · rw [Ideal.span_le]
      intro g hg
      have hmem : MvPolynomial.map (algebraMap ℤ (ZLoc p)) (gZ g hg) ∈
          Ideal.span (Set.range fun f : {q // q ∈ MR.2} => evalSparsePoly MR.1 f.1) := by
        let spR : SparsePoly (ZLoc p) :=
          (mvPolyToSparse N (gZ g hg)).map fun t => (t.1, algebraMap ℤ (ZLoc p) t.2)
        have hspR : spR ∈ MR.2 := by
          simp only [MR, mapPresentation, M, List.mem_map, List.mem_attach, true_and,
            Subtype.exists]
          exact ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        have hev : evalSparsePoly MR.1 spR =
            MvPolynomial.map (algebraMap ℤ (ZLoc p)) (gZ g hg) := by
          change evalSparsePoly N _ = _
          rw [evalSparsePoly_map (algebraMap ℤ (ZLoc p)), evalSparsePoly_mvPolyToSparse]
        rw [← hev]
        exact Ideal.subset_span ⟨⟨spR, hspR⟩, rfl⟩
      rw [heq g hg] at hmem
      have hinv := Ideal.mul_mem_left _ (MvPolynomial.C (↑(u g hg)⁻¹ : ZLoc p)) hmem
      have hcan : MvPolynomial.C (↑(u g hg)⁻¹ : ZLoc p) * ((u g hg : ZLoc p) • g) = g := by
        have hsm : (u g hg : ZLoc p) • g = MvPolynomial.C (u g hg : ZLoc p) * g := by
          rw [Algebra.smul_def]; rfl
        rw [hsm, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      exact hcan ▸ hinv
  let ℐMR : (projSpace (ZLoc p) N).IdealSheafData := projIdealSheaf (ZLoc p) N (presIdeal MR)
  have hci_MR : IsClosedImmersion ℐMR.subschemeι :=
    (subscheme_helpers ℐMR (stdOpen (ZLoc p) N 0)).1
  have hker_eq : ℐMR.subschemeι.ker = ι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    dsimp only [ℐMR]
    rw [hspan_eq, hfsR_eq]
  let liftHom : calX ⟶ ℐMR.subscheme :=
    IsClosedImmersion.lift ℐMR.subschemeι ι (le_of_eq hker_eq)
  have hlift_fac : liftHom ≫ ℐMR.subschemeι = ι :=
    IsClosedImmersion.lift_fac ℐMR.subschemeι ι (le_of_eq hker_eq)
  let invHom : ℐMR.subscheme ⟶ calX :=
    IsClosedImmersion.lift ι ℐMR.subschemeι (le_of_eq hker_eq.symm)
  have hinv_fac : invHom ≫ ι = ℐMR.subschemeι :=
    IsClosedImmersion.lift_fac ι ℐMR.subschemeι (le_of_eq hker_eq.symm)
  have hiso_lift : IsIso liftHom := ⟨invHom,
    (cancel_mono ι).mp (by rw [Category.assoc, hinv_fac, hlift_fac, Category.id_comp]),
    (cancel_mono ℐMR.subschemeι).mp (by
      rw [Category.assoc, hlift_fac, hinv_fac, Category.id_comp])⟩
  refine ⟨M, hM, @asIso _ _ _ _ liftHom hiso_lift, ?_⟩
  exact (Category.assoc liftHom ℐMR.subschemeι (projSpaceToSpec (ZLoc p) N)).symm.trans
    (by rw [hlift_fac, hιf])

/-- `ℚ` is the localization of `ℤ_{(p)}` away from `p`. -/
private lemma isLocalization_away_p_rat (p : ℕ) [Fact p.Prime] :
    let : Algebra (ZLoc p) ℚ := (zLocToRat p).toAlgebra
    IsLocalization.Away (algebraMap ℤ (ZLoc p) (p : ℤ)) ℚ := by
  let : Algebra (ZLoc p) ℚ := (zLocToRat p).toAlgebra
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have halg : ∀ z : ℤ, algebraMap (ZLoc p) ℚ (algebraMap ℤ (ZLoc p) z) = (z : ℚ) := by
    intro z
    change zLocToRat p (algebraMap ℤ (ZLoc p) z) = (z : ℚ)
    simp [zLocToRat]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, rfl⟩
    rw [map_pow, halg]
    exact (IsUnit.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).pow m
  · intro q
    -- Factor `q.den = p^m * d` with `¬ p ∣ d`
    have hd_ne : q.den ≠ 0 := q.den_nz
    let m : ℕ := q.den.factorization p
    let d : ℕ := q.den / p ^ m
    have hdiv : p ^ m ∣ q.den := Nat.ordProj_dvd q.den p
    have hd_eq : p ^ m * d = q.den := Nat.mul_div_cancel' hdiv
    have hnot_dvd : ¬ p ∣ d := Nat.not_dvd_ordCompl (Fact.out : p.Prime) hd_ne
    have hd_not_mem : (d : ℤ) ∉ Ideal.span {(p : ℤ)} := by
      rw [Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
      exact hnot_dvd
    let dSub : (Ideal.span {(p : ℤ)}).primeCompl := ⟨(d : ℤ), hd_not_mem⟩
    let x : ZLoc p := IsLocalization.mk' (ZLoc p) q.num dSub
    refine ⟨(x, ⟨algebraMap ℤ (ZLoc p) (p : ℤ) ^ m, ⟨m, rfl⟩⟩), ?_⟩
    have hx_mul : algebraMap ℤ (ZLoc p) (d : ℤ) * x = algebraMap ℤ (ZLoc p) q.num :=
      IsLocalization.mk'_spec' (ZLoc p) q.num dSub
    have hd_q_ne : (d : ℚ) ≠ 0 := by
      have : d ≠ 0 := fun h => by rw [h, mul_zero] at hd_eq; exact hd_ne hd_eq.symm
      exact Nat.cast_ne_zero.mpr this
    apply mul_left_cancel₀ hd_q_ne
    have hlhs : (d : ℚ) * algebraMap (ZLoc p) ℚ x = (q.num : ℚ) := by
      have hd_alg : algebraMap (ZLoc p) ℚ (algebraMap ℤ (ZLoc p) (d : ℤ)) = (d : ℚ) := halg (d : ℤ)
      rw [← hd_alg, ← map_mul, show algebraMap ℤ (ZLoc p) (d : ℤ) * x = _ from hx_mul, halg]
    rw [hlhs, ← mul_assoc, map_pow, halg, mul_comm (d : ℚ)]
    have hpm : (d : ℚ) * ((p : ℤ) : ℚ) ^ m = (q.den : ℚ) := by
      rw [mul_comm]; exact_mod_cast hd_eq
    rw [mul_assoc, hpm, Rat.mul_den_eq_num]
  · intro x y hxy
    refine ⟨⟨1, ⟨0, pow_zero _⟩⟩, ?_⟩
    simp only [one_mul]
    obtain ⟨a₁, b₁, rfl⟩ := IsLocalization.exists_mk'_eq (Ideal.span {(p : ℤ)}).primeCompl x
    obtain ⟨a₂, b₂, rfl⟩ := IsLocalization.exists_mk'_eq (Ideal.span {(p : ℤ)}).primeCompl y
    have h1 : (b₁.1 : ℚ) * algebraMap (ZLoc p) ℚ (IsLocalization.mk' (ZLoc p) a₁ b₁) = a₁ := by
      rw [← halg b₁.1, ← map_mul, IsLocalization.mk'_spec', halg]
    have h2 : (b₂.1 : ℚ) * algebraMap (ZLoc p) ℚ (IsLocalization.mk' (ZLoc p) a₂ b₂) = a₂ := by
      rw [← halg b₂.1, ← map_mul, IsLocalization.mk'_spec', halg]
    have hq : (a₁ : ℚ) * (b₂.1 : ℚ) = (a₂ : ℚ) * (b₁.1 : ℚ) := by
      rw [← h1, ← h2, hxy]; ring
    have hz : a₁ * b₂.1 = a₂ * b₁.1 := by exact_mod_cast hq
    rw [IsLocalization.mk'_eq_iff_eq]
    have hz' : b₂.1 * a₁ = b₁.1 * a₂ := by linarith
    simpa only [map_mul] using congr_arg (algebraMap ℤ (ZLoc p)) hz'

/-- For any `ℤ_{(p)}`-algebra `A` and localization `B` of `A` away from `p`, the square
`Spec B ⟶ Spec A` over `Spec ℚ ⟶ Spec ℤ_{(p)}` is a pullback square. -/
private lemma isPullback_spec_of_away_p (p : ℕ) [Fact p.Prime]
    {A B : Type} [CommRing A] [CommRing B] [Algebra (ZLoc p) A] [Algebra A B]
    (hB : IsLocalization.Away (algebraMap (ZLoc p) A (algebraMap ℤ (ZLoc p) (p : ℤ))) B)
    (φQ : ℚ →+* B)
    (hcomp : φQ.comp (zLocToRat p) = (algebraMap A B).comp (algebraMap (ZLoc p) A)) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (Spec.map (CommRingCat.ofHom φQ))
      (Spec.map (CommRingCat.ofHom (algebraMap (ZLoc p) A)))
      (specRatToZLoc p) := by
  let : Algebra (ZLoc p) ℚ := (zLocToRat p).toAlgebra
  have hQ : IsLocalization.Away (algebraMap ℤ (ZLoc p) (p : ℤ)) ℚ := isLocalization_away_p_rat p
  let pR : ZLoc p := algebraMap ℤ (ZLoc p) (p : ℤ)
  have hcomm : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (ZLoc p) A)) =
      Spec.map (CommRingCat.ofHom φQ) ≫ specRatToZLoc p := by
    unfold specRatToZLoc
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      hcomp]
  have hnat : ∀ (T : Scheme) {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
      (u : T ⟶ Spec (CommRingCat.of R₁)) (ψ : R₂ →+* R₁),
      ((ΓSpec.adjunction.homEquiv T (Opposite.op (CommRingCat.of R₂))).symm
        (u ≫ Spec.map (CommRingCat.ofHom ψ))).unop.hom =
      (((ΓSpec.adjunction.homEquiv T (Opposite.op (CommRingCat.of R₁))).symm u).unop.hom).comp
        ψ := fun T _ _ _ _ u ψ =>
    congr_arg (fun z => z.unop.hom)
      (Adjunction.homEquiv_naturality_right_symm ΓSpec.adjunction u (CommRingCat.ofHom ψ).op)
  have hext_spec : ∀ (T : Scheme) {R₁ : Type} [CommRing R₁]
      (u v : T ⟶ Spec (CommRingCat.of R₁)),
      ((ΓSpec.adjunction.homEquiv T (Opposite.op (CommRingCat.of R₁))).symm u).unop.hom =
      ((ΓSpec.adjunction.homEquiv T (Opposite.op (CommRingCat.of R₁))).symm v).unop.hom →
      u = v := fun T {R₁} _ u v h =>
    (ΓSpec.adjunction.homEquiv T (Opposite.op (CommRingCat.of R₁))).symm.injective
      (Quiver.Hom.unop_inj (CommRingCat.hom_ext h))
  let xA : A := algebraMap (ZLoc p) A pR
  have _ : IsLocalization.Away xA B := hB
  have hex_lift : ∀ s : PullbackCone (Spec.map (CommRingCat.ofHom (algebraMap (ZLoc p) A)))
      (specRatToZLoc p), ∃ gB : B →+* Γ(s.pt, ⊤), ∀ a : A,
      gB (algebraMap A B a) =
        ((ΓSpec.adjunction.homEquiv s.pt
          (Opposite.op (CommRingCat.of A))).symm s.fst).unop.hom a := by
    intro s
    have h1 := congr_arg
      (fun k => ((ΓSpec.adjunction.homEquiv s.pt
        (Opposite.op (CommRingCat.of (ZLoc p)))).symm k).unop.hom) s.condition
    unfold specRatToZLoc at h1
    rw [hnat, hnat] at h1
    have hp_unit : IsUnit
        (((ΓSpec.adjunction.homEquiv s.pt (Opposite.op (CommRingCat.of A))).symm s.fst).unop.hom
          xA) := by
      have heq := RingHom.congr_fun h1 pR
      simp only [RingHom.coe_comp, Function.comp_apply] at heq
      rw [heq]
      exact (@IsLocalization.map_units (ZLoc p) _ (Submonoid.powers pR) ℚ _
        (zLocToRat p).toAlgebra hQ ⟨pR, ⟨1, pow_one pR⟩⟩).map _
    exact ⟨IsLocalization.Away.lift xA hp_unit, IsLocalization.Away.lift_eq (S := B) xA hp_unit⟩
  choose gBFn hgBFn using hex_lift
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm
    (fun s => ΓSpec.adjunction.homEquiv s.pt (Opposite.op (CommRingCat.of B))
      (Opposite.op (CommRingCat.ofHom (gBFn s))))
    (fun s => ?_) (fun s => ?_) (fun s m hm1 _ => ?_)⟩⟩
  · apply hext_spec; rw [hnat]; ext a
    simp only [Equiv.symm_apply_apply, RingHom.coe_comp, Function.comp_apply]
    exact hgBFn s a
  · apply hext_spec
    change ((ΓSpec.adjunction.homEquiv s.pt (Opposite.op (CommRingCat.of ℚ))).symm
      (_ ≫ Spec.map (CommRingCat.ofHom (φQ : ℚ →+* B)))).unop.hom = _
    rw [hnat]
    refine @IsLocalization.ringHom_ext (ZLoc p) _ (Submonoid.powers pR) ℚ _
      (zLocToRat p).toAlgebra hQ Γ(s.pt, ⊤) _ _ _ ?_
    have h1 := congr_arg
      (fun k => ((ΓSpec.adjunction.homEquiv s.pt
        (Opposite.op (CommRingCat.of (ZLoc p)))).symm k).unop.hom) s.condition
    unfold specRatToZLoc at h1
    rw [hnat, hnat] at h1
    ext r
    have hfr : φQ (zLocToRat p r) = algebraMap A B (algebraMap (ZLoc p) A r) :=
      RingHom.congr_fun hcomp r
    simp only [Equiv.symm_apply_apply]
    change gBFn s (φQ (zLocToRat p r)) = _
    rw [hfr, hgBFn s]
    exact RingHom.congr_fun h1 r
  · apply hext_spec
    refine @IsLocalization.ringHom_ext A _ (Submonoid.powers xA) B _ _ hB Γ(s.pt, ⊤) _ _ _ ?_
    have hm1' := congr_arg
      (fun k => ((ΓSpec.adjunction.homEquiv s.pt
        (Opposite.op (CommRingCat.of A))).symm k).unop.hom) hm1
    rw [hnat] at hm1'
    ext a
    have h1a := RingHom.congr_fun hm1' a
    dsimp only [RingHom.coe_comp, Function.comp_apply] at h1a ⊢
    simp only [Equiv.symm_apply_apply]
    exact h1a.trans (hgBFn s a).symm

private noncomputable def zLocToRatChartHom (p : ℕ) [Fact p.Prime] (M : ProjPresentation ℤ)
    (k : Fin (M.1 + 1)) :
    chartQuot (mapPresentation (algebraMap ℤ (ZLoc p)) M) k →+*
      chartQuot (mapPresentation (algebraMap ℤ ℚ) M) k :=
  Ideal.Quotient.lift (dehomogPresIdeal (mapPresentation (algebraMap ℤ (ZLoc p)) M) k)
    ((Ideal.Quotient.mk (dehomogPresIdeal (mapPresentation (algebraMap ℤ ℚ) M) k)).comp
      (MvPolynomial.map (zLocToRat p)))
    (by
      have hle : Ideal.map (MvPolynomial.map (zLocToRat p))
          (dehomogPresIdeal (mapPresentation (algebraMap ℤ (ZLoc p)) M) k :
            Ideal (MvPolynomial (Fin M.1) (ZLoc p))) ≤
          (dehomogPresIdeal (mapPresentation (algebraMap ℤ ℚ) M) k :
            Ideal (MvPolynomial (Fin M.1) ℚ)) := by
        change Ideal.map (MvPolynomial.map (zLocToRat p)) (Ideal.span _) ≤ Ideal.span _
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨_, ⟨⟨sp, hsp⟩, rfl⟩, rfl⟩, rfl⟩
        simp only [mapPresentation, List.mem_map] at hsp
        obtain ⟨spZ, hspZ, rfl⟩ := hsp
        change MvPolynomial.map (zLocToRat p)
          (dehomogAlgHom (ZLoc p) M.1 k (evalSparsePoly M.1 _)) ∈ _
        rw [← dehomogAlgHom_map, evalSparsePoly_map (algebraMap ℤ (ZLoc p)),
          MvPolynomial.map_map]
        have hcomp : (zLocToRat p).comp (algebraMap ℤ (ZLoc p)) = algebraMap ℤ ℚ := by
          ext z; simp [zLocToRat]
        rw [hcomp, ← evalSparsePoly_map (algebraMap ℤ ℚ)]
        refine Ideal.subset_span
          ⟨evalSparsePoly M.1 (spZ.map fun t => (t.1, algebraMap ℤ ℚ t.2)),
            ⟨⟨spZ.map fun t => (t.1, algebraMap ℤ ℚ t.2), ?_⟩, rfl⟩, rfl⟩
        simp only [mapPresentation, List.mem_map]
        exact ⟨spZ, hspZ, rfl⟩
      intro a ha
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.mem_map_of_mem _ ha)))

/-- `chartQuot M_Q k` is the localization of `chartQuot M_ZLoc k` away from `p`. -/
private lemma isLocalization_away_p_chartQuot (p : ℕ) [Fact p.Prime] (M : ProjPresentation ℤ)
    (k : Fin (M.1 + 1)) :
    @IsLocalization.Away _ _
      (algebraMap (ZLoc p) (chartQuot (mapPresentation (algebraMap ℤ (ZLoc p)) M) k)
        (algebraMap ℤ (ZLoc p) (p : ℤ)))
      (chartQuot (mapPresentation (algebraMap ℤ ℚ) M) k) _
      (zLocToRatChartHom p M k).toAlgebra := by
  let MR : ProjPresentation (ZLoc p) := mapPresentation (algebraMap ℤ (ZLoc p)) M
  let MQ : ProjPresentation ℚ := mapPresentation (algebraMap ℤ ℚ) M
  let φ : chartQuot MR k →+* chartQuot MQ k := zLocToRatChartHom p M k
  let : Algebra (chartQuot MR k) (chartQuot MQ k) := φ.toAlgebra
  let : Algebra (ZLoc p) ℚ := (zLocToRat p).toAlgebra
  have hQ : IsLocalization.Away (algebraMap ℤ (ZLoc p) (p : ℤ)) ℚ := isLocalization_away_p_rat p
  let pR : ZLoc p := algebraMap ℤ (ZLoc p) (p : ℤ)
  have hcompZ : (zLocToRat p).comp (algebraMap ℤ (ZLoc p)) = algebraMap ℤ ℚ := by
    ext z; simp [zLocToRat]
  have hpQ_unit : IsUnit (zLocToRat p pR) :=
    @IsLocalization.map_units _ _ (Submonoid.powers pR) ℚ _ _ hQ ⟨pR, ⟨1, pow_one _⟩⟩
  -- Helper: clear p-power denominator of any `g ∈ ℚ[Y]` to `p^m * g = map (zLocToRat p) gR`
  have hclear_poly : ∀ g : MvPolynomial (Fin M.1) ℚ,
      ∃ (m : ℕ) (gR : MvPolynomial (Fin M.1) (ZLoc p)),
        MvPolynomial.map (zLocToRat p) gR = MvPolynomial.C (zLocToRat p (pR ^ m)) * g := by
    classical
    intro g
    have hcoeff : ∀ s : Fin M.1 →₀ ℕ, ∃ (m : ℕ) (r : ZLoc p),
        zLocToRat p r = zLocToRat p (pR ^ m) * MvPolynomial.coeff s g := by
      intro s
      obtain ⟨r, ⟨_, m, rfl⟩, hr⟩ :=
        @IsLocalization.exists_mk'_eq _ _ (Submonoid.powers pR) ℚ _ _ hQ (MvPolynomial.coeff s g)
      refine ⟨m, r, ?_⟩
      rw [← hr]
      exact (@IsLocalization.mk'_spec' _ _ (Submonoid.powers pR) ℚ _ _ hQ r
        (⟨pR ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers pR)).symm
    choose mc rc hrc using hcoeff
    let mMax : ℕ := g.support.sup mc
    refine ⟨mMax, ∑ s ∈ g.support,
      MvPolynomial.monomial s (pR ^ (mMax - mc s) * rc s), ?_⟩
    conv_rhs => rw [g.as_sum]
    simp only [map_sum, MvPolynomial.map_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [MvPolynomial.C_mul_monomial]
    congr 1
    rw [map_mul, hrc s, ← mul_assoc, ← map_mul, ← pow_add,
      Nat.sub_add_cancel (Finset.le_sup hs)]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, rfl⟩
    change IsUnit (φ (algebraMap (ZLoc p) (chartQuot MR k) pR ^ m))
    rw [map_pow]
    refine IsUnit.pow _ ?_
    have hφp : φ (algebraMap (ZLoc p) (chartQuot MR k) pR) =
        Ideal.Quotient.mk (dehomogPresIdeal MQ k) (MvPolynomial.C (zLocToRat p pR)) := by
      change Ideal.Quotient.mk (dehomogPresIdeal MQ k)
        (MvPolynomial.map (zLocToRat p) (MvPolynomial.C pR)) = _
      rw [MvPolynomial.map_C]
    rw [hφp]
    exact RingHom.isUnit_map _ (RingHom.isUnit_map MvPolynomial.C hpQ_unit)
  · intro q
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨m, gR, hgR⟩ := hclear_poly g
    refine ⟨(Ideal.Quotient.mk (dehomogPresIdeal MR k) gR,
      ⟨algebraMap (ZLoc p) (chartQuot MR k) pR ^ m, ⟨m, rfl⟩⟩), ?_⟩
    have hφpm : φ (algebraMap (ZLoc p) (chartQuot MR k) pR ^ m) =
        Ideal.Quotient.mk (dehomogPresIdeal MQ k) (MvPolynomial.C (zLocToRat p (pR ^ m))) := by
      rw [← map_pow]
      change Ideal.Quotient.mk (dehomogPresIdeal MQ k)
        (MvPolynomial.map (zLocToRat p) (MvPolynomial.C (pR ^ m))) = _
      rw [MvPolynomial.map_C]
    dsimp only
    change Ideal.Quotient.mk (dehomogPresIdeal MQ k) g *
        φ (algebraMap (ZLoc p) (chartQuot MR k) pR ^ m) =
      Ideal.Quotient.mk (dehomogPresIdeal MQ k) (MvPolynomial.map (zLocToRat p) gR)
    rw [hφpm, mul_comm, ← map_mul]
    exact congr_arg (Ideal.Quotient.mk (dehomogPresIdeal MQ k)) hgR.symm
  · intro x y hxy
    let IR : Ideal (MvPolynomial (Fin M.1) (ZLoc p)) := dehomogPresIdeal MR k
    let IQ : Ideal (MvPolynomial (Fin M.1) ℚ) :=
      Ideal.span (dehomogAlgHom ℚ M.1 k ''
        Set.range fun f : {x // x ∈ MQ.2} => evalSparsePoly M.1 f.1)
    let mapRQ : MvPolynomial (Fin M.1) (ZLoc p) →+* MvPolynomial (Fin M.1) ℚ :=
      MvPolynomial.map (zLocToRat p)
    obtain ⟨gx : MvPolynomial (Fin M.1) (ZLoc p), rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨gy : MvPolynomial (Fin M.1) (ZLoc p), rfl⟩ := Ideal.Quotient.mk_surjective y
    have hdiff : mapRQ (gx - gy) ∈ IQ := by
      have hxy' : Ideal.Quotient.mk IQ (mapRQ gx) = Ideal.Quotient.mk IQ (mapRQ gy) := hxy
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      exact sub_eq_zero.mpr hxy'
    have hspan_mem : ∀ h : MvPolynomial (Fin M.1) ℚ, h ∈ IQ →
        ∃ m : ℕ, ∃ w ∈ IR, MvPolynomial.C (zLocToRat p (pR ^ m)) * h = mapRQ w := by
      intro h hh
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
      · rintro _ ⟨_, ⟨⟨spQ, hspQ⟩, rfl⟩, rfl⟩
        simp only [MQ, mapPresentation, List.mem_map] at hspQ
        obtain ⟨spZ, hspZ, rfl⟩ := hspQ
        let spR : SparsePoly (ZLoc p) := spZ.map fun t => (t.1, algebraMap ℤ (ZLoc p) t.2)
        have hspR : spR ∈ MR.2 := by
          simp only [MR, mapPresentation, List.mem_map]; exact ⟨spZ, hspZ, rfl⟩
        have hmemR : dehomogAlgHom (ZLoc p) M.1 k (evalSparsePoly M.1 spR) ∈ IR :=
          Ideal.subset_span ⟨evalSparsePoly MR.1 spR, ⟨⟨spR, hspR⟩, rfl⟩, rfl⟩
        refine ⟨0, dehomogAlgHom (ZLoc p) M.1 k (evalSparsePoly M.1 spR), hmemR, ?_⟩
        simp only [pow_zero, map_one, one_mul]
        change dehomogAlgHom ℚ M.1 k _ = MvPolynomial.map (zLocToRat p) _
        rw [← dehomogAlgHom_map, evalSparsePoly_map (algebraMap ℤ (ZLoc p)),
          MvPolynomial.map_map, hcompZ, ← evalSparsePoly_map (algebraMap ℤ ℚ)]
      · exact ⟨0, 0, zero_mem IR, by simp only [mul_zero, map_zero]⟩
      · rintro a b _ _ ⟨m₁, w₁, hw₁, he₁⟩ ⟨m₂, w₂, hw₂, he₂⟩
        refine ⟨m₁ + m₂, MvPolynomial.C (pR ^ m₂) * w₁ + MvPolynomial.C (pR ^ m₁) * w₂,
          add_mem (Ideal.mul_mem_left _ _ hw₁) (Ideal.mul_mem_left _ _ hw₂), ?_⟩
        simp only [map_add, map_mul, ← he₁, ← he₂, mapRQ, MvPolynomial.map_C, pow_add]
        ring
      · rintro a b _ ⟨m₁, w₁, hw₁, he₁⟩
        obtain ⟨m₂, aR, haR⟩ := hclear_poly a
        refine ⟨m₂ + m₁, aR * w₁, Ideal.mul_mem_left _ _ hw₁, ?_⟩
        change MvPolynomial.C (zLocToRat p (pR ^ (m₂ + m₁))) * (a * b) =
          MvPolynomial.map (zLocToRat p) (aR * w₁)
        rw [map_mul, ← he₁, haR, pow_add, map_mul, map_mul]
        ring
    obtain ⟨m, w, hw, hmw⟩ := hspan_mem _ hdiff
    have hinj : Function.Injective (zLocToRat p) :=
      @IsLocalization.injective _ _ (Submonoid.powers pR) ℚ _ _ hQ (by
        rintro _ ⟨k, rfl⟩
        exact pow_mem (mem_nonZeroDivisors_of_ne_zero (by
          intro h0
          have : (p : ℚ) = 0 := by
            have := congr_arg (zLocToRat p) h0
            simpa [pR, zLocToRat] using this
          exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) this)) k)
    have hinj_poly : Function.Injective (MvPolynomial.map (zLocToRat p) :
        MvPolynomial (Fin M.1) (ZLoc p) →+* MvPolynomial (Fin M.1) ℚ) :=
      MvPolynomial.map_injective (zLocToRat p) hinj
    have hw_eq : mapRQ (MvPolynomial.C (pR ^ m) * (gx - gy)) = mapRQ w := by
      rw [map_mul, show mapRQ (MvPolynomial.C (pR ^ m)) =
        MvPolynomial.C (zLocToRat p (pR ^ m)) from MvPolynomial.map_C _ _, hmw]
    have hsub_mem : MvPolynomial.C (pR ^ m) * (gx - gy) ∈ dehomogPresIdeal MR k :=
      (hinj_poly hw_eq).symm ▸ hw
    refine ⟨⟨algebraMap (ZLoc p) (chartQuot MR k) pR ^ m, ⟨m, rfl⟩⟩, ?_⟩
    dsimp only
    rw [← map_pow]
    exact (map_mul (Ideal.Quotient.mk IR) (MvPolynomial.C (pR ^ m)) gx).symm.trans
      ((Ideal.Quotient.eq.mpr (by rwa [← mul_sub])).trans
        (map_mul (Ideal.Quotient.mk IR) (MvPolynomial.C (pR ^ m)) gy))

/-- Base-change morphism `projSubscheme M_Q ⟶ projSubscheme M_ZLoc`. -/
private noncomputable def ratToZLocGrHom' (p : ℕ) [Fact p.Prime] (M : ProjPresentation ℤ) :
    projGrading (ZLoc p) M.1 →+*ᵍ projGrading ℚ M.1 where
  toRingHom := MvPolynomial.map (zLocToRat p)
  map_mem := fun {d} f hf =>
    show (MvPolynomial.map (zLocToRat p) f).IsHomogeneous d from
      (show f.IsHomogeneous d from hf).map (zLocToRat p)

private lemma ratToZLoc_irrelevant_le (p : ℕ) [Fact p.Prime] (M : ProjPresentation ℤ) :
    let _gR : GradedAlgebra (projGrading (ZLoc p) M.1) := MvPolynomial.gradedAlgebra
    let _gQ : GradedAlgebra (projGrading ℚ M.1) := MvPolynomial.gradedAlgebra
    HomogeneousIdeal.irrelevant (projGrading ℚ M.1) ≤
      HomogeneousIdeal.map (ratToZLocGrHom' p M)
        (HomogeneousIdeal.irrelevant (projGrading (ZLoc p) M.1)) := by
  let : GradedAlgebra (projGrading (ZLoc p) M.1) := MvPolynomial.gradedAlgebra
  let : GradedAlgebra (projGrading ℚ M.1) := MvPolynomial.gradedAlgebra
  let φ := ratToZLocGrHom' p M
  show HomogeneousIdeal.irrelevant (projGrading ℚ M.1) ≤
      HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant (projGrading (ZLoc p) M.1))
  if True then
    rw [HomogeneousIdeal.irrelevant_le]
    intro d hd f hf
    have hfd : f.IsHomogeneous d := hf
    rw [f.as_sum]
    refine sum_mem fun s hs => ?_
    have hsd : (∑ j : Fin (M.1 + 1), s j) = d := by
      rw [← weight_one_eq_sum]; exact hfd (MvPolynomial.mem_support_iff.mp hs)
    have hex : ∃ k : Fin (M.1 + 1), 0 < s k := by
      by_contra h0; push Not at h0
      have : (∑ j : Fin (M.1 + 1), s j) = 0 :=
        Finset.sum_eq_zero fun k _ => Nat.eq_zero_of_le_zero (h0 k)
      omega
    obtain ⟨k, hsk⟩ := hex
    have hxk : (MvPolynomial.X k : MvPolynomial (Fin (M.1 + 1)) ℚ) ∈
        (HomogeneousIdeal.map φ
          (HomogeneousIdeal.irrelevant (projGrading (ZLoc p) M.1))).toIdeal := by
      have : φ (MvPolynomial.X k) = MvPolynomial.X k := MvPolynomial.map_X _ k
      rw [← this]
      exact Ideal.mem_map_of_mem φ.toRingHom
        (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
          (MvPolynomial.isHomogeneous_X (ZLoc p) k))
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine Ideal.mul_mem_left _ _ ?_
    classical
    rw [← Finset.mul_prod_erase Finset.univ (fun i => MvPolynomial.X i ^ s i) (Finset.mem_univ k)]
    refine Ideal.mul_mem_right _ _ ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hsk)
    rw [hm, pow_succ]
    exact Ideal.mul_mem_left _ _ hxk
  else trivial

private noncomputable def ratToZLocProjMap (p : ℕ) [Fact p.Prime] (M : ProjPresentation ℤ) :
    projSpace ℚ M.1 ⟶ projSpace (ZLoc p) M.1 :=
  let : GradedAlgebra (projGrading (ZLoc p) M.1) := MvPolynomial.gradedAlgebra
  let : GradedAlgebra (projGrading ℚ M.1) := MvPolynomial.gradedAlgebra
  Proj.map (ratToZLocGrHom' p M) (ratToZLoc_irrelevant_le p M)

private lemma awayι_comp_ratToZLocProjMap (p : ℕ) [Fact p.Prime] (M : ProjPresentation ℤ)
    (k : Fin (M.1 + 1)) :
    let _gR : GradedAlgebra (projGrading (ZLoc p) M.1) := MvPolynomial.gradedAlgebra
    let _gQ : GradedAlgebra (projGrading ℚ M.1) := MvPolynomial.gradedAlgebra
    ∃ (ψ : HomogeneousLocalization.Away (projGrading (ZLoc p) M.1) (MvPolynomial.X k) →+*
        HomogeneousLocalization.Away (projGrading ℚ M.1) (MvPolynomial.X k)),
      (Proj.awayι (projGrading ℚ M.1) (MvPolynomial.X k)
          (MvPolynomial.isHomogeneous_X ℚ k) Nat.one_pos ≫ ratToZLocProjMap p M =
        Spec.map (CommRingCat.ofHom ψ) ≫
          Proj.awayι (projGrading (ZLoc p) M.1) (MvPolynomial.X k)
            (MvPolynomial.isHomogeneous_X (ZLoc p) k) Nat.one_pos) ∧
      (∀ (d : ℕ) (f : MvPolynomial (Fin (M.1 + 1)) (ZLoc p))
          (hf : f ∈ projGrading (ZLoc p) M.1 (d • 1)),
        ψ (HomogeneousLocalization.Away.mk (projGrading (ZLoc p) M.1)
            (MvPolynomial.isHomogeneous_X (ZLoc p) k) d f hf) =
          HomogeneousLocalization.Away.mk (projGrading ℚ M.1)
            (MvPolynomial.isHomogeneous_X ℚ k) d ((ratToZLocGrHom' p M) f)
            ((ratToZLocGrHom' p M).map_mem hf)) := by
  let : GradedAlgebra (projGrading (ZLoc p) M.1) := MvPolynomial.gradedAlgebra
  let : GradedAlgebra (projGrading ℚ M.1) := MvPolynomial.gradedAlgebra
  let φ := ratToZLocGrHom' p M
  have hXk : φ (MvPolynomial.X k) = MvPolynomial.X k := MvPolynomial.map_X (zLocToRat p) k
  have hm : Proj.awayι (projGrading ℚ M.1) (φ (MvPolynomial.X k))
        (φ.map_mem (MvPolynomial.isHomogeneous_X (ZLoc p) k)) Nat.one_pos ≫
        ratToZLocProjMap p M =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ (MvPolynomial.X k))) ≫
        Proj.awayι (projGrading (ZLoc p) M.1) (MvPolynomial.X k)
          (MvPolynomial.isHomogeneous_X (ZLoc p) k) Nat.one_pos :=
    Proj.awayι_comp_map φ (ratToZLoc_irrelevant_le p M) Nat.one_pos (MvPolynomial.X k)
      (MvPolynomial.isHomogeneous_X (ZLoc p) k)
  have hgen : ∀ (y : MvPolynomial (Fin (M.1 + 1)) ℚ) (hy : y = MvPolynomial.X k)
      (hhy : y ∈ projGrading ℚ M.1 1)
      (α : HomogeneousLocalization.Away (projGrading (ZLoc p) M.1) (MvPolynomial.X k) →+*
        HomogeneousLocalization.Away (projGrading ℚ M.1) y),
      Proj.awayι (projGrading ℚ M.1) y hhy Nat.one_pos ≫ ratToZLocProjMap p M =
        Spec.map (CommRingCat.ofHom α) ≫
          Proj.awayι (projGrading (ZLoc p) M.1) (MvPolynomial.X k)
            (MvPolynomial.isHomogeneous_X (ZLoc p) k) Nat.one_pos →
      (∀ (d : ℕ) (f : MvPolynomial (Fin (M.1 + 1)) (ZLoc p))
          (hf : f ∈ projGrading (ZLoc p) M.1 (d • 1)),
        (α (HomogeneousLocalization.Away.mk (projGrading (ZLoc p) M.1)
            (MvPolynomial.isHomogeneous_X (ZLoc p) k) d f hf)).val =
          Localization.mk (φ f) (⟨y ^ d, ⟨d, rfl⟩⟩ : Submonoid.powers y)) →
      ∃ (ψ : HomogeneousLocalization.Away (projGrading (ZLoc p) M.1) (MvPolynomial.X k) →+*
          HomogeneousLocalization.Away (projGrading ℚ M.1) (MvPolynomial.X k)),
        (Proj.awayι (projGrading ℚ M.1) (MvPolynomial.X k)
            (MvPolynomial.isHomogeneous_X ℚ k) Nat.one_pos ≫ ratToZLocProjMap p M =
          Spec.map (CommRingCat.ofHom ψ) ≫
            Proj.awayι (projGrading (ZLoc p) M.1) (MvPolynomial.X k)
              (MvPolynomial.isHomogeneous_X (ZLoc p) k) Nat.one_pos) ∧
        (∀ d f hf,
          ψ (HomogeneousLocalization.Away.mk (projGrading (ZLoc p) M.1)
              (MvPolynomial.isHomogeneous_X (ZLoc p) k) d f hf) =
            HomogeneousLocalization.Away.mk (projGrading ℚ M.1)
              (MvPolynomial.isHomogeneous_X ℚ k) d (φ f) (φ.map_mem hf)) := by
    rintro y rfl _ α hα hval
    refine ⟨α, hα, fun d f hf => ?_⟩
    apply HomogeneousLocalization.val_injective
    exact hval d f hf
  refine hgen (φ (MvPolynomial.X k)) hXk (φ.map_mem (MvPolynomial.isHomogeneous_X (ZLoc p) k))
    (HomogeneousLocalization.Away.map φ (MvPolynomial.X k)) hm fun d f hf => ?_
  erw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
  congr 1
  exact Subtype.ext (map_pow φ.toRingHom (MvPolynomial.X k) d)

private lemma ratToZLocProjMap_le (p : ℕ) [Fact p.Prime] (M : ProjPresentation ℤ) :
    projIdealSheaf (ZLoc p) M.1 (presIdeal (mapPresentation (algebraMap ℤ (ZLoc p)) M)) ≤
      (projIdealSheaf ℚ M.1 (presIdeal (mapPresentation (algebraMap ℤ ℚ) M))).map
        (ratToZLocProjMap p M) := by
  let gR : GradedAlgebra (projGrading (ZLoc p) M.1) := MvPolynomial.gradedAlgebra
  let gQ : GradedAlgebra (projGrading ℚ M.1) := MvPolynomial.gradedAlgebra
  let φ : projGrading (ZLoc p) M.1 →+*ᵍ projGrading ℚ M.1 :=
    { toRingHom := MvPolynomial.map (zLocToRat p)
      map_mem := fun {d} f hf =>
        show (MvPolynomial.map (zLocToRat p) f).IsHomogeneous d from
          (show f.IsHomogeneous d from hf).map (zLocToRat p) }
  let pmap : projSpace ℚ M.1 ⟶ projSpace (ZLoc p) M.1 := ratToZLocProjMap p M
  refine Scheme.IdealSheafData.le_of_iSup_eq_top (stdOpen (ZLoc p) M.1)
    (iSup_stdOpen_eq_top (ZLoc p) M.1) fun k => ?_
  refine (projIdealSheaf_stdOpen (ZLoc p) M.1 _ k).le.trans ?_
  intro y hy
  refine (Ideal.map_le_iff_le_comap.mpr ?_) hy
  unfold chartIdeal
  rw [Ideal.span_le]
  rintro _ ⟨d, f, hf, hfI, rfl⟩
  have hcompZ : (zLocToRat p).comp (algebraMap ℤ (ZLoc p)) = algebraMap ℤ ℚ := by
    ext z; simp [zLocToRat]
  have hfI' : f ∈ Ideal.span (Set.range
      fun g : {x // x ∈ (mapPresentation (algebraMap ℤ (ZLoc p)) M).2} =>
      (evalSparsePoly M.1 g.1 : MvPolynomial (Fin (M.1 + 1)) (ZLoc p))) := hfI
  have hfQ : φ f ∈ presIdeal (mapPresentation (algebraMap ℤ ℚ) M) := by
    refine Submodule.span_induction ?_ (by change φ 0 ∈ _; rw [map_zero]; exact zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
      (fun a b _ hb => by
        change φ (a * b) ∈ _
        rw [map_mul]; exact Ideal.mul_mem_left _ _ hb) hfI'
    rintro _ ⟨⟨spR, hspR⟩, rfl⟩
    simp only [mapPresentation, List.mem_map] at hspR
    obtain ⟨spZ, hspZ, rfl⟩ := hspR
    change MvPolynomial.map (zLocToRat p) (evalSparsePoly M.1 _) ∈ _
    rw [evalSparsePoly_map (algebraMap ℤ (ZLoc p)), MvPolynomial.map_map, hcompZ,
      ← evalSparsePoly_map (algebraMap ℤ ℚ)]
    refine Ideal.subset_span ⟨⟨spZ.map fun t => (t.1, algebraMap ℤ ℚ t.2), ?_⟩, rfl⟩
    simp only [mapPresentation, List.mem_map]
    exact ⟨spZ, hspZ, rfl⟩
  have hpre_all : ∀ j : Fin (M.1 + 1),
      pmap ⁻¹ᵁ (stdOpen (ZLoc p) M.1 j).1 = (stdOpen ℚ M.1 j).1 := fun j => by
    have h1 : pmap ⁻¹ᵁ (stdOpen (ZLoc p) M.1 j).1 =
        Proj.basicOpen (projGrading ℚ M.1) (φ (MvPolynomial.X j)) := rfl
    exact h1.trans
      (congr_arg (Proj.basicOpen (projGrading ℚ M.1)) (MvPolynomial.map_X (zLocToRat p) j))
  have hqc : QuasiCompact pmap := by
    have hcs : CompactSpace (projSpace ℚ M.1) := by
      rw [← isCompact_univ_iff]
      have huniv : (Set.univ : Set (projSpace ℚ M.1)) =
          ⋃ j : Fin (M.1 + 1), ((stdOpen ℚ M.1 j).1 : Set (projSpace ℚ M.1)) := by
        rw [← TopologicalSpace.Opens.coe_iSup, iSup_stdOpen_eq_top ℚ M.1]; rfl
      rw [huniv]
      exact isCompact_iUnion fun j => (stdOpen ℚ M.1 j).2.isCompact
    have hqs : QuasiSeparatedSpace (projSpace (ZLoc p) M.1) :=
      (inferInstance : QuasiSeparatedSpace (Proj (projGrading (ZLoc p) M.1)))
    exact @quasiCompact_of_compactSpace _ _ pmap hcs hqs
  have hpre : pmap ⁻¹ᵁ (stdOpen (ZLoc p) M.1 k).1 = (stdOpen ℚ M.1 k).1 := hpre_all k
  rw [Scheme.IdealSheafData.ideal_map]
  let zR : HomogeneousLocalization.Away (projGrading (ZLoc p) M.1) (MvPolynomial.X k) :=
    HomogeneousLocalization.Away.mk (projGrading (ZLoc p) M.1)
      (MvPolynomial.isHomogeneous_X (ZLoc p) k) d f hf
  let IQ := projIdealSheaf ℚ M.1 (presIdeal (mapPresentation (algebraMap ℤ ℚ) M))
  let Wpre : (projSpace ℚ M.1).affineOpens :=
    ⟨pmap ⁻¹ᵁ (stdOpen (ZLoc p) M.1 k).1, hpre.symm ▸ (stdOpen ℚ M.1 k).2⟩
  change (pmap.app (stdOpen (ZLoc p) M.1 k).1).hom
    ((Proj.awayToSection (projGrading (ZLoc p) M.1) (MvPolynomial.X k)).hom zR) ∈
    IQ.ideal Wpre
  have hXk : φ (MvPolynomial.X k) = MvPolynomial.X k := MvPolynomial.map_X _ k
  let Uφ : (projSpace ℚ M.1).Opens := Proj.basicOpen (projGrading ℚ M.1) (φ (MvPolynomial.X k))
  have hUφ : Uφ = (stdOpen ℚ M.1 k).1 := congr_arg (Proj.basicOpen (projGrading ℚ M.1)) hXk
  have hle_φ : Uφ ≤ Wpre.1 := le_rfl
  have happLE := congr_arg (fun ψ => ψ.hom zR)
    (Proj.awayToSection_comp_appLE (ratToZLocGrHom' p M) (ratToZLoc_irrelevant_le p M)
      (s := MvPolynomial.X k) (MvPolynomial.isHomogeneous_X (ZLoc p) k))
  change ((projSpace ℚ M.1).presheaf.map (homOfLE hle_φ).op).hom
      ((pmap.app (stdOpen (ZLoc p) M.1 k).1).hom
        ((Proj.awayToSection (projGrading (ZLoc p) M.1) (MvPolynomial.X k)).hom zR)) =
    (Proj.awayToSection (projGrading ℚ M.1) (φ (MvPolynomial.X k))).hom
      (HomogeneousLocalization.Away.map φ (MvPolynomial.X k) zR) at happLE
  have hmemUφ : (Proj.awayToSection (projGrading ℚ M.1) (φ (MvPolynomial.X k))).hom
      (HomogeneousLocalization.Away.map φ (MvPolynomial.X k) zR) ∈
      IQ.ideal ⟨Uφ, hUφ.symm ▸ (stdOpen ℚ M.1 k).2⟩ := by
    have hmap_zR : HomogeneousLocalization.Away.map φ (MvPolynomial.X k) zR =
        HomogeneousLocalization.Away.mk (projGrading ℚ M.1)
          (hXk.symm ▸ MvPolynomial.isHomogeneous_X ℚ k) d (φ f) (φ.map_mem hf) := by
      apply HomogeneousLocalization.val_injective
      erw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
        HomogeneousLocalization.Away.val_mk]
      congr 1
      exact Subtype.ext (map_pow φ.toRingHom (MvPolynomial.X k) d)
    rw [hmap_zR]
    have hmem_std : (Proj.awayToSection (projGrading ℚ M.1) (MvPolynomial.X k)).hom
        (HomogeneousLocalization.Away.mk (projGrading ℚ M.1)
          (MvPolynomial.isHomogeneous_X ℚ k) d (φ f) (φ.map_mem hf)) ∈
        IQ.ideal (stdOpen ℚ M.1 k) := by
      have hstd := projIdealSheaf_stdOpen ℚ M.1 (presIdeal (mapPresentation (algebraMap ℤ ℚ) M)) k
      change _ ∈ (projIdealSheaf ℚ M.1 (presIdeal (mapPresentation (algebraMap ℤ ℚ) M))).ideal
        (stdOpen ℚ M.1 k)
      rw [hstd]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨d, φ f, φ.map_mem hf, hfQ, rfl⟩)
    have htr : ∀ (y : MvPolynomial (Fin (M.1 + 1)) ℚ) (hy : y = MvPolynomial.X k)
        (hhy : y ∈ projGrading ℚ M.1 1),
        (Proj.awayToSection (projGrading ℚ M.1) y).hom
          (HomogeneousLocalization.Away.mk (projGrading ℚ M.1) hhy d (φ f) (φ.map_mem hf)) ∈
        IQ.ideal ⟨Proj.basicOpen (projGrading ℚ M.1) y,
          (congr_arg (Proj.basicOpen (projGrading ℚ M.1)) hy).symm ▸ (stdOpen ℚ M.1 k).2⟩ := by
      rintro y rfl _; exact hmem_std
    exact htr (φ (MvPolynomial.X k)) hXk (hXk.symm ▸ MvPolynomial.isHomogeneous_X ℚ k)
  rw [← happLE] at hmemUφ
  have hid_res : ((projSpace ℚ M.1).presheaf.map (homOfLE hle_φ).op).hom =
      RingHom.id _ := by
    exact congr_arg CommRingCat.Hom.hom
      ((projSpace ℚ M.1).presheaf.map_id (Opposite.op Wpre.1))
  rw [hid_res] at hmemUφ
  exact hmemUφ

private noncomputable def ratToZLocSubschemeHom (p : ℕ) [Fact p.Prime] (M : ProjPresentation ℤ) :
    projSubscheme (mapPresentation (algebraMap ℤ ℚ) M) ⟶
      projSubscheme (mapPresentation (algebraMap ℤ (ZLoc p)) M) :=
  Scheme.IdealSheafData.subschemeMap _ _ (ratToZLocProjMap p M) (ratToZLocProjMap_le p M)

/-- Corollary 3d: The generic fiber of `projSubscheme (mapPresentation (algebraMap ℤ (ZLoc p)) M)`
is canonically isomorphic over `Spec ℚ` to `projSubscheme (mapPresentation (algebraMap ℤ ℚ) M)`. -/
private lemma genericFiber_iso_ratPres (p : ℕ) [Fact p.Prime] (M : ProjPresentation ℤ)
    (hM : IsHomogeneousPres M) :
    ∃ e : pullback
        (projSubschemeToSpec (mapPresentation (algebraMap ℤ (ZLoc p)) M))
        (specRatToZLoc p) ≅
        projSubscheme (mapPresentation (algebraMap ℤ ℚ) M),
      e.hom ≫ projSubschemeToSpec (mapPresentation (algebraMap ℤ ℚ) M) =
        pullback.snd
          (projSubschemeToSpec (mapPresentation (algebraMap ℤ (ZLoc p)) M))
          (specRatToZLoc p) := by
  let MR : ProjPresentation (ZLoc p) := mapPresentation (algebraMap ℤ (ZLoc p)) M
  let MQ := mapPresentation (algebraMap ℤ ℚ) M
  have hhom_map : ∀ {S : Type} [CommRing S] (ψ : ℤ →+* S),
      IsHomogeneousPres (mapPresentation ψ M) := by
    intro S _ ψ sp hsp
    simp only [mapPresentation, List.mem_map] at hsp
    obtain ⟨spZ, hspZ, rfl⟩ := hsp
    obtain ⟨hlen, d, hd⟩ := hM spZ hspZ
    refine ⟨?_, d, ?_⟩
    · intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨tZ, htZ, rfl⟩ := ht
      exact hlen tZ htZ
    · change (evalSparsePoly M.1 _).IsHomogeneous d
      rw [evalSparsePoly_map ψ]
      exact hd.map ψ
  have hMR : IsHomogeneousPres MR := hhom_map (algebraMap ℤ (ZLoc p))
  have hMQ : IsHomogeneousPres MQ := hhom_map (algebraMap ℤ ℚ)
  -- Construct `e` by showing `IsPullback (ratToZLocSubschemeHom p M) (projSubschemeToSpec MQ)
  -- (projSubschemeToSpec MR) (specRatToZLoc p)` via the affine open cover `chartOpenImm MR hMR k`!
  let g := ratToZLocSubschemeHom p M
  have hg_comm : g ≫ projSubschemeToSpec MR = projSubschemeToSpec MQ ≫ specRatToZLoc p := by
    let gR : GradedAlgebra (projGrading (ZLoc p) M.1) := MvPolynomial.gradedAlgebra
    let gQ : GradedAlgebra (projGrading ℚ M.1) := MvPolynomial.gradedAlgebra
    have hsub : g ≫ (projIdealSheaf (ZLoc p) M.1 (presIdeal MR)).subschemeι =
        (projIdealSheaf ℚ M.1 (presIdeal MQ)).subschemeι ≫ ratToZLocProjMap p M :=
      Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
    suffices hpm : ratToZLocProjMap p M ≫ projSpaceToSpec (ZLoc p) M.1 =
        projSpaceToSpec ℚ M.1 ≫ specRatToZLoc p by
      exact (Category.assoc g (projIdealSheaf (ZLoc p) M.1 (presIdeal MR)).subschemeι
        (projSpaceToSpec (ZLoc p) M.1)).symm.trans
        ((congr_arg (· ≫ projSpaceToSpec (ZLoc p) M.1) hsub).trans
          ((Category.assoc _ _ _).trans
            ((congr_arg (_ ≫ ·) hpm).trans (Category.assoc _ _ _).symm)))
    -- Check compatibility with the structure maps to `Spec`
    -- on the standard open cover `Proj.awayι (X k)`!
    have haway_oi : ∀ j : Fin (M.1 + 1),
        IsOpenImmersion (Proj.awayι (projGrading ℚ M.1) (MvPolynomial.X j)
          (MvPolynomial.isHomogeneous_X ℚ j) Nat.one_pos) :=
      fun _ => IsOpenImmersion.comp _ _
    let 𝒰 : (projSpace ℚ M.1).OpenCover :=
      Scheme.Cover.mkOfCovers (Fin (M.1 + 1))
        (fun k => Spec (.of (HomogeneousLocalization.Away (projGrading ℚ M.1) (MvPolynomial.X k))))
        (fun k => Proj.awayι (projGrading ℚ M.1) (MvPolynomial.X k)
          (MvPolynomial.isHomogeneous_X ℚ k) Nat.one_pos)
        (fun x => by
          have hx : x ∈ (⨆ k : Fin (M.1 + 1), (stdOpen ℚ M.1 k).1) :=
            (iSup_stdOpen_eq_top ℚ M.1).symm ▸ trivial
          obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
          change x ∈ Proj.basicOpen (projGrading ℚ M.1) (MvPolynomial.X k) at hk
          rw [← Proj.opensRange_awayι (projGrading ℚ M.1) (MvPolynomial.X k)
            (MvPolynomial.isHomogeneous_X ℚ k) Nat.one_pos] at hk
          exact ⟨k, hk⟩)
        haway_oi
    have hcell : ∀ k : Fin (M.1 + 1),
        𝒰.f k ≫ (ratToZLocProjMap p M ≫ projSpaceToSpec (ZLoc p) M.1) =
          𝒰.f k ≫ (projSpaceToSpec ℚ M.1 ≫ specRatToZLoc p) := fun k => by
      obtain ⟨ψ, hψ_comm, hψ_mk⟩ := awayι_comp_ratToZLocProjMap p M k
      have hl : 𝒰.f k ≫ (ratToZLocProjMap p M ≫ projSpaceToSpec (ZLoc p) M.1) =
          Spec.map (CommRingCat.ofHom (ψ.comp
            ((HomogeneousLocalization.fromZeroRingHom (projGrading (ZLoc p) M.1)
              (Submonoid.powers (MvPolynomial.X k))).comp (toDegreeZero (ZLoc p) M.1)))) := by
        let : GradedAlgebra (projGrading ℚ M.1) := gQ
        let : GradedAlgebra (projGrading (ZLoc p) M.1) := gR
        have h1 : 𝒰.f k ≫ ratToZLocProjMap p M = Spec.map (CommRingCat.ofHom ψ) ≫
            Proj.awayι (projGrading (ZLoc p) M.1) (MvPolynomial.X k)
              (MvPolynomial.isHomogeneous_X (ZLoc p) k) Nat.one_pos := hψ_comm
        have h2 : Proj.awayι (projGrading (ZLoc p) M.1) (MvPolynomial.X k)
            (MvPolynomial.isHomogeneous_X (ZLoc p) k) Nat.one_pos ≫ projSpaceToSpec (ZLoc p) M.1 =
            Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom
              (projGrading (ZLoc p) M.1) (Submonoid.powers (MvPolynomial.X k)))) ≫
              Spec.map (CommRingCat.ofHom (toDegreeZero (ZLoc p) M.1)) :=
          Proj.awayι_toSpecZero_assoc (projGrading (ZLoc p) M.1) (MvPolynomial.X k)
            (MvPolynomial.isHomogeneous_X (ZLoc p) k) Nat.one_pos _
        rw [← Category.assoc, h1]
        refine (Category.assoc _ _ _).trans ((congr_arg _ h2).trans ?_)
        let fzR := HomogeneousLocalization.fromZeroRingHom (projGrading (ZLoc p) M.1)
          (Submonoid.powers (MvPolynomial.X k))
        exact (congr_arg _ (Spec.map_comp (CommRingCat.ofHom (toDegreeZero (ZLoc p) M.1))
          (CommRingCat.ofHom fzR)).symm).trans
          (Spec.map_comp (CommRingCat.ofHom (fzR.comp (toDegreeZero (ZLoc p) M.1)))
            (CommRingCat.ofHom ψ)).symm
      have hr : 𝒰.f k ≫ (projSpaceToSpec ℚ M.1 ≫ specRatToZLoc p) =
          Spec.map (CommRingCat.ofHom
            ((HomogeneousLocalization.fromZeroRingHom (projGrading ℚ M.1)
              (Submonoid.powers (MvPolynomial.X k))).comp
              ((toDegreeZero ℚ M.1).comp (zLocToRat p)))) := by
        let : GradedAlgebra (projGrading ℚ M.1) := gQ
        have h2 : 𝒰.f k ≫ projSpaceToSpec ℚ M.1 =
            Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom
              (projGrading ℚ M.1) (Submonoid.powers (MvPolynomial.X k)))) ≫
              Spec.map (CommRingCat.ofHom (toDegreeZero ℚ M.1)) :=
          Proj.awayι_toSpecZero_assoc (projGrading ℚ M.1) (MvPolynomial.X k)
            (MvPolynomial.isHomogeneous_X ℚ k) Nat.one_pos _
        rw [← Category.assoc, h2]
        refine (Category.assoc _ _ _).trans ?_
        unfold specRatToZLoc
        let fzQ := HomogeneousLocalization.fromZeroRingHom (projGrading ℚ M.1)
          (Submonoid.powers (MvPolynomial.X k))
        exact (congr_arg _ (Spec.map_comp (CommRingCat.ofHom (zLocToRat p))
          (CommRingCat.ofHom (toDegreeZero ℚ M.1))).symm).trans
          (Spec.map_comp (CommRingCat.ofHom ((toDegreeZero ℚ M.1).comp (zLocToRat p)))
            (CommRingCat.ofHom fzQ)).symm
      rw [hl, hr]; apply congr_arg Spec.map; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
      have h0 : HomogeneousLocalization.fromZeroRingHom (projGrading (ZLoc p) M.1)
          (Submonoid.powers (MvPolynomial.X k)) (toDegreeZero (ZLoc p) M.1 r) =
          HomogeneousLocalization.Away.mk (projGrading (ZLoc p) M.1)
            (MvPolynomial.isHomogeneous_X (ZLoc p) k) 0 (MvPolynomial.C r)
            (by rw [zero_smul]; exact MvPolynomial.isHomogeneous_C (Fin (M.1 + 1)) r) := by
        apply HomogeneousLocalization.val_injective
        change Localization.mk (MvPolynomial.C r) 1 =
          Localization.mk (MvPolynomial.C r)
            (⟨MvPolynomial.X k ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers (MvPolynomial.X k))
        congr 1
      change ψ (HomogeneousLocalization.fromZeroRingHom _ _ (toDegreeZero _ _ r)) = _
      rw [h0, hψ_mk]
      apply HomogeneousLocalization.val_injective
      erw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_mk]
      congr 1
      change MvPolynomial.map (zLocToRat p) (MvPolynomial.C r) = MvPolynomial.C (zLocToRat p r)
      exact MvPolynomial.map_C (zLocToRat p) r
    exact 𝒰.hom_ext _ _ hcell
  -- Check `IsPullback g (projSubschemeToSpec MQ) (projSubschemeToSpec MR) (specRatToZLoc p)`
  have hpb : IsPullback g (projSubschemeToSpec MQ) (projSubschemeToSpec MR) (specRatToZLoc p) := by
    let φk : ∀ k : Fin (M.1 + 1), chartQuot MR k →+* chartQuot MQ k := zLocToRatChartHom p M
    have hchart_g : ∀ k : Fin (M.1 + 1),
        chartOpenImm MQ hMQ k ≫ g =
          Spec.map (CommRingCat.ofHom (φk k)) ≫ chartOpenImm MR hMR k := by
      intro k
      let gR : GradedAlgebra (projGrading (ZLoc p) M.1) := MvPolynomial.gradedAlgebra
      let gQ : GradedAlgebra (projGrading ℚ M.1) := MvPolynomial.gradedAlgebra
      have hci : IsClosedImmersion (projIdealSheaf (ZLoc p) M.1 (presIdeal MR)).subschemeι :=
        (subscheme_helpers (projIdealSheaf (ZLoc p) M.1 (presIdeal MR)) (stdOpen (ZLoc p) M.1 0)).1
      apply (cancel_mono (projIdealSheaf (ZLoc p) M.1 (presIdeal MR)).subschemeι).mp
      have hsub_eq : g ≫ (projIdealSheaf (ZLoc p) M.1 (presIdeal MR)).subschemeι =
          (projIdealSheaf ℚ M.1 (presIdeal MQ)).subschemeι ≫ ratToZLocProjMap p M :=
        Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
      refine (Category.assoc _ _ _).trans ((congr_arg (_ ≫ ·) hsub_eq).trans ?_)
      refine (Category.assoc _ _ _).symm.trans
        ((congr_arg (· ≫ ratToZLocProjMap p M) (chartOpenImm_comp_subschemeι MQ hMQ k)).trans ?_)
      symm
      refine (Category.assoc _ _ _).trans
        ((congr_arg (_ ≫ ·) (chartOpenImm_comp_subschemeι MR hMR k)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans
        ((congr_arg (· ≫ _) (Spec.map_comp _ _).symm).trans ?_)
      symm
      refine (Category.assoc _ _ _).trans ?_
      obtain ⟨ψ, hψ_comm, hψ_mk⟩ := awayι_comp_ratToZLocProjMap p M k
      refine ((congr_arg (_ ≫ ·) hψ_comm).trans
        ((Category.assoc _ _ _).symm.trans
          (congr_arg (· ≫ _) (Spec.map_comp _ _).symm))).trans ?_
      apply congr_arg (· ≫ _); apply congr_arg Spec.map
      apply CommRingCat.hom_ext; apply RingHom.ext; intro z
      obtain ⟨d, f, hf, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
        (projGrading (ZLoc p) M.1) (MvPolynomial.isHomogeneous_X (ZLoc p) k) z
      change Ideal.Quotient.mk (dehomogPresIdeal MQ k) (awayRingEquiv ℚ M.1 k (ψ _)) =
        φk k (Ideal.Quotient.mk (dehomogPresIdeal MR k) (awayRingEquiv (ZLoc p) M.1 k _))
      rw [hψ_mk, awayRingEquiv_mk, awayRingEquiv_mk]
      change Ideal.Quotient.mk (dehomogPresIdeal MQ k)
        (dehomogAlgHom ℚ M.1 k (MvPolynomial.map (zLocToRat p) f)) = _
      rw [dehomogAlgHom_map]; rfl
    have hoiMR : ∀ k : Fin (M.1 + 1), IsOpenImmersion (chartOpenImm MR hMR k) :=
      fun k => chartOpenImm_isOpenImmersion MR hMR k
    have hoiMQ : ∀ k : Fin (M.1 + 1), IsOpenImmersion (chartOpenImm MQ hMQ k) :=
      fun k => chartOpenImm_isOpenImmersion MQ hMQ k
    have hpre_range : ∀ k : Fin (M.1 + 1),
        g ⁻¹ᵁ (chartOpenImm MR hMR k).opensRange = (chartOpenImm MQ hMQ k).opensRange := by
      intro k
      rw [chartOpenImm_opensRange MR hMR k, chartOpenImm_opensRange MQ hMQ k]
      refine (Scheme.Hom.comp_preimage g
        (projIdealSheaf (ZLoc p) M.1 (presIdeal MR)).subschemeι _).symm.trans ?_
      have hsub_g : g ≫ (projIdealSheaf (ZLoc p) M.1 (presIdeal MR)).subschemeι =
          (projIdealSheaf ℚ M.1 (presIdeal MQ)).subschemeι ≫ ratToZLocProjMap p M :=
        Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
      refine (congr_arg (· ⁻¹ᵁ _) hsub_g).trans ((Scheme.Hom.comp_preimage _ _ _).trans ?_)
      let : GradedAlgebra (projGrading (ZLoc p) M.1) := MvPolynomial.gradedAlgebra
      let : GradedAlgebra (projGrading ℚ M.1) := MvPolynomial.gradedAlgebra
      have hbo : ratToZLocProjMap p M ⁻¹ᵁ (stdOpen (ZLoc p) M.1 k).1 = (stdOpen ℚ M.1 k).1 :=
        (Proj.map_preimage_basicOpen (ratToZLocGrHom' p M) (ratToZLoc_irrelevant_le p M)
          (MvPolynomial.X k)).trans
          (congr_arg (Proj.basicOpen (projGrading ℚ M.1)) (MvPolynomial.map_X (zLocToRat p) k))
      exact congr_arg ((projIdealSheaf ℚ M.1 (presIdeal MQ)).subschemeι ⁻¹ᵁ ·) hbo
    -- Compare `projSubscheme MQ` with `pullback (projSubschemeToSpec MR) (specRatToZLoc p)`
    let liftPB : projSubscheme MQ ⟶ pullback (projSubschemeToSpec MR) (specRatToZLoc p) :=
      pullback.lift g (projSubschemeToSpec MQ) hg_comm
    suffices hiso : IsIso liftPB by
      exact IsPullback.of_iso_pullback ⟨hg_comm⟩ (asIso liftPB)
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    -- Check `IsIso liftPB` locally on the standard affine chart pullback cover
    rw [← MorphismProperty.isomorphisms.iff,
      IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) _
      (show (⨆ k : Fin (M.1 + 1),
        (pullback.fst (projSubschemeToSpec MR) (specRatToZLoc p)) ⁻¹ᵁ
          (chartOpenImm MR hMR k).opensRange) = ⊤ by
        rw [eq_top_iff]; intro x _; rw [TopologicalSpace.Opens.mem_iSup]
        have hx : pullback.fst (projSubschemeToSpec MR) (specRatToZLoc p) x ∈
            (⨆ k : Fin (M.1 + 1), (chartOpenImm MR hMR k).opensRange) :=
          (iSup_chartOpenImm_opensRange MR hMR).symm ▸ trivial
        obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        exact ⟨k, hk⟩)]
    intro k
    let Vk := (chartOpenImm MR hMR k).opensRange
    let Wk := (pullback.fst (projSubschemeToSpec MR) (specRatToZLoc p)) ⁻¹ᵁ Vk
    have hpre_lift : liftPB ⁻¹ᵁ Wk = (chartOpenImm MQ hMQ k).opensRange := by
      change (liftPB ≫ pullback.fst _ _) ⁻¹ᵁ Vk = _
      rw [pullback.lift_fst]
      exact hpre_range k
    -- On chart `k`, the square is `isPullback_spec_of_away_p`!
    let : Algebra (chartQuot MR k) (chartQuot MQ k) := (φk k).toAlgebra
    have hpb_k : IsPullback
        (Spec.map (CommRingCat.ofHom (φk k)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ (chartQuot MQ k))))
        (Spec.map (CommRingCat.ofHom (algebraMap (ZLoc p) (chartQuot MR k))))
        (specRatToZLoc p) :=
      isPullback_spec_of_away_p p (isLocalization_away_p_chartQuot p M k)
        (algebraMap ℚ (chartQuot MQ k)) (by
          ext r
          change Ideal.Quotient.mk _ (MvPolynomial.C (zLocToRat p r)) =
            Ideal.Quotient.mk _ (MvPolynomial.map (zLocToRat p) (MvPolynomial.C r))
          rw [MvPolynomial.map_C])
    -- `Wk.ι : Wk ⟶ pullback` is the pullback of `chartOpenImm MR hMR k` along `pullback.fst`:
    let eQ : Spec (.of (chartQuot MQ k)) ≅ ↑(liftPB ⁻¹ᵁ Wk) :=
      IsOpenImmersion.isoOfRangeEq (chartOpenImm MQ hMQ k) (liftPB ⁻¹ᵁ Wk).ι
        (by rw [Scheme.Opens.range_ι, hpre_lift]; rfl)
    have heQ : eQ.hom ≫ (liftPB ⁻¹ᵁ Wk).ι = chartOpenImm MQ hMQ k :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    have hWk_pb : IsPullback
        (Wk.ι ≫ pullback.snd (projSubschemeToSpec MR) (specRatToZLoc p))
        (IsOpenImmersion.lift (chartOpenImm MR hMR k)
          (Wk.ι ≫ pullback.fst (projSubschemeToSpec MR) (specRatToZLoc p))
          (by rintro _ ⟨x, rfl⟩; exact x.2))
        (specRatToZLoc p)
        (Spec.map (CommRingCat.ofHom (algebraMap (ZLoc p) (chartQuot MR k)))) := by
      let uR := IsOpenImmersion.lift (chartOpenImm MR hMR k)
        (Wk.ι ≫ pullback.fst (projSubschemeToSpec MR) (specRatToZLoc p))
        (by rintro _ ⟨x, rfl⟩; exact x.2)
      have huR : uR ≫ chartOpenImm MR hMR k =
          Wk.ι ≫ pullback.fst (projSubschemeToSpec MR) (specRatToZLoc p) :=
        IsOpenImmersion.lift_fac _ _ _
      have htop : IsPullback Wk.ι uR
          (pullback.fst (projSubschemeToSpec MR) (specRatToZLoc p))
          (chartOpenImm MR hMR k) := by
        refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk huR.symm
          (fun s => IsOpenImmersion.lift Wk.ι s.fst (by
            rintro _ ⟨z, rfl⟩
            rw [Scheme.Opens.range_ι]
            show pullback.fst (projSubschemeToSpec MR) (specRatToZLoc p) (s.fst z) ∈ Vk
            have hz : (s.fst ≫ pullback.fst (projSubschemeToSpec MR) (specRatToZLoc p)) z =
                (s.snd ≫ chartOpenImm MR hMR k) z := congr_arg (fun h => h z) s.condition
            have hz' : (pullback.fst (projSubschemeToSpec MR) (specRatToZLoc p)) (s.fst z) =
                (chartOpenImm MR hMR k) (s.snd z) := hz
            rw [hz']
            exact ⟨s.snd z, rfl⟩))
          (fun s => IsOpenImmersion.lift_fac _ _ _)
          (fun s => by
            apply (cancel_mono (chartOpenImm MR hMR k)).mp
            refine ((Category.assoc _ _ _).trans ((congr_arg (_ ≫ ·) huR).trans
              ((Category.assoc _ _ _).symm.trans ?_)))
            exact (congr_arg (· ≫ _) (IsOpenImmersion.lift_fac Wk.ι s.fst _)).trans s.condition)
          (fun s m hm _ => by
            apply (cancel_mono Wk.ι).mp
            exact hm.trans (IsOpenImmersion.lift_fac Wk.ι s.fst _).symm))
      have hbot : IsPullback
          (pullback.fst (projSubschemeToSpec MR) (specRatToZLoc p))
          (pullback.snd (projSubschemeToSpec MR) (specRatToZLoc p))
          (projSubschemeToSpec MR) (specRatToZLoc p) := IsPullback.of_hasPullback _ _
      have hpasted := htop.flip.paste_vert hbot
      rw [chartOpenImm_toSpec MR hMR k] at hpasted
      exact hpasted.flip
    have hcomp_iso : IsIso (eQ.hom ≫ (liftPB ∣_ Wk)) := by
      let uR := IsOpenImmersion.lift (chartOpenImm MR hMR k)
        (Wk.ι ≫ pullback.fst (projSubschemeToSpec MR) (specRatToZLoc p))
        (by rintro _ ⟨x, rfl⟩; exact x.2)
      have hfac1 : (eQ.hom ≫ (liftPB ∣_ Wk)) ≫ uR = Spec.map (CommRingCat.ofHom (φk k)) := by
        rw [← cancel_mono (chartOpenImm MR hMR k)]
        have huR_fac : uR ≫ chartOpenImm MR hMR k =
            Wk.ι ≫ pullback.fst (projSubschemeToSpec MR) (specRatToZLoc p) :=
          IsOpenImmersion.lift_fac _ _ _
        calc ((eQ.hom ≫ (liftPB ∣_ Wk)) ≫ uR) ≫ chartOpenImm MR hMR k
            = eQ.hom ≫ ((liftPB ∣_ Wk) ≫ Wk.ι) ≫ pullback.fst _ _ := by
              simp only [Category.assoc, huR_fac]
          _ = (eQ.hom ≫ (liftPB ⁻¹ᵁ Wk).ι) ≫ (liftPB ≫ pullback.fst _ _) := by
              simp only [morphismRestrict_ι, Category.assoc]
          _ = chartOpenImm MQ hMQ k ≫ g := by
              rw [heQ, pullback.lift_fst]
          _ = Spec.map (CommRingCat.ofHom (φk k)) ≫ chartOpenImm MR hMR k := hchart_g k
      have hfac2 : (eQ.hom ≫ (liftPB ∣_ Wk)) ≫
          (Wk.ι ≫ pullback.snd (projSubschemeToSpec MR) (specRatToZLoc p)) =
          Spec.map (CommRingCat.ofHom (algebraMap ℚ (chartQuot MQ k))) := by
        calc (eQ.hom ≫ (liftPB ∣_ Wk)) ≫ (Wk.ι ≫ pullback.snd _ _)
            = eQ.hom ≫ ((liftPB ∣_ Wk) ≫ Wk.ι) ≫ pullback.snd _ _ := by
              simp only [Category.assoc]
          _ = (eQ.hom ≫ (liftPB ⁻¹ᵁ Wk).ι) ≫ (liftPB ≫ pullback.snd _ _) := by
              simp only [morphismRestrict_ι, Category.assoc]
          _ = chartOpenImm MQ hMQ k ≫ projSubschemeToSpec MQ := by
              rw [heQ, pullback.lift_snd]
          _ = Spec.map (CommRingCat.ofHom (algebraMap ℚ (chartQuot MQ k))) :=
              chartOpenImm_toSpec MQ hMQ k
      let invMap := hpb_k.flip.lift (Wk.ι ≫ pullback.snd _ _) uR hWk_pb.w
      have hi1 : invMap ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (chartQuot MQ k))) =
          Wk.ι ≫ pullback.snd _ _ := hpb_k.flip.lift_fst _ _ _
      have hi2 : invMap ≫ Spec.map (CommRingCat.ofHom (φk k)) = uR := hpb_k.flip.lift_snd _ _ _
      exact ⟨invMap,
        hpb_k.flip.hom_ext
          (by rw [Category.assoc, hi1, hfac2, Category.id_comp])
          (by rw [Category.assoc, hi2, hfac1, Category.id_comp]),
        hWk_pb.hom_ext
          (by rw [Category.assoc, hfac2, hi1, Category.id_comp])
          (by rw [Category.assoc, hfac1, hi2, Category.id_comp])⟩
    rw [MorphismProperty.isomorphisms.iff]
    have hfac_wk : liftPB ∣_ Wk = eQ.inv ≫ (eQ.hom ≫ (liftPB ∣_ Wk)) := by simp
    rw [hfac_wk]
    exact IsIso.comp_isIso
  refine ⟨hpb.isoPullback.symm, ?_⟩
  exact hpb.isoPullback_inv_snd

end SubschemeCorollaries

-- Part 2: Standard Smoothness Certificate over `ZLoc p`
private lemma isUnit_of_map_eq_mul {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {x y z : A} (hx : IsUnit (f x)) (h : x = y * z) : IsUnit (f y) ∧ IsUnit (f z) := by
  rw [h, map_mul] at hx
  exact ⟨isUnit_of_mul_isUnit_left hx, isUnit_of_mul_isUnit_right hx⟩

private lemma smooth_quot_congr {R : Type} [CommRing R] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) R)} (h : I = J)
    (hsm : Algebra.Smooth R (MvPolynomial (Fin n) R ⧸ I)) :
    Algebra.Smooth R (MvPolynomial (Fin n) R ⧸ J) := by
  subst h; exact hsm

section SmoothCert

/-- Patch certificate for `IsStandardSmooth (ZLoc p) (Localization.Away (mk g))`:
`(g, a, b, rels, (s_jac, t_jac, jacInv, jacCofs), (d, Ps, relWit),
  (t_Q, Qs, chartWit), (s_g, t_g, gInv, gInvCofs), (rt1Wit, rt2Wit))`. -/
private abbrev SmoothPatchZ : Type :=
  SPolyZ × ℕ × ℕ × List SPolyZ ×
  (ℤ × ℤ × SPolyZ × List SPolyZ) ×
  (ℕ × List SPolyZ × List (ℕ × ℤ × List SPolyZ)) ×
  (ℤ × List SPolyZ × List (ℤ × List SPolyZ)) ×
  (ℤ × ℤ × SPolyZ × List SPolyZ) ×
  (List (ℕ × ℤ × List SPolyZ) × List (ℤ × List SPolyZ))

/-- Smoothness certificate for one standard affine chart:
`(s_cov, coverCofs, patches)`. -/
private abbrev ChartSmoothCertZ : Type :=
  ℤ × List SPolyZ × List SmoothPatchZ

private def zNotDvd (p : ℕ) (t : ℤ) : Bool :=
  decide (t % (p : ℤ) ≠ 0)

private def checkSmoothPatch (p N : ℕ) (chartGens : List SPolyZ) (pt : SmoothPatchZ) : Bool :=
  let g := pt.1
  let a := pt.2.1
  let b := pt.2.2.1
  let rels := pt.2.2.2.1
  let jw := pt.2.2.2.2.1
  let fw := pt.2.2.2.2.2.1
  let bw := pt.2.2.2.2.2.2.1
  let gw := pt.2.2.2.2.2.2.2.1
  let rtw := pt.2.2.2.2.2.2.2.2
  let jac := spDet a b (spJacMat a b rels)
  let okShape := decide (b ≤ a) && decide (rels.length = b) &&
    decide (fw.2.1.length = a) && decide (bw.2.1.length = N)
  let okJac := zNotDvd p jw.2.1 &&
    spInIdealZLoc p a jw.1 (spSub (spMul a jw.2.2.1 jac) (spConst a jw.2.1)) rels jw.2.2.2
  let okRel := (List.range b).foldl (fun ok i =>
    let w := fw.2.2.getD i (0, 0, [])
    let sub := spSubstFrac a N (rels.getD i []) fw.2.1 g fw.1
    ok && spInIdealZLoc p N w.2.1 (spMul N (spPow N g w.1) sub) chartGens w.2.2) true
  let tQPoly := spConst a bw.1
  let okChart := zNotDvd p bw.1 &&
    (List.range chartGens.length).foldl (fun ok idx =>
      let w := bw.2.2.getD idx (0, [])
      let sub := spSubstFrac N a (chartGens.getD idx []) bw.2.1 tQPoly 1
      ok && spInIdealZLoc p a w.1 sub rels w.2) true
  let gSub := spSubstFrac N a g bw.2.1 tQPoly 1
  let okG := zNotDvd p gw.2.1 &&
    spInIdealZLoc p a gw.1 (spSub (spMul a gw.2.2.1 gSub) (spConst a gw.2.1)) rels gw.2.2.2
  let okRt1 := (List.range N).foldl (fun ok l =>
    let w := rtw.1.getD l (0, 0, [])
    let Ql := bw.2.1.getD l []
    let Dl := spMaxDeg a Ql
    let diff := spSub (spSubstFrac a N Ql fw.2.1 g fw.1)
      (spScale bw.1 (spMul N (spPow N g (fw.1 * Dl)) (spVar N l)))
    ok && spInIdealZLoc p N w.2.1 (spMul N (spPow N g w.1) diff) chartGens w.2.2) true
  let Dg := spMaxDeg N g
  let okRt2 := (List.range a).foldl (fun ok j =>
    let w := rtw.2.getD j (0, [])
    let Pj := fw.2.1.getD j []
    let DP := spMaxDeg N Pj
    let PSub := spSubstFrac N a Pj bw.2.1 tQPoly 1
    let lhs := spMul a (spPow a tQPoly (fw.1 * Dg)) PSub
    let rhs := spMul a (spMul a (spPow a tQPoly DP) (spPow a gSub fw.1)) (spVar a j)
    ok && spInIdealZLoc p a w.1 (spSub lhs rhs) rels w.2) true
  okShape && okJac && okRel && okChart && okG && okRt1 && okRt2

private def checkChartSmooth (p N : ℕ) (chartGens : List SPolyZ)
    (cert : ChartSmoothCertZ) : Bool :=
  let gs := cert.2.2.map fun pt => pt.1
  let okCov := spInIdealZLoc p N cert.1 (spConst N 1) (gs ++ chartGens) cert.2.1
  let okPatches := cert.2.2.foldl
    (fun ok pt => ok && checkSmoothPatch p N chartGens pt) true
  okCov && okPatches

private def checkAllChartsSmooth (p : ℕ) (M : ProjPresentation ℤ)
    (certs : List ChartSmoothCertZ) : Bool :=
  (List.range (M.1 + 1)).foldl (fun ok k =>
    let c := certs.getD k (0, [], [])
    let gens := M.2.map (spDehomog M.1 k)
    ok && checkChartSmooth p M.1 gens c) true

private lemma primrec_zNotDvd {γ : Type} [Primcodable γ] {fp : γ → ℕ} {ft : γ → ℤ}
    (hp : Primrec fp) (ht : Primrec ft) :
    Primrec (fun c => zNotDvd (fp c) (ft c)) :=
  pdecide (PrimrecPred.not (PrimrecRel.comp Primrec.eq
    (primrec_int_emod_nat.comp ht hp) (Primrec.const (0 : ℤ))))

private lemma primrec_inIdealZLoc {γ : Type} [Primcodable γ]
    {fp fk : γ → ℕ} {fs : γ → ℤ} {ft : γ → SPolyZ} {fg fq : γ → List SPolyZ}
    (hp : Primrec fp) (hk : Primrec fk) (hs : Primrec fs)
    (ht : Primrec ft) (hg : Primrec fg) (hq : Primrec fq) :
    Primrec (fun c => spInIdealZLoc (fp c) (fk c) (fs c) (ft c) (fg c) (fq c)) :=
  Primrec.comp primrec_spInIdealZLoc
    (Primrec.pair hp (Primrec.pair hk (Primrec.pair hs (Primrec.pair ht (Primrec.pair hg hq)))))

private lemma primrec_checkSmoothPatch {γ : Type} [Primcodable γ]
    {fp fN : γ → ℕ} {fgens : γ → List SPolyZ} {fpt : γ → SmoothPatchZ}
    (hp : Primrec fp) (hN : Primrec fN) (hgens : Primrec fgens) (hpt : Primrec fpt) :
    Primrec (fun c => checkSmoothPatch (fp c) (fN c) (fgens c) (fpt c)) := by
  have hg := Primrec.comp Primrec.fst hpt
  have hr1 := Primrec.comp Primrec.snd hpt
  have ha := Primrec.comp Primrec.fst hr1
  have hr2 := Primrec.comp Primrec.snd hr1
  have hb := Primrec.comp Primrec.fst hr2
  have hr3 := Primrec.comp Primrec.snd hr2
  have hrels := Primrec.comp Primrec.fst hr3
  have hr4 := Primrec.comp Primrec.snd hr3
  have hjw := Primrec.comp Primrec.fst hr4
  have hr5 := Primrec.comp Primrec.snd hr4
  have hfw := Primrec.comp Primrec.fst hr5
  have hr6 := Primrec.comp Primrec.snd hr5
  have hbw := Primrec.comp Primrec.fst hr6
  have hr7 := Primrec.comp Primrec.snd hr6
  have hgw := Primrec.comp Primrec.fst hr7
  have hrtw := Primrec.comp Primrec.snd hr7
  have hd := Primrec.comp Primrec.fst hfw
  have hPs := Primrec.comp Primrec.fst (Primrec.comp Primrec.snd hfw)
  have hrelW := Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hfw)
  have htQ := Primrec.comp Primrec.fst hbw
  have hQs := Primrec.comp Primrec.fst (Primrec.comp Primrec.snd hbw)
  have hchW := Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hbw)
  have htQP := Primrec₂.comp primrec_spConst ha htQ
  have hjac := pcomp3 primrec_spDet ha hb (pcomp3 primrec_spJacMat ha hb hrels)
  have hokShape := Primrec₂.comp Primrec.and
    (Primrec₂.comp Primrec.and
      (Primrec₂.comp Primrec.and (pdecide (PrimrecRel.comp Primrec.nat_le hb ha))
        (pdecide (PrimrecRel.comp Primrec.eq (Primrec.comp Primrec.list_length hrels) hb)))
      (pdecide (PrimrecRel.comp Primrec.eq (Primrec.comp Primrec.list_length hPs) ha)))
    (pdecide (PrimrecRel.comp Primrec.eq (Primrec.comp Primrec.list_length hQs) hN))
  have hjw2 := Primrec.comp Primrec.snd hjw
  have hjw3 := Primrec.comp Primrec.snd hjw2
  have hokJac := Primrec₂.comp Primrec.and
    (primrec_zNotDvd hp (Primrec.comp Primrec.fst hjw2))
    (primrec_inIdealZLoc hp ha (Primrec.comp Primrec.fst hjw)
      (Primrec₂.comp primrec_spSub
        (pcomp3 primrec_spMul ha (Primrec.comp Primrec.fst hjw3) hjac)
        (Primrec₂.comp primrec_spConst ha (Primrec.comp Primrec.fst hjw2)))
      hrels (Primrec.comp Primrec.snd hjw3))
  have hokRel : Primrec (fun c =>
      (List.range (fpt c).2.2.1).foldl (fun ok i =>
        let w := (fpt c).2.2.2.2.2.1.2.2.getD i (0, 0, [])
        let sub := spSubstFrac (fpt c).2.1 (fN c) ((fpt c).2.2.2.1.getD i [])
          (fpt c).2.2.2.2.2.1.2.1 (fpt c).1 (fpt c).2.2.2.2.2.1.1
        ok && spInIdealZLoc (fp c) (fN c) w.2.1
          (spMul (fN c) (spPow (fN c) (fpt c).1 w.1) sub) (fgens c) w.2.2) true) :=
    pfoldl_code
    (Primrec.comp Primrec.list_range hb) (Primrec.const true)
    fun hc hok hi =>
      let hw := pgetD (0, (0 : ℤ), ([] : List SPolyZ))
        (Primrec.comp hrelW hc) hi
      let hsub := primrec_spSubstFrac (Primrec.comp ha hc) (Primrec.comp hN hc)
        (pgetD ([] : SPolyZ) (Primrec.comp hrels hc) hi)
        (Primrec.comp hPs hc) (Primrec.comp hg hc) (Primrec.comp hd hc)
      (Primrec₂.comp Primrec.and hok
        (primrec_inIdealZLoc (Primrec.comp hp hc) (Primrec.comp hN hc)
          (Primrec.comp Primrec.fst (Primrec.comp Primrec.snd hw))
          (pcomp3 primrec_spMul (Primrec.comp hN hc)
            (pcomp3 primrec_spPow (Primrec.comp hN hc) (Primrec.comp hg hc)
              (Primrec.comp Primrec.fst hw)) hsub)
          (Primrec.comp hgens hc)
          (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hw)))).of_eq fun _ => rfl
  have hokChart := Primrec₂.comp Primrec.and (primrec_zNotDvd hp htQ)
    (pfoldl_code (h := fun c ok idx =>
        let bw := (fpt c).2.2.2.2.2.2.1
        let w := bw.2.2.getD idx (0, [])
        let sub := spSubstFrac (fN c) (fpt c).2.1 ((fgens c).getD idx []) bw.2.1
          (spConst (fpt c).2.1 bw.1) 1
        ok && spInIdealZLoc (fp c) (fpt c).2.1 w.1 sub (fpt c).2.2.2.1 w.2)
      (Primrec.comp Primrec.list_range (Primrec.comp Primrec.list_length hgens))
      (Primrec.const true) fun hc hok hi =>
        let hw := pgetD ((0 : ℤ), ([] : List SPolyZ))
          (Primrec.comp hchW hc) hi
        let hsub := primrec_spSubstFrac (Primrec.comp hN hc) (Primrec.comp ha hc)
          (pgetD ([] : SPolyZ) (Primrec.comp hgens hc) hi)
          (Primrec.comp hQs hc) (Primrec.comp htQP hc) (Primrec.const 1)
        (Primrec₂.comp Primrec.and hok
          (primrec_inIdealZLoc (Primrec.comp hp hc) (Primrec.comp ha hc)
            (Primrec.comp Primrec.fst hw) hsub (Primrec.comp hrels hc)
            (Primrec.comp Primrec.snd hw))).of_eq fun _ => rfl)
  have hgSub := primrec_spSubstFrac hN ha hg hQs htQP (Primrec.const 1)
  have hgw2 := Primrec.comp Primrec.snd hgw
  have hgw3 := Primrec.comp Primrec.snd hgw2
  have hokG := Primrec₂.comp Primrec.and
    (primrec_zNotDvd hp (Primrec.comp Primrec.fst hgw2))
    (primrec_inIdealZLoc hp ha (Primrec.comp Primrec.fst hgw)
      (Primrec₂.comp primrec_spSub
        (pcomp3 primrec_spMul ha (Primrec.comp Primrec.fst hgw3) hgSub)
        (Primrec₂.comp primrec_spConst ha (Primrec.comp Primrec.fst hgw2)))
      hrels (Primrec.comp Primrec.snd hgw3))
  have hokRt1 : Primrec (fun c =>
      (List.range (fN c)).foldl (fun ok l =>
        let fw := (fpt c).2.2.2.2.2.1; let bw := (fpt c).2.2.2.2.2.2.1
        let w := (fpt c).2.2.2.2.2.2.2.2.1.getD l (0, 0, [])
        let Ql := bw.2.1.getD l []
        let diff := spSub (spSubstFrac (fpt c).2.1 (fN c) Ql fw.2.1 (fpt c).1 fw.1)
          (spScale bw.1 (spMul (fN c) (spPow (fN c) (fpt c).1 (fw.1 * spMaxDeg (fpt c).2.1 Ql))
            (spVar (fN c) l)))
        ok && spInIdealZLoc (fp c) (fN c) w.2.1
          (spMul (fN c) (spPow (fN c) (fpt c).1 w.1) diff) (fgens c) w.2.2) true) :=
    pfoldl_code (Primrec.comp Primrec.list_range hN) (Primrec.const true)
    fun hc hok hl =>
      let hw := pgetD (0, (0 : ℤ), ([] : List SPolyZ))
        (Primrec.comp (Primrec.comp Primrec.fst hrtw) hc) hl
      let hQl := pgetD ([] : SPolyZ) (Primrec.comp hQs hc) hl
      let hDl := Primrec₂.comp primrec_spMaxDeg (Primrec.comp ha hc) hQl
      let hNc := Primrec.comp hN hc
      let hgc := Primrec.comp hg hc
      let hdc := Primrec.comp hd hc
      let hdiff := Primrec₂.comp primrec_spSub
        (primrec_spSubstFrac (Primrec.comp ha hc) hNc hQl (Primrec.comp hPs hc) hgc hdc)
        (Primrec₂.comp primrec_spScale (Primrec.comp htQ hc)
          (pcomp3 primrec_spMul hNc
            (pcomp3 primrec_spPow hNc hgc (Primrec₂.comp Primrec.nat_mul hdc hDl))
            (Primrec₂.comp primrec_spVar hNc hl)))
      Primrec₂.comp Primrec.and hok
        (primrec_inIdealZLoc (Primrec.comp hp hc) hNc
          (Primrec.comp Primrec.fst (Primrec.comp Primrec.snd hw))
          (pcomp3 primrec_spMul hNc (pcomp3 primrec_spPow hNc hgc (Primrec.comp Primrec.fst hw))
            hdiff)
          (Primrec.comp hgens hc)
          (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hw)))
  have hDg := Primrec₂.comp primrec_spMaxDeg hN hg
  have hokRt2 : Primrec (fun c =>
      (List.range (fpt c).2.1).foldl (fun ok j =>
        let g := (fpt c).1; let a := (fpt c).2.1
        let fw := (fpt c).2.2.2.2.2.1; let bw := (fpt c).2.2.2.2.2.2.1
        let tQPoly := spConst a bw.1
        let gSub := spSubstFrac (fN c) a g bw.2.1 tQPoly 1
        let w := (fpt c).2.2.2.2.2.2.2.2.2.getD j (0, [])
        let Pj := fw.2.1.getD j []
        let lhs := spMul a (spPow a tQPoly (fw.1 * spMaxDeg (fN c) g))
          (spSubstFrac (fN c) a Pj bw.2.1 tQPoly 1)
        let rhs := spMul a (spMul a (spPow a tQPoly (spMaxDeg (fN c) Pj)) (spPow a gSub fw.1))
          (spVar a j)
        ok && spInIdealZLoc (fp c) a w.1 (spSub lhs rhs) (fpt c).2.2.2.1 w.2) true) :=
    pfoldl_code (Primrec.comp Primrec.list_range ha) (Primrec.const true)
    fun hc hok hj =>
      let hw := pgetD ((0 : ℤ), ([] : List SPolyZ))
        (Primrec.comp (Primrec.comp Primrec.snd hrtw) hc) hj
      let hac := Primrec.comp ha hc
      let hNc := Primrec.comp hN hc
      let htQPc := Primrec.comp htQP hc
      let hdc := Primrec.comp hd hc
      let hPj := pgetD ([] : SPolyZ) (Primrec.comp hPs hc) hj
      let hDP := Primrec₂.comp primrec_spMaxDeg hNc hPj
      let hPSub := primrec_spSubstFrac hNc hac hPj (Primrec.comp hQs hc) htQPc (Primrec.const 1)
      let hlhs := pcomp3 primrec_spMul hac
        (pcomp3 primrec_spPow hac htQPc (Primrec₂.comp Primrec.nat_mul hdc (Primrec.comp hDg hc)))
        hPSub
      let hrhs := pcomp3 primrec_spMul hac
        (pcomp3 primrec_spMul hac (pcomp3 primrec_spPow hac htQPc hDP)
          (pcomp3 primrec_spPow hac (Primrec.comp hgSub hc) hdc))
        (Primrec₂.comp primrec_spVar hac hj)
      (Primrec₂.comp Primrec.and hok
        (primrec_inIdealZLoc (Primrec.comp hp hc) hac
          (Primrec.comp Primrec.fst hw) (Primrec₂.comp primrec_spSub hlhs hrhs)
          (Primrec.comp hrels hc) (Primrec.comp Primrec.snd hw))).of_eq fun _ => rfl
  exact Primrec₂.comp Primrec.and
    (Primrec₂.comp Primrec.and
      (Primrec₂.comp Primrec.and
        (Primrec₂.comp Primrec.and
          (Primrec₂.comp Primrec.and
            (Primrec₂.comp Primrec.and hokShape hokJac) hokRel) hokChart) hokG) hokRt1) hokRt2

private lemma primrec_checkChartSmooth {γ : Type} [Primcodable γ]
    {fp fN : γ → ℕ} {fgens : γ → List SPolyZ} {fcert : γ → ChartSmoothCertZ}
    (hp : Primrec fp) (hN : Primrec fN) (hgens : Primrec fgens) (hcert : Primrec fcert) :
    Primrec (fun c => checkChartSmooth (fp c) (fN c) (fgens c) (fcert c)) := by
  have hpts := Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hcert)
  have hgs : Primrec (fun c => (fcert c).2.2.map fun pt => pt.1) :=
    pmap hpts (Primrec.comp Primrec.fst Primrec.snd)
  have hokCov := primrec_inIdealZLoc hp hN (Primrec.comp Primrec.fst hcert)
    (Primrec₂.comp primrec_spConst hN (Primrec.const (1 : ℤ)))
    (Primrec₂.comp Primrec.list_append hgs hgens)
    (Primrec.comp Primrec.fst (Primrec.comp Primrec.snd hcert))
  have hokPts := pfoldl_code (h := fun c ok pt =>
      ok && checkSmoothPatch (fp c) (fN c) (fgens c) pt)
    hpts (Primrec.const true) fun hc hok hpt =>
    Primrec₂.comp Primrec.and hok
      (primrec_checkSmoothPatch (Primrec.comp hp hc) (Primrec.comp hN hc)
        (Primrec.comp hgens hc) hpt)
  exact Primrec₂.comp Primrec.and hokCov hokPts

private lemma primrec_checkAllChartsSmooth {γ : Type} [Primcodable γ]
    {fp : γ → ℕ} {fM : γ → ProjPresentation ℤ} {fcerts : γ → List ChartSmoothCertZ}
    (hp : Primrec fp) (hM : Primrec fM) (hcerts : Primrec fcerts) :
    Primrec (fun c => checkAllChartsSmooth (fp c) (fM c) (fcerts c)) :=
  pfoldl_code
    (Primrec.comp Primrec.list_range (Primrec.comp Primrec.succ (Primrec.comp Primrec.fst hM)))
    (Primrec.const true) fun hc hok hk =>
      let hMc := Primrec.comp hM hc
      let hNc := Primrec.comp Primrec.fst hMc
      let hgens : Primrec (fun x : _ × ℕ => (fM x.1).2.map (spDehomog (fM x.1).1 x.2)) :=
        pmap (Primrec.comp Primrec.snd (Primrec.comp hM Primrec.fst))
          (pcomp3 primrec_spDehomog
            (Primrec.comp Primrec.fst (Primrec.comp hM (Primrec.comp Primrec.fst Primrec.fst)))
            (Primrec.comp Primrec.snd Primrec.fst) Primrec.snd)
      Primrec₂.comp Primrec.and hok
        (primrec_checkChartSmooth (Primrec.comp hp hc) hNc
          (Primrec.comp hgens (Primrec.pair hc hk))
          (pgetD ((0 : ℤ), ([] : List SPolyZ), ([] : List SmoothPatchZ))
            (Primrec.comp hcerts hc) hk))

-- Helpers for ZLoc p units and polynomial denominator clearing

private lemma zNotDvd_iff_not_mem (p : ℕ) [Fact p.Prime] (t : ℤ) :
    zNotDvd p t = true ↔ t ∉ Ideal.span {(p : ℤ)} := by
  simp only [zNotDvd, decide_eq_true_eq, Ideal.mem_span_singleton, Int.dvd_iff_emod_eq_zero]

private lemma zNotDvd_isUnit (p : ℕ) [Fact p.Prime] (t : ℤ) (ht : zNotDvd p t = true) :
    IsUnit (algebraMap ℤ (ZLoc p) t) :=
  IsLocalization.map_units (ZLoc p)
    (⟨t, (zNotDvd_iff_not_mem p t).mp ht⟩ : (Ideal.span {(p : ℤ)}).primeCompl)

private lemma polyZ_to_sp (k : ℕ) (q : MvPolynomial (Fin k) ℤ) :
    ∃ sp : SPolyZ, (evalSP k sp : MvPolynomial (Fin k) ℤ) = q ∧
      ∀ R : Type, ∀ [CommRing R],
        (evalSP k sp : MvPolynomial (Fin k) R) = MvPolynomial.map (algebraMap ℤ R) q := by
  let sp : SPolyZ := q.support.toList.map fun m =>
    ((List.range k).map fun i => if hi : i < k then m ⟨i, hi⟩ else 0, MvPolynomial.coeff m q)
  have hev : (evalSP k sp : MvPolynomial (Fin k) ℤ) = q := by
    unfold evalSP sp
    rw [List.map_map]
    have hl : q.support.toList.map ((fun t : List ℕ × ℤ =>
        MvPolynomial.C (algebraMap ℤ ℤ t.2) *
          ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ t.1.getD i.1 0) ∘
        fun m : Fin k →₀ ℕ => ((List.range k).map fun i => if hi : i < k then m ⟨i, hi⟩ else 0,
          MvPolynomial.coeff m q)) =
        q.support.toList.map (fun m => MvPolynomial.monomial m (MvPolynomial.coeff m q)) := by
      refine List.map_congr_left fun m _ => ?_
      simp only [Function.comp_apply, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), eq_intCast, Int.cast_id]
      congr 1
      refine Finset.prod_congr rfl fun i _ => by
        rw [getD_map_range k _ 0 i.1 i.2, dif_pos i.2]
    rw [hl, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    exact q.as_sum.symm
  refine ⟨sp, hev, fun R _ => ?_⟩
  rw [← hev, evalSP_map (algebraMap ℤ R)]

private lemma clear_zloc_poly (p : ℕ) [Fact p.Prime] (k : ℕ) (f : MvPolynomial (Fin k) (ZLoc p)) :
    ∃ (t : ℤ) (sp : SPolyZ), zNotDvd p t = true ∧
      (evalSP k sp : MvPolynomial (Fin k) (ZLoc p)) =
        MvPolynomial.C (algebraMap ℤ (ZLoc p) t) * f := by
  have hsurj : ∀ m, ∃ (a : ℤ) (b : (Ideal.span {(p : ℤ)}).primeCompl),
      IsLocalization.mk' (ZLoc p) a b = MvPolynomial.coeff m f :=
    fun m => IsLocalization.exists_mk'_eq (Ideal.span {(p : ℤ)}).primeCompl _
  choose a b hab using hsurj
  let B : (Ideal.span {(p : ℤ)}).primeCompl := ∏ m ∈ f.support, b m
  let q : MvPolynomial (Fin k) ℤ :=
    ∑ m ∈ f.support, MvPolynomial.monomial m (a m * ∏ m' ∈ f.support.erase m, (b m').1)
  obtain ⟨sp, _, hsp⟩ := polyZ_to_sp k q
  refine ⟨B.1, sp, (zNotDvd_iff_not_mem p B.1).mpr B.2, ?_⟩
  rw [hsp (ZLoc p)]
  conv_rhs => rw [f.as_sum]
  simp only [q, map_sum, MvPolynomial.map_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.C_mul_monomial]
  congr 1
  have hB : B.1 = (b m).1 * ∏ m' ∈ f.support.erase m, (b m').1 := by
    have hc : B.1 = ∏ m' ∈ f.support, (b m').1 :=
      map_prod (Ideal.span {(p : ℤ)}).primeCompl.subtype b f.support
    rw [hc, ← Finset.mul_prod_erase f.support (fun m' => (b m').1) hm]
  have ha : algebraMap ℤ (ZLoc p) (a m) =
      algebraMap ℤ (ZLoc p) (b m).1 * MvPolynomial.coeff m f := by
    rw [← hab m, IsLocalization.mk'_spec']
  simp only [map_mul, eq_intCast] at ha ⊢
  rw [ha, hB, Int.cast_mul]; ring

private lemma clear_zloc_poly_family (p : ℕ) [Fact p.Prime] (k m : ℕ)
    (fs : Fin m → MvPolynomial (Fin k) (ZLoc p)) :
    ∃ (t : ℤ) (sps : Fin m → SPolyZ), zNotDvd p t = true ∧
      ∀ i : Fin m, (evalSP k (sps i) : MvPolynomial (Fin k) (ZLoc p)) =
        MvPolynomial.C (algebraMap ℤ (ZLoc p) t) * fs i := by
  choose ts sps hts hsps using fun i => clear_zloc_poly p k (fs i)
  let B : (Ideal.span {(p : ℤ)}).primeCompl :=
    ∏ i : Fin m, ⟨ts i, (zNotDvd_iff_not_mem p (ts i)).mp (hts i)⟩
  refine ⟨B.1, fun i => spScale (∏ j ∈ Finset.univ.erase i, ts j) (sps i),
    (zNotDvd_iff_not_mem p B.1).mpr B.2, fun i => ?_⟩
  have hB : B.1 = (∏ j ∈ Finset.univ.erase i, ts j) * ts i := by
    have hc : B.1 = ∏ j : Fin m, ts j :=
      map_prod (Ideal.span {(p : ℤ)}).primeCompl.subtype
        (fun j : Fin m => (⟨ts j, (zNotDvd_iff_not_mem p (ts j)).mp (hts j)⟩ :
          (Ideal.span {(p : ℤ)}).primeCompl)) Finset.univ
    rw [hc, ← Finset.mul_prod_erase Finset.univ ts (Finset.mem_univ i), mul_comm]
  rw [evalSP_scale, hsps i, hB, map_mul, map_mul, mul_assoc]
  simp only [eq_intCast]

private lemma sp_list_ideal_eq {R : Type} [CommRing R] (k : ℕ) (L : List SPolyZ) :
    Ideal.span { q : MvPolynomial (Fin k) R | ∃ f ∈ L, q = evalSP k f } =
      Ideal.span (Set.range fun i : Fin L.length =>
        (evalSP k (L.getD i.1 []) : MvPolynomial (Fin k) R)) := by
  apply le_antisymm <;> rw [Ideal.span_le]
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    refine Ideal.subset_span ⟨⟨i, hi⟩, ?_⟩
    simp [List.getD_eq_getElem?_getD, hi]
  · rintro _ ⟨i, rfl⟩
    refine Ideal.subset_span ⟨L[i.1], List.getElem_mem i.2, ?_⟩
    simp [List.getD_eq_getElem?_getD, i.2]

private lemma evalSP_dehomog {R : Type} [CommRing R] (n : ℕ) (k : Fin (n + 1)) (f : SPolyZ) :
    (evalSP n (spDehomog n k.1 f) : MvPolynomial (Fin n) R) =
      dehomogAlgHom R n k (evalSP (n + 1) f) := by
  induction f with
  | nil => simp [spDehomog, evalSP]
  | cons t ts ih =>
    simp only [spDehomog, evalSP, List.map_cons, List.sum_cons, map_add, map_mul, map_prod,
      map_pow] at ih ⊢
    rw [ih]
    congr 1
    have hC : dehomogAlgHom R n k (MvPolynomial.C (algebraMap ℤ R t.2)) =
        MvPolynomial.C (algebraMap ℤ R t.2) := dehomogAlgHom_C R n k _
    rw [hC]
    congr 1
    conv_rhs => rw [k.prod_univ_succAbove
      (fun j : Fin (n + 1) => dehomogAlgHom R n k (MvPolynomial.X j) ^ t.1.getD j.1 0)]
    rw [dehomogAlgHom_X_self, one_pow, one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [dehomogAlgHom_X_succAbove, getD_map_range n _ 0 i.1 i.2]
    congr 2
    by_cases hik : i.1 < k.1
    · have hlt : i.castSucc < k := hik
      simp [hik, Fin.succAbove, hlt]
    · have hlt : ¬ i.castSucc < k := hik
      simp [hik, Fin.succAbove, hlt]

private lemma dehomogPresIdeal_int_eq {R : Type} [CommRing R] (φ : ℤ →+* R)
    (M : ProjPresentation ℤ) (k : Fin (M.1 + 1)) :
    dehomogPresIdeal (mapPresentation φ M) k =
      Ideal.span { g : MvPolynomial (Fin M.1) R |
        ∃ f ∈ M.2.map (spDehomog M.1 k.1), g = evalSP M.1 f } := by
  have hφ : φ = algebraMap ℤ R := Subsingleton.elim _ _
  subst hφ
  change Ideal.span (dehomogAlgHom R M.1 k ''
      Set.range fun f : {x // x ∈ (mapPresentation (algebraMap ℤ R) M).2} =>
        evalSparsePoly M.1 f.1) =
    Ideal.span _
  apply le_antisymm <;> rw [Ideal.span_le]
  · rintro _ ⟨_, ⟨⟨sp, hsp⟩, rfl⟩, rfl⟩
    simp only [mapPresentation, List.mem_map] at hsp
    obtain ⟨f, hf, rfl⟩ := hsp
    refine Ideal.subset_span ⟨spDehomog M.1 k.1 f, List.mem_map.mpr ⟨f, hf, rfl⟩, ?_⟩
    rw [evalSP_dehomog]
    congr 1
    dsimp only
    rw [evalSparsePoly_map (algebraMap ℤ R), ← evalSP_succ_int, evalSP_map (algebraMap ℤ R)]
  · rintro _ ⟨_, hf, rfl⟩
    obtain ⟨f, hfM, rfl⟩ := List.mem_map.mp hf
    rw [evalSP_dehomog]
    let spR : SparsePoly R := f.map fun t => (t.1, algebraMap ℤ R t.2)
    have hspR : spR ∈ (mapPresentation (algebraMap ℤ R) M).2 :=
      List.mem_map.mpr ⟨f, hfM, rfl⟩
    have hev : (evalSP (M.1 + 1) f : MvPolynomial (Fin (M.1 + 1)) R) = evalSparsePoly M.1 spR := by
      rw [← evalSP_map (algebraMap ℤ R), evalSP_succ_int, ← evalSparsePoly_map (algebraMap ℤ R)]
    rw [hev]
    exact Ideal.subset_span ⟨_, ⟨⟨spR, hspR⟩, rfl⟩, rfl⟩

/-- Soundness of a single standard smoothness patch over `ZLoc p`. -/
private lemma smooth_of_algEquiv {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (h : Algebra.Smooth R A) (e : A ≃ₐ[R] B) :
    Algebra.Smooth R B :=
  Algebra.Smooth.of_equiv e

private lemma away_lift_algHom {R A L B : Type} [CommRing R] [CommRing A] [CommRing L]
    [CommRing B] [Algebra R A] [Algebra R L] [Algebra A L] [IsScalarTower R A L] [Algebra R B]
    (g : A) [IsLocalization.Away g L] (ψ0 : A →ₐ[R] B) (hu : IsUnit (ψ0 g)) :
    ∃ ψ : L →ₐ[R] B, ∀ a : A, ψ (algebraMap A L a) = ψ0 a := by
  have hu' : IsUnit (ψ0.toRingHom g) := hu
  let fn : L →+* B := IsLocalization.Away.lift (S := L) g (g := ψ0.toRingHom) hu'
  refine ⟨{ fn with
    commutes' := fun r => by
      rw [IsScalarTower.algebraMap_apply R A L]
      exact (IsLocalization.Away.lift_eq (S := L) g (g := ψ0.toRingHom) hu' _).trans
        (ψ0.commutes r) },
    fun a => IsLocalization.Away.lift_eq (S := L) g (g := ψ0.toRingHom) hu' a⟩

private lemma checkSmoothPatch_sound (p : ℕ) [Fact p.Prime] (N : ℕ) (chartGens : List SPolyZ)
    (pt : SmoothPatchZ) (hok : checkSmoothPatch p N chartGens pt = true) :
    let Ik : Ideal (MvPolynomial (Fin N) (ZLoc p)) :=
      Ideal.span { q | ∃ f ∈ chartGens, q = evalSP N f }
    Algebra.Smooth (ZLoc p) (Localization.Away (Ideal.Quotient.mk Ik (evalSP N pt.1))) := by
  rcases pt with ⟨g, a, b, rels, ⟨sJac, tJac, jacInv, jacCofs⟩, ⟨d, Ps, relWit⟩,
    ⟨tQ, Qs, chartWit⟩, ⟨sG, tG, gInv, gInvCofs⟩, ⟨rt1Wit, rt2Wit⟩⟩
  unfold checkSmoothPatch at hok
  simp only [Bool.and_eq_true, foldl_and_true, List.mem_range, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hba, hrels_len⟩, hPs_len⟩, hQs_len⟩, htJac, hJac⟩, hRel⟩,
    htQ, hChart⟩, htG, hG⟩, hRt1⟩, hRt2⟩
  let R := ZLoc p
  let Ik : Ideal (MvPolynomial (Fin N) R) :=
    Ideal.span { q | ∃ f ∈ chartGens, q = evalSP N f }
  let Ak := MvPolynomial (Fin N) R ⧸ Ik
  let mkA : MvPolynomial (Fin N) R →ₐ[R] Ak := Ideal.Quotient.mkₐ R Ik
  let gA : Ak := mkA (evalSP N g)
  let Lg := Localization.Away gA
  let toL : MvPolynomial (Fin N) R →ₐ[R] Lg := (IsScalarTower.toAlgHom R Ak Lg).comp mkA
  let J : Ideal (MvPolynomial (Fin a) R) :=
    Ideal.span { q | ∃ r ∈ rels, q = evalSP a r }
  let B := MvPolynomial (Fin a) R ⧸ J
  let mkB : MvPolynomial (Fin a) R →ₐ[R] B := Ideal.Quotient.mkₐ R J
  -- Step 1: `B` has a `SubmersivePresentation` over `R`, hence `Algebra.Smooth R B`.
  have hB_smooth : Algebra.Smooth R B := by
    have hsurj : Function.Surjective
        (MvPolynomial.aeval (R := R) (fun j : Fin a => mkB (MvPolynomial.X j))) := fun y => by
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨q, ?_⟩
      have hid : MvPolynomial.aeval (R := R) (fun j : Fin a => mkB (MvPolynomial.X j)) = mkB :=
        MvPolynomial.algHom_ext fun j => by simp
      exact AlgHom.congr_fun hid q
    let G : Algebra.Generators R B (Fin a) :=
      Algebra.Generators.ofSurjective (fun j : Fin a => mkB (MvPolynomial.X j)) hsurj
    have halgG : ∀ q : MvPolynomial (Fin a) R, algebraMap G.Ring B q = mkB q := fun q => by
      rw [G.algebraMap_apply]
      have hid : MvPolynomial.aeval (R := R) G.val = mkB :=
        MvPolynomial.algHom_ext fun j => by simp [G]
      exact AlgHom.congr_fun hid q
    have hspan_ker : Ideal.span (Set.range fun i : Fin b =>
        (evalSP a (rels.getD i.1 []) : MvPolynomial (Fin a) R)) = G.ker := by
      have hker : G.ker = J := by
        ext q
        change algebraMap G.Ring B q = 0 ↔ q ∈ J
        rw [halgG]
        exact Ideal.Quotient.eq_zero_iff_mem
      rw [hker]; dsimp only [J]; rw [sp_list_ideal_eq]
      apply le_antisymm <;> rw [Ideal.span_le]
      · rintro _ ⟨i, rfl⟩
        exact Ideal.subset_span ⟨⟨i.1, hrels_len ▸ i.2⟩, rfl⟩
      · rintro _ ⟨i, rfl⟩
        exact Ideal.subset_span ⟨⟨i.1, hrels_len.symm ▸ i.2⟩, rfl⟩
    let Pres : Algebra.Presentation R B (Fin a) (Fin b) :=
      { toGenerators := G
        relation := fun i => evalSP a (rels.getD i.1 [])
        span_range_relation_eq_ker := hspan_ker }
    let Pre : Algebra.PreSubmersivePresentation R B (Fin a) (Fin b) :=
      { toPresentation := Pres
        map := Fin.castLE hba
        map_inj := Fin.castLE_injective hba }
    have hjac_det : Pre.jacobiMatrix.det =
        (evalSP a (spDet a b (spJacMat a b rels)) : MvPolynomial (Fin a) R) := by
      rw [evalSP_det, ← Matrix.det_transpose]
      congr 1; apply Matrix.ext; intro i j
      rw [Matrix.transpose_apply, Pre.jacobiMatrix_apply, Matrix.of_apply]
      change MvPolynomial.pderiv (Fin.castLE hba j) (evalSP a (rels.getD i.1 [])) = _
      have hmat : ((spJacMat a b rels).getD i.1 []).getD j.1 [] =
          spPderiv a j.1 (rels.getD i.1 []) := by
        simp [spJacMat, i.2, j.2]
      rw [hmat, ← evalSP_pderiv a (Fin.castLE hba j)]
      rfl
    have hjac_mem : (evalSP a (spSub (spMul a jacInv (spDet a b (spJacMat a b rels)))
        (spConst a tJac)) : MvPolynomial (Fin a) R) ∈ J :=
      (spInIdealZLoc_iff p a _ rels).mp ⟨sJac, jacCofs, hJac⟩
    obtain ⟨utJ, hutJ⟩ := zNotDvd_isUnit p tJac htJac
    have hjac_unit : IsUnit Pre.jacobian := by
      rw [Pre.jacobian_eq_jacobiMatrix_det, hjac_det, halgG]
      have h0 : mkB (evalSP a (spSub (spMul a jacInv (spDet a b (spJacMat a b rels)))
          (spConst a tJac))) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hjac_mem
      rw [evalSP_sub, evalSP_mul, evalSP_const, map_sub, map_mul, sub_eq_zero] at h0
      have h0' : mkB (evalSP a jacInv) * mkB (evalSP a (spDet a b (spJacMat a b rels))) =
          algebraMap R B (utJ : R) := by
        refine h0.trans ?_
        have ht_eq : (tJac : R) = (utJ : R) := by simpa [eq_intCast] using hutJ.symm
        simp only [eq_intCast, ht_eq]; rfl
      refine IsUnit.of_mul_eq_one (algebraMap R B (↑utJ⁻¹ : R) * mkB (evalSP a jacInv)) ?_
      calc mkB (evalSP a (spDet a b (spJacMat a b rels))) *
              (algebraMap R B (↑utJ⁻¹ : R) * mkB (evalSP a jacInv))
          = algebraMap R B (↑utJ⁻¹ : R) *
              (mkB (evalSP a jacInv) * mkB (evalSP a (spDet a b (spJacMat a b rels)))) := by ring
        _ = algebraMap R B (↑utJ⁻¹ : R) * algebraMap R B (utJ : R) := by rw [h0']
        _ = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    let Sub : Algebra.SubmersivePresentation R B (Fin a) (Fin b) :=
      { toPreSubmersivePresentation := Pre, jacobian_isUnit := hjac_unit }
    have : Algebra.IsStandardSmooth R B := Sub.isStandardSmooth
    exact inferInstance
  -- Step 2: Construct `R`-algebra isomorphism `B ≃ₐ[R] Lg` from `Ps` and `Qs`!
  have htoL_eq : ∀ q : MvPolynomial (Fin N) R,
      toL q = algebraMap Ak Lg (Ideal.Quotient.mk Ik q) := fun q => by
    simp only [toL, mkA, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']; rfl
  have hg_unit : IsUnit (toL (evalSP N g)) := by
    rw [htoL_eq]
    exact IsLocalization.Away.algebraMap_isUnit gA
  obtain ⟨ug, hug⟩ := hg_unit
  let φ0 : MvPolynomial (Fin a) R →ₐ[R] Lg :=
    MvPolynomial.aeval fun j : Fin a => toL (evalSP N (Ps.getD j.1 [])) * (↑(ug ^ d)⁻¹ : Lg)
  have hφ0_J : ∀ q ∈ J, φ0 q = 0 := by
    intro q hq
    dsimp only [J] at hq; rw [sp_list_ideal_eq, hrels_len] at hq
    refine Submodule.span_induction ?_ (map_zero φ0)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun c x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hq
    rintro _ ⟨i, rfl⟩
    have hi := hRel i.1 i.2
    have hmem : (evalSP N (spMul N (spPow N g (relWit.getD i.1 (0, 0, [])).1)
        (spSubstFrac a N (rels.getD i.1 []) Ps g d)) : MvPolynomial (Fin N) R) ∈ Ik :=
      (spInIdealZLoc_iff p N _ chartGens).mp ⟨_, _, hi⟩
    have h0 : toL (evalSP N (spMul N (spPow N g (relWit.getD i.1 (0, 0, [])).1)
        (spSubstFrac a N (rels.getD i.1 []) Ps g d))) = 0 := by
      rw [htoL_eq]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    rw [evalSP_mul, evalSP_pow, map_mul, map_pow, ← hug,
      evalSP_substFrac a N (rels.getD i.1 []) Ps g d toL ug hug.symm] at h0
    set e := (relWit.getD i.1 (0, 0, [])).1
    set D := spMaxDeg a (rels.getD i.1 [])
    have hcan := congr_arg (fun z => (↑(ug ^ D)⁻¹ : Lg) ^ d * ((↑ug⁻¹ : Lg) ^ e * z)) h0
    have hu1 : (↑ug⁻¹ : Lg) ^ e * ((ug : Lg) ^ e * ((ug : Lg) ^ (d * D) *
        φ0 (evalSP a (rels.getD i.1 [])))) =
        (ug : Lg) ^ (d * D) * φ0 (evalSP a (rels.getD i.1 [])) := by
      rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
    have hu2 : (↑(ug ^ D)⁻¹ : Lg) ^ d * ((ug : Lg) ^ (d * D) *
        φ0 (evalSP a (rels.getD i.1 []))) = φ0 (evalSP a (rels.getD i.1 [])) := by
      rw [← mul_assoc, mul_comm d D, pow_mul]
      have : (↑(ug ^ D)⁻¹ : Lg) ^ d * ((ug : Lg) ^ D) ^ d = 1 := by
        rw [← mul_pow]; change ((↑(ug ^ D)⁻¹ : Lg) * (ug ^ D : Lg)) ^ d = 1
        rw [← Units.val_pow_eq_pow_val, Units.inv_mul, one_pow]
      rw [this, one_mul]
    rwa [mul_zero, mul_zero, hu1, hu2] at hcan
  let φ : B →ₐ[R] Lg := Ideal.Quotient.liftₐ J φ0 hφ0_J
  -- Backward map `ψ : Lg →ₐ[R] B`
  obtain ⟨utQ_R, hutQ_R⟩ := zNotDvd_isUnit p tQ htQ
  let utQ : Bˣ := Units.map (algebraMap R B).toMonoidHom utQ_R
  have hutQ : mkB (evalSP a (spConst a tQ)) = (utQ : B) := by
    rw [evalSP_const]
    have ht_eq : (tQ : R) = (utQ_R : R) := by simpa [eq_intCast] using hutQ_R.symm
    simp only [eq_intCast, ht_eq]; rfl
  let ψ_poly : MvPolynomial (Fin N) R →ₐ[R] B :=
    MvPolynomial.aeval fun l : Fin N => mkB (evalSP a (Qs.getD l.1 [])) * (↑(utQ ^ 1)⁻¹ : B)
  have hψ_subst : ∀ f : SPolyZ,
      mkB (evalSP a (spSubstFrac N a f Qs (spConst a tQ) 1)) =
        (utQ : B) ^ spMaxDeg N f * ψ_poly (evalSP N f) := fun f => by
    have hs := evalSP_substFrac (R := R) (S := B) N a f Qs (spConst a tQ) 1 mkB utQ hutQ
    simpa only [one_mul] using hs
  have hψ_Ik : ∀ q ∈ Ik, ψ_poly q = 0 := by
    intro q hq
    dsimp only [Ik] at hq; rw [sp_list_ideal_eq] at hq
    refine Submodule.span_induction ?_ (map_zero ψ_poly)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun c x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hq
    rintro _ ⟨idx, rfl⟩
    have hmem : (evalSP a (spSubstFrac N a (chartGens.getD idx.1 []) Qs (spConst a tQ) 1) :
        MvPolynomial (Fin a) R) ∈ J :=
      (spInIdealZLoc_iff p a _ rels).mp ⟨_, _, hChart idx.1 idx.2⟩
    have h0 : mkB (evalSP a (spSubstFrac N a (chartGens.getD idx.1 []) Qs (spConst a tQ) 1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [hψ_subst] at h0
    have hcan := congr_arg (fun z => (↑utQ⁻¹ : B) ^ spMaxDeg N (chartGens.getD idx.1 []) * z) h0
    rw [← mul_assoc, ← mul_pow (↑utQ⁻¹ : B) (utQ : B), Units.inv_mul, one_pow,
      one_mul, mul_zero] at hcan
    exact hcan
  let ψ0 : Ak →ₐ[R] B := Ideal.Quotient.liftₐ Ik ψ_poly hψ_Ik
  have hψ0_g_unit : IsUnit (ψ0 gA) := by
    have hmem : (evalSP a (spSub (spMul a gInv (spSubstFrac N a g Qs (spConst a tQ) 1))
        (spConst a tG)) : MvPolynomial (Fin a) R) ∈ J :=
      (spInIdealZLoc_iff p a _ rels).mp ⟨sG, gInvCofs, hG⟩
    obtain ⟨utG, hutG⟩ := zNotDvd_isUnit p tG htG
    have h0 : mkB (evalSP a (spSub (spMul a gInv (spSubstFrac N a g Qs (spConst a tQ) 1))
        (spConst a tG))) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [evalSP_sub, evalSP_mul, evalSP_const, map_sub, map_mul, sub_eq_zero, hψ_subst g] at h0
    have h0' : mkB (evalSP a gInv) * ((utQ : B) ^ spMaxDeg N g * ψ_poly (evalSP N g)) =
        algebraMap R B (utG : R) := by
      refine h0.trans ?_
      have ht_eq : (tG : R) = (utG : R) := by simpa [eq_intCast] using hutG.symm
      simp only [eq_intCast, ht_eq]; rfl
    refine IsUnit.of_mul_eq_one
      (algebraMap R B (↑utG⁻¹ : R) * mkB (evalSP a gInv) * (utQ : B) ^ spMaxDeg N g) ?_
    change ψ_poly (evalSP N g) * _ = 1
    calc ψ_poly (evalSP N g) *
            (algebraMap R B (↑utG⁻¹ : R) * mkB (evalSP a gInv) * (utQ : B) ^ spMaxDeg N g)
        = algebraMap R B (↑utG⁻¹ : R) *
            (mkB (evalSP a gInv) * ((utQ : B) ^ spMaxDeg N g * ψ_poly (evalSP N g))) := by ring
      _ = algebraMap R B (↑utG⁻¹ : R) * algebraMap R B (utG : R) := by rw [h0']
      _ = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  obtain ⟨ψ, hψ_alg⟩ := away_lift_algHom (R := R) (A := Ak) (L := Lg) (B := B) gA ψ0 hψ0_g_unit
  have hψ_toL : ∀ q : MvPolynomial (Fin N) R, ψ (toL q) = ψ_poly q := fun q => hψ_alg (mkA q)
  -- Round-trip 1: `φ.comp ψ = AlgHom.id R Lg`
  have hrt1 : φ.comp ψ = AlgHom.id R Lg := by
    apply IsLocalization.algHom_ext (Submonoid.powers gA)
    have hpoly : (φ.comp ψ).comp toL = toL := by
      refine MvPolynomial.algHom_ext fun l : Fin N => ?_
      simp only [AlgHom.comp_apply, hψ_toL, ψ_poly, MvPolynomial.aeval_X, pow_one, map_mul]
      have hmem := (spInIdealZLoc_iff p N _ chartGens).mp ⟨_, _, hRt1 l.1 l.2⟩
      have h0 : toL (evalSP N (spMul N (spPow N g (rt1Wit.getD l.1 (0, 0, [])).1)
          (spSub (spSubstFrac a N (Qs.getD l.1 []) Ps g d)
            (spScale tQ (spMul N (spPow N g (d * spMaxDeg a (Qs.getD l.1 [])))
              (spVar N l.1)))))) = 0 := by
        rw [htoL_eq]
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
      set Ql := Qs.getD l.1 []
      set Dl := spMaxDeg a Ql
      set el := (rt1Wit.getD l.1 (0, 0, [])).1
      rw [evalSP_mul, evalSP_pow, evalSP_sub, evalSP_scale, evalSP_mul, evalSP_pow,
        evalSP_var N l, map_mul, map_pow, ← hug, map_sub,
        evalSP_substFrac a N Ql Ps g d toL ug hug.symm, map_mul, map_mul, map_pow, ← hug] at h0
      have hsub : (ug : Lg) ^ (d * Dl) * φ0 (evalSP a Ql) =
          toL (MvPolynomial.C (tQ : R)) *
            ((ug : Lg) ^ (d * Dl) * toL (MvPolynomial.X l)) := by
        apply sub_eq_zero.mp
        exact (ug ^ el).mul_right_inj.mp (by
          simp only [Units.val_pow_eq_pow_val, mul_zero]
          exact h0)
      have hsub2 : φ0 (evalSP a Ql) =
          algebraMap R Lg (utQ_R : R) * toL (MvPolynomial.X l) := by
        apply (ug ^ (d * Dl)).mul_right_inj.mp
        have hctQ : toL (MvPolynomial.C (tQ : R)) = algebraMap R Lg (utQ_R : R) := by
          have hu' : (utQ_R : R) = (tQ : R) := by simpa only [eq_intCast] using hutQ_R
          rw [← hu']; rfl
        rw [Units.val_pow_eq_pow_val, hsub, hctQ]; ring
      have hφ_inv : φ (↑utQ⁻¹ : B) = algebraMap R Lg (↑utQ_R⁻¹ : R) := by
        change φ (algebraMap R B (↑utQ_R⁻¹ : R)) = _
        exact φ.commutes _
      change φ0 (evalSP a Ql) * φ (↑utQ⁻¹ : B) = toL (MvPolynomial.X l)
      rw [hsub2, hφ_inv]
      calc algebraMap R Lg (utQ_R : R) * toL (MvPolynomial.X l) * algebraMap R Lg (↑utQ_R⁻¹ : R)
          = (algebraMap R Lg (utQ_R : R) * algebraMap R Lg (↑utQ_R⁻¹ : R)) *
              toL (MvPolynomial.X l) := by ring
        _ = toL (MvPolynomial.X l) := by rw [← map_mul, Units.mul_inv, map_one, one_mul]
    ext x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact AlgHom.congr_fun hpoly q
  -- Round-trip 2: `ψ.comp φ = AlgHom.id R B`
  have hrt2 : ψ.comp φ = AlgHom.id R B := by
    have hpoly : (ψ.comp φ).comp mkB = mkB := by
      refine MvPolynomial.algHom_ext fun j : Fin a => ?_
      simp only [AlgHom.comp_apply]
      have hφX : φ (mkB (MvPolynomial.X j)) =
          toL (evalSP N (Ps.getD j.1 [])) * (↑(ug ^ d)⁻¹ : Lg) := MvPolynomial.aeval_X _ j
      rw [hφX]
      have hmem := (spInIdealZLoc_iff p a _ rels).mp ⟨_, _, hRt2 j.1 j.2⟩
      have h0 : mkB (evalSP a _) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      set Pj := Ps.getD j.1 []
      set DP := spMaxDeg N Pj
      set Dg := spMaxDeg N g
      rw [evalSP_sub, map_sub, sub_eq_zero, evalSP_mul, evalSP_pow, map_mul, map_pow, hutQ,
        hψ_subst Pj, evalSP_mul, evalSP_mul, evalSP_pow, evalSP_pow, evalSP_var a j,
        map_mul, map_mul, map_pow, map_pow, hutQ, hψ_subst g] at h0
      have heq1 : (utQ : B) ^ (DP + d * Dg) * ψ_poly (evalSP N Pj) =
          (utQ : B) ^ (DP + d * Dg) * (ψ_poly (evalSP N g) ^ d * mkB (MvPolynomial.X j)) := by
        calc (utQ : B) ^ (DP + d * Dg) * ψ_poly (evalSP N Pj)
            = (utQ : B) ^ (d * Dg) * ((utQ : B) ^ DP * ψ_poly (evalSP N Pj)) := by
              rw [pow_add]; ring
          _ = (utQ : B) ^ DP * ((utQ : B) ^ Dg * ψ_poly (evalSP N g)) ^ d *
                mkB (MvPolynomial.X j) := h0
          _ = (utQ : B) ^ (DP + d * Dg) * (ψ_poly (evalSP N g) ^ d * mkB (MvPolynomial.X j)) := by
              rw [pow_add, mul_comm d Dg, pow_mul]; ring
      have heq2 : ψ_poly (evalSP N Pj) = ψ_poly (evalSP N g) ^ d * mkB (MvPolynomial.X j) :=
        (utQ ^ (DP + d * Dg)).mul_right_inj.mp (by simpa only [Units.val_pow_eq_pow_val] using heq1)
      have hinv : ψ_poly (evalSP N g) ^ d * ψ (↑(ug ^ d)⁻¹ : Lg) = 1 := by
        have h1 : ψ_poly (evalSP N g) ^ d = ψ ((ug ^ d : Lgˣ) : Lg) := by
          rw [Units.val_pow_eq_pow_val, hug, map_pow, hψ_toL]
        rw [h1, ← map_mul, Units.mul_inv, map_one]
      rw [map_mul, hψ_toL, heq2, mul_right_comm (ψ_poly (evalSP N g) ^ d), hinv, one_mul]
    ext y
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact AlgHom.congr_fun hpoly q
  let eBL : B ≃ₐ[R] Lg := AlgEquiv.ofAlgHom φ ψ hrt1 hrt2
  exact smooth_of_algEquiv hB_smooth eBL

/-- Extend an injection `f : Fin b → ι` (with `Fintype.card ι = a`) to `e : Fin a ≃ ι` satisfying
`e (Fin.castLE hba i) = f i`. -/
private lemma extend_fin_inj {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ℕ}
    (ha : Fintype.card ι = a) (f : Fin b → ι) (hf : Function.Injective f) :
    ∃ (hba : b ≤ a) (e : Fin a ≃ ι), ∀ i : Fin b, e (Fin.castLE hba i) = f i := by
  have hba : b ≤ a := by
    rw [← ha, ← Fintype.card_fin b]
    exact Fintype.card_le_of_injective f hf
  let S : Finset ι := Finset.univ.image f
  have hS_card : S.card = b := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let Sc : Finset ι := Finset.univ \ S
  have hSc_card : Fintype.card {x // x ∈ Sc} = a - b := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, ha, hS_card]
  let ec : Fin (a - b) ≃ {x // x ∈ Sc} := (Fintype.equivFinOfCardEq hSc_card).symm
  let fn : Fin a → ι := fun j =>
    if hj : j.1 < b then f ⟨j.1, hj⟩ else (ec ⟨j.1 - b, by omega⟩).1
  have hfn_inj : Function.Injective fn := by
    intro j₁ j₂ h
    dsimp only [fn] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (by simpa using congr_arg Fin.val (hf h))
    · have hm1 : f ⟨j₁.1, h1⟩ ∈ S := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      have hm2 : (ec ⟨j₂.1 - b, by omega⟩).1 ∉ S :=
        (Finset.mem_sdiff.mp (ec ⟨j₂.1 - b, by omega⟩).2).2
      exact (hm2 (h ▸ hm1)).elim
    · have hm2 : f ⟨j₂.1, h2⟩ ∈ S := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      have hm1 : (ec ⟨j₁.1 - b, by omega⟩).1 ∉ S :=
        (Finset.mem_sdiff.mp (ec ⟨j₁.1 - b, by omega⟩).2).2
      exact (hm1 (h.symm ▸ hm2)).elim
    · have heq := congr_arg Fin.val (ec.injective (Subtype.ext h))
      dsimp only at heq
      exact Fin.ext (by omega)
  have hbij : Function.Bijective fn :=
    (Fintype.bijective_iff_injective_and_card fn).mpr ⟨hfn_inj, by rw [Fintype.card_fin, ha]⟩
  exact ⟨hba, Equiv.ofBijective fn hbij, fun i => dif_pos i.2⟩

/-- Soundness and completeness of `checkChartSmooth` over `ZLoc p`. -/
private lemma away_mk'_spec {A : Type} [CommRing A] (x y : A) (m : ℕ) :
    IsLocalization.mk' (Localization.Away x) y (⟨x ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers x) *
      algebraMap A (Localization.Away x) (x ^ m) =
    algebraMap A (Localization.Away x) y :=
  IsLocalization.mk'_spec (Localization.Away x) y (⟨x ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers x)

private lemma away_self_isUnit {A : Type} [CommRing A] (x : A) :
    IsUnit (algebraMap A (Localization.Away x) x) :=
  IsLocalization.Away.algebraMap_isUnit x

private lemma away_eq_zero_pow {A : Type} [CommRing A] (x a : A)
    (h : algebraMap A (Localization.Away x) a = 0) : ∃ e : ℕ, x ^ e * a = 0 := by
  have h' : algebraMap A (Localization.Away x) a = algebraMap A (Localization.Away x) 0 := by
    rw [h, map_zero]
  obtain ⟨⟨_, e, rfl⟩, he⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers x) (Localization.Away x)).mp h'
  exact ⟨e, by simpa only [mul_zero] using he⟩

private lemma exists_submersive_spoly_zloc (p : ℕ) [Fact p.Prime]
    {Lx : Type} [CommRing Lx] [Algebra (ZLoc p) Lx]
    (hstd : Algebra.IsStandardSmooth (ZLoc p) Lx) :
    ∃ (a b : ℕ) (rels : List SPolyZ) (sJac tJac : ℤ) (jacInv : SPolyZ)
      (jacCofs : List SPolyZ),
      b ≤ a ∧ rels.length = b ∧ zNotDvd p tJac = true ∧
      spInIdealZLoc p a sJac
        (spSub (spMul a jacInv (spDet a b (spJacMat a b rels))) (spConst a tJac))
        rels jacCofs = true ∧
      Nonempty ((MvPolynomial (Fin a) (ZLoc p) ⧸
        (Ideal.span { q | ∃ r ∈ rels, q = evalSP a r } :
          Ideal (MvPolynomial (Fin a) (ZLoc p)))) ≃ₐ[ZLoc p] Lx) := by
  classical
  let R := ZLoc p
  obtain ⟨ι, σ, hfin_ι, hfin_σ, ⟨SP⟩⟩ := hstd.out
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  let a : ℕ := Fintype.card ι
  let b : ℕ := Fintype.card σ
  let eσ : Fin b ≃ σ := (Fintype.equivFin σ).symm
  obtain ⟨hba, eι, heι⟩ :=
    extend_fin_inj (a := a) rfl (SP.map ∘ eσ) (SP.map_inj.comp eσ.injective)
  let relR : Fin b → MvPolynomial (Fin a) R :=
    fun i => MvPolynomial.rename eι.symm (SP.relation (eσ i))
  choose trel relSp htrel hrelSp using fun i => clear_zloc_poly p a (relR i)
  let rels : List SPolyZ :=
    (List.range b).map fun i => if hi : i < b then relSp ⟨i, hi⟩ else []
  have hrels_len : rels.length = b := by simp [rels]
  have hrels_get : ∀ i : Fin b, rels.getD i.1 [] = relSp i := fun i => by
    simp [rels, i.2]
  let J : Ideal (MvPolynomial (Fin a) R) :=
    Ideal.span { q | ∃ r ∈ rels, q = evalSP a r }
  have hJ_eq : J = Ideal.span (Set.range relR) := by
    dsimp only [J]; rw [sp_list_ideal_eq]
    apply le_antisymm <;> rw [Ideal.span_le]
    · rintro _ ⟨idx, rfl⟩
      let i : Fin b := ⟨idx.1, hrels_len ▸ idx.2⟩
      dsimp only
      rw [show rels.getD idx.1 [] = rels.getD i.1 [] from rfl, hrels_get i, hrelSp i]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      obtain ⟨ui, hui⟩ := zNotDvd_isUnit p (trel i) (htrel i)
      have hmem : (evalSP a (rels.getD i.1 []) : MvPolynomial (Fin a) R) ∈
          Ideal.span (Set.range fun idx : Fin rels.length => evalSP a (rels.getD idx.1 [])) :=
        Ideal.subset_span ⟨⟨i.1, hrels_len.symm ▸ i.2⟩, rfl⟩
      rw [hrels_get i, hrelSp i, ← hui] at hmem
      have hinv := Ideal.mul_mem_left _ (MvPolynomial.C (↑ui⁻¹ : R)) hmem
      rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hinv
  let B := MvPolynomial (Fin a) R ⧸ J
  let renEquiv : MvPolynomial (Fin a) R ≃ₐ[R] MvPolynomial ι R :=
    MvPolynomial.renameEquiv R eι
  have hJ_ker : J = RingHom.ker ((IsScalarTower.toAlgHom R SP.Ring Lx).comp
      renEquiv.toAlgHom).toRingHom := by
    rw [hJ_eq]
    ext q
    change q ∈ Ideal.span (Set.range relR) ↔ algebraMap SP.Ring Lx (renEquiv q) = 0
    have hker : algebraMap SP.Ring Lx (renEquiv q) = 0 ↔
        renEquiv q ∈ Ideal.span (Set.range SP.relation) := by
      rw [SP.span_range_relation_eq_ker]; rfl
    rw [hker]
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv => by rw [map_add]; exact add_mem hu hv)
        (fun c u _ hu => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hu) hq
      rintro _ ⟨i, rfl⟩
      have hr : renEquiv (relR i) = SP.relation (eσ i) := by
        simp [renEquiv, relR, MvPolynomial.rename_rename]
      rw [hr]; exact Ideal.subset_span ⟨eσ i, rfl⟩
    · have hq' := Ideal.mem_map_of_mem renEquiv.symm.toAlgHom.toRingHom hq
      have hq' : q ∈ Ideal.map renEquiv.symm.toAlgHom.toRingHom
          (Ideal.span (Set.range SP.relation)) := by simpa using hq'
      rw [Ideal.map_span] at hq'
      refine Ideal.span_mono ?_ hq'
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      obtain ⟨i, rfl⟩ := eσ.surjective s
      exact ⟨i, rfl⟩
  have hsurj_BLx : Function.Surjective
      ((IsScalarTower.toAlgHom R SP.Ring Lx).comp renEquiv.toAlgHom) :=
    SP.algebraMap_surjective.comp renEquiv.surjective
  let eBLx : B ≃ₐ[R] Lx :=
    (Ideal.quotientEquivAlgOfEq R hJ_ker).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj_BLx)
  have heBLx_mk : ∀ q : MvPolynomial (Fin a) R,
      eBLx (Ideal.Quotient.mk J q) = algebraMap SP.Ring Lx (renEquiv q) := fun _ => rfl
  have hjac_isUnit : IsUnit (Ideal.Quotient.mk J
      (evalSP a (spDet a b (spJacMat a b rels)) : MvPolynomial (Fin a) R)) := by
    apply (MulEquiv.isUnit_map eBLx.toMulEquiv).mp
    change IsUnit (eBLx (Ideal.Quotient.mk J _))
    rw [heBLx_mk, evalSP_det]
    have hmat_eq : (Matrix.of fun i j : Fin b =>
        (evalSP a (((spJacMat a b rels).getD i.1 []).getD j.1 []) :
          MvPolynomial (Fin a) R)) =
        Matrix.diagonal (fun i : Fin b => MvPolynomial.C (algebraMap ℤ R (trel i))) *
          Matrix.of (fun i j : Fin b =>
            MvPolynomial.pderiv (Fin.castLE hba j) (relR i)) := by
      apply Matrix.ext; intro i j
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · have hm : ((spJacMat a b rels).getD i.1 []).getD j.1 [] =
            spPderiv a j.1 (relSp i) := by
          simp only [spJacMat, getD_map_range _ _ _ i.1 i.2, getD_map_range _ _ _ j.1 j.2,
            hrels_get i]
        have hpd : (evalSP a (spPderiv a j.1 (relSp i)) : MvPolynomial (Fin a) R) =
            MvPolynomial.pderiv (Fin.castLE hba j) (evalSP a (relSp i)) :=
          evalSP_pderiv a (Fin.castLE hba j) (relSp i)
        rw [Matrix.of_apply, hm, hpd, hrelSp i,
          Matrix.diagonal_apply_eq, Matrix.of_apply, Derivation.leibniz,
          MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]
      · intro l _ hli; rw [Matrix.diagonal_apply_ne _ (Ne.symm hli), zero_mul]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hmat_eq, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_mul]
    refine IsUnit.mul ?_ ?_
    · rw [map_prod, map_prod]
      refine Finset.prod_induction _ IsUnit
        (fun _ _ ha hb => ha.mul hb) isUnit_one fun i _ => ?_
      simpa using (zNotDvd_isUnit p (trel i) (htrel i)).map (algebraMap R Lx)
    · have hren_pderiv : ∀ (i j : Fin b),
          renEquiv (MvPolynomial.pderiv (Fin.castLE hba j) (relR i)) =
            SP.jacobiMatrix (eσ j) (eσ i) := by
        intro i j
        rw [SP.jacobiMatrix_apply]
        have hrel_back : SP.relation (eσ i) = renEquiv (relR i) := by
          simp [renEquiv, relR, MvPolynomial.rename_rename]
        have hmap_ij : SP.map (eσ j) = eι (Fin.castLE hba j) := (heι j).symm
        rw [hrel_back, hmap_ij]
        change MvPolynomial.rename eι (MvPolynomial.pderiv _ _) =
          MvPolynomial.pderiv (eι _) (MvPolynomial.rename eι _)
        exact (MvPolynomial.pderiv_rename eι.injective _ _).symm
      have hren_det : renEquiv (Matrix.det (Matrix.of fun i j : Fin b =>
          MvPolynomial.pderiv (Fin.castLE hba j) (relR i))) =
          SP.jacobiMatrix.det :=
        (RingHom.map_det renEquiv.toAlgHom.toRingHom _).trans (by
          have hm : (RingHom.mapMatrix renEquiv.toAlgHom.toRingHom)
              (Matrix.of fun i j : Fin b =>
                MvPolynomial.pderiv (Fin.castLE hba j) (relR i)) =
              (SP.jacobiMatrix.submatrix eσ eσ).transpose := by
            apply Matrix.ext; intro i j; exact hren_pderiv i j
          rw [hm, Matrix.det_transpose, Matrix.det_submatrix_equiv_self eσ])
      rw [hren_det, ← SP.jacobian_eq_jacobiMatrix_det]
      exact SP.jacobian_isUnit
  obtain ⟨uJac, huJac⟩ := hjac_isUnit
  obtain ⟨jacInvR, hjacInvR⟩ := Ideal.Quotient.mk_surjective (↑uJac⁻¹ : B)
  obtain ⟨tJac, jacInv, htJac, hjacInv⟩ := clear_zloc_poly p a jacInvR
  have hjac_in : (evalSP a (spSub (spMul a jacInv (spDet a b (spJacMat a b rels)))
      (spConst a tJac)) : MvPolynomial (Fin a) R) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, evalSP_sub, evalSP_mul, evalSP_const,
      map_sub, map_mul, hjacInv, map_mul, hjacInvR, ← huJac, mul_assoc, Units.inv_mul,
      mul_one]; simp only [eq_intCast, sub_self]
  obtain ⟨sJac, jacCofs, hJac_ok⟩ := (spInIdealZLoc_iff p a _ rels).mpr hjac_in
  exact ⟨a, b, rels, sJac, tJac, jacInv, jacCofs, hba, hrels_len, htJac, hJac_ok, ⟨eBLx⟩⟩

private lemma exists_smoothPatch_fwd (p : ℕ) [Fact p.Prime] (N a : ℕ)
    (Ik : Ideal (MvPolynomial (Fin N) (ZLoc p)))
    (J : Ideal (MvPolynomial (Fin a) (ZLoc p)))
    (x : MvPolynomial (Fin N) (ZLoc p) ⧸ Ik)
    (eBLx : (MvPolynomial (Fin a) (ZLoc p) ⧸ J) ≃ₐ[ZLoc p] Localization.Away x) :
    ∃ (g : SPolyZ) (uTot : (ZLoc p)ˣ) (ug : (Localization.Away x)ˣ)
      (d : ℕ) (Ps : List SPolyZ),
      Ps.length = a ∧
      Ideal.Quotient.mk Ik (evalSP N g) =
        algebraMap (ZLoc p) (MvPolynomial (Fin N) (ZLoc p) ⧸ Ik) (uTot : ZLoc p) * x ∧
      (ug : Localization.Away x) =
        IsScalarTower.toAlgHom (ZLoc p) (MvPolynomial (Fin N) (ZLoc p) ⧸ Ik)
          (Localization.Away x) (Ideal.Quotient.mk Ik (evalSP N g)) ∧
      ∀ j : Fin a, eBLx (Ideal.Quotient.mk J (MvPolynomial.X j)) =
        IsScalarTower.toAlgHom (ZLoc p) (MvPolynomial (Fin N) (ZLoc p) ⧸ Ik)
          (Localization.Away x) (Ideal.Quotient.mk Ik (evalSP N (Ps.getD j.1 []))) *
          (↑(ug ^ d)⁻¹ : Localization.Away x) := by
  classical
  let R := ZLoc p
  let Ak := MvPolynomial (Fin N) R ⧸ Ik
  let Lx := Localization.Away x
  let akToLx : Ak →ₐ[R] Lx := IsScalarTower.toAlgHom R Ak Lx
  obtain ⟨gR, hgR⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨tg0, g0, htg0, hg0⟩ := clear_zloc_poly p N gR
  obtain ⟨ug0, hug0⟩ := zNotDvd_isUnit p tg0 htg0
  let g0A : Ak := Ideal.Quotient.mk Ik (evalSP N g0)
  have hg0A : g0A = algebraMap R Ak (ug0 : R) * x := by
    change Ideal.Quotient.mk Ik (evalSP N g0) = _
    rw [hg0, map_mul, hgR, ← hug0]; rfl
  have hfwd_el : ∀ j : Fin a, ∃ (m : ℕ) (pR : MvPolynomial (Fin N) R),
      eBLx (Ideal.Quotient.mk J (MvPolynomial.X j)) * akToLx (g0A ^ m) =
        akToLx (Ideal.Quotient.mk Ik pR) := by
    intro j
    obtain ⟨yA, ⟨_, m, rfl⟩, hy⟩ :=
      IsLocalization.exists_mk'_eq (Submonoid.powers x)
        (eBLx (Ideal.Quotient.mk J (MvPolynomial.X j)))
    obtain ⟨pR, hpR⟩ := Ideal.Quotient.mk_surjective (algebraMap R Ak (ug0 : R) ^ m * yA)
    refine ⟨m, pR, ?_⟩
    have hmk : eBLx (Ideal.Quotient.mk J (MvPolynomial.X j)) *
        akToLx (x ^ m) = akToLx yA := by
      rw [← hy]; exact away_mk'_spec x yA m
    rw [hpR, hg0A, mul_pow (algebraMap R Ak (ug0 : R)) x, map_mul, map_mul,
      mul_comm (akToLx (algebraMap R Ak (ug0 : R) ^ m)) (akToLx (x ^ m)),
      ← mul_assoc, hmk, mul_comm]
  choose mfwd pfwdR hpfwdR using hfwd_el
  let d : ℕ := (Finset.univ.sup mfwd) + 1
  have hd_pos : 1 ≤ d := Nat.succ_pos _
  let pfwdR' : Fin a → MvPolynomial (Fin N) R :=
    fun j => pfwdR j * evalSP N g0 ^ (d - mfwd j)
  obtain ⟨tP, pSp0, htP, hpSp0⟩ := clear_zloc_poly_family p N a pfwdR'
  obtain ⟨utP, hutP⟩ := zNotDvd_isUnit p tP htP
  let g : SPolyZ := spScale tP g0
  let Ps : List SPolyZ :=
    (List.range a).map fun j =>
      if hj : j < a then spScale (tP ^ (d - 1)) (pSp0 ⟨j, hj⟩) else []
  have hPs_len : Ps.length = a := by simp [Ps]
  have hPs_get : ∀ j : Fin a, Ps.getD j.1 [] = spScale (tP ^ (d - 1)) (pSp0 j) :=
    fun j => by simp [Ps, j.2]
  let gA : Ak := Ideal.Quotient.mk Ik (evalSP N g)
  let uTot : Rˣ := utP * ug0
  have hgA_eq : gA = algebraMap R Ak (uTot : R) * x := by
    change Ideal.Quotient.mk Ik (evalSP N (spScale tP g0)) = _
    rw [evalSP_scale, map_mul]
    have hc : Ideal.Quotient.mk Ik (MvPolynomial.C (tP : R)) =
        algebraMap R Ak (utP : R) := by
      have hu' : (utP : R) = (tP : R) := by simpa only [eq_intCast] using hutP
      rw [← hu']; rfl
    simp only [eq_intCast]
    rw [hc, show Ideal.Quotient.mk Ik (evalSP N g0) = g0A from rfl,
      hg0A, ← mul_assoc, ← map_mul]; rfl
  have hgA_unit_Lx : IsUnit (akToLx gA) := by
    rw [hgA_eq, map_mul]
    exact ((uTot.isUnit.map (algebraMap R Ak)).map akToLx.toRingHom).mul
      (away_self_isUnit x)
  obtain ⟨ug, hug⟩ := hgA_unit_Lx
  have heBLx_X : ∀ j : Fin a,
      eBLx (Ideal.Quotient.mk J (MvPolynomial.X j)) =
        akToLx (Ideal.Quotient.mk Ik (evalSP N (Ps.getD j.1 []))) *
          (↑(ug ^ d)⁻¹ : Lx) := by
    intro j
    apply (ug ^ d).mul_left_inj.mp
    rw [mul_assoc, Units.inv_mul, mul_one, Units.val_pow_eq_pow_val, hug, ← map_pow]
    have hd_split : d = mfwd j + (d - mfwd j) :=
      (Nat.add_sub_of_le (le_trans (Finset.le_sup (Finset.mem_univ j))
        (Nat.le_succ _))).symm
    have hg_scale : gA = algebraMap R Ak (utP : R) * g0A := by
      change Ideal.Quotient.mk Ik (evalSP N (spScale tP g0)) = _
      have hu' : (utP : R) = (tP : R) := by simpa only [eq_intCast] using hutP
      rw [evalSP_scale, map_mul]; simp only [eq_intCast, ← hu']; rfl
    have hP_eval : Ideal.Quotient.mk Ik (evalSP N (Ps.getD j.1 [])) =
        algebraMap R Ak (utP : R) ^ d * Ideal.Quotient.mk Ik (pfwdR' j) := by
      have hu' : (utP : R) = (tP : R) := by simpa only [eq_intCast] using hutP
      rw [hPs_get j, evalSP_scale, hpSp0 j, ← mul_assoc, ← map_mul, map_mul]
      congr 1
      simp only [eq_intCast, ← hu', ← pow_succ, Nat.sub_add_cancel hd_pos, map_pow]; rfl
    rw [hP_eval, hg_scale, mul_pow (algebraMap R Ak (utP : R)) g0A, map_mul, map_mul,
      ← mul_assoc (eBLx _), mul_right_comm (eBLx _)]
    conv_lhs => rw [hd_split, pow_add, map_mul, ← mul_assoc]
    rw [hpfwdR j]
    simp only [pfwdR', map_mul, map_pow]
    have hup : akToLx (algebraMap R Ak (utP : R)) ^ d =
        akToLx (algebraMap R Ak (utP : R)) ^ mfwd j *
          akToLx (algebraMap R Ak (utP : R)) ^ (d - mfwd j) := by
      conv_lhs => rw [hd_split, pow_add]
    rw [hup]; dsimp only [g0A]; ring
  exact ⟨g, uTot, ug, d, Ps, hPs_len, hgA_eq, hug, heBLx_X⟩

private lemma exists_smoothPatch_rt1 (p : ℕ) [Fact p.Prime] (N a d : ℕ)
    {Lx : Type} [CommRing Lx] [Algebra (ZLoc p) Lx]
    (J : Ideal (MvPolynomial (Fin a) (ZLoc p)))
    (chartGens Ps Qs : List SPolyZ) (g : SPolyZ) (tQ : ℤ)
    (qSp : Fin N → SPolyZ) (qbwdR : Fin N → MvPolynomial (Fin a) (ZLoc p))
    (eBLx : (MvPolynomial (Fin a) (ZLoc p) ⧸ J) ≃ₐ[ZLoc p] Lx)
    (toLxPoly : MvPolynomial (Fin N) (ZLoc p) →ₐ[ZLoc p] Lx)
    (ug : Lxˣ) (htoLx_g : toLxPoly (evalSP N g) = (ug : Lx))
    (hφ_eq : MvPolynomial.aeval (R := ZLoc p)
      (fun j : Fin a => toLxPoly (evalSP N (Ps.getD j.1 [])) * (↑(ug ^ d)⁻¹ : Lx)) =
      eBLx.toAlgHom.comp (Ideal.Quotient.mkₐ (ZLoc p) J))
    (hQs_get : ∀ l : Fin N, Qs.getD l.1 [] = qSp l)
    (hqSp : ∀ l : Fin N, (evalSP a (qSp l) : MvPolynomial (Fin a) (ZLoc p)) =
      MvPolynomial.C (algebraMap ℤ (ZLoc p) tQ) * qbwdR l)
    (hqbwdR : ∀ l : Fin N, Ideal.Quotient.mk J (qbwdR l) =
      eBLx.symm (toLxPoly (MvPolynomial.X l)))
    (hzero : ∀ q : SPolyZ, toLxPoly (evalSP N q) = 0 →
      ∃ w : ℕ × ℤ × List SPolyZ,
        spInIdealZLoc p N w.2.1 (spMul N (spPow N g w.1) q) chartGens w.2.2 = true) :
    ∃ rt1Wit : List (ℕ × ℤ × List SPolyZ), ∀ l, l ∈ List.range N →
      spInIdealZLoc p N (rt1Wit.getD l (0, 0, [])).2.1
        (spMul N (spPow N g (rt1Wit.getD l (0, 0, [])).1)
          (spSub (spSubstFrac a N (Qs.getD l []) Ps g d)
            (spScale tQ (spMul N (spPow N g (d * spMaxDeg a (Qs.getD l [])))
              (spVar N l))))) chartGens (rt1Wit.getD l (0, 0, [])).2.2 = true := by
  classical
  let R := ZLoc p
  let B := MvPolynomial (Fin a) R ⧸ J
  have hmkC : Ideal.Quotient.mk J (MvPolynomial.C (tQ : R)) = algebraMap R B (tQ : R) := rfl
  have hrt1_ex : ∀ l : Fin N, ∃ w : ℕ × ℤ × List SPolyZ,
      spInIdealZLoc p N w.2.1
        (spMul N (spPow N g w.1)
          (spSub (spSubstFrac a N (Qs.getD l.1 []) Ps g d)
            (spScale tQ (spMul N (spPow N g (d * spMaxDeg a (Qs.getD l.1 [])))
              (spVar N l.1))))) chartGens w.2.2 = true := fun l => by
    refine hzero _ ?_
    set Ql := Qs.getD l.1 []
    set Dl := spMaxDeg a Ql
    have hsub_Ql : toLxPoly (evalSP N (spSubstFrac a N Ql Ps g d)) =
        (ug : Lx) ^ (d * Dl) * eBLx (Ideal.Quotient.mk J (evalSP a Ql)) :=
      (evalSP_substFrac (R := R) (S := Lx) a N Ql Ps g d toLxPoly ug htoLx_g).trans
        (congr_arg ((ug : Lx) ^ (d * Dl) * ·) (AlgHom.congr_fun hφ_eq (evalSP a Ql)))
    have hQl_eval : eBLx (Ideal.Quotient.mk J (evalSP a Ql)) =
        algebraMap R Lx (tQ : R) * toLxPoly (MvPolynomial.X l) := by
      change eBLx (Ideal.Quotient.mk J (evalSP a (Qs.getD l.1 []))) = _
      rw [hQs_get l, hqSp l, map_mul, map_mul, hqbwdR l, AlgEquiv.apply_symm_apply,
        eq_intCast, hmkC, eBLx.commutes (tQ : R)]
    have hsc : toLxPoly (evalSP N (spScale tQ (spMul N (spPow N g (d * Dl)) (spVar N l.1)))) =
        algebraMap R Lx (tQ : R) * ((ug : Lx) ^ (d * Dl) * toLxPoly (MvPolynomial.X l)) := by
      rw [evalSP_scale, evalSP_mul, evalSP_pow, evalSP_var N l, map_mul, map_mul, map_pow,
        htoLx_g, eq_intCast]
      exact congr_arg (· * _) (toLxPoly.commutes (tQ : R))
    rw [evalSP_sub, map_sub, hsub_Ql, hQl_eval, hsc]
    ring
  choose rt1W hrt1W using hrt1_ex
  let rt1Wit : List (ℕ × ℤ × List SPolyZ) :=
    (List.range N).map fun l => if hl : l < N then rt1W ⟨l, hl⟩ else (0, 0, [])
  refine ⟨rt1Wit, fun l hl => ?_⟩
  rw [List.mem_range] at hl
  have hw : rt1Wit.getD l (0, 0, []) = rt1W ⟨l, hl⟩ := by simp [rt1Wit, hl]
  rw [hw]; exact hrt1W ⟨l, hl⟩

private lemma exists_smoothPatch_rt2 (p : ℕ) [Fact p.Prime] (N a d : ℕ)
    {Lx : Type} [CommRing Lx] [Algebra (ZLoc p) Lx]
    (J : Ideal (MvPolynomial (Fin a) (ZLoc p)))
    (rels Ps Qs : List SPolyZ) (g : SPolyZ) (tQ : ℤ)
    (hJ : J = Ideal.span { q | ∃ r ∈ rels, q = evalSP a r })
    (eBLx : (MvPolynomial (Fin a) (ZLoc p) ⧸ J) ≃ₐ[ZLoc p] Lx)
    (toLxPoly : MvPolynomial (Fin N) (ZLoc p) →ₐ[ZLoc p] Lx)
    (ug : Lxˣ) (htoLx_g : toLxPoly (evalSP N g) = (ug : Lx))
    (utQ : (MvPolynomial (Fin a) (ZLoc p) ⧸ J)ˣ)
    (hutQ : Ideal.Quotient.mk J (evalSP a (spConst a tQ)) =
      (utQ : MvPolynomial (Fin a) (ZLoc p) ⧸ J))
    (hψ_sub : ∀ f : SPolyZ,
      Ideal.Quotient.mk J (evalSP a (spSubstFrac N a f Qs (spConst a tQ) 1)) =
        (utQ : MvPolynomial (Fin a) (ZLoc p) ⧸ J) ^ spMaxDeg N f *
          eBLx.symm (toLxPoly (evalSP N f)))
    (heBLx_X : ∀ j : Fin a, eBLx (Ideal.Quotient.mk J (MvPolynomial.X j)) =
      toLxPoly (evalSP N (Ps.getD j.1 [])) * (↑(ug ^ d)⁻¹ : Lx)) :
    ∃ rt2Wit : List (ℤ × List SPolyZ), ∀ j, j ∈ List.range a →
      spInIdealZLoc p a (rt2Wit.getD j (0, [])).1
        (spSub
          (spMul a (spPow a (spConst a tQ) (d * spMaxDeg N g))
            (spSubstFrac N a (Ps.getD j []) Qs (spConst a tQ) 1))
          (spMul a (spMul a (spPow a (spConst a tQ) (spMaxDeg N (Ps.getD j [])))
            (spPow a (spSubstFrac N a g Qs (spConst a tQ) 1) d)) (spVar a j)))
        rels (rt2Wit.getD j (0, [])).2 = true := by
  classical
  let R := ZLoc p
  let B := MvPolynomial (Fin a) R ⧸ J
  have hrt2_ex : ∀ j : Fin a, ∃ w : ℤ × List SPolyZ,
      spInIdealZLoc p a w.1
        (spSub
          (spMul a (spPow a (spConst a tQ) (d * spMaxDeg N g))
            (spSubstFrac N a (Ps.getD j.1 []) Qs (spConst a tQ) 1))
          (spMul a (spMul a (spPow a (spConst a tQ) (spMaxDeg N (Ps.getD j.1 [])))
            (spPow a (spSubstFrac N a g Qs (spConst a tQ) 1) d)) (spVar a j.1)))
        rels w.2 = true := fun j => by
    set Pj := Ps.getD j.1 []
    set DP := spMaxDeg N Pj
    set Dg := spMaxDeg N g
    have hmem : (evalSP a (spSub
        (spMul a (spPow a (spConst a tQ) (d * Dg))
          (spSubstFrac N a Pj Qs (spConst a tQ) 1))
        (spMul a (spMul a (spPow a (spConst a tQ) DP)
          (spPow a (spSubstFrac N a g Qs (spConst a tQ) 1) d)) (spVar a j.1))) :
        MvPolynomial (Fin a) R) ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, evalSP_sub, map_sub, sub_eq_zero,
        evalSP_mul, evalSP_pow, map_mul, map_pow, hutQ, hψ_sub Pj,
        evalSP_mul, evalSP_mul, evalSP_pow, evalSP_pow, evalSP_var a j,
        map_mul, map_mul, map_pow, map_pow, hutQ, hψ_sub g]
      have hPj_eq : eBLx.symm (toLxPoly (evalSP N Pj)) =
          eBLx.symm (toLxPoly (evalSP N g)) ^ d *
            Ideal.Quotient.mk J (MvPolynomial.X j) := by
        apply eBLx.injective
        rw [map_mul, map_pow, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
          heBLx_X j, htoLx_g, mul_comm (toLxPoly (evalSP N Pj)), ← mul_assoc]
        change _ = (ug ^ d : Lxˣ).1 * (↑(ug ^ d)⁻¹ : Lx) * _
        rw [Units.mul_inv, one_mul]
      rw [hPj_eq, mul_pow ((utQ : B) ^ Dg), ← pow_mul, mul_comm Dg d]; ring
    rw [hJ] at hmem
    obtain ⟨s, cofs, hs⟩ := (spInIdealZLoc_iff p a _ rels).mpr hmem
    exact ⟨(s, cofs), hs⟩
  choose rt2W hrt2W using hrt2_ex
  let rt2Wit : List (ℤ × List SPolyZ) :=
    (List.range a).map fun j => if hj : j < a then rt2W ⟨j, hj⟩ else (0, [])
  refine ⟨rt2Wit, fun j hj => ?_⟩
  rw [List.mem_range] at hj
  have hw : rt2Wit.getD j (0, []) = rt2W ⟨j, hj⟩ := by simp [rt2Wit, hj]
  rw [hw]; exact hrt2W ⟨j, hj⟩

private lemma exists_smoothPatch_zloc (p : ℕ) [Fact p.Prime] (N : ℕ)
    (chartGens : List SPolyZ)
    (x : MvPolynomial (Fin N) (ZLoc p) ⧸
      (Ideal.span { q | ∃ f ∈ chartGens, q = evalSP N f } :
        Ideal (MvPolynomial (Fin N) (ZLoc p))))
    (hstd : Algebra.IsStandardSmooth (ZLoc p) (Localization.Away x)) :
    ∃ (pt : SmoothPatchZ) (u : (ZLoc p)ˣ),
      Ideal.Quotient.mk
        (Ideal.span { q | ∃ f ∈ chartGens, q = evalSP N f } :
          Ideal (MvPolynomial (Fin N) (ZLoc p))) (evalSP N pt.1) =
        algebraMap (ZLoc p) _ (u : ZLoc p) * x ∧
      checkSmoothPatch p N chartGens pt = true := by
  classical
  let R := ZLoc p
  let Ik : Ideal (MvPolynomial (Fin N) R) :=
    Ideal.span { q | ∃ f ∈ chartGens, q = evalSP N f }
  let Ak := MvPolynomial (Fin N) R ⧸ Ik
  let Lx := Localization.Away x
  obtain ⟨a, b, rels, sJac, tJac, jacInv, jacCofs, hba, hrels_len, htJac, hJac_ok, ⟨eBLx⟩⟩ :=
    exists_submersive_spoly_zloc p hstd
  let J : Ideal (MvPolynomial (Fin a) R) :=
    Ideal.span { q | ∃ r ∈ rels, q = evalSP a r }
  let B := MvPolynomial (Fin a) R ⧸ J
  obtain ⟨g, uTot, ug, d, Ps, hPs_len, hgA_eq, htoLx_g0, heBLx_X⟩ :=
    exists_smoothPatch_fwd p N a Ik J x eBLx
  let gA : Ak := Ideal.Quotient.mk Ik (evalSP N g)
  let akToLx : Ak →ₐ[R] Lx := IsScalarTower.toAlgHom R Ak Lx
  let toLxPoly : MvPolynomial (Fin N) R →ₐ[R] Lx := akToLx.comp (Ideal.Quotient.mkₐ R Ik)
  have hφ_eq : MvPolynomial.aeval (R := R)
      (fun j : Fin a => toLxPoly (evalSP N (Ps.getD j.1 [])) * (↑(ug ^ d)⁻¹ : Lx)) =
      eBLx.toAlgHom.comp (Ideal.Quotient.mkₐ R J) :=
    MvPolynomial.algHom_ext fun j => by
      rw [MvPolynomial.aeval_X]; exact (heBLx_X j).symm
  have htoLx_g : toLxPoly (evalSP N g) = (ug : Lx) := htoLx_g0.symm
  have hzero_iff : ∀ q : SPolyZ, toLxPoly (evalSP N q) = 0 →
      ∃ w : ℕ × ℤ × List SPolyZ,
        spInIdealZLoc p N w.2.1 (spMul N (spPow N g w.1) q) chartGens w.2.2 = true := by
    intro q hq
    obtain ⟨e, hxe⟩ := away_eq_zero_pow x (Ideal.Quotient.mk Ik (evalSP N q)) hq
    have he : gA ^ e * Ideal.Quotient.mk Ik (evalSP N q) = 0 := by
      change Ideal.Quotient.mk Ik (evalSP N g) ^ e * _ = 0
      rw [hgA_eq, mul_pow (algebraMap R Ak (uTot : R)) x, mul_assoc, hxe, mul_zero]
    have hmem : (evalSP N (spMul N (spPow N g e) q) : MvPolynomial (Fin N) R) ∈ Ik := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, evalSP_mul, evalSP_pow, map_mul, map_pow]
      exact he
    obtain ⟨s, cofs, hs⟩ := (spInIdealZLoc_iff p N _ chartGens).mpr hmem
    exact ⟨(e, s, cofs), hs⟩
  have hrel_ex : ∀ i : Fin b, ∃ w : ℕ × ℤ × List SPolyZ,
      spInIdealZLoc p N w.2.1
        (spMul N (spPow N g w.1) (spSubstFrac a N (rels.getD i.1 []) Ps g d))
        chartGens w.2.2 = true := fun i => by
    refine hzero_iff _ ?_
    set ri := rels.getD i.1 []
    have hsub_r : toLxPoly (evalSP N (spSubstFrac a N ri Ps g d)) =
        (ug : Lx) ^ (d * spMaxDeg a ri) * eBLx (Ideal.Quotient.mk J (evalSP a ri)) :=
      (evalSP_substFrac (R := R) (S := Lx) a N ri Ps g d toLxPoly ug htoLx_g).trans
        (congr_arg ((ug : Lx) ^ (d * spMaxDeg a ri) * ·)
          (AlgHom.congr_fun hφ_eq (evalSP a ri)))
    have hi' : i.1 < rels.length := hrels_len.symm ▸ i.2
    have hmem : (evalSP a ri : MvPolynomial (Fin a) R) ∈ J :=
      Ideal.subset_span ⟨rels[i.1]'hi', List.getElem_mem hi', by
        simp [ri, List.getD_eq_getElem?_getD, hi']⟩
    rw [hsub_r, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero, mul_zero]
  choose relW hrelW using hrel_ex
  let relWit : List (ℕ × ℤ × List SPolyZ) :=
    (List.range b).map fun i => if hi : i < b then relW ⟨i, hi⟩ else (0, 0, [])
  have hbwd_lift : ∀ l : Fin N, ∃ qR : MvPolynomial (Fin a) R,
      Ideal.Quotient.mk J qR = eBLx.symm (toLxPoly (MvPolynomial.X l)) :=
    fun l => Ideal.Quotient.mk_surjective _
  choose qbwdR hqbwdR using hbwd_lift
  obtain ⟨tQ, qSp, htQ, hqSp⟩ := clear_zloc_poly_family p a N qbwdR
  let Qs : List SPolyZ :=
    (List.range N).map fun l => if hl : l < N then qSp ⟨l, hl⟩ else []
  have hQs_len : Qs.length = N := by simp [Qs]
  have hQs_get : ∀ l : Fin N, Qs.getD l.1 [] = qSp l := fun l => by
    simp [Qs, l.2]
  obtain ⟨utQ_R, hutQ_R⟩ := zNotDvd_isUnit p tQ htQ
  let mkB : MvPolynomial (Fin a) R →ₐ[R] B := Ideal.Quotient.mkₐ R J
  let utQ : Bˣ := Units.map (algebraMap R B).toMonoidHom utQ_R
  have hutQ_c : mkB (MvPolynomial.C (tQ : R)) = (utQ : B) := by
    have hu' : (utQ_R : R) = (tQ : R) := by simpa only [eq_intCast] using hutQ_R
    rw [← hu']; rfl
  have hutQ : mkB (evalSP a (spConst a tQ)) = (utQ : B) := by
    rw [evalSP_const]; simp only [eq_intCast]; exact hutQ_c
  have hψ_eq : MvPolynomial.aeval (R := R)
      (fun l : Fin N => mkB (evalSP a (Qs.getD l.1 [])) * (↑(utQ ^ 1)⁻¹ : B)) =
      eBLx.symm.toAlgHom.comp toLxPoly := by
    refine MvPolynomial.algHom_ext fun l : Fin N => ?_
    simp only [MvPolynomial.aeval_X, pow_one, AlgHom.comp_apply, hQs_get l, hqSp l, map_mul]
    have hc : Ideal.Quotient.mk J (MvPolynomial.C (algebraMap ℤ R tQ)) = (utQ : B) := by
      simp only [eq_intCast]; exact hutQ_c
    change Ideal.Quotient.mk J (MvPolynomial.C (algebraMap ℤ R tQ)) *
      Ideal.Quotient.mk J (qbwdR l) * (↑utQ⁻¹ : B) = _
    rw [hc, hqbwdR l, mul_right_comm (utQ : B), Units.mul_inv, one_mul]; rfl
  have hψ_sub : ∀ f : SPolyZ,
      mkB (evalSP a (spSubstFrac N a f Qs (spConst a tQ) 1)) =
        (utQ : B) ^ spMaxDeg N f * eBLx.symm (toLxPoly (evalSP N f)) := fun f => by
    have hs := evalSP_substFrac (R := R) (S := B) N a f Qs (spConst a tQ) 1 mkB utQ hutQ
    rw [one_mul, AlgHom.congr_fun hψ_eq] at hs
    exact hs
  have hch_ex : ∀ idx : Fin chartGens.length, ∃ w : ℤ × List SPolyZ,
      spInIdealZLoc p a w.1
        (spSubstFrac N a (chartGens.getD idx.1 []) Qs (spConst a tQ) 1) rels w.2 = true := by
    intro idx
    have hmem : (evalSP a (spSubstFrac N a (chartGens.getD idx.1 []) Qs (spConst a tQ) 1) :
        MvPolynomial (Fin a) R) ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change mkB _ = 0
      rw [hψ_sub]
      have hf0 : toLxPoly (evalSP N (chartGens.getD idx.1 [])) = 0 := by
        change akToLx (Ideal.Quotient.mk Ik _) = 0
        have hm : (evalSP N (chartGens.getD idx.1 []) : MvPolynomial (Fin N) R) ∈ Ik :=
          Ideal.subset_span ⟨chartGens[idx.1], List.getElem_mem idx.2, by
            simp [List.getD_eq_getElem?_getD, idx.2]⟩
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero]
      rw [hf0, map_zero, mul_zero]
    obtain ⟨s, cofs, hs⟩ := (spInIdealZLoc_iff p a _ rels).mpr hmem
    exact ⟨(s, cofs), hs⟩
  choose chW hchW using hch_ex
  let chartWit : List (ℤ × List SPolyZ) :=
    (List.range chartGens.length).map fun i =>
      if hi : i < chartGens.length then chW ⟨i, hi⟩ else (0, [])
  have hgSub_unit : IsUnit (mkB (evalSP a (spSubstFrac N a g Qs (spConst a tQ) 1))) := by
    rw [hψ_sub g, htoLx_g]
    exact (utQ.isUnit.pow _).mul (ug.isUnit.map eBLx.symm.toRingHom)
  obtain ⟨ugB, hugB⟩ := hgSub_unit
  obtain ⟨gInvR, hgInvR⟩ := Ideal.Quotient.mk_surjective (↑ugB⁻¹ : B)
  obtain ⟨tG, gInv, htG, hgInv⟩ := clear_zloc_poly p a gInvR
  have hgInv_in : (evalSP a (spSub (spMul a gInv (spSubstFrac N a g Qs (spConst a tQ) 1))
      (spConst a tG)) : MvPolynomial (Fin a) R) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, evalSP_sub, evalSP_mul, evalSP_const,
      map_sub, map_mul, hgInv, map_mul, hgInvR]
    have hgB' : Ideal.Quotient.mk J (evalSP a (spSubstFrac N a g Qs (spConst a tQ) 1)) =
        (ugB : B) := hugB.symm
    rw [mul_assoc, hgB', Units.inv_mul, mul_one]; simp only [eq_intCast, sub_self]
  obtain ⟨sG, gInvCofs, hG_ok⟩ := (spInIdealZLoc_iff p a _ rels).mpr hgInv_in
  obtain ⟨rt1Wit, hrt1_ok⟩ := exists_smoothPatch_rt1 p N a d J chartGens Ps Qs g tQ
    qSp qbwdR eBLx toLxPoly ug htoLx_g hφ_eq hQs_get hqSp hqbwdR hzero_iff
  obtain ⟨rt2Wit, hrt2_ok⟩ := exists_smoothPatch_rt2 p N a d J rels Ps Qs g tQ rfl
    eBLx toLxPoly ug htoLx_g utQ hutQ hψ_sub heBLx_X
  refine ⟨(g, a, b, rels, (sJac, tJac, jacInv, jacCofs), (d, Ps, relWit),
    (tQ, Qs, chartWit), (sG, tG, gInv, gInvCofs), (rt1Wit, rt2Wit)), uTot, hgA_eq, ?_⟩
  unfold checkSmoothPatch
  simp only [Bool.and_eq_true, foldl_and_true, List.mem_range, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hba, hrels_len⟩, hPs_len⟩, hQs_len⟩,
    htJac, hJac_ok⟩, ?_⟩, htQ, ?_⟩, htG, hG_ok⟩,
    fun l hl => hrt1_ok l (List.mem_range.mpr hl)⟩,
    fun j hj => hrt2_ok j (List.mem_range.mpr hj)⟩
  · intro i hi
    have hw : relWit.getD i (0, 0, []) = relW ⟨i, hi⟩ := by simp [relWit, hi]
    rw [hw]; exact hrelW ⟨i, hi⟩
  · intro idx hidx
    have hw : chartWit.getD idx (0, []) = chW ⟨idx, hidx⟩ := by simp [chartWit, hidx]
    rw [hw]; exact hchW ⟨idx, hidx⟩

private lemma checkChartSmooth_iff (p : ℕ) [Fact p.Prime] (N : ℕ) (chartGens : List SPolyZ) :
    (∃ cert : ChartSmoothCertZ, checkChartSmooth p N chartGens cert = true) ↔
      Algebra.Smooth (ZLoc p)
        (MvPolynomial (Fin N) (ZLoc p) ⧸
          (Ideal.span { q | ∃ f ∈ chartGens, q = evalSP N f } :
            Ideal (MvPolynomial (Fin N) (ZLoc p)))) := by
  let R := ZLoc p
  let Ik : Ideal (MvPolynomial (Fin N) R) :=
    Ideal.span { q | ∃ f ∈ chartGens, q = evalSP N f }
  let Ak := MvPolynomial (Fin N) R ⧸ Ik
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨sCov, covCofs, patches⟩, hok⟩
    unfold checkChartSmooth at hok
    simp only [Bool.and_eq_true, foldl_and_true] at hok
    obtain ⟨hcov, hpts⟩ := hok
    have h1 : (evalSP N (spConst N 1) : MvPolynomial (Fin N) R) ∈
        Ideal.span { q | ∃ f ∈ (patches.map fun pt => pt.1) ++ chartGens, q = evalSP N f } :=
      (spInIdealZLoc_iff p N _ _).mp ⟨sCov, covCofs, hcov⟩
    rw [evalSP_const, map_one, map_one] at h1
    let S : Set Ak := { x | ∃ pt ∈ patches, x = Ideal.Quotient.mk Ik (evalSP N pt.1) }
    have hspan : Ideal.span S = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have hmk := Ideal.mem_map_of_mem (Ideal.Quotient.mk Ik) h1
      rw [Ideal.map_span] at hmk
      refine Ideal.span_le.mpr ?_ hmk
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      rw [List.mem_append] at hf
      rcases hf with hf | hf
      · obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hf
        exact Ideal.subset_span ⟨pt, hpt, rfl⟩
      · have h0 : Ideal.Quotient.mk Ik (evalSP N f) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨f, hf, rfl⟩)
        rw [h0]; exact zero_mem _
    rw [← RingHom.smooth_algebraMap]
    refine RingHom.Smooth.ofLocalizationSpanTarget (algebraMap R Ak) S hspan fun s => ?_
    rcases s with ⟨_, pt, hpt, rfl⟩
    have hsm : Algebra.Smooth R (Localization.Away (Ideal.Quotient.mk Ik (evalSP N pt.1))) :=
      checkSmoothPatch_sound p N chartGens pt (hpts pt hpt)
    let gPt : Ak := Ideal.Quotient.mk Ik (evalSP N pt.1)
    have hsm' : (algebraMap R (Localization.Away gPt)).Smooth :=
      (RingHom.smooth_algebraMap (R := R) (S := Localization.Away gPt)).mpr hsm
    convert hsm' using 1
    ext r
    exact (IsScalarTower.algebraMap_apply R Ak (Localization.Away gPt) r).symm
  · intro hsm
    classical
    obtain ⟨S, hS_top, hS_std⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth R Ak
    rw [Ideal.eq_top_iff_one, Finsupp.mem_span_iff_linearCombination] at hS_top
    obtain ⟨c, hc⟩ := hS_top
    choose ptFn uFn hpt_eq hpt_ok using fun x : S =>
      exists_smoothPatch_zloc p N chartGens x.1 (hS_std x.1 x.2)
    let patches : List SmoothPatchZ := c.support.toList.map ptFn
    have h1_in : (evalSP N (spConst N 1) : MvPolynomial (Fin N) R) ∈
        Ideal.span { q | ∃ f ∈ (patches.map fun pt => pt.1) ++ chartGens, q = evalSP N f } := by
      rw [evalSP_const, map_one, map_one]
      let Jcov : Ideal (MvPolynomial (Fin N) R) :=
        Ideal.span { q | ∃ f ∈ (patches.map fun pt => pt.1) ++ chartGens, q = evalSP N f }
      have hIk_le : Ik ≤ Jcov := Ideal.span_mono fun q ⟨f, hf, hq⟩ =>
        ⟨f, List.mem_append_right _ hf, hq⟩
      have h1A : (1 : Ak) = ∑ x ∈ c.support,
          (c x * algebraMap R Ak (↑(uFn x)⁻¹ : R)) *
            Ideal.Quotient.mk Ik (evalSP N (ptFn x).1) := by
        have hcs : ∑ x ∈ c.support, c x * x.1 = 1 := by
          simpa only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hc
        rw [← hcs]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hpt_eq x, mul_assoc, ← mul_assoc (algebraMap R Ak _), ← map_mul,
          Units.inv_mul, map_one, one_mul]
      have hlift : ∀ x : S, ∃ aR : MvPolynomial (Fin N) R,
          Ideal.Quotient.mk Ik aR = c x * algebraMap R Ak (↑(uFn x)⁻¹ : R) :=
        fun x => Ideal.Quotient.mk_surjective _
      choose aR haR using hlift
      have hdiff : 1 - ∑ x ∈ c.support, aR x * evalSP N (ptFn x).1 ∈ Ik := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_sum, sub_eq_zero, h1A]
        exact Finset.sum_congr rfl fun x _ => by rw [map_mul, haR x]
      have hsum_in : ∑ x ∈ c.support, aR x * evalSP N (ptFn x).1 ∈ Jcov :=
        sum_mem fun x hx => Ideal.mul_mem_left _ _ <| Ideal.subset_span
          ⟨(ptFn x).1, List.mem_append_left _
            (List.mem_map.mpr ⟨ptFn x, List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩, rfl⟩),
            rfl⟩
      have := add_mem (hIk_le hdiff) hsum_in
      rwa [sub_add_cancel] at this
    obtain ⟨sCov, covCofs, hcov_ok⟩ :=
      (spInIdealZLoc_iff p N (spConst N 1) ((patches.map fun pt => pt.1) ++ chartGens)).mpr h1_in
    refine ⟨(sCov, covCofs, patches), ?_⟩
    unfold checkChartSmooth
    simp only [Bool.and_eq_true, foldl_and_true]
    refine ⟨hcov_ok, fun pt hpt => ?_⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hpt
    exact hpt_ok x

/-- Smoothness equivalence for a homogeneous integer presentation over `Spec ℤ_{(p)}`. -/
private lemma checkAllChartsSmooth_iff (p : ℕ) [Fact p.Prime] (M : ProjPresentation ℤ)
    (hM : IsHomogeneousPres M) :
    (∃ certs : List ChartSmoothCertZ, checkAllChartsSmooth p M certs = true) ↔
      Smooth (projSubschemeToSpec (mapPresentation (algebraMap ℤ (ZLoc p)) M)) := by
  have hMR : IsHomogeneousPres (mapPresentation (algebraMap ℤ (ZLoc p)) M) := by
    intro sp hsp
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hsp
    obtain ⟨hlen, d, hd⟩ := hM f hf
    refine ⟨fun t ht => ?_, d, ?_⟩
    · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht; exact hlen t0 ht0
    · rw [evalSparsePoly_map (algebraMap ℤ (ZLoc p))]
      exact hd.map (algebraMap ℤ (ZLoc p))
  rw [smooth_projSubschemeToSpec_iff _ hMR]
  unfold checkAllChartsSmooth
  simp only [foldl_and_true, List.mem_range]
  refine ⟨fun ⟨certs, hc⟩ k => ?_, fun hall => ?_⟩
  · have inst_loc : Algebra.Smooth (ZLoc p)
        (MvPolynomial (Fin M.1) (ZLoc p) ⧸
          (Ideal.span { q | ∃ f ∈ M.2.map (spDehomog M.1 k.1), q = evalSP M.1 f } :
            Ideal (MvPolynomial (Fin M.1) (ZLoc p)))) :=
      (checkChartSmooth_iff p M.1 (M.2.map (spDehomog M.1 k.1))).mp ⟨_, hc k.1 k.2⟩
    exact smooth_quot_congr (dehomogPresIdeal_int_eq (algebraMap ℤ (ZLoc p)) M k).symm inst_loc
  · have hex : ∀ k : Fin (M.1 + 1), ∃ c : ChartSmoothCertZ,
        checkChartSmooth p M.1 (M.2.map (spDehomog M.1 k.1)) c = true := fun k => by
      rw [checkChartSmooth_iff]
      exact smooth_quot_congr (dehomogPresIdeal_int_eq (algebraMap ℤ (ZLoc p)) M k) (hall k)
    choose cFn hcFn using hex
    refine ⟨(List.range (M.1 + 1)).map fun k =>
      if hk : k < M.1 + 1 then cFn ⟨k, hk⟩ else (0, [], []), fun k hk => ?_⟩
    rw [getD_map_range (M.1 + 1) _ _ k hk, dif_pos hk]
    exact hcFn ⟨k, hk⟩

end SmoothCert

-- Part 4: `ℚ`-Scheme Isomorphism Certificate
section IsoCert

private def succAboveNat (k j : ℕ) : ℕ :=
  if j < k then j else j + 1

private def chartIdxNat (k m : ℕ) : ℕ :=
  if m < k then m else m - 1

private def transDen (n k₁ k₂ : ℕ) : SPolyZ :=
  if k₁ = k₂ then spConst n 1 else spVar n (chartIdxNat k₁ k₂)

private def transNum (n k₁ k₂ j : ℕ) : SPolyZ :=
  let m := succAboveNat k₂ j
  if m = k₁ then spConst n 1 else spVar n (chartIdxNat k₁ m)

private def transNums (n k₁ k₂ : ℕ) : List SPolyZ :=
  (List.range n).map (transNum n k₁ k₂)

private def clearChartGens (P : ProjPresentation ℚ) (k : ℕ) : List SPolyZ :=
  P.2.map fun f => spDehomog P.1 k (clearRatPoly f)

/-- Affine basic-open morphism patch `(k, l, h, d, Ps, relWit)` mapping `D_k(h) → chart l`
by `Z_j ↦ P_j / h^d` (`d ≥ 1`). -/
private abbrev MorphPatchZ : Type :=
  ℕ × ℕ × SPolyZ × ℕ × List SPolyZ × List (ℕ × ℤ × List SPolyZ)

/-- Witness `(e0, t0, uInv, s0, cofs0)` that `w` is invertible in `A_k[1/H]`. -/
private abbrev UnitWitZ : Type :=
  ℕ × ℤ × SPolyZ × ℤ × List SPolyZ

/-- Pairwise overlap witness `(unitWit, coordWits)`. -/
private abbrev OverlapWitZ : Type :=
  UnitWitZ × List (ℕ × ℤ × List SPolyZ)

/-- Morphism certificate `(patches, covWits, ovWits)`. -/
private abbrev MorphCertZ : Type :=
  List MorphPatchZ × List (ℤ × List SPolyZ) × List (List OverlapWitZ)

/-- Full `ℚ`-scheme isomorphism certificate `(fwdCert, bwdCert, comp1Wits, comp2Wits)`. -/
private instance instPrimcodableUnitWitZ : Primcodable UnitWitZ := inferInstance
private instance instPrimcodableOverlapWitZ : Primcodable OverlapWitZ := inferInstance
private instance instPrimcodableMorphPatchZ : Primcodable MorphPatchZ := inferInstance
private instance instPrimcodableMorphCertZ : Primcodable MorphCertZ := inferInstance

private abbrev IsoCertZ : Type :=
  MorphCertZ × MorphCertZ × List (List OverlapWitZ) × List (List OverlapWitZ)

private def defUnitWit : UnitWitZ := (0, 0, [], 0, [])
private def defOverlapWit : OverlapWitZ := (defUnitWit, [])
private def defMorphPatch : MorphPatchZ := (0, 0, [], 0, [], [])

private instance instPrimcodableIsoCertZ : Primcodable IsoCertZ := inferInstance

private def checkUnitInAwayQ (n : ℕ) (gens : List SPolyZ) (H w : SPolyZ) (uw : UnitWitZ) : Bool :=
  decide (uw.2.1 ≠ 0) &&
    spInIdealQ n uw.2.2.2.1
      (spSub (spMul n uw.2.2.1 w) (spScale uw.2.1 (spPow n H uw.1))) gens uw.2.2.2.2

private def checkZeroInAwayQ (n : ℕ) (gens : List SPolyZ) (H diff : SPolyZ)
    (zw : ℕ × ℤ × List SPolyZ) : Bool :=
  spInIdealQ n zw.2.1 (spMul n (spPow n H zw.1) diff) gens zw.2.2

private def checkMorphPatch (n₁ n₂ : ℕ) (gens₁ gens₂ : List (List SPolyZ))
    (pt : MorphPatchZ) : Bool :=
  let k := pt.1; let l := pt.2.1; let h := pt.2.2.1
  let d := pt.2.2.2.1; let Ps := pt.2.2.2.2.1; let rw := pt.2.2.2.2.2
  let g₁ := gens₁.getD k []
  let g₂ := gens₂.getD l []
  let okShape := decide (k < n₁ + 1) && decide (l < n₂ + 1) &&
    decide (1 ≤ d) && decide (Ps.length = n₂)
  let okRel := (List.range g₂.length).foldl (fun ok idx =>
    let sub := spSubstFrac n₂ n₁ (g₂.getD idx []) Ps h d
    ok && checkZeroInAwayQ n₁ g₁ h sub (rw.getD idx (0, 0, []))) true
  okShape && okRel

private def checkPatchOverlap (n₁ n₂ : ℕ) (gens₁ : List (List SPolyZ))
    (pt₁ pt₂ : MorphPatchZ) (ow : OverlapWitZ) : Bool :=
  let k₁ := pt₁.1; let l₁ := pt₁.2.1; let h₁ := pt₁.2.2.1
  let d₁ := pt₁.2.2.2.1; let Ps₁ := pt₁.2.2.2.2.1
  let k₂ := pt₂.1; let l₂ := pt₂.2.1; let h₂ := pt₂.2.2.1
  let d₂ := pt₂.2.2.2.1; let Ps₂ := pt₂.2.2.2.2.1
  let g₁ := gens₁.getD k₁ []
  let tD := transDen n₁ k₁ k₂
  let tNs := transNums n₁ k₁ k₂
  let h2Sub := spSubstFrac n₁ n₁ h₂ tNs tD 1
  let H := spMul n₁ (spMul n₁ h₁ tD) h2Sub
  let w12 := if l₁ = l₂ then spConst n₁ 1 else Ps₁.getD (chartIdxNat l₁ l₂) []
  let okU := checkUnitInAwayQ n₁ g₁ H w12 ow.1
  let Dh2 := spMaxDeg n₁ h₂
  let okCoords := (List.range n₂).foldl (fun ok j =>
    let numL :=
      if l₁ = l₂ then Ps₁.getD j []
      else if succAboveNat l₂ j = l₁ then spPow n₁ h₁ d₁
      else Ps₁.getD (chartIdxNat l₁ (succAboveNat l₂ j)) []
    let denL := if l₁ = l₂ then spPow n₁ h₁ d₁ else w12
    let P2j := Ps₂.getD j []
    let DP2 := spMaxDeg n₁ P2j
    let P2Sub := spSubstFrac n₁ n₁ P2j tNs tD 1
    let numR := spMul n₁ (spPow n₁ tD (d₂ * Dh2)) P2Sub
    let denR := spMul n₁ (spPow n₁ tD DP2) (spPow n₁ h2Sub d₂)
    let diff := spSub (spMul n₁ numL denR) (spMul n₁ numR denL)
    ok && checkZeroInAwayQ n₁ g₁ H diff (ow.2.getD j (0, 0, []))) true
  okU && okCoords

private def checkMorphCert (n₁ n₂ : ℕ) (gens₁ gens₂ : List (List SPolyZ))
    (mc : MorphCertZ) : Bool :=
  let pts := mc.1
  let okPts := pts.foldl (fun ok pt => ok && checkMorphPatch n₁ n₂ gens₁ gens₂ pt) true
  let okCov := (List.range (n₁ + 1)).foldl (fun ok k =>
    let hs := pts.filterMap fun pt => if pt.1 = k then some pt.2.2.1 else none
    let cw := mc.2.1.getD k (0, [])
    ok && spInIdealQ n₁ cw.1 (spConst n₁ 1) (hs ++ gens₁.getD k []) cw.2) true
  let okOv := (List.range pts.length).foldl (fun ok a =>
    (List.range pts.length).foldl (fun ok2 b =>
      ok2 && checkPatchOverlap n₁ n₂ gens₁ (pts.getD a defMorphPatch)
        (pts.getD b defMorphPatch) ((mc.2.2.getD a []).getD b defOverlapWit)) ok) true
  okPts && okCov && okOv

private def checkCompPair (n₁ n₂ : ℕ) (gens₁ : List (List SPolyZ))
    (pt₁ pt₂ : MorphPatchZ) (ow : OverlapWitZ) : Bool :=
  let k₁ := pt₁.1; let l₁ := pt₁.2.1; let h₁ := pt₁.2.2.1
  let d₁ := pt₁.2.2.2.1; let Ps₁ := pt₁.2.2.2.2.1
  let k₂ := pt₂.1; let l₂ := pt₂.2.1; let h₂ := pt₂.2.2.1
  let d₂ := pt₂.2.2.2.1; let Ps₂ := pt₂.2.2.2.2.1
  if l₁ = k₂ then
    let g₁ := gens₁.getD k₁ []
    let h2Sub := spSubstFrac n₂ n₁ h₂ Ps₁ h₁ d₁
    let H := spMul n₁ h₁ h2Sub
    let tD := transDen n₁ k₁ l₂
    let okU := checkUnitInAwayQ n₁ g₁ H tD ow.1
    let Dh2 := spMaxDeg n₂ h₂
    let okCoords := (List.range n₁).foldl (fun ok j =>
      let P2j := Ps₂.getD j []
      let DP2 := spMaxDeg n₂ P2j
      let P2Sub := spSubstFrac n₂ n₁ P2j Ps₁ h₁ d₁
      let numC := spMul n₁ (spPow n₁ h₁ (d₁ * (d₂ * Dh2))) P2Sub
      let denC := spMul n₁ (spPow n₁ h₁ (d₁ * DP2)) (spPow n₁ h2Sub d₂)
      let diff := spSub (spMul n₁ numC tD) (spMul n₁ (transNum n₁ k₁ l₂ j) denC)
      ok && checkZeroInAwayQ n₁ g₁ H diff (ow.2.getD j (0, 0, []))) true
    okU && okCoords
  else true

private def checkCompId (n₁ n₂ : ℕ) (gens₁ : List (List SPolyZ))
    (pts₁ pts₂ : List MorphPatchZ) (wits : List (List OverlapWitZ)) : Bool :=
  (List.range pts₁.length).foldl (fun ok a =>
    (List.range pts₂.length).foldl (fun ok2 b =>
      ok2 && checkCompPair n₁ n₂ gens₁ (pts₁.getD a defMorphPatch)
        (pts₂.getD b defMorphPatch) ((wits.getD a []).getD b defOverlapWit)) ok) true

private def checkIsoCert (n₁ n₂ : ℕ) (gens₁ gens₂ : List (List SPolyZ))
    (ic : IsoCertZ) : Bool :=
  checkMorphCert n₁ n₂ gens₁ gens₂ ic.1 &&
  checkMorphCert n₂ n₁ gens₂ gens₁ ic.2.1 &&
  checkCompId n₁ n₂ gens₁ ic.1.1 ic.2.1.1 ic.2.2.1 &&
  checkCompId n₂ n₁ gens₂ ic.2.1.1 ic.1.1 ic.2.2.2

private def intChartGensList (M : ProjPresentation ℤ) : List (List SPolyZ) :=
  (List.range (M.1 + 1)).map fun k => M.2.map (spDehomog M.1 k)

private def ratChartGensList (X : ProjPresentation ℚ) : List (List SPolyZ) :=
  (List.range (X.1 + 1)).map fun k => clearChartGens X k

-- Primrec proofs for Part 4

private lemma primrec_succAboveNat : Primrec₂ succAboveNat :=
  Primrec.ite (PrimrecRel.comp Primrec.nat_lt Primrec.snd Primrec.fst)
    Primrec.snd (Primrec.comp Primrec.succ Primrec.snd)

private lemma primrec_chartIdxNat : Primrec₂ chartIdxNat :=
  Primrec.ite (PrimrecRel.comp Primrec.nat_lt Primrec.snd Primrec.fst)
    Primrec.snd (Primrec.comp Primrec.pred Primrec.snd)

private lemma primrec_transDen {γ : Type} [Primcodable γ] {fn fk₁ fk₂ : γ → ℕ}
    (hn : Primrec fn) (hk₁ : Primrec fk₁) (hk₂ : Primrec fk₂) :
    Primrec (fun c => transDen (fn c) (fk₁ c) (fk₂ c)) :=
  Primrec.ite (PrimrecRel.comp Primrec.eq hk₁ hk₂)
    (Primrec₂.comp primrec_spConst hn (Primrec.const (1 : ℤ)))
    (Primrec₂.comp primrec_spVar hn (Primrec₂.comp primrec_chartIdxNat hk₁ hk₂))

private lemma primrec_transNum {γ : Type} [Primcodable γ] {fn fk₁ fk₂ fj : γ → ℕ}
    (hn : Primrec fn) (hk₁ : Primrec fk₁) (hk₂ : Primrec fk₂) (hj : Primrec fj) :
    Primrec (fun c => transNum (fn c) (fk₁ c) (fk₂ c) (fj c)) :=
  let hm := Primrec₂.comp primrec_succAboveNat hk₂ hj
  Primrec.ite (PrimrecRel.comp Primrec.eq hm hk₁)
    (Primrec₂.comp primrec_spConst hn (Primrec.const (1 : ℤ)))
    (Primrec₂.comp primrec_spVar hn (Primrec₂.comp primrec_chartIdxNat hk₁ hm))

private lemma primrec_transNums {γ : Type} [Primcodable γ] {fn fk₁ fk₂ : γ → ℕ}
    (hn : Primrec fn) (hk₁ : Primrec fk₁) (hk₂ : Primrec fk₂) :
    Primrec (fun c => transNums (fn c) (fk₁ c) (fk₂ c)) :=
  pmap (Primrec.comp Primrec.list_range hn)
    (primrec_transNum (Primrec.comp hn Primrec.fst) (Primrec.comp hk₁ Primrec.fst)
      (Primrec.comp hk₂ Primrec.fst) Primrec.snd)

private lemma primrec_inIdealQ {γ : Type} [Primcodable γ]
    {fk : γ → ℕ} {fs : γ → ℤ} {ft : γ → SPolyZ} {fg fq : γ → List SPolyZ}
    (hk : Primrec fk) (hs : Primrec fs) (ht : Primrec ft) (hg : Primrec fg) (hq : Primrec fq) :
    Primrec (fun c => spInIdealQ (fk c) (fs c) (ft c) (fg c) (fq c)) :=
  Primrec.comp primrec_spInIdealQ
    (Primrec.pair hk (Primrec.pair hs (Primrec.pair ht (Primrec.pair hg hq))))

private lemma primrec_checkUnitInAwayQ {γ : Type} [Primcodable γ]
    {fn : γ → ℕ} {fg : γ → List SPolyZ} {fH fw : γ → SPolyZ} {fuw : γ → UnitWitZ}
    (hn : Primrec fn) (hg : Primrec fg) (hH : Primrec fH) (hw : Primrec fw) (huw : Primrec fuw) :
    Primrec (fun c => checkUnitInAwayQ (fn c) (fg c) (fH c) (fw c) (fuw c)) :=
  let hr1 := Primrec.comp Primrec.snd huw
  let hr2 := Primrec.comp Primrec.snd hr1
  let hr3 := Primrec.comp Primrec.snd hr2
  let ht0 := Primrec.comp Primrec.fst hr1
  Primrec₂.comp Primrec.and
    (pdecide (PrimrecPred.not (PrimrecRel.comp Primrec.eq ht0 (Primrec.const (0 : ℤ)))))
    (primrec_inIdealQ hn (Primrec.comp Primrec.fst hr3)
      (Primrec₂.comp primrec_spSub (pcomp3 primrec_spMul hn (Primrec.comp Primrec.fst hr2) hw)
        (Primrec₂.comp primrec_spScale ht0
          (pcomp3 primrec_spPow hn hH (Primrec.comp Primrec.fst huw))))
      hg (Primrec.comp Primrec.snd hr3))

private lemma primrec_checkZeroInAwayQ {γ : Type} [Primcodable γ]
    {fn : γ → ℕ} {fg : γ → List SPolyZ} {fH fd : γ → SPolyZ} {fzw : γ → ℕ × ℤ × List SPolyZ}
    (hn : Primrec fn) (hg : Primrec fg) (hH : Primrec fH) (hd : Primrec fd) (hzw : Primrec fzw) :
    Primrec (fun c => checkZeroInAwayQ (fn c) (fg c) (fH c) (fd c) (fzw c)) :=
  let hr := Primrec.comp Primrec.snd hzw
  primrec_inIdealQ hn (Primrec.comp Primrec.fst hr)
    (pcomp3 primrec_spMul hn (pcomp3 primrec_spPow hn hH (Primrec.comp Primrec.fst hzw)) hd)
    hg (Primrec.comp Primrec.snd hr)

private lemma primrec_checkMorphPatch {γ : Type} [Primcodable γ]
    {fn₁ fn₂ : γ → ℕ} {fg₁ fg₂ : γ → List (List SPolyZ)} {fpt : γ → MorphPatchZ}
    (hn₁ : Primrec fn₁) (hn₂ : Primrec fn₂) (hg₁ : Primrec fg₁)
    (hg₂ : Primrec fg₂) (hpt : Primrec fpt) :
    Primrec (fun c => checkMorphPatch (fn₁ c) (fn₂ c) (fg₁ c) (fg₂ c) (fpt c)) := by
  have hk := Primrec.comp Primrec.fst hpt
  have hr1 := Primrec.comp Primrec.snd hpt
  have hl := Primrec.comp Primrec.fst hr1
  have hr2 := Primrec.comp Primrec.snd hr1
  have hh := Primrec.comp Primrec.fst hr2
  have hr3 := Primrec.comp Primrec.snd hr2
  have hd := Primrec.comp Primrec.fst hr3
  have hr4 := Primrec.comp Primrec.snd hr3
  have hPs := Primrec.comp Primrec.fst hr4
  have hrw := Primrec.comp Primrec.snd hr4
  have hgk := pgetD ([] : List SPolyZ) hg₁ hk
  have hgl := pgetD ([] : List SPolyZ) hg₂ hl
  have hsh := Primrec₂.comp Primrec.and
    (Primrec₂.comp Primrec.and
      (Primrec₂.comp Primrec.and
        (pdecide (PrimrecRel.comp Primrec.nat_lt hk (Primrec.comp Primrec.succ hn₁)))
        (pdecide (PrimrecRel.comp Primrec.nat_lt hl (Primrec.comp Primrec.succ hn₂))))
      (pdecide (PrimrecRel.comp Primrec.nat_le (Primrec.const 1) hd)))
    (pdecide (PrimrecRel.comp Primrec.eq (Primrec.comp Primrec.list_length hPs) hn₂))
  have hrel : Primrec (fun c =>
      (List.range ((fg₂ c).getD (fpt c).2.1 []).length).foldl (fun ok idx =>
        let sub := spSubstFrac (fn₂ c) (fn₁ c) (((fg₂ c).getD (fpt c).2.1 []).getD idx [])
          (fpt c).2.2.2.2.1 (fpt c).2.2.1 (fpt c).2.2.2.1
        ok && checkZeroInAwayQ (fn₁ c) ((fg₁ c).getD (fpt c).1 []) (fpt c).2.2.1 sub
          ((fpt c).2.2.2.2.2.getD idx (0, 0, []))) true) :=
    pfoldl_code
    (Primrec.comp Primrec.list_range (Primrec.comp Primrec.list_length hgl))
    (Primrec.const true) fun hc hok hi =>
      let hsub := primrec_spSubstFrac (Primrec.comp hn₂ hc) (Primrec.comp hn₁ hc)
        (pgetD ([] : SPolyZ) (Primrec.comp hgl hc) hi)
        (Primrec.comp hPs hc) (Primrec.comp hh hc) (Primrec.comp hd hc)
      (Primrec₂.comp Primrec.and hok
        (primrec_checkZeroInAwayQ (Primrec.comp hn₁ hc) (Primrec.comp hgk hc)
          (Primrec.comp hh hc) hsub
          (pgetD (0, (0 : ℤ), ([] : List SPolyZ))
            (Primrec.comp hrw hc) hi))).of_eq fun _ => rfl
  exact Primrec₂.comp Primrec.and hsh hrel

private lemma primrec_checkPatchOverlap {γ : Type} [Primcodable γ]
    {fn₁ fn₂ : γ → ℕ} {fg₁ : γ → List (List SPolyZ)}
    {fpt₁ fpt₂ : γ → MorphPatchZ} {fow : γ → OverlapWitZ}
    (hn₁ : Primrec fn₁) (hn₂ : Primrec fn₂) (hg₁ : Primrec fg₁)
    (hpt₁ : Primrec fpt₁) (hpt₂ : Primrec fpt₂) (how : Primrec fow) :
    Primrec (fun c => checkPatchOverlap (fn₁ c) (fn₂ c) (fg₁ c) (fpt₁ c) (fpt₂ c) (fow c)) := by
  have hk₁ := Primrec.comp Primrec.fst hpt₁
  have hl₁ := Primrec.comp Primrec.fst (Primrec.comp Primrec.snd hpt₁)
  have hh₁ := Primrec.comp Primrec.fst (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hpt₁))
  have hd₁ := Primrec.comp Primrec.fst
    (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hpt₁)))
  have hPs₁ := Primrec.comp Primrec.fst (Primrec.comp Primrec.snd
    (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hpt₁))))
  have hk₂ := Primrec.comp Primrec.fst hpt₂
  have hl₂ := Primrec.comp Primrec.fst (Primrec.comp Primrec.snd hpt₂)
  have hh₂ := Primrec.comp Primrec.fst (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hpt₂))
  have hd₂ := Primrec.comp Primrec.fst
    (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hpt₂)))
  have hPs₂ := Primrec.comp Primrec.fst (Primrec.comp Primrec.snd
    (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hpt₂))))
  have hgk := pgetD ([] : List SPolyZ) hg₁ hk₁
  have htD := primrec_transDen hn₁ hk₁ hk₂
  have htNs := primrec_transNums hn₁ hk₁ hk₂
  have hh2Sub := primrec_spSubstFrac hn₁ hn₁ hh₂ htNs htD (Primrec.const 1)
  have hH := pcomp3 primrec_spMul hn₁ (pcomp3 primrec_spMul hn₁ hh₁ htD) hh2Sub
  have hw12 := Primrec.ite (PrimrecRel.comp Primrec.eq hl₁ hl₂)
    (Primrec₂.comp primrec_spConst hn₁ (Primrec.const (1 : ℤ)))
    (pgetD ([] : SPolyZ) hPs₁ (Primrec₂.comp primrec_chartIdxNat hl₁ hl₂))
  have hokU := primrec_checkUnitInAwayQ hn₁ hgk hH hw12 (Primrec.comp Primrec.fst how)
  have hDh2 := Primrec₂.comp primrec_spMaxDeg hn₁ hh₂
  have hokC : Primrec (fun c =>
      let k₁ := (fpt₁ c).1; let l₁ := (fpt₁ c).2.1; let h₁ := (fpt₁ c).2.2.1
      let d₁ := (fpt₁ c).2.2.2.1; let Ps₁ := (fpt₁ c).2.2.2.2.1
      let k₂ := (fpt₂ c).1; let l₂ := (fpt₂ c).2.1; let h₂ := (fpt₂ c).2.2.1
      let d₂ := (fpt₂ c).2.2.2.1; let Ps₂ := (fpt₂ c).2.2.2.2.1
      let tD := transDen (fn₁ c) k₁ k₂; let tNs := transNums (fn₁ c) k₁ k₂
      let h2Sub := spSubstFrac (fn₁ c) (fn₁ c) h₂ tNs tD 1
      let H := spMul (fn₁ c) (spMul (fn₁ c) h₁ tD) h2Sub
      let w12 := if l₁ = l₂ then spConst (fn₁ c) 1 else Ps₁.getD (chartIdxNat l₁ l₂) []
      let Dh2 := spMaxDeg (fn₁ c) h₂
      (List.range (fn₂ c)).foldl (fun ok j =>
        let numL :=
          if l₁ = l₂ then Ps₁.getD j []
          else if succAboveNat l₂ j = l₁ then spPow (fn₁ c) h₁ d₁
          else Ps₁.getD (chartIdxNat l₁ (succAboveNat l₂ j)) []
        let denL := if l₁ = l₂ then spPow (fn₁ c) h₁ d₁ else w12
        let P2j := Ps₂.getD j []
        let DP2 := spMaxDeg (fn₁ c) P2j
        let P2Sub := spSubstFrac (fn₁ c) (fn₁ c) P2j tNs tD 1
        let numR := spMul (fn₁ c) (spPow (fn₁ c) tD (d₂ * Dh2)) P2Sub
        let denR := spMul (fn₁ c) (spPow (fn₁ c) tD DP2) (spPow (fn₁ c) h2Sub d₂)
        let diff := spSub (spMul (fn₁ c) numL denR) (spMul (fn₁ c) numR denL)
        ok && checkZeroInAwayQ (fn₁ c) ((fg₁ c).getD k₁ []) H diff
          ((fow c).2.getD j (0, 0, []))) true) :=
    pfoldl_code (Primrec.comp Primrec.list_range hn₂) (Primrec.const true)
    fun hc hok hj =>
      let hn₁c := Primrec.comp hn₁ hc
      let hl₁c := Primrec.comp hl₁ hc
      let hl₂c := Primrec.comp hl₂ hc
      let hPs₁c := Primrec.comp hPs₁ hc
      let htDc := Primrec.comp htD hc
      let hm := Primrec₂.comp primrec_succAboveNat hl₂c hj
      let hnumL := Primrec.ite (PrimrecRel.comp Primrec.eq hl₁c hl₂c)
        (pgetD ([] : SPolyZ) hPs₁c hj)
        (Primrec.ite (PrimrecRel.comp Primrec.eq hm hl₁c)
          (pcomp3 primrec_spPow hn₁c (Primrec.comp hh₁ hc) (Primrec.comp hd₁ hc))
          (pgetD ([] : SPolyZ) hPs₁c
            (Primrec₂.comp primrec_chartIdxNat hl₁c hm)))
      let hdenL := Primrec.ite (PrimrecRel.comp Primrec.eq hl₁c hl₂c)
        (pcomp3 primrec_spPow hn₁c (Primrec.comp hh₁ hc) (Primrec.comp hd₁ hc))
        (Primrec.comp hw12 hc)
      let hP2j := pgetD ([] : SPolyZ) (Primrec.comp hPs₂ hc) hj
      let hDP2 := Primrec₂.comp primrec_spMaxDeg hn₁c hP2j
      let hP2Sub := primrec_spSubstFrac hn₁c hn₁c hP2j (Primrec.comp htNs hc) htDc
        (Primrec.const 1)
      let hnumR := pcomp3 primrec_spMul hn₁c
        (pcomp3 primrec_spPow hn₁c htDc
          (Primrec₂.comp Primrec.nat_mul (Primrec.comp hd₂ hc) (Primrec.comp hDh2 hc))) hP2Sub
      let hdenR := pcomp3 primrec_spMul hn₁c (pcomp3 primrec_spPow hn₁c htDc hDP2)
        (pcomp3 primrec_spPow hn₁c (Primrec.comp hh2Sub hc) (Primrec.comp hd₂ hc))
      let hdiff := Primrec₂.comp primrec_spSub
        (pcomp3 primrec_spMul hn₁c hnumL hdenR) (pcomp3 primrec_spMul hn₁c hnumR hdenL)
      (Primrec₂.comp Primrec.and hok
        (primrec_checkZeroInAwayQ hn₁c (Primrec.comp hgk hc) (Primrec.comp hH hc) hdiff
          (pgetD (0, (0 : ℤ), ([] : List SPolyZ))
            (Primrec.comp (Primrec.comp Primrec.snd how) hc) hj))).of_eq fun _ => rfl
  exact Primrec₂.comp Primrec.and hokU hokC

private lemma primrec_checkMorphCert {γ : Type} [Primcodable γ]
    {fn₁ fn₂ : γ → ℕ} {fg₁ fg₂ : γ → List (List SPolyZ)} {fmc : γ → MorphCertZ}
    (hn₁ : Primrec fn₁) (hn₂ : Primrec fn₂) (hg₁ : Primrec fg₁)
    (hg₂ : Primrec fg₂) (hmc : Primrec fmc) :
    Primrec (fun c => checkMorphCert (fn₁ c) (fn₂ c) (fg₁ c) (fg₂ c) (fmc c)) := by
  have hpts := Primrec.comp Primrec.fst hmc
  have hcwL := Primrec.comp Primrec.fst (Primrec.comp Primrec.snd hmc)
  have howL := Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hmc)
  have hokPts := pfoldl_code (h := fun c ok pt =>
      ok && checkMorphPatch (fn₁ c) (fn₂ c) (fg₁ c) (fg₂ c) pt)
    hpts (Primrec.const true) fun hc hok hpt =>
    Primrec₂.comp Primrec.and hok
      (primrec_checkMorphPatch (Primrec.comp hn₁ hc) (Primrec.comp hn₂ hc)
        (Primrec.comp hg₁ hc) (Primrec.comp hg₂ hc) hpt)
  have hflt : Primrec (fun p : List MorphPatchZ × ℕ =>
      p.1.filterMap fun pt => if pt.1 = p.2 then some pt.2.2.1 else none) :=
    pfilterMap Primrec.fst
      (Primrec.ite (PrimrecRel.comp Primrec.eq (Primrec.comp Primrec.fst Primrec.snd)
          (Primrec.comp Primrec.snd Primrec.fst))
        (Primrec.comp Primrec.option_some (Primrec.comp Primrec.fst
          (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd Primrec.snd))))
        (Primrec.const none))
  have hokCov : Primrec (fun c =>
      (List.range (fn₁ c + 1)).foldl (fun ok k =>
        let hs := (fmc c).1.filterMap fun pt => if pt.1 = k then some pt.2.2.1 else none
        let cw := (fmc c).2.1.getD k (0, [])
        ok && spInIdealQ (fn₁ c) cw.1 (spConst (fn₁ c) 1)
          (hs ++ (fg₁ c).getD k []) cw.2) true) :=
    pfoldl_code
    (Primrec.comp Primrec.list_range (Primrec.comp Primrec.succ hn₁))
    (Primrec.const true) fun hc hok hk =>
      let hhs := Primrec.comp hflt (Primrec.pair (Primrec.comp hpts hc) hk)
      let hcw := pgetD ((0 : ℤ), ([] : List SPolyZ))
        (Primrec.comp hcwL hc) hk
      let hn₁c := Primrec.comp hn₁ hc
      Primrec₂.comp Primrec.and hok
        (primrec_inIdealQ hn₁c (Primrec.comp Primrec.fst hcw)
          (Primrec₂.comp primrec_spConst hn₁c (Primrec.const (1 : ℤ)))
          (Primrec₂.comp Primrec.list_append hhs
            (pgetD ([] : List SPolyZ) (Primrec.comp hg₁ hc) hk))
          (Primrec.comp Primrec.snd hcw))
  have hplen := Primrec.comp Primrec.list_length hpts
  have hokOv : Primrec (fun c =>
      (List.range (fmc c).1.length).foldl (fun ok a =>
        (List.range (fmc c).1.length).foldl (fun ok2 b =>
          ok2 && checkPatchOverlap (fn₁ c) (fn₂ c) (fg₁ c)
            ((fmc c).1.getD a defMorphPatch) ((fmc c).1.getD b defMorphPatch)
            (((fmc c).2.2.getD a []).getD b defOverlapWit)) ok) true) :=
    pfoldl_code (Primrec.comp Primrec.list_range hplen) (Primrec.const true)
    fun {_} [_] {fa _ fb} hc hok ha =>
      (pfoldl_code (h := fun x ok2 b =>
          ok2 && checkPatchOverlap (fn₁ (fa x)) (fn₂ (fa x)) (fg₁ (fa x))
            ((fmc (fa x)).1.getD (fb x) defMorphPatch) ((fmc (fa x)).1.getD b defMorphPatch)
            (((fmc (fa x)).2.2.getD (fb x) []).getD b defOverlapWit))
        (Primrec.comp Primrec.list_range
          (Primrec.comp Primrec.list_length (Primrec.comp hpts hc))) hok
        fun hc2 hok2 hb =>
          let hcc := Primrec.comp hc hc2
          let hac := Primrec.comp ha hc2
          (Primrec₂.comp Primrec.and hok2
            (primrec_checkPatchOverlap (Primrec.comp hn₁ hcc) (Primrec.comp hn₂ hcc)
              (Primrec.comp hg₁ hcc)
              (pgetD defMorphPatch (Primrec.comp hpts hcc) hac)
              (pgetD defMorphPatch (Primrec.comp hpts hcc) hb)
              (pgetD defOverlapWit
                (pgetD ([] : List OverlapWitZ) (Primrec.comp howL hcc) hac) hb))).of_eq
            fun _ => rfl).of_eq fun _ => rfl
  exact Primrec₂.comp Primrec.and (Primrec₂.comp Primrec.and hokPts hokCov) hokOv

private lemma primrec_checkCompPair {γ : Type} [Primcodable γ]
    {fn₁ fn₂ : γ → ℕ} {fg₁ : γ → List (List SPolyZ)}
    {fpt₁ fpt₂ : γ → MorphPatchZ} {fow : γ → OverlapWitZ}
    (hn₁ : Primrec fn₁) (hn₂ : Primrec fn₂) (hg₁ : Primrec fg₁)
    (hpt₁ : Primrec fpt₁) (hpt₂ : Primrec fpt₂) (how : Primrec fow) :
    Primrec (fun c => checkCompPair (fn₁ c) (fn₂ c) (fg₁ c) (fpt₁ c) (fpt₂ c) (fow c)) := by
  have hk₁ := Primrec.comp Primrec.fst hpt₁
  have hl₁ := Primrec.comp Primrec.fst (Primrec.comp Primrec.snd hpt₁)
  have hh₁ := Primrec.comp Primrec.fst (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hpt₁))
  have hd₁ := Primrec.comp Primrec.fst
    (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hpt₁)))
  have hPs₁ := Primrec.comp Primrec.fst (Primrec.comp Primrec.snd
    (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hpt₁))))
  have hk₂ := Primrec.comp Primrec.fst hpt₂
  have hl₂ := Primrec.comp Primrec.fst (Primrec.comp Primrec.snd hpt₂)
  have hh₂ := Primrec.comp Primrec.fst (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hpt₂))
  have hd₂ := Primrec.comp Primrec.fst
    (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hpt₂)))
  have hPs₂ := Primrec.comp Primrec.fst (Primrec.comp Primrec.snd
    (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hpt₂))))
  have hgk := pgetD ([] : List SPolyZ) hg₁ hk₁
  have hh2Sub := primrec_spSubstFrac hn₂ hn₁ hh₂ hPs₁ hh₁ hd₁
  have hH := pcomp3 primrec_spMul hn₁ hh₁ hh2Sub
  have htD := primrec_transDen hn₁ hk₁ hl₂
  have hokU := primrec_checkUnitInAwayQ hn₁ hgk hH htD (Primrec.comp Primrec.fst how)
  have hDh2 := Primrec₂.comp primrec_spMaxDeg hn₂ hh₂
  have hokC : Primrec (fun c =>
      let k₁ := (fpt₁ c).1; let h₁ := (fpt₁ c).2.2.1
      let d₁ := (fpt₁ c).2.2.2.1; let Ps₁ := (fpt₁ c).2.2.2.2.1
      let l₂ := (fpt₂ c).2.1; let h₂ := (fpt₂ c).2.2.1
      let d₂ := (fpt₂ c).2.2.2.1; let Ps₂ := (fpt₂ c).2.2.2.2.1
      let g₁ := (fg₁ c).getD k₁ []
      let h2Sub := spSubstFrac (fn₂ c) (fn₁ c) h₂ Ps₁ h₁ d₁
      let H := spMul (fn₁ c) h₁ h2Sub
      let tD := transDen (fn₁ c) k₁ l₂
      let Dh2 := spMaxDeg (fn₂ c) h₂
      (List.range (fn₁ c)).foldl (fun ok j =>
        let P2j := Ps₂.getD j []
        let DP2 := spMaxDeg (fn₂ c) P2j
        let P2Sub := spSubstFrac (fn₂ c) (fn₁ c) P2j Ps₁ h₁ d₁
        let numC := spMul (fn₁ c) (spPow (fn₁ c) h₁ (d₁ * (d₂ * Dh2))) P2Sub
        let denC := spMul (fn₁ c) (spPow (fn₁ c) h₁ (d₁ * DP2)) (spPow (fn₁ c) h2Sub d₂)
        let diff := spSub (spMul (fn₁ c) numC tD)
          (spMul (fn₁ c) (transNum (fn₁ c) k₁ l₂ j) denC)
        ok && checkZeroInAwayQ (fn₁ c) g₁ H diff
          ((fow c).2.getD j (0, 0, []))) true) :=
    pfoldl_code (Primrec.comp Primrec.list_range hn₁) (Primrec.const true)
    fun hc hok hj =>
      let hn₁c := Primrec.comp hn₁ hc
      let hn₂c := Primrec.comp hn₂ hc
      let hh₁c := Primrec.comp hh₁ hc
      let hd₁c := Primrec.comp hd₁ hc
      let hd₂c := Primrec.comp hd₂ hc
      let htDc := Primrec.comp htD hc
      let hP2j := pgetD ([] : SPolyZ) (Primrec.comp hPs₂ hc) hj
      let hDP2 := Primrec₂.comp primrec_spMaxDeg hn₂c hP2j
      let hP2Sub := primrec_spSubstFrac hn₂c hn₁c hP2j (Primrec.comp hPs₁ hc) hh₁c hd₁c
      let hnumC := pcomp3 primrec_spMul hn₁c
        (pcomp3 primrec_spPow hn₁c hh₁c
          (Primrec₂.comp Primrec.nat_mul hd₁c
            (Primrec₂.comp Primrec.nat_mul hd₂c (Primrec.comp hDh2 hc)))) hP2Sub
      let hdenC := pcomp3 primrec_spMul hn₁c
        (pcomp3 primrec_spPow hn₁c hh₁c (Primrec₂.comp Primrec.nat_mul hd₁c hDP2))
        (pcomp3 primrec_spPow hn₁c (Primrec.comp hh2Sub hc) hd₂c)
      let hdiff := Primrec₂.comp primrec_spSub (pcomp3 primrec_spMul hn₁c hnumC htDc)
        (pcomp3 primrec_spMul hn₁c
          (primrec_transNum hn₁c (Primrec.comp hk₁ hc) (Primrec.comp hl₂ hc) hj) hdenC)
      (Primrec₂.comp Primrec.and hok
        (primrec_checkZeroInAwayQ hn₁c (Primrec.comp hgk hc) (Primrec.comp hH hc) hdiff
          (pgetD (0, (0 : ℤ), ([] : List SPolyZ))
            (Primrec.comp (Primrec.comp Primrec.snd how) hc) hj))).of_eq fun _ => rfl
  exact Primrec.ite (PrimrecRel.comp Primrec.eq hl₁ hk₂)
    (Primrec₂.comp Primrec.and hokU hokC) (Primrec.const true)

private lemma primrec_checkCompId {γ : Type} [Primcodable γ]
    {fn₁ fn₂ : γ → ℕ} {fg₁ : γ → List (List SPolyZ)}
    {fpts₁ fpts₂ : γ → List MorphPatchZ} {fwits : γ → List (List OverlapWitZ)}
    (hn₁ : Primrec fn₁) (hn₂ : Primrec fn₂) (hg₁ : Primrec fg₁)
    (hpts₁ : Primrec fpts₁) (hpts₂ : Primrec fpts₂) (hwits : Primrec fwits) :
    Primrec (fun c => checkCompId (fn₁ c) (fn₂ c) (fg₁ c) (fpts₁ c) (fpts₂ c) (fwits c)) :=
  pfoldl_code (h := fun c ok a =>
      (List.range (fpts₂ c).length).foldl (fun ok2 b =>
        ok2 && checkCompPair (fn₁ c) (fn₂ c) (fg₁ c)
          ((fpts₁ c).getD a defMorphPatch) ((fpts₂ c).getD b defMorphPatch)
          (((fwits c).getD a []).getD b defOverlapWit)) ok)
    (Primrec.comp Primrec.list_range (Primrec.comp Primrec.list_length hpts₁))
    (Primrec.const true) fun {_} [_] {fa _ fb} hc hok ha =>
      (pfoldl_code (h := fun x ok2 b =>
          ok2 && checkCompPair (fn₁ (fa x)) (fn₂ (fa x)) (fg₁ (fa x))
            ((fpts₁ (fa x)).getD (fb x) defMorphPatch) ((fpts₂ (fa x)).getD b defMorphPatch)
            (((fwits (fa x)).getD (fb x) []).getD b defOverlapWit))
        (Primrec.comp Primrec.list_range
          (Primrec.comp Primrec.list_length (Primrec.comp hpts₂ hc)))
        hok fun hc2 hok2 hb =>
          let hcc := Primrec.comp hc hc2
          let hac := Primrec.comp ha hc2
          (Primrec₂.comp Primrec.and hok2
            (primrec_checkCompPair (Primrec.comp hn₁ hcc) (Primrec.comp hn₂ hcc)
              (Primrec.comp hg₁ hcc)
              (pgetD defMorphPatch (Primrec.comp hpts₁ hcc) hac)
              (pgetD defMorphPatch (Primrec.comp hpts₂ hcc) hb)
              (pgetD defOverlapWit
                (pgetD ([] : List OverlapWitZ) (Primrec.comp hwits hcc) hac) hb))).of_eq
            fun _ => rfl).of_eq fun _ => rfl

private lemma primrec_checkIsoCert {γ : Type} [Primcodable γ]
    {fn₁ fn₂ : γ → ℕ} {fg₁ fg₂ : γ → List (List SPolyZ)} {fic : γ → IsoCertZ}
    (hn₁ : Primrec fn₁) (hn₂ : Primrec fn₂) (hg₁ : Primrec fg₁)
    (hg₂ : Primrec fg₂) (hic : Primrec fic) :
    Primrec (fun c => checkIsoCert (fn₁ c) (fn₂ c) (fg₁ c) (fg₂ c) (fic c)) :=
  let h1 := Primrec.comp Primrec.fst hic
  let h2 := Primrec.comp Primrec.fst (Primrec.comp Primrec.snd hic)
  let hw := Primrec.comp Primrec.snd (Primrec.comp Primrec.snd hic)
  Primrec₂.comp Primrec.and
    (Primrec₂.comp Primrec.and
      (Primrec₂.comp Primrec.and
        (primrec_checkMorphCert hn₁ hn₂ hg₁ hg₂ h1)
        (primrec_checkMorphCert hn₂ hn₁ hg₂ hg₁ h2))
      (primrec_checkCompId hn₁ hn₂ hg₁ (Primrec.comp Primrec.fst h1)
        (Primrec.comp Primrec.fst h2) (Primrec.comp Primrec.fst hw)))
    (primrec_checkCompId hn₂ hn₁ hg₂ (Primrec.comp Primrec.fst h2)
      (Primrec.comp Primrec.fst h1) (Primrec.comp Primrec.snd hw))

private lemma primrec_intChartGensList : Primrec intChartGensList :=
  pmap (Primrec.comp Primrec.list_range (Primrec.comp Primrec.succ Primrec.fst))
    (pmap (Primrec.comp Primrec.snd Primrec.fst)
      (pcomp3 primrec_spDehomog
        (Primrec.comp Primrec.fst (Primrec.comp Primrec.fst Primrec.fst))
        (Primrec.comp Primrec.snd Primrec.fst) Primrec.snd))

private lemma primrec_ratChartGensList : Primrec ratChartGensList :=
  pmap (Primrec.comp Primrec.list_range (Primrec.comp Primrec.succ Primrec.fst))
    (pmap (Primrec.comp Primrec.snd Primrec.fst)
      (pcomp3 primrec_spDehomog
        (Primrec.comp Primrec.fst (Primrec.comp Primrec.fst Primrec.fst))
        (Primrec.comp Primrec.snd Primrec.fst)
        (Primrec.comp primrec_clearRatPoly Primrec.snd)))

-- Rational polynomial denominator clearing & algebraic helpers

private lemma clear_rat_poly (k : ℕ) (f : MvPolynomial (Fin k) ℚ) :
    ∃ (D : ℕ) (sp : SPolyZ), 0 < D ∧
      (evalSP k sp : MvPolynomial (Fin k) ℚ) = MvPolynomial.C (D : ℚ) * f := by
  let D : ℕ := ∏ s ∈ f.support, (MvPolynomial.coeff s f).den
  have hD : 0 < D := Finset.prod_pos fun s _ => (MvPolynomial.coeff s f).pos
  let qZ : MvPolynomial (Fin k) ℤ :=
    ∑ s ∈ f.support, MvPolynomial.monomial s
      ((MvPolynomial.coeff s f).num * ((D / (MvPolynomial.coeff s f).den : ℕ) : ℤ))
  obtain ⟨sp, _, hsp⟩ := polyZ_to_sp k qZ
  refine ⟨D, sp, hD, ?_⟩
  rw [hsp ℚ]
  conv_rhs => rw [f.as_sum]
  simp only [qZ, map_sum, MvPolynomial.map_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [MvPolynomial.C_mul_monomial]; congr 1
  set qs := MvPolynomial.coeff s f
  have hdvd : qs.den ∣ D :=
    Finset.dvd_prod_of_mem (fun x => (MvPolynomial.coeff x f).den) hs
  have hdm : (qs.den : ℚ) * ((D / qs.den : ℕ) : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr qs.den_nz : (qs.den : ℚ) ≠ 0)
  change (qs.den : ℚ) * ((qs.num * ((D / qs.den : ℕ) : ℤ) : ℤ) : ℚ) = _
  push_cast
  calc (qs.den : ℚ) * ((qs.num : ℚ) * ((D / qs.den : ℕ) : ℚ))
      = (qs.num : ℚ) * ((qs.den : ℚ) * ((D / qs.den : ℕ) : ℚ)) := by ring
    _ = (qs.num : ℚ) * (D : ℚ) := by rw [hdm]
    _ = (D : ℚ) * (qs * (qs.den : ℚ)) := by rw [Rat.mul_den_eq_num, mul_comm]
    _ = (qs.den : ℚ) * ((D : ℚ) * qs) := by ring

private lemma clear_rat_poly_family (k m : ℕ) (fs : Fin m → MvPolynomial (Fin k) ℚ) :
    ∃ (D : ℕ) (sps : Fin m → SPolyZ), 0 < D ∧
      ∀ i : Fin m, (evalSP k (sps i) : MvPolynomial (Fin k) ℚ) =
        MvPolynomial.C (D : ℚ) * fs i := by
  choose Ds sps hDs hsps using fun i => clear_rat_poly k (fs i)
  let D : ℕ := ∏ i : Fin m, Ds i
  refine ⟨D, fun i => spScale ((∏ j ∈ Finset.univ.erase i, Ds j : ℕ) : ℤ) (sps i),
    Finset.prod_pos (fun i _ => hDs i), fun i => ?_⟩
  have hD : (D : ℚ) = ((∏ j ∈ Finset.univ.erase i, Ds j : ℕ) : ℚ) * (Ds i : ℚ) := by
    have : D = (∏ j ∈ Finset.univ.erase i, Ds j) * Ds i := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ Ds (Finset.mem_univ i)]
    exact_mod_cast this
  rw [evalSP_scale, hsps i, ← mul_assoc, ← map_mul, hD]
  congr 2

private lemma succAboveNat_eq {n : ℕ} (k : Fin (n + 1)) (j : Fin n) :
    succAboveNat k.1 j.1 = (k.succAbove j).1 := by
  unfold succAboveNat
  by_cases h : j.1 < k.1
  · have hlt : j.castSucc < k := h
    simp [h, Fin.succAbove, hlt]
  · have hlt : ¬ j.castSucc < k := h
    simp [h, Fin.succAbove, hlt]

private lemma evalSP_transDen {R : Type} [CommRing R] {n : ℕ} (k₁ k₂ : Fin (n + 1)) :
    (evalSP n (transDen n k₁.1 k₂.1) : MvPolynomial (Fin n) R) =
      dehomogAlgHom R n k₁ (MvPolynomial.X k₂) := by
  unfold transDen
  by_cases h : k₁ = k₂
  · subst h; rw [if_pos rfl, evalSP_const, map_one, map_one, dehomogAlgHom_X_self]
  · have hne : k₁.1 ≠ k₂.1 := Fin.val_ne_of_ne h
    rw [if_neg hne, dehomogAlgHom_X_ne R n k₁ k₂ (Ne.symm h)]
    have hidx : chartIdxNat k₁.1 k₂.1 = (chartIdx k₁ k₂ (Ne.symm h)).1 := by
      simp only [chartIdxNat, chartIdx]; split_ifs with hlt <;> rfl
    rw [hidx]
    exact evalSP_var n (chartIdx k₁ k₂ (Ne.symm h))

private lemma evalSP_transNum {R : Type} [CommRing R] {n : ℕ} (k₁ k₂ : Fin (n + 1)) (j : Fin n) :
    (evalSP n (transNum n k₁.1 k₂.1 j.1) : MvPolynomial (Fin n) R) =
      dehomogAlgHom R n k₁ (MvPolynomial.X (k₂.succAbove j)) := by
  unfold transNum
  dsimp only
  rw [succAboveNat_eq k₂ j]
  by_cases h : k₂.succAbove j = k₁
  · rw [if_pos (congr_arg Fin.val h), h, evalSP_const, map_one, map_one, dehomogAlgHom_X_self]
  · rw [if_neg (Fin.val_ne_of_ne h), dehomogAlgHom_X_ne R n k₁ _ h]
    have hidx : chartIdxNat k₁.1 (k₂.succAbove j).1 = (chartIdx k₁ (k₂.succAbove j) h).1 := by
      simp only [chartIdxNat, chartIdx]; split_ifs with hlt <;> rfl
    rw [hidx]
    exact evalSP_var n (chartIdx k₁ (k₂.succAbove j) h)

private lemma dehomogPresIdeal_rat_eq (X : ProjPresentation ℚ) (k : Fin (X.1 + 1)) :
    dehomogPresIdeal X k =
      Ideal.span { g : MvPolynomial (Fin X.1) ℚ |
        ∃ f ∈ clearChartGens X k.1, g = evalSP X.1 f } := by
  unfold dehomogPresIdeal clearChartGens
  apply le_antisymm <;> rw [Ideal.span_le]
  · rintro _ ⟨_, ⟨⟨f, hf⟩, rfl⟩, rfl⟩
    obtain ⟨D, hD, hev⟩ := clearRatPoly_eval (X.1 + 1) f
    have hmem : (evalSP X.1 (spDehomog X.1 k.1 (clearRatPoly f)) : MvPolynomial (Fin X.1) ℚ) ∈
        Ideal.span { g | ∃ q ∈ X.2.map fun r => spDehomog X.1 k.1 (clearRatPoly r),
          g = evalSP X.1 q } :=
      Ideal.subset_span ⟨_, List.mem_map.mpr ⟨f, hf, rfl⟩, rfl⟩
    rw [evalSP_dehomog, hev, map_mul, dehomogAlgHom_C] at hmem
    have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
    have hinv := Ideal.mul_mem_left _ (MvPolynomial.C (D : ℚ)⁻¹) hmem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hDne, map_one, one_mul] at hinv
  · rintro _ ⟨_, hf, rfl⟩
    obtain ⟨f, hfX, rfl⟩ := List.mem_map.mp hf
    obtain ⟨D, _, hev⟩ := clearRatPoly_eval (X.1 + 1) f
    rw [evalSP_dehomog, hev, map_mul, dehomogAlgHom_C]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ⟨⟨f, hfX⟩, rfl⟩, rfl⟩)

private def IsChartGensFor (P : ProjPresentation ℚ) (gens : List (List SPolyZ)) : Prop :=
  ∀ k : Fin (P.1 + 1),
    dehomogPresIdeal P k =
      Ideal.span { g : MvPolynomial (Fin P.1) ℚ | ∃ f ∈ gens.getD k.1 [], g = evalSP P.1 f }

private lemma isChartGensFor_int (M : ProjPresentation ℤ) :
    IsChartGensFor (mapPresentation (algebraMap ℤ ℚ) M) (intChartGensList M) := fun k => by
  unfold intChartGensList
  rw [getD_map_range (M.1 + 1) _ [] k.1 k.2]
  exact dehomogPresIdeal_int_eq (algebraMap ℤ ℚ) M k

private lemma isChartGensFor_rat (X : ProjPresentation ℚ) :
    IsChartGensFor X (ratChartGensList X) := fun k => by
  unfold ratChartGensList
  rw [getD_map_range (X.1 + 1) _ [] k.1 k.2]
  exact dehomogPresIdeal_rat_eq X k

private lemma checkUnitInAwayQ_iff {P : ProjPresentation ℚ} {gens : List (List SPolyZ)}
    (hG : IsChartGensFor P gens) (k : Fin (P.1 + 1)) (H w : SPolyZ) :
    (∃ uw : UnitWitZ, checkUnitInAwayQ P.1 (gens.getD k.1 []) H w uw = true) ↔
    IsUnit (algebraMap (chartQuot P k)
      (Localization.Away (Ideal.Quotient.mk (dehomogPresIdeal P k) (evalSP P.1 H)))
      (Ideal.Quotient.mk (dehomogPresIdeal P k) (evalSP P.1 w))) := by
  let Ik := dehomogPresIdeal P k
  let Ak := chartQuot P k
  let HA : Ak := Ideal.Quotient.mk Ik (evalSP P.1 H)
  let wA : Ak := Ideal.Quotient.mk Ik (evalSP P.1 w)
  let LH := Localization.Away HA
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨e0, t0, uInv, s0, cofs0⟩, hok⟩
    simp only [checkUnitInAwayQ, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨ht0, hok⟩ := hok
    have hmem : (evalSP P.1 (spSub (spMul P.1 uInv w) (spScale t0 (spPow P.1 H e0))) :
        MvPolynomial (Fin P.1) ℚ) ∈ Ik := by
      dsimp only [Ik]; rw [hG k]; exact (spInIdealQ_iff P.1 _ _).mp ⟨s0, cofs0, hok⟩
    have h0 : Ideal.Quotient.mk Ik
        (evalSP P.1 (spSub (spMul P.1 uInv w) (spScale t0 (spPow P.1 H e0)))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [evalSP_sub, evalSP_mul, evalSP_scale, evalSP_pow,
      map_sub, map_mul, map_mul, map_pow, sub_eq_zero] at h0
    obtain ⟨uH, huH⟩ := (IsLocalization.map_units LH
      (⟨HA, ⟨1, pow_one HA⟩⟩ : Submonoid.powers HA)).pow e0
    have ht0Q : (t0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht0
    refine IsUnit.of_mul_eq_one
      (algebraMap ℚ LH (t0 : ℚ)⁻¹ * (↑uH⁻¹ : LH) *
        algebraMap Ak LH (Ideal.Quotient.mk Ik (evalSP P.1 uInv))) ?_
    have heq : algebraMap Ak LH (Ideal.Quotient.mk Ik (evalSP P.1 uInv)) * algebraMap Ak LH wA =
        algebraMap ℚ LH (t0 : ℚ) * (uH : LH) := by
      rw [← map_mul, h0, map_mul, map_pow, ← huH]; congr 1
    calc algebraMap Ak LH wA *
            (algebraMap ℚ LH (t0 : ℚ)⁻¹ * (↑uH⁻¹ : LH) *
              algebraMap Ak LH (Ideal.Quotient.mk Ik (evalSP P.1 uInv)))
        = algebraMap ℚ LH (t0 : ℚ)⁻¹ * (↑uH⁻¹ : LH) *
            (algebraMap Ak LH (Ideal.Quotient.mk Ik (evalSP P.1 uInv)) * algebraMap Ak LH wA) := by
          ring
      _ = (algebraMap ℚ LH (t0 : ℚ)⁻¹ * algebraMap ℚ LH (t0 : ℚ)) * ((↑uH⁻¹ : LH) * uH) := by
          rw [heq]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ ht0Q, map_one, Units.inv_mul, one_mul]
  · intro hunit
    obtain ⟨u, hu⟩ := hunit
    rcases IsLocalization.exists_mk'_eq (Submonoid.powers HA) (↑u⁻¹ : LH) with ⟨invA, sm, hinv⟩
    obtain ⟨m, hm_eq⟩ := sm.2
    have hmul : algebraMap Ak LH (invA * wA) = algebraMap Ak LH (HA ^ m) := by
      have hs : algebraMap Ak LH (HA ^ m) * (↑u⁻¹ : LH) = algebraMap Ak LH invA := by
        dsimp only at hm_eq; rw [hm_eq, ← hinv]; exact IsLocalization.mk'_spec' LH invA sm
      rw [map_mul, ← hs, mul_assoc, ← hu, Units.inv_mul, mul_one]
    rcases (IsLocalization.eq_iff_exists (Submonoid.powers HA) LH).mp hmul with ⟨se, he⟩
    obtain ⟨e, he_eq⟩ := se.2
    rw [← he_eq] at he
    obtain ⟨invQ, hinvQ⟩ := Ideal.Quotient.mk_surjective invA
    obtain ⟨D, uInv, hD, huInv⟩ := clear_rat_poly P.1 invQ
    have ht0 : ((D : ℤ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hD)
    have hmem : (evalSP P.1 (spSub (spMul P.1 (spMul P.1 (spPow P.1 H e) uInv) w)
        (spScale (D : ℤ) (spPow P.1 H (e + m)))) : MvPolynomial (Fin P.1) ℚ) ∈ Ik := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, evalSP_sub, evalSP_mul, evalSP_mul, evalSP_pow,
        evalSP_scale, evalSP_pow, huInv, map_sub, map_mul, map_mul, map_mul, map_pow,
        map_mul, map_pow, hinvQ, sub_eq_zero]
      change HA ^ e * (Ideal.Quotient.mk Ik (MvPolynomial.C (D : ℚ)) * invA) * wA =
        Ideal.Quotient.mk Ik (MvPolynomial.C (algebraMap ℤ ℚ (D : ℤ))) * HA ^ (e + m)
      have hc : algebraMap ℤ ℚ (D : ℤ) = (D : ℚ) := Int.cast_natCast D
      rw [hc, pow_add]
      calc HA ^ e * (Ideal.Quotient.mk Ik (MvPolynomial.C (D : ℚ)) * invA) * wA
          = Ideal.Quotient.mk Ik (MvPolynomial.C (D : ℚ)) * (HA ^ e * (invA * wA)) := by ring
        _ = Ideal.Quotient.mk Ik (MvPolynomial.C (D : ℚ)) * (HA ^ e * HA ^ m) := by rw [he]
    dsimp only [Ik] at hmem; rw [hG k] at hmem
    obtain ⟨s0, cofs0, hok⟩ := (spInIdealQ_iff P.1 _ _).mpr hmem
    exact ⟨(e + m, (D : ℤ), spMul P.1 (spPow P.1 H e) uInv, s0, cofs0),
      by simp only [checkUnitInAwayQ, decide_eq_true_eq, Bool.and_eq_true]; exact ⟨ht0, hok⟩⟩

private lemma checkZeroInAwayQ_iff {P : ProjPresentation ℚ} {gens : List (List SPolyZ)}
    (hG : IsChartGensFor P gens) (k : Fin (P.1 + 1)) (H diff : SPolyZ) :
    (∃ zw : ℕ × ℤ × List SPolyZ,
      checkZeroInAwayQ P.1 (gens.getD k.1 []) H diff zw = true) ↔
    algebraMap (chartQuot P k)
      (Localization.Away (Ideal.Quotient.mk (dehomogPresIdeal P k) (evalSP P.1 H)))
      (Ideal.Quotient.mk (dehomogPresIdeal P k) (evalSP P.1 diff)) = 0 := by
  let Ik := dehomogPresIdeal P k
  let Ak := chartQuot P k
  let HA : Ak := Ideal.Quotient.mk Ik (evalSP P.1 H)
  let LH := Localization.Away HA
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨e, s, cofs⟩, hok⟩
    have hmem : (evalSP P.1 (spMul P.1 (spPow P.1 H e) diff) : MvPolynomial (Fin P.1) ℚ) ∈ Ik := by
      dsimp only [Ik]; rw [hG k]; exact (spInIdealQ_iff P.1 _ _).mp ⟨s, cofs, hok⟩
    have h0 : algebraMap Ak LH
        (Ideal.Quotient.mk Ik (evalSP P.1 (spMul P.1 (spPow P.1 H e) diff))) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    rw [evalSP_mul, evalSP_pow, map_mul, map_pow, map_mul, map_pow] at h0
    obtain ⟨uH, huH⟩ := (IsLocalization.map_units LH
      (⟨HA, ⟨1, pow_one HA⟩⟩ : Submonoid.powers HA)).pow e
    rw [← huH] at h0
    exact uH.mul_right_inj.mp (by simpa only [mul_zero] using h0)
  · intro h0
    have h0' : algebraMap Ak LH (Ideal.Quotient.mk Ik (evalSP P.1 diff)) =
        algebraMap Ak LH 0 := by rw [h0, map_zero]
    rcases (IsLocalization.eq_iff_exists (Submonoid.powers HA) LH).mp h0' with ⟨se, he⟩
    obtain ⟨e, he_eq⟩ := se.2
    rw [← he_eq, mul_zero] at he
    have hmem : (evalSP P.1 (spMul P.1 (spPow P.1 H e) diff) : MvPolynomial (Fin P.1) ℚ) ∈ Ik := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, evalSP_mul, evalSP_pow, map_mul, map_pow]
      exact he
    dsimp only [Ik] at hmem; rw [hG k] at hmem
    obtain ⟨s, cofs, hok⟩ := (spInIdealQ_iff P.1 _ _).mpr hmem
    exact ⟨(e, s, cofs), hok⟩

/-- Preimage of `(chartOpenImm P hP k₂).opensRange` under `chartOpenImm P hP k₁` is
`PrimeSpectrum.basicOpen (mk (evalSP P.1 (transDen P.1 k₁.1 k₂.1)))`. -/
private lemma chartOpenImm_preimage_range (P : ProjPresentation ℚ) (hP : IsHomogeneousPres P)
    (k₁ k₂ : Fin (P.1 + 1)) :
    chartOpenImm P hP k₁ ⁻¹ᵁ (chartOpenImm P hP k₂).opensRange =
      PrimeSpectrum.basicOpen
        (Ideal.Quotient.mk (dehomogPresIdeal P k₁) (evalSP P.1 (transDen P.1 k₁.1 k₂.1))) := by
  let _ : GradedAlgebra (projGrading ℚ P.1) := MvPolynomial.gradedAlgebra
  refine (congr_arg _ (chartOpenImm_opensRange P hP k₂)).trans
    ((Scheme.Hom.comp_preimage (chartOpenImm P hP k₁)
      (projIdealSheaf ℚ P.1 (presIdeal P)).subschemeι _).symm.trans ?_)
  refine (congr_arg (· ⁻¹ᵁ (stdOpen ℚ P.1 k₂).1) (chartOpenImm_comp_subschemeι P hP k₁)).trans
    ((Scheme.Hom.comp_preimage _ _ _).trans ?_)
  have hpre : Proj.awayι (projGrading ℚ P.1) (MvPolynomial.X k₁)
      (MvPolynomial.isHomogeneous_X ℚ k₁) Nat.one_pos ⁻¹ᵁ (stdOpen ℚ P.1 k₂).1 =
      PrimeSpectrum.basicOpen
        (HomogeneousLocalization.Away.isLocalizationElem
          (MvPolynomial.isHomogeneous_X ℚ k₁) (MvPolynomial.isHomogeneous_X ℚ k₂)) :=
    Proj.awayι_preimage_basicOpen (projGrading ℚ P.1)
      (MvPolynomial.isHomogeneous_X ℚ k₁) Nat.one_pos
      (MvPolynomial.isHomogeneous_X ℚ k₂) Nat.one_pos
  refine (congr_arg _ hpre).trans ?_
  change PrimeSpectrum.basicOpen (Ideal.Quotient.mk (dehomogPresIdeal P k₁)
    (awayRingEquiv ℚ P.1 k₁ _)) = _
  congr 1
  rw [evalSP_transDen]
  change Ideal.Quotient.mk (dehomogPresIdeal P k₁)
    (awayRingEquiv ℚ P.1 k₁
      (HomogeneousLocalization.Away.mk (projGrading ℚ P.1)
        (MvPolynomial.isHomogeneous_X ℚ k₁) 1 (MvPolynomial.X k₂ ^ 1) _)) = _
  rw [awayRingEquiv_mk, pow_one]

/-- Canonical chart transition algebra hom `chartQuot P k₂ →ₐ[ℚ] (chartQuot P k₁)[1/transDen]`,
commuting with `chartOpenImm P hP`. -/
private lemma chartTransition_exists (P : ProjPresentation ℚ) (hP : IsHomogeneousPres P)
    (k₁ k₂ : Fin (P.1 + 1)) :
    let dA : chartQuot P k₁ :=
      Ideal.Quotient.mk (dehomogPresIdeal P k₁) (evalSP P.1 (transDen P.1 k₁.1 k₂.1))
    let Ld := Localization.Away dA
    ∃ (τ : chartQuot P k₂ →ₐ[ℚ] Ld) (ud : Ldˣ),
      algebraMap (chartQuot P k₁) Ld dA = (ud : Ld) ∧
      (∀ j : Fin P.1,
        τ (Ideal.Quotient.mk (dehomogPresIdeal P k₂) (MvPolynomial.X j)) =
          algebraMap (chartQuot P k₁) Ld
            (Ideal.Quotient.mk (dehomogPresIdeal P k₁)
              (evalSP P.1 (transNum P.1 k₁.1 k₂.1 j.1))) * (↑ud⁻¹ : Ld)) ∧
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ chartOpenImm P hP k₂ =
        Spec.map (CommRingCat.ofHom (algebraMap (chartQuot P k₁) Ld)) ≫ chartOpenImm P hP k₁ := by
  let _ : GradedAlgebra (projGrading ℚ P.1) := MvPolynomial.gradedAlgebra
  let I₁ := dehomogPresIdeal P k₁
  let I₂ := dehomogPresIdeal P k₂
  let A₁ := chartQuot P k₁
  let A₂ := chartQuot P k₂
  let dA : A₁ := Ideal.Quotient.mk I₁ (evalSP P.1 (transDen P.1 k₁.1 k₂.1))
  let Ld := Localization.Away dA
  obtain ⟨ud, hud⟩ := IsLocalization.map_units Ld (⟨dA, ⟨1, pow_one dA⟩⟩ : Submonoid.powers dA)
  let toL : MvPolynomial (Fin P.1) ℚ →ₐ[ℚ] Ld :=
    (IsScalarTower.toAlgHom ℚ A₁ Ld).comp (Ideal.Quotient.mkₐ ℚ I₁)
  let τPoly : MvPolynomial (Fin P.1) ℚ →ₐ[ℚ] Ld :=
    MvPolynomial.aeval fun j : Fin P.1 =>
      toL (evalSP P.1 (transNum P.1 k₁.1 k₂.1 j.1)) * (↑ud⁻¹ : Ld)
  -- Key identity on homogeneous polynomials: `τPoly (dehomog k₂ F) * ud^d = toL (dehomog k₁ F)`
  have hhom_id : ∀ (d : ℕ) (F : MvPolynomial (Fin (P.1 + 1)) ℚ), F.IsHomogeneous d →
      τPoly (dehomogAlgHom ℚ P.1 k₂ F) * (ud : Ld) ^ d = toL (dehomogAlgHom ℚ P.1 k₁ F) := by
    intro d F hF
    have hFs := F.as_sum
    conv_lhs => rw [hFs]
    conv_rhs => rw [hFs]
    rw [map_sum, map_sum, Finset.sum_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsd : (∑ i : Fin (P.1 + 1), s i) = d := by
      rw [← weight_one_eq_sum]; exact hF (MvPolynomial.mem_support_iff.mp hs)
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      map_mul, map_mul, map_mul, map_mul, dehomogAlgHom_C, dehomogAlgHom_C,
      mul_assoc]
    have hC : τPoly (MvPolynomial.C (MvPolynomial.coeff s F)) =
        toL (MvPolynomial.C (MvPolynomial.coeff s F)) := by
      change τPoly (algebraMap ℚ _ _) = toL (algebraMap ℚ _ _)
      rw [AlgHom.commutes, AlgHom.commutes]
    rw [hC]; congr 1
    rw [k₂.prod_univ_succAbove (fun i => MvPolynomial.X i ^ s i),
      map_mul, map_pow, dehomogAlgHom_X_self, one_pow, one_mul,
      map_mul, map_pow, map_prod, map_prod, map_prod, map_mul]
    have hsplit_d : d = s k₂ + ∑ j : Fin P.1, s (k₂.succAbove j) := by
      rw [← hsd, ← k₂.sum_univ_succAbove (fun i => s i)]
    rw [hsplit_d, pow_add]
    have hdk2 : (ud : Ld) = toL (dehomogAlgHom ℚ P.1 k₁ (MvPolynomial.X k₂)) := by
      rw [hud, ← evalSP_transDen]; rfl
    have hprod_eq : (∏ j : Fin P.1, τPoly (dehomogAlgHom ℚ P.1 k₂
        (MvPolynomial.X (k₂.succAbove j) ^ s (k₂.succAbove j)))) *
        (ud : Ld) ^ (∑ j : Fin P.1, s (k₂.succAbove j)) =
        ∏ j : Fin P.1, toL (dehomogAlgHom ℚ P.1 k₁
          (MvPolynomial.X (k₂.succAbove j) ^ s (k₂.succAbove j))) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow, map_pow, dehomogAlgHom_X_succAbove, map_pow, map_pow, ← mul_pow]
      apply congr_arg (· ^ s (k₂.succAbove j))
      simp only [τPoly, MvPolynomial.aeval_X]
      rw [mul_assoc, Units.inv_mul, mul_one, evalSP_transNum]
    rw [mul_comm ((ud : Ld) ^ s k₂), ← mul_assoc, hprod_eq, mul_comm, hdk2,
      ← map_pow, ← map_prod, ← map_prod]
  have hkill : ∀ q ∈ I₂, τPoly q = 0 := by
    intro q hq
    unfold I₂ dehomogPresIdeal at hq
    refine Submodule.span_induction ?_ (map_zero τPoly)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun c x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hq
    rintro _ ⟨_, ⟨⟨f, hf⟩, rfl⟩, rfl⟩
    obtain ⟨_, d, hd⟩ := hP f hf
    have hid := hhom_id d (evalSparsePoly P.1 f) hd
    have hr0 : toL (dehomogAlgHom ℚ P.1 k₁ (evalSparsePoly P.1 f)) = 0 := by
      change algebraMap A₁ Ld (Ideal.Quotient.mk I₁ _) = 0
      have hm : dehomogAlgHom ℚ P.1 k₁ (evalSparsePoly P.1 f) ∈ I₁ :=
        Ideal.subset_span ⟨_, ⟨⟨f, hf⟩, rfl⟩, rfl⟩
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero]
    rw [hr0] at hid
    exact (ud ^ d).mul_left_inj.mp (by simpa only [Units.val_pow_eq_pow_val, zero_mul] using hid)
  let τ : A₂ →ₐ[ℚ] Ld := Ideal.Quotient.liftₐ I₂ τPoly hkill
  refine ⟨τ, ud, hud.symm, fun j => by
    change τPoly (MvPolynomial.X j) = _; simp only [τPoly, MvPolynomial.aeval_X]; rfl, ?_⟩
  -- Check equality after composing with the monomorphism `subschemeι : projSubscheme P ⟶ ℙ^n_ℚ`
  have hci : IsClosedImmersion (projIdealSheaf ℚ P.1 (presIdeal P)).subschemeι :=
    (subscheme_helpers (projIdealSheaf ℚ P.1 (presIdeal P)) (stdOpen ℚ P.1 0)).1
  apply (cancel_mono (projIdealSheaf ℚ P.1 (presIdeal P)).subschemeι).mp
  have hc1 : chartOpenImm P hP k₁ ≫ (projIdealSheaf ℚ P.1 (presIdeal P)).subschemeι = _ :=
    chartOpenImm_comp_subschemeι P hP k₁
  have hc2 : chartOpenImm P hP k₂ ≫ (projIdealSheaf ℚ P.1 (presIdeal P)).subschemeι = _ :=
    chartOpenImm_comp_subschemeι P hP k₂
  refine (Category.assoc _ _ _).trans ((congr_arg (_ ≫ ·) hc2).trans ?_)
  symm
  refine (Category.assoc _ _ _).trans ((congr_arg (_ ≫ ·) hc1).trans ?_)
  symm
  refine (Category.assoc _ _ _).symm.trans ((congr_arg (· ≫ _) (Spec.map_comp _ _).symm).trans ?_)
  symm
  refine (Category.assoc _ _ _).symm.trans ((congr_arg (· ≫ _) (Spec.map_comp _ _).symm).trans ?_)
  symm
  -- Factor both `Proj.awayι (X k₁)` and `Proj.awayι (X k₂)` through `Proj.awayι (X k₁ * X k₂)`!
  let x : MvPolynomial (Fin (P.1 + 1)) ℚ := MvPolynomial.X k₁ * MvPolynomial.X k₂
  let aw1 := HomogeneousLocalization.awayMap (projGrading ℚ P.1)
    (MvPolynomial.isHomogeneous_X ℚ k₂) (x := x) rfl
  let aw2 := HomogeneousLocalization.awayMap (projGrading ℚ P.1)
    (MvPolynomial.isHomogeneous_X ℚ k₁) (x := x) (mul_comm _ _)
  let u12 : HomogeneousLocalization.Away (projGrading ℚ P.1) (MvPolynomial.X k₁) :=
    HomogeneousLocalization.Away.isLocalizationElem
      (MvPolynomial.isHomogeneous_X ℚ k₁) (MvPolynomial.isHomogeneous_X ℚ k₂)
  let alg1 : Algebra (HomogeneousLocalization.Away (projGrading ℚ P.1) (MvPolynomial.X k₁))
      (HomogeneousLocalization.Away (projGrading ℚ P.1) x) := aw1.toAlgebra
  have hloc1 : @IsLocalization.Away _ _ u12 _ _ alg1 :=
    HomogeneousLocalization.Away.isLocalization_mul (𝒜 := projGrading ℚ P.1)
      (MvPolynomial.isHomogeneous_X ℚ k₁) (MvPolynomial.isHomogeneous_X ℚ k₂) rfl Nat.one_ne_zero
  let f1 : HomogeneousLocalization.Away (projGrading ℚ P.1) (MvPolynomial.X k₁) →+* Ld :=
    (algebraMap A₁ Ld).comp ((Ideal.Quotient.mk I₁).comp (awayRingEquiv ℚ P.1 k₁).toRingHom)
  have hf1_eq : f1 u12 = (ud : Ld) := by
    rw [hud]
    change algebraMap A₁ Ld (Ideal.Quotient.mk I₁ (awayRingEquiv ℚ P.1 k₁ u12)) =
      algebraMap A₁ Ld dA
    congr 2
    dsimp only [u12]
    rw [evalSP_transDen, awayRingEquiv_mk, pow_one]
  have hf1_u : IsUnit (f1 u12) := hf1_eq ▸ ud.isUnit
  let ψx : HomogeneousLocalization.Away (projGrading ℚ P.1) x →+* Ld :=
    @IsLocalization.Away.lift _ _ _ _ alg1 _ _ u12 hloc1 f1 hf1_u
  have hψ_aw1 : ψx.comp aw1 = f1 :=
    RingHom.ext fun z => @IsLocalization.Away.lift_eq _ _ _ _ alg1 _ _ u12 hloc1 f1 hf1_u z
  have hψ_aw2 : ψx.comp aw2 =
      τ.toRingHom.comp ((Ideal.Quotient.mk I₂).comp (awayRingEquiv ℚ P.1 k₂).toRingHom) := by
    ext z
    obtain ⟨d, F, hF, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
      (projGrading ℚ P.1) (MvPolynomial.isHomogeneous_X ℚ k₂) z
    simp only [RingHom.coe_comp, Function.comp_apply]
    apply (ud ^ d).mul_left_inj.mp
    rw [Units.val_pow_eq_pow_val]
    have hF' : F.IsHomogeneous d := by have h := hF; rwa [smul_eq_mul, mul_one] at h
    have hrhs : τ (Ideal.Quotient.mk I₂ (dehomogAlgHom ℚ P.1 k₂ F)) * (ud : Ld) ^ d =
        toL (dehomogAlgHom ℚ P.1 k₁ F) := hhom_id d F hF'
    have haw2 : (awayRingEquiv ℚ P.1 k₂).toRingHom
        (HomogeneousLocalization.Away.mk (projGrading ℚ P.1)
          (MvPolynomial.isHomogeneous_X ℚ k₂) d F hF) = dehomogAlgHom ℚ P.1 k₂ F :=
      awayRingEquiv_mk ℚ P.1 k₂ d F hF
    rw [haw2]; change _ = τ _ * (ud : Ld) ^ d; rw [hrhs]
    have hmul_x : aw2 (HomogeneousLocalization.Away.mk (projGrading ℚ P.1)
        (MvPolynomial.isHomogeneous_X ℚ k₂) d F hF) * aw1 (u12 ^ d) =
        aw1 (HomogeneousLocalization.Away.mk (projGrading ℚ P.1)
          (MvPolynomial.isHomogeneous_X ℚ k₁) d F hF) := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_mul, map_pow]
      erw [HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_awayMap_mk]
      have hu_val : (aw1 u12).val ^ d =
          Localization.mk (MvPolynomial.X k₂ ^ (2 * d))
            (⟨x ^ d, ⟨d, rfl⟩⟩ : Submonoid.powers x) := by
        change HomogeneousLocalization.val (aw1 (HomogeneousLocalization.Away.mk _ _ 1 _ _)) ^ d = _
        erw [HomogeneousLocalization.val_awayMap_mk]
        rw [Localization.mk_pow]
        congr 1
        · simp only [pow_one, pow_mul, ← sq]
        · apply Subtype.ext; change (x ^ 1) ^ d = x ^ d; rw [pow_one]
      rw [HomogeneousLocalization.val_pow, hu_val, Localization.mk_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one, one_mul, x]; ring
    have hψ_u : ψx (aw1 (u12 ^ d)) = (ud : Ld) ^ d := by
      change (ψx.comp aw1) (u12 ^ d) = _
      rw [hψ_aw1, map_pow, hf1_eq]
    rw [← hψ_u, ← map_mul, hmul_x]
    change (ψx.comp aw1) _ = _
    rw [hψ_aw1]
    change algebraMap A₁ Ld (Ideal.Quotient.mk I₁ (awayRingEquiv ℚ P.1 k₁ _)) = _
    rw [awayRingEquiv_mk]; rfl
  have h1_eq : CommRingCat.ofHom
      ((Ideal.Quotient.mk I₁).comp (awayRingEquiv ℚ P.1 k₁).toRingHom) ≫
      CommRingCat.ofHom (algebraMap A₁ Ld) =
      CommRingCat.ofHom aw1 ≫ CommRingCat.ofHom ψx := CommRingCat.hom_ext hψ_aw1.symm
  have h2_eq : CommRingCat.ofHom
      ((Ideal.Quotient.mk I₂).comp (awayRingEquiv ℚ P.1 k₂).toRingHom) ≫
      CommRingCat.ofHom τ.toRingHom =
      CommRingCat.ofHom aw2 ≫ CommRingCat.ofHom ψx := CommRingCat.hom_ext hψ_aw2.symm
  rw [h1_eq, h2_eq, Spec.map_comp, Spec.map_comp]
  refine (Category.assoc _ _ _).trans ((congr_arg (Spec.map (CommRingCat.ofHom ψx) ≫ ·) ?_).trans
    (Category.assoc _ _ _).symm)
  have haw1 := Proj.SpecMap_awayMap_awayι (projGrading ℚ P.1)
    (f := MvPolynomial.X k₁) (MvPolynomial.isHomogeneous_X ℚ k₁) Nat.one_pos
    (g := MvPolynomial.X k₂) (MvPolynomial.isHomogeneous_X ℚ k₂) (m' := 1) (x := x) rfl
  have haw2 := Proj.SpecMap_awayMap_awayι (projGrading ℚ P.1)
    (f := MvPolynomial.X k₂) (MvPolynomial.isHomogeneous_X ℚ k₂) Nat.one_pos
    (g := MvPolynomial.X k₁) (MvPolynomial.isHomogeneous_X ℚ k₁) (m' := 1) (x := x) (mul_comm _ _)
  exact haw2.trans haw1.symm

/-- Two affine morphisms into charts `k₁, k₂` of `projSubscheme P` agree after composing with
`chartOpenImm P hP` iff the transition denominator is invertible and coordinate equations hold. -/
private lemma spec_comp_chartOpenImm_eq_iff (P : ProjPresentation ℚ) (hP : IsHomogeneousPres P)
    (k₁ k₂ : Fin (P.1 + 1)) {L : Type} [CommRing L] [Algebra ℚ L]
    (α₁ : chartQuot P k₁ →ₐ[ℚ] L) (α₂ : chartQuot P k₂ →ₐ[ℚ] L) :
    Spec.map (CommRingCat.ofHom α₁.toRingHom) ≫ chartOpenImm P hP k₁ =
      Spec.map (CommRingCat.ofHom α₂.toRingHom) ≫ chartOpenImm P hP k₂ ↔
    IsUnit (α₁ (Ideal.Quotient.mk (dehomogPresIdeal P k₁)
      (evalSP P.1 (transDen P.1 k₁.1 k₂.1)))) ∧
    ∀ j : Fin P.1,
      α₂ (Ideal.Quotient.mk (dehomogPresIdeal P k₂) (MvPolynomial.X j)) *
        α₁ (Ideal.Quotient.mk (dehomogPresIdeal P k₁)
          (evalSP P.1 (transDen P.1 k₁.1 k₂.1))) =
      α₁ (Ideal.Quotient.mk (dehomogPresIdeal P k₁)
        (evalSP P.1 (transNum P.1 k₁.1 k₂.1 j.1))) := by
  let dA : chartQuot P k₁ :=
    Ideal.Quotient.mk (dehomogPresIdeal P k₁) (evalSP P.1 (transDen P.1 k₁.1 k₂.1))
  let Ld := Localization.Away dA
  obtain ⟨τ, ud, hud, hτX, hτ_comm⟩ := chartTransition_exists P hP k₁ k₂
  refine ⟨fun heq => ?_, fun ⟨hu, hcoord⟩ => ?_⟩
  · have htop : PrimeSpectrum.basicOpen (α₁ dA) = ⊤ := by
      have hbo_pre : PrimeSpectrum.basicOpen (α₁ dA) =
          (Spec.map (CommRingCat.ofHom α₁.toRingHom)) ⁻¹ᵁ PrimeSpectrum.basicOpen dA := rfl
      rw [hbo_pre, ← chartOpenImm_preimage_range P hP k₁ k₂,
        ← Scheme.Hom.comp_preimage (Spec.map (CommRingCat.ofHom α₁.toRingHom))
          (chartOpenImm P hP k₁),
        heq]
      refine top_le_iff.mp fun y _ => ?_
      exact ⟨(Spec.map (CommRingCat.ofHom α₂.toRingHom)) y, rfl⟩
    have hu : IsUnit (α₁ dA) := by
      by_contra hnu
      obtain ⟨m, hm_max, hdm⟩ := Ideal.exists_le_maximal (Ideal.span {α₁ dA})
        (Ideal.span_singleton_ne_top hnu)
      have hmem : (⟨m, hm_max.isPrime⟩ : PrimeSpectrum L) ∈ PrimeSpectrum.basicOpen (α₁ dA) := by
        rw [htop]; trivial
      exact hmem (hdm (Ideal.subset_span rfl))
    let βRing : Ld →+* L := IsLocalization.Away.lift dA hu
    have hβ_alg : βRing.comp (algebraMap (chartQuot P k₁) Ld) = α₁.toRingHom :=
      RingHom.ext fun z => IsLocalization.Away.lift_eq dA hu z
    have hspec_eq : Spec.map (CommRingCat.ofHom (βRing.comp τ.toRingHom)) =
        Spec.map (CommRingCat.ofHom α₂.toRingHom) := by
      apply (cancel_mono (chartOpenImm P hP k₂)).mp
      rw [← heq, show CommRingCat.ofHom (βRing.comp τ.toRingHom) =
        CommRingCat.ofHom τ.toRingHom ≫ CommRingCat.ofHom βRing from rfl,
        Spec.map_comp, Category.assoc, hτ_comm, ← Category.assoc, ← Spec.map_comp,
        show CommRingCat.ofHom (algebraMap (chartQuot P k₁) Ld) ≫ CommRingCat.ofHom βRing =
          CommRingCat.ofHom α₁.toRingHom from CommRingCat.hom_ext hβ_alg]
    have hring_eq : βRing.comp τ.toRingHom = α₂.toRingHom :=
      CommRingCat.hom_ext_iff.mp (Spec.map_injective hspec_eq)
    refine ⟨hu, fun j => ?_⟩
    have hj := RingHom.congr_fun hring_eq
      (Ideal.Quotient.mk (dehomogPresIdeal P k₂) (MvPolynomial.X j))
    simp only [RingHom.coe_comp, Function.comp_apply] at hj
    change α₂.toRingHom _ * α₁.toRingHom _ = _
    rw [← hj, show τ.toRingHom _ = _ from hτX j, map_mul, mul_assoc]
    have hβ_ud : βRing (↑ud⁻¹ : Ld) * α₁ dA = 1 := by
      have : α₁ dA = βRing (ud : Ld) := by
        rw [← hud]; exact (IsLocalization.Away.lift_eq dA hu dA).symm
      rw [this, ← map_mul, Units.inv_mul, map_one]
    change _ * (βRing (↑ud⁻¹ : Ld) * α₁ dA) = _
    rw [hβ_ud, mul_one]
    exact IsLocalization.Away.lift_eq dA hu _
  · let βRing : Ld →+* L := IsLocalization.Away.lift dA hu
    have hβ_alg : βRing.comp (algebraMap (chartQuot P k₁) Ld) = α₁.toRingHom :=
      RingHom.ext fun z => IsLocalization.Away.lift_eq dA hu z
    let β : Ld →ₐ[ℚ] L :=
      { βRing with
        commutes' := fun q => by
          change (βRing.comp (algebraMap (chartQuot P k₁) Ld)) (algebraMap ℚ _ q) = _
          rw [hβ_alg]; exact α₁.commutes q }
    have hβτ : β.comp τ = α₂ := by
      have hpoly : (β.comp τ).comp (Ideal.Quotient.mkₐ ℚ (dehomogPresIdeal P k₂)) =
          α₂.comp (Ideal.Quotient.mkₐ ℚ (dehomogPresIdeal P k₂)) := by
        refine MvPolynomial.algHom_ext fun j : Fin P.1 => ?_
        change βRing (τ (Ideal.Quotient.mk _ (MvPolynomial.X j))) =
          α₂ (Ideal.Quotient.mk _ (MvPolynomial.X j))
        have hu_copy := hu; obtain ⟨u, hu_eq⟩ := hu_copy
        apply u.mul_left_inj.mp
        rw [hu_eq]; change βRing _ * α₁.toRingHom dA = α₂.toRingHom _ * α₁.toRingHom dA
        rw [show α₂.toRingHom _ * α₁.toRingHom dA = _ from hcoord j, hτX j, map_mul, mul_assoc]
        have hβ_ud : βRing (↑ud⁻¹ : Ld) * α₁ dA = 1 := by
          have : α₁ dA = βRing (ud : Ld) := by
            rw [← hud]; exact (IsLocalization.Away.lift_eq dA hu dA).symm
          rw [this, ← map_mul, Units.inv_mul, map_one]
        change _ * (βRing (↑ud⁻¹ : Ld) * α₁ dA) = _
        rw [hβ_ud, mul_one]
        exact IsLocalization.Away.lift_eq dA hu _
      ext z
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact AlgHom.congr_fun hpoly q
    have h2 : CommRingCat.ofHom α₂.toRingHom =
        CommRingCat.ofHom τ.toRingHom ≫ CommRingCat.ofHom βRing :=
      CommRingCat.hom_ext (congr_arg AlgHom.toRingHom hβτ.symm)
    have h1 : CommRingCat.ofHom α₁.toRingHom =
        CommRingCat.ofHom (algebraMap (chartQuot P k₁) Ld) ≫ CommRingCat.ofHom βRing :=
      CommRingCat.hom_ext hβ_alg.symm
    rw [h2, Spec.map_comp, Category.assoc, hτ_comm, ← Category.assoc, ← Spec.map_comp, ← h1]

/-- Construct the patch algebra hom `chartQuot P₂ l →ₐ[ℚ] (chartQuot P₁ k)[1/h]` from a verified
`MorphPatchZ`. -/
private noncomputable def evalPatchAlgHom {P₁ P₂ : ProjPresentation ℚ}
    {gens₁ gens₂ : List (List SPolyZ)} (hG₁ : IsChartGensFor P₁ gens₁)
    (hG₂ : IsChartGensFor P₂ gens₂) (pt : MorphPatchZ)
    (hok : checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ pt = true)
    (hk : pt.1 < P₁.1 + 1) (hl : pt.2.1 < P₂.1 + 1) :
    chartQuot P₂ ⟨pt.2.1, hl⟩ →ₐ[ℚ]
      Localization.Away
        (Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨pt.1, hk⟩) (evalSP P₁.1 pt.2.2.1)) := by
  let k : Fin (P₁.1 + 1) := ⟨pt.1, hk⟩
  let l : Fin (P₂.1 + 1) := ⟨pt.2.1, hl⟩
  let h := pt.2.2.1; let d := pt.2.2.2.1; let Ps := pt.2.2.2.2.1
  let I₁ := dehomogPresIdeal P₁ k
  let I₂ := dehomogPresIdeal P₂ l
  let A₁ := chartQuot P₁ k
  let hA : A₁ := Ideal.Quotient.mk I₁ (evalSP P₁.1 h)
  let Lh := Localization.Away hA
  let toL : MvPolynomial (Fin P₁.1) ℚ →ₐ[ℚ] Lh :=
    (IsScalarTower.toAlgHom ℚ A₁ Lh).comp (Ideal.Quotient.mkₐ ℚ I₁)
  let uh : Lhˣ := (IsLocalization.map_units Lh (⟨hA, ⟨1, pow_one hA⟩⟩ : Submonoid.powers hA)).unit
  have huh : toL (evalSP P₁.1 h) = (uh : Lh) :=
    (IsLocalization.map_units Lh (⟨hA, ⟨1, pow_one hA⟩⟩ : Submonoid.powers hA)).unit_spec.symm
  let φPoly : MvPolynomial (Fin P₂.1) ℚ →ₐ[ℚ] Lh :=
    MvPolynomial.aeval fun j : Fin P₂.1 =>
      toL (evalSP P₁.1 (Ps.getD j.1 [])) * (↑(uh ^ d)⁻¹ : Lh)
  refine Ideal.Quotient.liftₐ I₂ φPoly ?_
  unfold checkMorphPatch at hok
  simp only [Bool.and_eq_true, foldl_and_true, List.mem_range, decide_eq_true_eq] at hok
  obtain ⟨_, hrel⟩ := hok
  intro q hq
  change q ∈ dehomogPresIdeal P₂ l at hq
  rw [hG₂ l, sp_list_ideal_eq] at hq
  refine Submodule.span_induction ?_ (map_zero φPoly)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun c x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hq
  rintro _ ⟨idx, rfl⟩
  have h0 : toL (evalSP P₁.1 (spSubstFrac P₂.1 P₁.1
      ((gens₂.getD l.1 []).getD idx.1 []) Ps h d)) = 0 :=
    (checkZeroInAwayQ_iff hG₁ k h _).mp ⟨_, hrel idx.1 idx.2⟩
  rw [evalSP_substFrac P₂.1 P₁.1 _ Ps h d toL uh huh] at h0
  exact (uh ^ (d * spMaxDeg P₂.1 ((gens₂.getD l.1 []).getD idx.1 []))).mul_right_inj.mp
    (by simpa only [Units.val_pow_eq_pow_val, mul_zero] using h0)

private lemma pullback_openImm_hom_eq_iff {W X₁ X₂ Y Z : Scheme}
    (ι₁ : X₁ ⟶ Y) (ι₂ : X₂ ⟶ Y) [IsOpenImmersion ι₁] [IsOpenImmersion ι₂]
    (j₁ : W ⟶ X₁) (j₂ : W ⟶ X₂) (hcomm : j₁ ≫ ι₁ = j₂ ≫ ι₂)
    (hjι : IsOpenImmersion (j₁ ≫ ι₁))
    (hcov : ∀ (y₁ : X₁) (y₂ : X₂), ι₁ y₁ = ι₂ y₂ → ∃ w : W, (j₁ ≫ ι₁) w = ι₁ y₁)
    (f₁ : X₁ ⟶ Z) (f₂ : X₂ ⟶ Z) :
    (pullback.fst ι₁ ι₂ ≫ f₁ = pullback.snd ι₁ ι₂ ≫ f₂) ↔ (j₁ ≫ f₁ = j₂ ≫ f₂) := by
  have hpb_open : IsOpenImmersion (pullback.fst ι₁ ι₂ ≫ ι₁) :=
    MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have hrange : Set.range (j₁ ≫ ι₁) = Set.range (pullback.fst ι₁ ι₂ ≫ ι₁) := by
    have h1 : (pullback.fst ι₁ ι₂ ≫ ι₁).opensRange = ι₁.opensRange ⊓ ι₂.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Hom.opensRange_pullbackFst,
        Scheme.Hom.image_preimage_eq_opensRange_inf]
    change ((j₁ ≫ ι₁).opensRange : Set Y) = ((pullback.fst ι₁ ι₂ ≫ ι₁).opensRange : Set Y)
    rw [h1]; apply Set.Subset.antisymm
    · rintro _ ⟨w, rfl⟩; exact ⟨⟨j₁ w, rfl⟩, ⟨j₂ w, (congr_arg (· w) hcomm).symm⟩⟩
    · rintro _ ⟨⟨y₁, rfl⟩, ⟨y₂, hy₂⟩⟩; exact hcov y₁ y₂ hy₂.symm
  let e : W ≅ pullback ι₁ ι₂ := IsOpenImmersion.isoOfRangeEq (j₁ ≫ ι₁) _ hrange
  have he1 : e.hom ≫ pullback.fst ι₁ ι₂ = j₁ :=
    (cancel_mono ι₁).mp ((Category.assoc _ _ _).trans (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _))
  have he2 : e.hom ≫ pullback.snd ι₁ ι₂ = j₂ :=
    (cancel_mono ι₂).mp (by rw [Category.assoc, ← pullback.condition, ← Category.assoc, he1, hcomm])
  refine ⟨fun h => ?_, fun h => (cancel_epi e.hom).mp ?_⟩
  · rw [← he1, ← he2, Category.assoc, h, Category.assoc]
  · rw [← Category.assoc, he1, ← Category.assoc, he2, h]

private lemma spec_away_lift_comp {A B : Type} [CommRing A] [CommRing B] (h : A)
    (f : A →+* B) (hu : IsUnit (f h)) :
    Spec.map (CommRingCat.ofHom
        (IsLocalization.Away.lift (S := Localization.Away h) h (g := f) hu)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away h))) =
    Spec.map (CommRingCat.ofHom f) := by
  rw [← Spec.map_comp]
  exact congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z =>
    IsLocalization.Away.lift_eq (S := Localization.Away h) h (g := f) hu z))

private lemma mem_opensRange_away {A : Type} [CommRing A] (f : A) {y : PrimeSpectrum A}
    (hy : y ∈ PrimeSpectrum.basicOpen f) :
    ∃ z : Spec (CommRingCat.of (Localization.Away f)),
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))) z = y := by
  exact (SetLike.ext_iff.mp
    (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) f).symm y).mp hy

private lemma evalPatchAlgHom_X {P₁ P₂ : ProjPresentation ℚ}
    {gens₁ gens₂ : List (List SPolyZ)} (hG₁ : IsChartGensFor P₁ gens₁)
    (hG₂ : IsChartGensFor P₂ gens₂) (pt : MorphPatchZ)
    (hok : checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ pt = true)
    (hk : pt.1 < P₁.1 + 1) (hl : pt.2.1 < P₂.1 + 1) (j : Fin P₂.1) :
    let hA : chartQuot P₁ ⟨pt.1, hk⟩ :=
      Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨pt.1, hk⟩) (evalSP P₁.1 pt.2.2.1)
    evalPatchAlgHom hG₁ hG₂ pt hok hk hl
        (Ideal.Quotient.mk (dehomogPresIdeal P₂ ⟨pt.2.1, hl⟩) (MvPolynomial.X j)) *
      algebraMap (chartQuot P₁ ⟨pt.1, hk⟩) (Localization.Away hA) hA ^ pt.2.2.2.1 =
    algebraMap (chartQuot P₁ ⟨pt.1, hk⟩) (Localization.Away hA)
      (Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨pt.1, hk⟩)
        (evalSP P₁.1 (pt.2.2.2.2.1.getD j.1 []))) := by
  intro hA
  let uh := (IsLocalization.map_units (Localization.Away hA)
    (⟨hA, ⟨1, pow_one hA⟩⟩ : Submonoid.powers hA)).unit
  have huh : algebraMap _ (Localization.Away hA) hA = (uh : Localization.Away hA) :=
    (IsLocalization.map_units (Localization.Away hA)
      (⟨hA, ⟨1, pow_one hA⟩⟩ : Submonoid.powers hA)).unit_spec.symm
  have hev : evalPatchAlgHom hG₁ hG₂ pt hok hk hl
      (Ideal.Quotient.mk (dehomogPresIdeal P₂ ⟨pt.2.1, hl⟩) (MvPolynomial.X j)) =
      algebraMap (chartQuot P₁ ⟨pt.1, hk⟩) (Localization.Away hA)
        (Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨pt.1, hk⟩)
          (evalSP P₁.1 (pt.2.2.2.2.1.getD j.1 []))) *
        (↑(uh ^ pt.2.2.2.1)⁻¹ : Localization.Away hA) := by
    exact MvPolynomial.aeval_X _ j
  rw [hev, huh, ← Units.val_pow_eq_pow_val, mul_assoc, Units.inv_mul, mul_one]

/-- Soundness and completeness of `checkPatchOverlap`: two verified patches agree on the
intersection of their open-immersion images in `projSubscheme P₁` iff `checkPatchOverlap` has a
witness. -/
private lemma checkPatchOverlap_iff {P₁ P₂ : ProjPresentation ℚ}
    (hP₁ : IsHomogeneousPres P₁) (hP₂ : IsHomogeneousPres P₂)
    {gens₁ gens₂ : List (List SPolyZ)} (hG₁ : IsChartGensFor P₁ gens₁)
    (hG₂ : IsChartGensFor P₂ gens₂) (pt₁ pt₂ : MorphPatchZ)
    (hok₁ : checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ pt₁ = true)
    (hok₂ : checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ pt₂ = true)
    (hk₁ : pt₁.1 < P₁.1 + 1) (hl₁ : pt₁.2.1 < P₂.1 + 1)
    (hk₂ : pt₂.1 < P₁.1 + 1) (hl₂ : pt₂.2.1 < P₂.1 + 1) :
    let h₁A : chartQuot P₁ ⟨pt₁.1, hk₁⟩ :=
      Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨pt₁.1, hk₁⟩) (evalSP P₁.1 pt₁.2.2.1)
    let h₂A : chartQuot P₁ ⟨pt₂.1, hk₂⟩ :=
      Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨pt₂.1, hk₂⟩) (evalSP P₁.1 pt₂.2.2.1)
    let ι₁ := Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away h₁A))) ≫
      chartOpenImm P₁ hP₁ ⟨pt₁.1, hk₁⟩
    let ι₂ := Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away h₂A))) ≫
      chartOpenImm P₁ hP₁ ⟨pt₂.1, hk₂⟩
    let f₁ := Spec.map (CommRingCat.ofHom (evalPatchAlgHom hG₁ hG₂ pt₁ hok₁ hk₁ hl₁).toRingHom) ≫
      chartOpenImm P₂ hP₂ ⟨pt₁.2.1, hl₁⟩
    let f₂ := Spec.map (CommRingCat.ofHom (evalPatchAlgHom hG₁ hG₂ pt₂ hok₂ hk₂ hl₂).toRingHom) ≫
      chartOpenImm P₂ hP₂ ⟨pt₂.2.1, hl₂⟩
    (∃ ow : OverlapWitZ, checkPatchOverlap P₁.1 P₂.1 gens₁ pt₁ pt₂ ow = true) ↔
      pullback.fst ι₁ ι₂ ≫ f₁ = pullback.snd ι₁ ι₂ ≫ f₂ := by
  let k₁ : Fin (P₁.1 + 1) := ⟨pt₁.1, hk₁⟩; let l₁ : Fin (P₂.1 + 1) := ⟨pt₁.2.1, hl₁⟩
  let k₂ : Fin (P₁.1 + 1) := ⟨pt₂.1, hk₂⟩; let l₂ : Fin (P₂.1 + 1) := ⟨pt₂.2.1, hl₂⟩
  let h₁ := pt₁.2.2.1; let d₁ := pt₁.2.2.2.1; let Ps₁ := pt₁.2.2.2.2.1
  let h₂ := pt₂.2.2.1; let d₂ := pt₂.2.2.2.1; let Ps₂ := pt₂.2.2.2.2.1
  have hd₁_pos : 1 ≤ d₁ := by
    unfold checkMorphPatch at hok₁
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok₁; exact hok₁.1.1.2
  let I₁ := dehomogPresIdeal P₁ k₁
  let A₁ := chartQuot P₁ k₁
  let A₂ := chartQuot P₁ k₂
  let mk₁ : MvPolynomial (Fin P₁.1) ℚ →ₐ[ℚ] A₁ := Ideal.Quotient.mkₐ ℚ I₁
  let h₁A : A₁ := Ideal.Quotient.mk I₁ (evalSP P₁.1 h₁)
  let h₂A : A₂ := Ideal.Quotient.mk (dehomogPresIdeal P₁ k₂) (evalSP P₁.1 h₂)
  let tD := transDen P₁.1 k₁.1 k₂.1
  let tNs := transNums P₁.1 k₁.1 k₂.1
  let dA : A₁ := Ideal.Quotient.mk (dehomogPresIdeal P₁ k₁) (evalSP P₁.1 tD)
  let h2Sub := spSubstFrac P₁.1 P₁.1 h₂ tNs tD 1
  let H := spMul P₁.1 (spMul P₁.1 h₁ tD) h2Sub
  let HA : A₁ := mk₁ (evalSP P₁.1 H)
  let LH := Localization.Away HA
  let toLH : MvPolynomial (Fin P₁.1) ℚ →ₐ[ℚ] LH := (IsScalarTower.toAlgHom ℚ A₁ LH).comp mk₁
  -- Build canonical open-immersion model `Spec LH` for `pullback ι₁ ι₂`!
  have hHA_eq : HA = h₁A * dA * mk₁ (evalSP P₁.1 h2Sub) := by
    change mk₁ (evalSP P₁.1 (spMul P₁.1 (spMul P₁.1 h₁ tD) h2Sub)) = _
    rw [evalSP_mul, evalSP_mul, map_mul, map_mul]; rfl
  have hHA_u : IsUnit (algebraMap A₁ LH HA) :=
    IsLocalization.map_units LH (⟨HA, ⟨1, pow_one HA⟩⟩ : Submonoid.powers HA)
  have h12_3 := isUnit_of_map_eq_mul (algebraMap A₁ LH) hHA_u hHA_eq
  have h1_2 := isUnit_of_map_eq_mul (algebraMap A₁ LH) h12_3.1 rfl
  have hh₁_u : IsUnit (algebraMap A₁ LH h₁A) := h1_2.1
  have hdA_u : IsUnit (algebraMap A₁ LH dA) := h1_2.2
  have hh2Sub_u : IsUnit (algebraMap A₁ LH (mk₁ (evalSP P₁.1 h2Sub))) := h12_3.2
  obtain ⟨τ, ud, hud, hτX, hτ_comm⟩ := chartTransition_exists P₁ hP₁ k₁ k₂
  let r1 : Localization.Away h₁A →ₐ[ℚ] LH :=
    { IsLocalization.Away.lift h₁A hh₁_u with
      commutes' := fun q => by
        change IsLocalization.Away.lift h₁A hh₁_u (algebraMap A₁ _ (algebraMap ℚ A₁ q)) = _
        rw [IsLocalization.Away.lift_eq]; rfl }
  let rd : Localization.Away dA →ₐ[ℚ] LH :=
    { IsLocalization.Away.lift dA hdA_u with
      commutes' := fun q => by
        change IsLocalization.Away.lift dA hdA_u (algebraMap A₁ _ (algebraMap ℚ A₁ q)) = _
        rw [IsLocalization.Away.lift_eq]; rfl }
  let τH : A₂ →ₐ[ℚ] LH := rd.comp τ
  have hdA_u_copy := hdA_u; obtain ⟨udH, hudH⟩ := hdA_u_copy
  have hτH_subst : ∀ f : SPolyZ,
      toLH (evalSP P₁.1 (spSubstFrac P₁.1 P₁.1 f tNs tD 1)) =
        (udH : LH) ^ spMaxDeg P₁.1 f *
          τH (Ideal.Quotient.mk (dehomogPresIdeal P₁ k₂) (evalSP P₁.1 f)) := fun f => by
    have hs := evalSP_substFrac P₁.1 P₁.1 f tNs tD 1 toLH udH hudH.symm
    rw [one_mul] at hs
    refine hs.trans ?_
    congr 1
    have haev : MvPolynomial.aeval (R := ℚ)
        (fun j : Fin P₁.1 => toLH (evalSP P₁.1 (tNs.getD j.1 [])) * (↑(udH ^ 1)⁻¹ : LH)) =
        τH.comp (Ideal.Quotient.mkₐ ℚ (dehomogPresIdeal P₁ k₂)) := by
      refine MvPolynomial.algHom_ext fun j : Fin P₁.1 => ?_
      simp only [MvPolynomial.aeval_X, pow_one, AlgHom.comp_apply]
      have htn : tNs.getD j.1 [] = transNum P₁.1 k₁.1 k₂.1 j.1 :=
        getD_map_range P₁.1 _ [] j.1 j.2
      change toLH (evalSP P₁.1 (tNs.getD j.1 [])) * (↑udH⁻¹ : LH) =
        rd (τ (Ideal.Quotient.mk _ (MvPolynomial.X j)))
      rw [htn, hτX j]; erw [rd.toRingHom.map_mul]
      have hrd_a : rd.toRingHom (algebraMap A₁ _
          (Ideal.Quotient.mk (dehomogPresIdeal P₁ k₁)
            (evalSP P₁.1 (transNum P₁.1 k₁.1 k₂.1 j.1)))) =
          toLH (evalSP P₁.1 (transNum P₁.1 k₁.1 k₂.1 j.1)) :=
        IsLocalization.Away.lift_eq dA hdA_u _
      have hrd_u : rd.toRingHom (↑ud⁻¹ : Localization.Away _) = (↑udH⁻¹ : LH) := by
        apply udH.mul_left_inj.mp
        rw [Units.inv_mul]
        have : (udH : LH) = rd.toRingHom (ud : Localization.Away _) := by
          rw [hudH, ← hud]; exact (IsLocalization.Away.lift_eq dA hdA_u dA).symm
        rw [this, ← map_mul, Units.inv_mul, map_one]
      rw [hrd_a, hrd_u]
    exact AlgHom.congr_fun haev (evalSP P₁.1 f)
  have hh₂_u : IsUnit (τH h₂A) := by
    have hs := hτH_subst h₂
    have h1 : IsUnit (toLH (evalSP P₁.1 h2Sub)) := hh2Sub_u
    rw [hs] at h1
    exact isUnit_of_mul_isUnit_right h1
  let r2 : Localization.Away h₂A →ₐ[ℚ] LH :=
    { IsLocalization.Away.lift (S := Localization.Away h₂A) h₂A (g := τH.toRingHom) hh₂_u with
      commutes' := fun q => by
        change IsLocalization.Away.lift h₂A (g := τH.toRingHom) hh₂_u
          (algebraMap A₂ _ (algebraMap ℚ A₂ q)) = _
        rw [IsLocalization.Away.lift_eq]; exact τH.commutes q }
  let j₁ : Spec (CommRingCat.of LH) ⟶ Spec (CommRingCat.of (Localization.Away h₁A)) :=
    Spec.map (CommRingCat.ofHom r1.toRingHom)
  let j₂ : Spec (CommRingCat.of LH) ⟶ Spec (CommRingCat.of (Localization.Away h₂A)) :=
    Spec.map (CommRingCat.ofHom r2.toRingHom)
  let ι₁ := Spec.map (CommRingCat.ofHom (algebraMap A₁ (Localization.Away h₁A))) ≫
    chartOpenImm P₁ hP₁ k₁
  let ι₂ := Spec.map (CommRingCat.ofHom (algebraMap A₂ (Localization.Away h₂A))) ≫
    chartOpenImm P₁ hP₁ k₂
  have hj₁ι₁ : j₁ ≫ ι₁ = Spec.map (CommRingCat.ofHom (algebraMap A₁ LH)) ≫
      chartOpenImm P₁ hP₁ k₁ :=
    (Category.assoc _ _ _).symm.trans
      (congr_arg (· ≫ chartOpenImm P₁ hP₁ k₁) (spec_away_lift_comp h₁A (algebraMap A₁ LH) hh₁_u))
  have hj_comm : j₁ ≫ ι₁ = j₂ ≫ ι₂ := by
    have h2 : j₂ ≫ ι₂ = Spec.map (CommRingCat.ofHom rd.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ chartOpenImm P₁ hP₁ k₂) :=
      (Category.assoc _ _ _).symm.trans ((congr_arg (· ≫ chartOpenImm P₁ hP₁ k₂)
        ((spec_away_lift_comp h₂A τH.toRingHom hh₂_u).trans
          (Spec.map_comp (CommRingCat.ofHom τ.toRingHom)
            (CommRingCat.ofHom rd.toRingHom)))).trans
        (Category.assoc _ _ _))
    have hτc : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ chartOpenImm P₁ hP₁ k₂ =
        Spec.map (CommRingCat.ofHom (algebraMap A₁ (Localization.Away dA))) ≫
          chartOpenImm P₁ hP₁ k₁ := hτ_comm
    rw [hj₁ι₁, h2]; symm
    refine (congr_arg _ hτc).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact congr_arg (· ≫ chartOpenImm P₁ hP₁ k₁)
      (spec_away_lift_comp dA (algebraMap A₁ LH) hdA_u)
  have hι₁_open : IsOpenImmersion ι₁ := MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have hι₂_open : IsOpenImmersion ι₂ := MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have hjι_open : IsOpenImmersion (j₁ ≫ ι₁) := by
    rw [hj₁ι₁]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have hcov_pb : ∀ y₁ y₂, ι₁ y₁ = ι₂ y₂ → ∃ yH, (j₁ ≫ ι₁) yH = ι₁ y₁ := by
    intro y₁ y₂ hy12
    have hz₂ : ι₁ y₁ ∈ ι₂.opensRange := ⟨y₂, hy12.symm⟩
    if True then
      suffices hmem : ∃ yH : Spec (CommRingCat.of LH),
          (Spec.map (CommRingCat.ofHom (algebraMap A₁ LH)) ≫ chartOpenImm P₁ hP₁ k₁) yH =
            ι₁ y₁ by
        obtain ⟨yH, hyH⟩ := hmem
        exact ⟨yH, (congr_arg (· yH) hj₁ι₁).trans hyH⟩
      let p₁ : PrimeSpectrum A₁ :=
        Spec.map (CommRingCat.ofHom (algebraMap A₁ (Localization.Away h₁A))) y₁
      have hp_h₁ : p₁ ∈ PrimeSpectrum.basicOpen h₁A := by
        have hr := Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A₁) h₁A
        change p₁ ∈ (PrimeSpectrum.basicOpen h₁A : Set (PrimeSpectrum A₁))
        rw [← hr]; exact ⟨y₁, rfl⟩
      have hp_dA : p₁ ∈ PrimeSpectrum.basicOpen dA := by
        have : p₁ ∈ chartOpenImm P₁ hP₁ k₁ ⁻¹ᵁ (chartOpenImm P₁ hP₁ k₂).opensRange := by
          obtain ⟨y₂, hy₂⟩ := hz₂
          exact ⟨Spec.map (CommRingCat.ofHom (algebraMap A₂ (Localization.Away h₂A))) y₂, hy₂⟩
        rwa [chartOpenImm_preimage_range P₁ hP₁ k₁ k₂] at this
      have hp_h2S : p₁ ∈ PrimeSpectrum.basicOpen (mk₁ (evalSP P₁.1 h2Sub)) := by
        obtain ⟨y₂, hy₂⟩ := hz₂
        obtain ⟨yd, hyd⟩ := mem_opensRange_away dA hp_dA
        have hτ_yd : Spec.map (CommRingCat.ofHom τ.toRingHom) yd =
            Spec.map (CommRingCat.ofHom (algebraMap A₂ (Localization.Away h₂A))) y₂ := by
          apply (chartOpenImm P₁ hP₁ k₂).isOpenEmbedding.injective
          change (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ chartOpenImm P₁ hP₁ k₂) yd = _
          rw [hτ_comm]
          change chartOpenImm P₁ hP₁ k₁
            (Spec.map (CommRingCat.ofHom (algebraMap A₁ (Localization.Away dA))) yd) = _
          rw [hyd]; exact hy₂.symm
        have hτ_h₂ : Spec.map (CommRingCat.ofHom τ.toRingHom) yd ∈
            PrimeSpectrum.basicOpen h₂A := by
          rw [hτ_yd]
          have hr2 := Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A₂) h₂A
          exact hr2.symm ▸ ⟨y₂, rfl⟩
        change ¬ mk₁ (evalSP P₁.1 h2Sub) ∈ p₁.asIdeal
        intro hmem
        have hyd_mem : algebraMap A₁ (Localization.Away dA) (mk₁ (evalSP P₁.1 h2Sub)) ∈
            yd.asIdeal := by rw [← hyd] at hmem; exact hmem
        have hs := evalSP_substFrac P₁.1 P₁.1 h₂ tNs tD 1
          ((IsScalarTower.toAlgHom ℚ A₁ (Localization.Away dA)).comp mk₁) ud hud
        rw [one_mul] at hs
        have haev : MvPolynomial.aeval (R := ℚ)
            (fun j : Fin P₁.1 =>
              algebraMap A₁ (Localization.Away dA) (mk₁ (evalSP P₁.1 (tNs.getD j.1 []))) *
                (↑(ud ^ 1)⁻¹ : Localization.Away dA)) =
            τ.comp (Ideal.Quotient.mkₐ ℚ (dehomogPresIdeal P₁ k₂)) := by
          refine MvPolynomial.algHom_ext fun j : Fin P₁.1 => ?_
          simp only [MvPolynomial.aeval_X, pow_one, AlgHom.comp_apply]
          rw [show tNs.getD j.1 [] = transNum P₁.1 k₁.1 k₂.1 j.1 from
            getD_map_range P₁.1 _ [] j.1 j.2]
          exact (hτX j).symm
        have hs' : algebraMap A₁ (Localization.Away dA) (mk₁ (evalSP P₁.1 h2Sub)) =
            (ud : Localization.Away dA) ^ spMaxDeg P₁.1 h₂ *
              τ (Ideal.Quotient.mk (dehomogPresIdeal P₁ k₂) (evalSP P₁.1 h₂)) :=
          hs.trans (congr_arg _ (AlgHom.congr_fun haev (evalSP P₁.1 h₂)))
        rw [hs'] at hyd_mem
        rcases yd.isPrime.mem_or_mem hyd_mem with hu_in | hτ_in
        · exact yd.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem yd.asIdeal hu_in (ud.isUnit.pow _))
        · exact hτ_h₂ hτ_in
      have hp_HA : p₁ ∈ PrimeSpectrum.basicOpen HA := by
        rw [hHA_eq, PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul]
        exact ⟨⟨hp_h₁, hp_dA⟩, hp_h2S⟩
      obtain ⟨yH, hyH⟩ : ∃ yH : Spec (CommRingCat.of LH),
          Spec.map (CommRingCat.ofHom (algebraMap A₁ LH)) yH = p₁ :=
        mem_opensRange_away HA hp_HA
      exact ⟨yH, congr_arg (chartOpenImm P₁ hP₁ k₁) hyH⟩
    else trivial
  let φ₁ := evalPatchAlgHom hG₁ hG₂ pt₁ hok₁ hk₁ hl₁
  let φ₂ := evalPatchAlgHom hG₁ hG₂ pt₂ hok₂ hk₂ hl₂
  let f₁ := Spec.map (CommRingCat.ofHom φ₁.toRingHom) ≫ chartOpenImm P₂ hP₂ l₁
  let f₂ := Spec.map (CommRingCat.ofHom φ₂.toRingHom) ≫ chartOpenImm P₂ hP₂ l₂
  have hpb_iff : (pullback.fst ι₁ ι₂ ≫ f₁ = pullback.snd ι₁ ι₂ ≫ f₂) ↔
      (j₁ ≫ f₁ = j₂ ≫ f₂) :=
    @pullback_openImm_hom_eq_iff _ _ _ _ _ ι₁ ι₂ hι₁_open hι₂_open j₁ j₂ hj_comm hjι_open
      hcov_pb f₁ f₂
  refine Iff.trans ?_ hpb_iff.symm
  let α₁ : chartQuot P₂ l₁ →ₐ[ℚ] LH := r1.comp φ₁
  let α₂ : chartQuot P₂ l₂ →ₐ[ℚ] LH := r2.comp φ₂
  have hjf1 : j₁ ≫ f₁ = Spec.map (CommRingCat.ofHom α₁.toRingHom) ≫ chartOpenImm P₂ hP₂ l₁ :=
    (Category.assoc _ _ _).symm.trans (congr_arg (· ≫ _) (Spec.map_comp _ _).symm)
  have hjf2 : j₂ ≫ f₂ = Spec.map (CommRingCat.ofHom α₂.toRingHom) ≫ chartOpenImm P₂ hP₂ l₂ :=
    (Category.assoc _ _ _).symm.trans (congr_arg (· ≫ _) (Spec.map_comp _ _).symm)
  rw [hjf1, hjf2, spec_comp_chartOpenImm_eq_iff P₂ hP₂ l₁ l₂ α₁ α₂]
  -- Match the unit condition and the coordinate equations!
  have hh₁_u_copy := hh₁_u; obtain ⟨uh₁, huh₁⟩ := hh₁_u_copy
  have hα₁_X : ∀ j : Fin P₂.1,
      α₁ (Ideal.Quotient.mk (dehomogPresIdeal P₂ l₁) (MvPolynomial.X j)) =
        toLH (evalSP P₁.1 (Ps₁.getD j.1 [])) * (↑(uh₁ ^ d₁)⁻¹ : LH) := fun j => by
    apply (uh₁ ^ d₁).mul_left_inj.mp
    rw [mul_assoc, Units.inv_mul, mul_one, Units.val_pow_eq_pow_val, huh₁]
    have hr1_a : ∀ z : A₁, r1 (algebraMap A₁ (Localization.Away h₁A) z) = algebraMap A₁ LH z :=
      IsLocalization.Away.lift_eq h₁A hh₁_u
    have hX := evalPatchAlgHom_X hG₁ hG₂ pt₁ hok₁ hk₁ hl₁ j
    symm
    calc toLH (evalSP P₁.1 (Ps₁.getD j.1 []))
        = r1 (algebraMap A₁ (Localization.Away h₁A) (mk₁ (evalSP P₁.1 (Ps₁.getD j.1 [])))) :=
          (hr1_a _).symm
      _ = r1 (φ₁ (Ideal.Quotient.mk _ (MvPolynomial.X j)) *
            algebraMap A₁ (Localization.Away h₁A) h₁A ^ d₁) := congr_arg r1 hX.symm
      _ = r1 (φ₁ (Ideal.Quotient.mk _ (MvPolynomial.X j))) *
            r1 (algebraMap A₁ (Localization.Away h₁A) h₁A) ^ d₁ := by rw [map_mul, map_pow]
      _ = _ := by rw [hr1_a]; rfl
  obtain ⟨uh2S, huh2S⟩ := hh2Sub_u
  have hα₂_X : ∀ j : Fin P₂.1,
      α₂ (Ideal.Quotient.mk (dehomogPresIdeal P₂ l₂) (MvPolynomial.X j)) *
        ((udH : LH) ^ spMaxDeg P₁.1 (Ps₂.getD j.1 []) * (uh2S : LH) ^ d₂) =
      (udH : LH) ^ (d₂ * spMaxDeg P₁.1 h₂) *
        toLH (evalSP P₁.1 (spSubstFrac P₁.1 P₁.1 (Ps₂.getD j.1 []) tNs tD 1)) := fun j => by
    have hr2_a : ∀ z : A₂, r2 (algebraMap A₂ (Localization.Away h₂A) z) = τH z :=
      IsLocalization.Away.lift_eq (S := Localization.Away h₂A) h₂A (g := τH.toRingHom) hh₂_u
    have hX0 := evalPatchAlgHom_X hG₁ hG₂ pt₂ hok₂ hk₂ hl₂ j
    have hX : r2 (φ₂ (Ideal.Quotient.mk _ (MvPolynomial.X j))) * τH h₂A ^ d₂ =
        τH (Ideal.Quotient.mk _ (evalSP P₁.1 (Ps₂.getD j.1 []))) := by
      calc r2 (φ₂ (Ideal.Quotient.mk _ (MvPolynomial.X j))) * τH h₂A ^ d₂
          = r2 (φ₂ (Ideal.Quotient.mk _ (MvPolynomial.X j))) *
              r2 (algebraMap A₂ (Localization.Away h₂A) h₂A) ^ d₂ := by rw [hr2_a]
        _ = r2 (φ₂ (Ideal.Quotient.mk _ (MvPolynomial.X j)) *
              algebraMap A₂ (Localization.Away h₂A) h₂A ^ d₂) := by rw [← map_pow, ← map_mul]
        _ = r2 (algebraMap A₂ (Localization.Away h₂A)
              (Ideal.Quotient.mk _ (evalSP P₁.1 (Ps₂.getD j.1 [])))) := congr_arg r2 hX0
        _ = _ := hr2_a _
    have hsP := hτH_subst (Ps₂.getD j.1 [])
    have hsh : (uh2S : LH) = (udH : LH) ^ spMaxDeg P₁.1 h₂ * τH h₂A := by
      rw [huh2S]; exact hτH_subst h₂
    rw [hsP, hsh, mul_pow, ← pow_mul]
    change r2 (φ₂ _) * _ = _
    calc r2 (φ₂ (Ideal.Quotient.mk _ (MvPolynomial.X j))) *
            ((udH : LH) ^ spMaxDeg P₁.1 (Ps₂.getD j.1 []) *
              ((udH : LH) ^ (spMaxDeg P₁.1 h₂ * d₂) * τH h₂A ^ d₂))
        = (udH : LH) ^ (d₂ * spMaxDeg P₁.1 h₂) * ((udH : LH) ^ spMaxDeg P₁.1 (Ps₂.getD j.1 []) *
            (r2 (φ₂ (Ideal.Quotient.mk _ (MvPolynomial.X j))) * τH h₂A ^ d₂)) := by
          rw [mul_comm d₂]; ring
      _ = _ := by rw [hX]
  set w12 : SPolyZ := if l₁.1 = l₂.1 then spConst P₁.1 1 else Ps₁.getD (chartIdxNat l₁.1 l₂.1) []
  have hα₁_tD : α₁ (Ideal.Quotient.mk (dehomogPresIdeal P₂ l₁)
      (evalSP P₂.1 (transDen P₂.1 l₁.1 l₂.1))) =
      if l₁.1 = l₂.1 then 1 else toLH (evalSP P₁.1 w12) * (↑(uh₁ ^ d₁)⁻¹ : LH) := by
    by_cases hll : l₁ = l₂
    · have hlv : l₁.1 = l₂.1 := congr_arg Fin.val hll
      simp only [transDen, hlv, ↓reduceIte, evalSP_const, map_one]
    · have hne : l₁.1 ≠ l₂.1 := Fin.val_ne_of_ne hll
      simp only [transDen, w12, hne, ↓reduceIte]
      have hcidx : (chartIdx l₁ l₂ (Ne.symm hll)).1 = chartIdxNat l₁.1 l₂.1 := by
        unfold chartIdx chartIdxNat; split_ifs <;> rfl
      rw [← hcidx, evalSP_var P₂.1 (chartIdx l₁ l₂ (Ne.symm hll)), hα₁_X]
  have hunit_iff : IsUnit (toLH (evalSP P₁.1 w12)) ↔
      IsUnit (α₁ (Ideal.Quotient.mk (dehomogPresIdeal P₂ l₁)
        (evalSP P₂.1 (transDen P₂.1 l₁.1 l₂.1)))) := by
    rw [hα₁_tD]
    by_cases hne : l₁.1 = l₂.1
    · simp only [w12, hne, ↓reduceIte, evalSP_const, map_one, isUnit_one]
    · simp only [hne, ↓reduceIte]
      exact ⟨fun hu => hu.mul (Units.isUnit _), fun hu => by
        simpa only [mul_assoc, Units.inv_mul, mul_one] using hu.mul (uh₁ ^ d₁).isUnit⟩
  have hcoord_iff : IsUnit (toLH (evalSP P₁.1 w12)) → ∀ j : Fin P₂.1,
      (let numL :=
        if l₁.1 = l₂.1 then Ps₁.getD j.1 []
        else if succAboveNat l₂.1 j.1 = l₁.1 then spPow P₁.1 h₁ d₁
        else Ps₁.getD (chartIdxNat l₁.1 (succAboveNat l₂.1 j.1)) []
       let denL := if l₁.1 = l₂.1 then spPow P₁.1 h₁ d₁ else w12
       let P2j := Ps₂.getD j.1 []
       let numR := spMul P₁.1 (spPow P₁.1 tD (d₂ * spMaxDeg P₁.1 h₂))
         (spSubstFrac P₁.1 P₁.1 P2j tNs tD 1)
       let denR := spMul P₁.1 (spPow P₁.1 tD (spMaxDeg P₁.1 P2j)) (spPow P₁.1 h2Sub d₂)
       toLH (evalSP P₁.1 (spSub (spMul P₁.1 numL denR) (spMul P₁.1 numR denL))) = 0) ↔
      α₂ (Ideal.Quotient.mk (dehomogPresIdeal P₂ l₂) (MvPolynomial.X j)) *
        α₁ (Ideal.Quotient.mk (dehomogPresIdeal P₂ l₁)
          (evalSP P₂.1 (transDen P₂.1 l₁.1 l₂.1))) =
      α₁ (Ideal.Quotient.mk (dehomogPresIdeal P₂ l₁)
        (evalSP P₂.1 (transNum P₂.1 l₁.1 l₂.1 j.1))) := by
    intro hwU j
    dsimp only
    set numL := if l₁.1 = l₂.1 then Ps₁.getD j.1 []
      else if succAboveNat l₂.1 j.1 = l₁.1 then spPow P₁.1 h₁ d₁
      else Ps₁.getD (chartIdxNat l₁.1 (succAboveNat l₂.1 j.1)) []
    set denL := if l₁.1 = l₂.1 then spPow P₁.1 h₁ d₁ else w12
    set P2j := Ps₂.getD j.1 []
    set uDenR : LHˣ := udH ^ spMaxDeg P₁.1 P2j * uh2S ^ d₂
    have hdenR_ev : toLH (evalSP P₁.1 (spMul P₁.1 (spPow P₁.1 tD (spMaxDeg P₁.1 P2j))
        (spPow P₁.1 h2Sub d₂))) = (uDenR : LH) := by
      rw [evalSP_mul, evalSP_pow, evalSP_pow, map_mul, map_pow, map_pow]
      change algebraMap A₁ LH dA ^ _ * algebraMap A₁ LH (mk₁ (evalSP P₁.1 h2Sub)) ^ _ = _
      rw [← hudH, ← huh2S]; rfl
    have hnumR_ev : toLH (evalSP P₁.1 (spMul P₁.1 (spPow P₁.1 tD (d₂ * spMaxDeg P₁.1 h₂))
        (spSubstFrac P₁.1 P₁.1 P2j tNs tD 1))) =
        α₂ (Ideal.Quotient.mk (dehomogPresIdeal P₂ l₂) (MvPolynomial.X j)) * (uDenR : LH) := by
      rw [evalSP_mul, evalSP_pow, map_mul, map_pow]
      change algebraMap A₁ LH dA ^ _ * _ = _
      rw [← hudH, ← hα₂_X j]; rfl
    rw [evalSP_sub, map_sub, sub_eq_zero, evalSP_mul, map_mul, hdenR_ev,
      evalSP_mul, map_mul, hnumR_ev, mul_right_comm (α₂ _)]
    have hcanR : (toLH (evalSP P₁.1 numL) * (uDenR : LH) =
        α₂ (Ideal.Quotient.mk _ (MvPolynomial.X j)) * toLH (evalSP P₁.1 denL) * (uDenR : LH)) ↔
        toLH (evalSP P₁.1 numL) =
          α₂ (Ideal.Quotient.mk _ (MvPolynomial.X j)) * toLH (evalSP P₁.1 denL) :=
      ⟨uDenR.mul_left_inj.mp, fun h => congr_arg (· * (uDenR : LH)) h⟩
    rw [hcanR, hα₁_tD]
    by_cases hll : l₁ = l₂
    · have hlv : l₁.1 = l₂.1 := congr_arg Fin.val hll
      have htn' : (evalSP P₂.1 (transNum P₂.1 l₂.1 l₂.1 j.1) : MvPolynomial (Fin P₂.1) ℚ) =
          MvPolynomial.X j := by rw [evalSP_transNum, dehomogAlgHom_X_succAbove]
      simp only [numL, denL, hlv, ↓reduceIte, evalSP_pow, map_pow, mul_one, htn', hα₁_X j]
      have hh1p : toLH (evalSP P₁.1 h₁) ^ d₁ = ((uh₁ ^ d₁ : LHˣ) : LH) := by
        change algebraMap A₁ LH h₁A ^ d₁ = _; rw [Units.val_pow_eq_pow_val, huh₁]
      rw [hh1p]
      exact ⟨fun h => by rw [h, mul_assoc, Units.mul_inv, mul_one],
        fun h => by rw [h, mul_assoc, Units.inv_mul, mul_one]⟩
    · have hne : l₁.1 ≠ l₂.1 := Fin.val_ne_of_ne hll
      simp only [numL, denL, hne, ↓reduceIte]
      have hnum_rel : toLH (evalSP P₁.1 (if succAboveNat l₂.1 j.1 = l₁.1 then spPow P₁.1 h₁ d₁
          else Ps₁.getD (chartIdxNat l₁.1 (succAboveNat l₂.1 j.1)) [])) =
          α₁ (Ideal.Quotient.mk _ (evalSP P₂.1 (transNum P₂.1 l₁.1 l₂.1 j.1))) *
            ((uh₁ ^ d₁ : LHˣ) : LH) := by
        unfold transNum; dsimp only
        rw [succAboveNat_eq l₂ j]
        by_cases hm : l₂.succAbove j = l₁
        · rw [if_pos (congr_arg Fin.val hm), if_pos (congr_arg Fin.val hm),
            evalSP_const, map_one, map_one, evalSP_pow, map_pow,
            Units.val_pow_eq_pow_val, huh₁]
          have h1 : α₁ (Ideal.Quotient.mk (dehomogPresIdeal P₂ l₁) 1) = 1 := map_one α₁
          rw [h1, one_mul]; rfl
        · rw [if_neg (Fin.val_ne_of_ne hm), if_neg (Fin.val_ne_of_ne hm)]
          have hcidx : (chartIdx l₁ (l₂.succAbove j) hm).1 =
              chartIdxNat l₁.1 (l₂.succAbove j).1 := by
            unfold chartIdx chartIdxNat; split_ifs <;> rfl
          rw [← hcidx, evalSP_var P₂.1 (chartIdx l₁ (l₂.succAbove j) hm),
            hα₁_X, mul_assoc, Units.inv_mul, mul_one]
      rw [hnum_rel, ← mul_assoc (α₂ _)]
      exact ⟨fun h => (uh₁ ^ d₁).mul_left_inj.mp (by rw [mul_assoc, Units.inv_mul, mul_one, ← h]),
        fun h => by rw [← h, mul_assoc, Units.inv_mul, mul_one]⟩
  unfold checkPatchOverlap
  simp only [Bool.and_eq_true, foldl_and_true, List.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨uw, cws⟩, huw, hcws⟩
    have hwU : IsUnit (toLH (evalSP P₁.1 w12)) :=
      (checkUnitInAwayQ_iff hG₁ k₁ H w12).mp ⟨uw, huw⟩
    refine ⟨hunit_iff.mp hwU, fun j => (hcoord_iff hwU j).mp ?_⟩
    exact (checkZeroInAwayQ_iff hG₁ k₁ H _).mp ⟨cws.getD j.1 (0, 0, []), hcws j.1 j.2⟩
  · rintro ⟨hu, hcoords⟩
    have hwU : IsUnit (toLH (evalSP P₁.1 w12)) := hunit_iff.mpr hu
    obtain ⟨uw, huw⟩ := (checkUnitInAwayQ_iff hG₁ k₁ H w12).mpr hwU
    let diffFn : ℕ → SPolyZ := fun j =>
      let numL := if l₁.1 = l₂.1 then Ps₁.getD j []
        else if succAboveNat l₂.1 j = l₁.1 then spPow P₁.1 h₁ d₁
        else Ps₁.getD (chartIdxNat l₁.1 (succAboveNat l₂.1 j)) []
      let denL := if l₁.1 = l₂.1 then spPow P₁.1 h₁ d₁ else w12
      let P2j := Ps₂.getD j []
      let numR := spMul P₁.1 (spPow P₁.1 tD (d₂ * spMaxDeg P₁.1 h₂))
        (spSubstFrac P₁.1 P₁.1 P2j tNs tD 1)
      let denR := spMul P₁.1 (spPow P₁.1 tD (spMaxDeg P₁.1 P2j)) (spPow P₁.1 h2Sub d₂)
      spSub (spMul P₁.1 numL denR) (spMul P₁.1 numR denL)
    have hex : ∀ j : Fin P₂.1, ∃ zw : ℕ × ℤ × List SPolyZ,
        checkZeroInAwayQ P₁.1 (gens₁.getD k₁.1 []) H (diffFn j.1) zw = true := fun j =>
      (checkZeroInAwayQ_iff hG₁ k₁ H (diffFn j.1)).mpr ((hcoord_iff hwU j).mpr (hcoords j))
    choose zwFn hzwFn using hex
    refine ⟨(uw, (List.range P₂.1).map fun j =>
      if hj : j < P₂.1 then zwFn ⟨j, hj⟩ else (0, 0, [])), huw, fun j hj => ?_⟩
    rw [getD_map_range P₂.1 _ _ j hj, dif_pos hj]
    exact hzwFn ⟨j, hj⟩

/-- Glue a verified `MorphCertZ` into a `Spec ℚ`-morphism `projSubscheme P₁ ⟶ projSubscheme P₂`. -/
private lemma checkMorphPatch_bounds {n₁ n₂ : ℕ} {g₁ g₂ : List (List SPolyZ)}
    {pt : MorphPatchZ} (h : checkMorphPatch n₁ n₂ g₁ g₂ pt = true) :
    pt.1 < n₁ + 1 ∧ pt.2.1 < n₂ + 1 := by
  unfold checkMorphPatch at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

private lemma glue_morphCert {P₁ P₂ : ProjPresentation ℚ}
    (hP₁ : IsHomogeneousPres P₁) (hP₂ : IsHomogeneousPres P₂)
    {gens₁ gens₂ : List (List SPolyZ)} (hG₁ : IsChartGensFor P₁ gens₁)
    (hG₂ : IsChartGensFor P₂ gens₂) (mc : MorphCertZ)
    (hok : checkMorphCert P₁.1 P₂.1 gens₁ gens₂ mc = true) :
    ∃ Φ : projSubscheme P₁ ⟶ projSubscheme P₂,
      Φ ≫ projSubschemeToSpec P₂ = projSubschemeToSpec P₁ ∧
      ∀ (a : Fin mc.1.length) (hk : mc.1[a.1].1 < P₁.1 + 1) (hl : mc.1[a.1].2.1 < P₂.1 + 1)
        (hpa : checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ mc.1[a.1] = true),
        (Spec.map (CommRingCat.ofHom (algebraMap (chartQuot P₁ ⟨mc.1[a.1].1, hk⟩)
          (Localization.Away (Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨mc.1[a.1].1, hk⟩)
            (evalSP P₁.1 mc.1[a.1].2.2.1))))) ≫
          chartOpenImm P₁ hP₁ ⟨mc.1[a.1].1, hk⟩) ≫ Φ =
        Spec.map (CommRingCat.ofHom (evalPatchAlgHom hG₁ hG₂ mc.1[a.1] hpa hk hl).toRingHom) ≫
          chartOpenImm P₂ hP₂ ⟨mc.1[a.1].2.1, hl⟩ := by
  have hok' := hok
  unfold checkMorphCert at hok'
  simp only [Bool.and_eq_true, foldl_and_true, List.mem_range] at hok'
  rcases hok' with ⟨⟨hpts, hcov⟩, hov⟩
  let pts := mc.1
  have hpa : ∀ a : Fin pts.length, checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ pts[a.1] = true :=
    fun a => hpts pts[a.1] (List.getElem_mem a.2)
  have hka : ∀ a : Fin pts.length, pts[a.1].1 < P₁.1 + 1 := fun a => by
    have h := hpa a; unfold checkMorphPatch at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
  have hla : ∀ a : Fin pts.length, pts[a.1].2.1 < P₂.1 + 1 := fun a => by
    have h := hpa a; unfold checkMorphPatch at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2
  let hA : ∀ a : Fin pts.length, chartQuot P₁ ⟨pts[a.1].1, hka a⟩ := fun a =>
    Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨pts[a.1].1, hka a⟩) (evalSP P₁.1 pts[a.1].2.2.1)
  let Obj : Fin pts.length → Scheme := fun a => Spec (CommRingCat.of (Localization.Away (hA a)))
  let ι : ∀ a : Fin pts.length, Obj a ⟶ projSubscheme P₁ := fun a =>
    Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away (hA a)))) ≫
      chartOpenImm P₁ hP₁ ⟨pts[a.1].1, hka a⟩
  have hι_open : ∀ a : Fin pts.length, IsOpenImmersion (ι a) := fun _ =>
    MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have hcovers : ∀ x : projSubscheme P₁, ∃ a : Fin pts.length, x ∈ Set.range (ι a) := by
    intro x
    have hx_top : x ∈ (⨆ k : Fin (P₁.1 + 1), (chartOpenImm P₁ hP₁ k).opensRange) :=
      (iSup_chartOpenImm_opensRange P₁ hP₁).symm ▸ trivial
    obtain ⟨k, y, rfl⟩ := TopologicalSpace.Opens.mem_iSup.mp hx_top
    let hs := pts.filterMap fun pt => if pt.1 = k.1 then some pt.2.2.1 else none
    have h1 : (evalSP P₁.1 (spConst P₁.1 1) : MvPolynomial (Fin P₁.1) ℚ) ∈
        Ideal.span { q | ∃ f ∈ hs ++ gens₁.getD k.1 [], q = evalSP P₁.1 f } :=
      (spInIdealQ_iff P₁.1 _ _).mp ⟨_, _, hcov k.1 k.2⟩
    rw [evalSP_const, map_one, map_one] at h1
    have hnot_all : ∃ f ∈ hs,
        Ideal.Quotient.mk (dehomogPresIdeal P₁ k) (evalSP P₁.1 f) ∉ y.asIdeal := by
      by_contra hall; push Not at hall
      have hsub : Ideal.span { q : MvPolynomial (Fin P₁.1) ℚ |
          ∃ f ∈ hs ++ gens₁.getD k.1 [], q = evalSP P₁.1 f } ≤
          y.asIdeal.comap (Ideal.Quotient.mk (dehomogPresIdeal P₁ k)) := by
        rw [Ideal.span_le]
        rintro _ ⟨f, hf, rfl⟩
        rcases List.mem_append.mp hf with hf | hf
        · exact hall f hf
        · change Ideal.Quotient.mk (dehomogPresIdeal P₁ k) (evalSP P₁.1 f) ∈ y.asIdeal
          have hm : (evalSP P₁.1 f : MvPolynomial (Fin P₁.1) ℚ) ∈ dehomogPresIdeal P₁ k := by
            rw [hG₁ k]; exact Ideal.subset_span ⟨f, hf, rfl⟩
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm]; exact zero_mem _
      exact y.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hsub h1))
    obtain ⟨f, hf_hs, hf_not⟩ := hnot_all
    obtain ⟨pt, hpt_mem, hpt_eq⟩ := List.mem_filterMap.mp hf_hs
    split_ifs at hpt_eq with hptk
    cases Option.some.inj hpt_eq
    obtain ⟨ai, hai, rfl⟩ := List.getElem_of_mem hpt_mem
    let a : Fin pts.length := ⟨ai, hai⟩
    have hkeq : (⟨pts[a.1].1, hka a⟩ : Fin (P₁.1 + 1)) = k := Fin.ext hptk
    have hy_bo : y ∈ PrimeSpectrum.basicOpen
        (Ideal.Quotient.mk (dehomogPresIdeal P₁ k) (evalSP P₁.1 pts[a.1].2.2.1)) := hf_not
    have hgen : ∀ (k' : Fin (P₁.1 + 1)) (hk' : k' = k),
        ∃ z : Spec (CommRingCat.of (Localization.Away
          (Ideal.Quotient.mk (dehomogPresIdeal P₁ k') (evalSP P₁.1 pts[a.1].2.2.1)))),
          (Spec.map (CommRingCat.ofHom (algebraMap (chartQuot P₁ k') _)) ≫
            chartOpenImm P₁ hP₁ k') z = chartOpenImm P₁ hP₁ k y := by
      intro k' hk'; subst hk'
      obtain ⟨z, hz⟩ := mem_opensRange_away _ hy_bo
      exact ⟨z, congr_arg (chartOpenImm P₁ hP₁ k') hz⟩
    obtain ⟨z, hz⟩ := hgen ⟨pts[a.1].1, hka a⟩ hkeq
    exact ⟨a, z, hz⟩
  let 𝒰 : (projSubscheme P₁).OpenCover := Scheme.Cover.mkOfCovers (Fin pts.length) Obj ι hcovers
  let fa : ∀ a : Fin pts.length, Obj a ⟶ projSubscheme P₂ := fun a =>
    Spec.map (CommRingCat.ofHom
      (evalPatchAlgHom hG₁ hG₂ pts[a.1] (hpa a) (hka a) (hla a)).toRingHom) ≫
      chartOpenImm P₂ hP₂ ⟨pts[a.1].2.1, hla a⟩
  have hcompat : ∀ a b : Fin pts.length,
      pullback.fst (𝒰.f a) (𝒰.f b) ≫ fa a = pullback.snd (𝒰.f a) (𝒰.f b) ≫ fa b := by
    intro a b
    refine (checkPatchOverlap_iff hP₁ hP₂ hG₁ hG₂ pts[a.1] pts[b.1]
      (hpa a) (hpa b) (hka a) (hla a) (hka b) (hla b)).mp
      ⟨(mc.2.2.getD a.1 []).getD b.1 defOverlapWit, ?_⟩
    have hab := (foldl2_and_true (List.range pts.length) (List.range pts.length)
      (fun i j => checkPatchOverlap P₁.1 P₂.1 gens₁ (pts.getD i defMorphPatch)
        (pts.getD j defMorphPatch) ((mc.2.2.getD i []).getD j defOverlapWit))).mp hov
      a.1 (List.mem_range.mpr a.2) b.1 (List.mem_range.mpr b.2)
    have hga : pts.getD a.1 defMorphPatch = pts[a.1] := by simp [List.getD_eq_getElem?_getD, a.2]
    have hgb : pts.getD b.1 defMorphPatch = pts[b.1] := by simp [List.getD_eq_getElem?_getD, b.2]
    rwa [hga, hgb] at hab
  let Φ : projSubscheme P₁ ⟶ projSubscheme P₂ := 𝒰.glueMorphisms fa hcompat
  have hιΦ : ∀ a : Fin pts.length, ι a ≫ Φ = fa a := fun a => 𝒰.ι_glueMorphisms fa hcompat a
  refine ⟨Φ, ?_, fun a _ _ _ => hιΦ a⟩
  refine 𝒰.hom_ext _ _ fun a => ?_
  change ι a ≫ Φ ≫ projSubschemeToSpec P₂ = ι a ≫ projSubschemeToSpec P₁
  rw [← Category.assoc, hιΦ a]
  simp only [fa, ι, Category.assoc, chartOpenImm_toSpec, ← Spec.map_comp]
  congr 1; ext q
  exact (evalPatchAlgHom hG₁ hG₂ pts[a.1] (hpa a) (hka a) (hla a)).commutes q

/-- Soundness of `checkCompId`: `Φ ≫ Ψ = 𝟙 (projSubscheme P₁)`. -/
private lemma checkCompId_sound {P₁ P₂ : ProjPresentation ℚ}
    (hP₁ : IsHomogeneousPres P₁) (hP₂ : IsHomogeneousPres P₂)
    {gens₁ gens₂ : List (List SPolyZ)} (hG₁ : IsChartGensFor P₁ gens₁)
    (hG₂ : IsChartGensFor P₂ gens₂) (mc₁ mc₂ : MorphCertZ)
    (hok₁ : checkMorphCert P₁.1 P₂.1 gens₁ gens₂ mc₁ = true)
    (hok₂ : checkMorphCert P₂.1 P₁.1 gens₂ gens₁ mc₂ = true)
    (Φ : projSubscheme P₁ ⟶ projSubscheme P₂) (Ψ : projSubscheme P₂ ⟶ projSubscheme P₁)
    (hΦ : ∀ (a : Fin mc₁.1.length) (hk : (mc₁.1.get a).1 < P₁.1 + 1)
      (hl : (mc₁.1.get a).2.1 < P₂.1 + 1)
      (hpa : checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ (mc₁.1.get a) = true),
      (Spec.map (CommRingCat.ofHom (algebraMap (chartQuot P₁ ⟨(mc₁.1.get a).1, hk⟩)
        (Localization.Away (Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨(mc₁.1.get a).1, hk⟩)
          (evalSP P₁.1 (mc₁.1.get a).2.2.1))))) ≫
        chartOpenImm P₁ hP₁ ⟨(mc₁.1.get a).1, hk⟩) ≫ Φ =
      Spec.map (CommRingCat.ofHom (evalPatchAlgHom hG₁ hG₂ (mc₁.1.get a) hpa hk hl).toRingHom) ≫
        chartOpenImm P₂ hP₂ ⟨(mc₁.1.get a).2.1, hl⟩)
    (hΨ : ∀ (b : Fin mc₂.1.length) (hk : (mc₂.1.get b).1 < P₂.1 + 1)
      (hl : (mc₂.1.get b).2.1 < P₁.1 + 1)
      (hpb : checkMorphPatch P₂.1 P₁.1 gens₂ gens₁ (mc₂.1.get b) = true),
      (Spec.map (CommRingCat.ofHom (algebraMap (chartQuot P₂ ⟨(mc₂.1.get b).1, hk⟩)
        (Localization.Away (Ideal.Quotient.mk (dehomogPresIdeal P₂ ⟨(mc₂.1.get b).1, hk⟩)
          (evalSP P₂.1 (mc₂.1.get b).2.2.1))))) ≫
        chartOpenImm P₂ hP₂ ⟨(mc₂.1.get b).1, hk⟩) ≫ Ψ =
      Spec.map (CommRingCat.ofHom (evalPatchAlgHom hG₂ hG₁ (mc₂.1.get b) hpb hk hl).toRingHom) ≫
        chartOpenImm P₁ hP₁ ⟨(mc₂.1.get b).2.1, hl⟩)
    (wits : List (List OverlapWitZ))
    (hcomp : checkCompId P₁.1 P₂.1 gens₁ mc₁.1 mc₂.1 wits = true) :
    Φ ≫ Ψ = 𝟙 (projSubscheme P₁) := by
  unfold checkMorphCert at hok₁ hok₂
  unfold checkCompId at hcomp
  simp only [Bool.and_eq_true, foldl_and_true, List.mem_range] at hok₁ hok₂ hcomp
  rcases hok₁ with ⟨⟨hpts₁, hcov₁⟩, _⟩
  rcases hok₂ with ⟨⟨hpts₂, hcov₂⟩, _⟩
  -- Open immersions `Spec LH ⟶ projSubscheme P₁` for compatible pairs `(a, b)`
  -- on which `Φ ≫ Ψ = 𝟙`, and check that these open immersions cover `projSubscheme P₁`!
  let Idx := { p : Fin mc₁.1.length × Fin mc₂.1.length // (mc₁.1.get p.1).2.1 = (mc₂.1.get p.2).1 }
  have hpa : ∀ a : Fin mc₁.1.length,
      checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ (mc₁.1.get a) = true :=
    fun a => hpts₁ _ (List.get_mem mc₁.1 a)
  have hpb : ∀ b : Fin mc₂.1.length,
      checkMorphPatch P₂.1 P₁.1 gens₂ gens₁ (mc₂.1.get b) = true :=
    fun b => hpts₂ _ (List.get_mem mc₂.1 b)
  have hk₁ : ∀ a : Fin mc₁.1.length, (mc₁.1.get a).1 < P₁.1 + 1 := fun a => by
    have h := hpa a; unfold checkMorphPatch at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
  have hl₁ : ∀ a : Fin mc₁.1.length, (mc₁.1.get a).2.1 < P₂.1 + 1 := fun a => by
    have h := hpa a; unfold checkMorphPatch at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2
  have hk₂ : ∀ b : Fin mc₂.1.length, (mc₂.1.get b).1 < P₂.1 + 1 := fun b => by
    have h := hpb b; unfold checkMorphPatch at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
  have hl₂ : ∀ b : Fin mc₂.1.length, (mc₂.1.get b).2.1 < P₁.1 + 1 := fun b => by
    have h := hpb b; unfold checkMorphPatch at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2
  let Hpoly : Idx → SPolyZ := fun idx =>
    let pt₁ := mc₁.1[idx.1.1.1]; let pt₂ := mc₂.1[idx.1.2.1]
    spMul P₁.1 pt₁.2.2.1
      (spSubstFrac P₂.1 P₁.1 pt₂.2.2.1 pt₁.2.2.2.2.1 pt₁.2.2.1 pt₁.2.2.2.1)
  let HA : ∀ idx : Idx, chartQuot P₁ ⟨mc₁.1[idx.1.1.1].1, hk₁ idx.1.1⟩ := fun idx =>
    Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨mc₁.1[idx.1.1.1].1, hk₁ idx.1.1⟩)
      (evalSP P₁.1 (Hpoly idx))
  let ιH : ∀ idx : Idx, Spec (CommRingCat.of (Localization.Away (HA idx))) ⟶ projSubscheme P₁ :=
    fun idx => Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away (HA idx)))) ≫
      chartOpenImm P₁ hP₁ ⟨mc₁.1[idx.1.1.1].1, hk₁ idx.1.1⟩
  have hιH_open : ∀ idx : Idx, IsOpenImmersion (ιH idx) := fun _ =>
    MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  -- Show these open immersions cover `projSubscheme P₁`
  have hcovers : ∀ x : projSubscheme P₁, ∃ idx : Idx, x ∈ Set.range (ιH idx) := by
    intro x
    -- First pick `a` covering `x`
    have hx_top : x ∈ (⨆ k : Fin (P₁.1 + 1), (chartOpenImm P₁ hP₁ k).opensRange) :=
      (iSup_chartOpenImm_opensRange P₁ hP₁).symm ▸ trivial
    obtain ⟨k, y, rfl⟩ := TopologicalSpace.Opens.mem_iSup.mp hx_top
    have hex_a : ∃ (a : Fin mc₁.1.length),
        (⟨(mc₁.1.get a).1, hk₁ a⟩ : Fin (P₁.1 + 1)) = k ∧
        Ideal.Quotient.mk (dehomogPresIdeal P₁ k)
          (evalSP P₁.1 (mc₁.1.get a).2.2.1) ∉ y.asIdeal := by
      let hs := mc₁.1.filterMap fun pt => if pt.1 = k.1 then some pt.2.2.1 else none
      have h1 := (spInIdealQ_iff P₁.1 _ _).mp ⟨_, _, hcov₁ k.1 k.2⟩
      rw [evalSP_const, map_one, map_one] at h1
      have hex : ∃ f ∈ hs,
          Ideal.Quotient.mk (dehomogPresIdeal P₁ k) (evalSP P₁.1 f) ∉ y.asIdeal := by
        by_contra hall; push Not at hall
        have hsub : Ideal.span { q : MvPolynomial (Fin P₁.1) ℚ |
            ∃ f ∈ hs ++ gens₁.getD k.1 [], q = evalSP P₁.1 f } ≤
            y.asIdeal.comap (Ideal.Quotient.mk (dehomogPresIdeal P₁ k)) := by
          rw [Ideal.span_le]; rintro _ ⟨f, hf, rfl⟩
          rcases List.mem_append.mp hf with hf | hf
          · exact hall f hf
          · have hm : (evalSP P₁.1 f : MvPolynomial (Fin P₁.1) ℚ) ∈ dehomogPresIdeal P₁ k := by
              rw [hG₁ k]; exact Ideal.subset_span ⟨f, hf, rfl⟩
            change Ideal.Quotient.mk _ _ ∈ y.asIdeal
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm]; exact zero_mem _
        exact y.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hsub h1))
      obtain ⟨f, hf_hs, hf_not⟩ := hex
      obtain ⟨pt, hpt_m, hpt_e⟩ := List.mem_filterMap.mp hf_hs
      split_ifs at hpt_e with hpk
      cases Option.some.inj hpt_e
      obtain ⟨ai, hai, rfl⟩ := List.getElem_of_mem hpt_m
      exact ⟨⟨ai, hai⟩, Fin.ext hpk, hf_not⟩
    obtain ⟨a, hka_eq, hya⟩ := hex_a
    -- Work in chart `ka := ⟨mc₁.1[a].1, hk₁ a⟩`
    suffices hstep : ∀ (y' : PrimeSpectrum (chartQuot P₁ ⟨(mc₁.1.get a).1, hk₁ a⟩)),
        Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨(mc₁.1.get a).1, hk₁ a⟩)
          (evalSP P₁.1 (mc₁.1.get a).2.2.1) ∉ y'.asIdeal →
        ∃ idx : Idx, chartOpenImm P₁ hP₁ ⟨(mc₁.1.get a).1, hk₁ a⟩ y' ∈ Set.range (ιH idx) by
      have : ∀ (k' : Fin (P₁.1 + 1)) (he : k' = k)
          (hy' : Ideal.Quotient.mk (dehomogPresIdeal P₁ k)
            (evalSP P₁.1 (mc₁.1.get a).2.2.1) ∉ y.asIdeal),
          ∃ y' : PrimeSpectrum (chartQuot P₁ k'),
            Ideal.Quotient.mk (dehomogPresIdeal P₁ k')
              (evalSP P₁.1 (mc₁.1.get a).2.2.1) ∉ y'.asIdeal ∧
            chartOpenImm P₁ hP₁ k' y' = chartOpenImm P₁ hP₁ k y := by
        intro k' he hy'; subst he; exact ⟨y, hy', rfl⟩
      obtain ⟨y', hy', heq'⟩ := this _ hka_eq hya
      rw [← heq']; exact hstep y' hy'
    intro y' hy'
    let ka : Fin (P₁.1 + 1) := ⟨(mc₁.1.get a).1, hk₁ a⟩
    let la : Fin (P₂.1 + 1) := ⟨(mc₁.1.get a).2.1, hl₁ a⟩
    let h₁A := Ideal.Quotient.mk (dehomogPresIdeal P₁ ka) (evalSP P₁.1 (mc₁.1.get a).2.2.1)
    obtain ⟨z₁, hz₁⟩ : ∃ z₁ : Spec (CommRingCat.of (Localization.Away h₁A)),
        Spec.map (CommRingCat.ofHom (algebraMap (chartQuot P₁ ka) _)) z₁ = y' :=
      mem_opensRange_away h₁A hy'
    let φ₁ := evalPatchAlgHom hG₁ hG₂ (mc₁.1.get a) (hpa a) (hk₁ a) (hl₁ a)
    let w₂ : PrimeSpectrum (chartQuot P₂ la) := Spec.map (CommRingCat.ofHom φ₁.toRingHom) z₁
    -- Pick `b` covering `w₂` in chart `la`
    have hex_b : ∃ (b : Fin mc₂.1.length), (mc₂.1.get b).1 = la.1 ∧
        Ideal.Quotient.mk (dehomogPresIdeal P₂ la)
          (evalSP P₂.1 (mc₂.1.get b).2.2.1) ∉ w₂.asIdeal := by
      let hs := mc₂.1.filterMap fun pt => if pt.1 = la.1 then some pt.2.2.1 else none
      have h1 := (spInIdealQ_iff P₂.1 _ _).mp ⟨_, _, hcov₂ la.1 la.2⟩
      rw [evalSP_const, map_one, map_one] at h1
      have hex : ∃ f ∈ hs,
          Ideal.Quotient.mk (dehomogPresIdeal P₂ la) (evalSP P₂.1 f) ∉ w₂.asIdeal := by
        by_contra hall; push Not at hall
        have hsub : Ideal.span { q : MvPolynomial (Fin P₂.1) ℚ |
            ∃ f ∈ hs ++ gens₂.getD la.1 [], q = evalSP P₂.1 f } ≤
            w₂.asIdeal.comap (Ideal.Quotient.mk (dehomogPresIdeal P₂ la)) := by
          rw [Ideal.span_le]; rintro _ ⟨f, hf, rfl⟩
          rcases List.mem_append.mp hf with hf | hf
          · exact hall f hf
          · have hm : (evalSP P₂.1 f : MvPolynomial (Fin P₂.1) ℚ) ∈ dehomogPresIdeal P₂ la := by
              rw [hG₂ la]; exact Ideal.subset_span ⟨f, hf, rfl⟩
            change Ideal.Quotient.mk _ _ ∈ w₂.asIdeal
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm]; exact zero_mem _
        exact w₂.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hsub h1))
      obtain ⟨f, hf_hs, hf_not⟩ := hex
      obtain ⟨pt, hpt_m, hpt_e⟩ := List.mem_filterMap.mp hf_hs
      split_ifs at hpt_e with hpl
      cases Option.some.inj hpt_e
      obtain ⟨bi, hbi, rfl⟩ := List.getElem_of_mem hpt_m
      exact ⟨⟨bi, hbi⟩, hpl, hf_not⟩
    obtain ⟨b, hbl, hwb⟩ := hex_b
    let idx : Idx := ⟨(a, b), hbl.symm⟩
    have hy'_H : y' ∈ PrimeSpectrum.basicOpen (HA idx) := by
      change ¬ Ideal.Quotient.mk (dehomogPresIdeal P₁ ka) (evalSP P₁.1 (Hpoly idx)) ∈ y'.asIdeal
      simp only [Hpoly, evalSP_mul, map_mul]
      intro hmem
      rcases y'.isPrime.mem_or_mem hmem with h1 | h2
      · exact hy' h1
      · have hz_in : algebraMap (chartQuot P₁ ka) (Localization.Away h₁A)
            (Ideal.Quotient.mk (dehomogPresIdeal P₁ ka) (evalSP P₁.1
              (spSubstFrac P₂.1 P₁.1 (mc₂.1.get b).2.2.1 (mc₁.1.get a).2.2.2.2.1
                (mc₁.1.get a).2.2.1 (mc₁.1.get a).2.2.2.1))) ∈ z₁.asIdeal := by
          rw [← hz₁] at h2; exact h2
        let uh := (IsLocalization.map_units (Localization.Away h₁A)
          (⟨h₁A, ⟨1, pow_one h₁A⟩⟩ : Submonoid.powers h₁A)).unit
        have huh : algebraMap _ (Localization.Away h₁A) h₁A = (uh : _) :=
          (IsLocalization.map_units (Localization.Away h₁A)
            (⟨h₁A, ⟨1, pow_one h₁A⟩⟩ : Submonoid.powers h₁A)).unit_spec.symm
        have hs := evalSP_substFrac P₂.1 P₁.1 (mc₂.1.get b).2.2.1 (mc₁.1.get a).2.2.2.2.1
          (mc₁.1.get a).2.2.1 (mc₁.1.get a).2.2.2.1
          ((IsScalarTower.toAlgHom ℚ (chartQuot P₁ ka) (Localization.Away h₁A)).comp
            (Ideal.Quotient.mkₐ ℚ (dehomogPresIdeal P₁ ka))) uh huh
        change algebraMap _ _ _ = (uh : _) ^ _ *
          φ₁ (Ideal.Quotient.mk _ (evalSP P₂.1 (mc₂.1.get b).2.2.1)) at hs
        have hz_in' : (uh : Localization.Away h₁A) ^ _ * _ ∈ z₁.asIdeal := hs ▸ hz_in
        clear hz_in; rename' hz_in' => hz_in
        rcases z₁.isPrime.mem_or_mem hz_in with hu_in | hφ_in
        · exact z₁.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem z₁.asIdeal hu_in (uh.isUnit.pow _))
        · exact hwb hφ_in
    obtain ⟨zH, hzH⟩ := mem_opensRange_away (HA idx) hy'_H
    exact ⟨idx, zH, congr_arg (chartOpenImm P₁ hP₁ ka) hzH⟩
  let 𝒰 : (projSubscheme P₁).OpenCover := Scheme.Cover.mkOfCovers Idx _ ιH hcovers
  refine 𝒰.hom_ext _ _ fun idx => ?_
  rcases idx with ⟨⟨a, b⟩, hlk⟩
  have hcomp' := (foldl2_and_true (List.range mc₁.1.length) (List.range mc₂.1.length)
    (fun i j => checkCompPair P₁.1 P₂.1 gens₁ (mc₁.1.getD i defMorphPatch)
      (mc₂.1.getD j defMorphPatch) ((wits.getD i []).getD j defOverlapWit))).mp hcomp
  have hpair := hcomp' a.1 (List.mem_range.mpr a.2) b.1 (List.mem_range.mpr b.2)
  have hga : mc₁.1.getD a.1 defMorphPatch = (mc₁.1.get a) := by
    simp [List.getD_eq_getElem?_getD, a.2]
  have hgb : mc₂.1.getD b.1 defMorphPatch = (mc₂.1.get b) := by
    simp [List.getD_eq_getElem?_getD, b.2]
  rw [hga, hgb] at hpair
  unfold checkCompPair at hpair
  simp only [hlk, ↓reduceIte, Bool.and_eq_true, foldl_and_true, List.mem_range] at hpair
  obtain ⟨huw, hcws⟩ := hpair
  let ka : Fin (P₁.1 + 1) := ⟨(mc₁.1.get a).1, hk₁ a⟩
  let la : Fin (P₂.1 + 1) := ⟨(mc₁.1.get a).2.1, hl₁ a⟩
  let lb : Fin (P₁.1 + 1) := ⟨(mc₂.1.get b).2.1, hl₂ b⟩
  let h₁ := (mc₁.1.get a).2.2.1; let d₁ := (mc₁.1.get a).2.2.2.1; let Ps₁ := (mc₁.1.get a).2.2.2.2.1
  let h₂ := (mc₂.1.get b).2.2.1; let d₂ := (mc₂.1.get b).2.2.2.1; let Ps₂ := (mc₂.1.get b).2.2.2.2.1
  let h2Sub := spSubstFrac P₂.1 P₁.1 h₂ Ps₁ h₁ d₁
  let H := spMul P₁.1 h₁ h2Sub
  let A₁ := chartQuot P₁ ka
  let mk₁ : MvPolynomial (Fin P₁.1) ℚ →ₐ[ℚ] A₁ := Ideal.Quotient.mkₐ ℚ (dehomogPresIdeal P₁ ka)
  let h₁A : A₁ := Ideal.Quotient.mk (dehomogPresIdeal P₁ ka) (evalSP P₁.1 h₁)
  let HA' : A₁ := mk₁ (evalSP P₁.1 H)
  let LH := Localization.Away HA'
  let toLH : MvPolynomial (Fin P₁.1) ℚ →ₐ[ℚ] LH := (IsScalarTower.toAlgHom ℚ A₁ LH).comp mk₁
  have hH_u : IsUnit (algebraMap A₁ LH HA') :=
    IsLocalization.map_units LH (⟨HA', ⟨1, pow_one HA'⟩⟩ : Submonoid.powers HA')
  have hHA_mul : HA' = h₁A * mk₁ (evalSP P₁.1 h2Sub) := by
    change mk₁ (evalSP P₁.1 (spMul P₁.1 h₁ h2Sub)) = _; rw [evalSP_mul, map_mul]; rfl
  have hh₁_u : IsUnit (algebraMap A₁ LH h₁A) :=
    (isUnit_of_map_eq_mul (algebraMap A₁ LH) hH_u hHA_mul).1
  have hh2S_u : IsUnit (algebraMap A₁ LH (mk₁ (evalSP P₁.1 h2Sub))) :=
    (isUnit_of_map_eq_mul (algebraMap A₁ LH) hH_u hHA_mul).2
  let r1 : Localization.Away h₁A →ₐ[ℚ] LH :=
    { IsLocalization.Away.lift h₁A hh₁_u with
      commutes' := fun q => by
        change IsLocalization.Away.lift h₁A hh₁_u (algebraMap A₁ _ (algebraMap ℚ A₁ q)) = _
        rw [IsLocalization.Away.lift_eq]; rfl }
  let φ₁ := evalPatchAlgHom hG₁ hG₂ (mc₁.1.get a) (hpa a) (hk₁ a) (hl₁ a)
  let hk₂' : (mc₂.1.get b).1 < P₂.1 + 1 := hlk ▸ hl₁ a
  have hkb_eq : (⟨(mc₂.1.get b).1, hk₂ b⟩ : Fin (P₂.1 + 1)) = la := Fin.ext hlk.symm
  let α₁₂ : chartQuot P₂ ⟨(mc₂.1.get b).1, hk₂ b⟩ →ₐ[ℚ] LH :=
    (r1.comp φ₁).comp
      (Ideal.quotientEquivAlgOfEq ℚ
        (show dehomogPresIdeal P₂ ⟨(mc₂.1.get b).1, hk₂ b⟩ = dehomogPresIdeal P₂ la by
          rw [hkb_eq])).toAlgHom
  have hh₁_u_copy := hh₁_u; obtain ⟨uh₁, huh₁⟩ := hh₁_u_copy
  have hα₁₂_subst : ∀ f : SPolyZ,
      toLH (evalSP P₁.1 (spSubstFrac P₂.1 P₁.1 f Ps₁ h₁ d₁)) =
        (uh₁ : LH) ^ (d₁ * spMaxDeg P₂.1 f) *
          α₁₂ (Ideal.Quotient.mk (dehomogPresIdeal P₂ ⟨(mc₂.1.get b).1, hk₂ b⟩)
            (evalSP P₂.1 f)) := by
    intro f
    refine (evalSP_substFrac P₂.1 P₁.1 f Ps₁ h₁ d₁ toLH uh₁ huh₁.symm).trans ?_
    congr 1
    have haev : MvPolynomial.aeval (R := ℚ)
        (fun j : Fin P₂.1 => toLH (evalSP P₁.1 (Ps₁.getD j.1 [])) * (↑(uh₁ ^ d₁)⁻¹ : LH)) =
        α₁₂.comp (Ideal.Quotient.mkₐ ℚ (dehomogPresIdeal P₂ ⟨(mc₂.1.get b).1, hk₂ b⟩)) := by
      refine MvPolynomial.algHom_ext fun j : Fin P₂.1 => ?_
      simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]
      apply (uh₁ ^ d₁).mul_left_inj.mp
      rw [mul_assoc, Units.inv_mul, mul_one, Units.val_pow_eq_pow_val, huh₁]
      have hr1_eq : ∀ z : A₁, r1 (algebraMap A₁ (Localization.Away h₁A) z) = algebraMap A₁ LH z :=
        IsLocalization.Away.lift_eq h₁A hh₁_u
      have hX := evalPatchAlgHom_X hG₁ hG₂ (mc₁.1.get a) (hpa a) (hk₁ a) (hl₁ a) j
      calc toLH (evalSP P₁.1 (Ps₁.getD j.1 []))
          = r1 (algebraMap A₁ (Localization.Away h₁A) (mk₁ (evalSP P₁.1 (Ps₁.getD j.1 [])))) :=
            (hr1_eq _).symm
        _ = r1 (φ₁ (Ideal.Quotient.mk _ (MvPolynomial.X j)) *
              algebraMap A₁ (Localization.Away h₁A) h₁A ^ d₁) := congr_arg r1 hX.symm
        _ = r1 (φ₁ (Ideal.Quotient.mk _ (MvPolynomial.X j))) *
              r1 (algebraMap A₁ (Localization.Away h₁A) h₁A) ^ d₁ := by rw [map_mul, map_pow]
        _ = _ := by rw [hr1_eq]; rfl
    exact AlgHom.congr_fun haev (evalSP P₂.1 f)
  let h₂A := Ideal.Quotient.mk (dehomogPresIdeal P₂ ⟨(mc₂.1.get b).1, hk₂ b⟩) (evalSP P₂.1 h₂)
  have hh₂_u : IsUnit (α₁₂ h₂A) := by
    have h1 : IsUnit (toLH (evalSP P₁.1 h2Sub)) := hh2S_u
    rw [hα₁₂_subst h₂] at h1
    exact isUnit_of_mul_isUnit_right h1
  let r2 : Localization.Away h₂A →ₐ[ℚ] LH :=
    { IsLocalization.Away.lift (S := Localization.Away h₂A) h₂A (g := α₁₂.toRingHom) hh₂_u with
      commutes' := fun q => by
        rw [IsScalarTower.algebraMap_apply ℚ (chartQuot P₂ ⟨(mc₂.1.get b).1, hk₂ b⟩)
          (Localization.Away h₂A)]
        exact (IsLocalization.Away.lift_eq (S := Localization.Away h₂A) h₂A
          (g := α₁₂.toRingHom) hh₂_u _).trans (α₁₂.commutes q) }
  let φ₂ := evalPatchAlgHom hG₂ hG₁ (mc₂.1.get b) (hpb b) (hk₂ b) (hl₂ b)
  let compAlg : chartQuot P₁ lb →ₐ[ℚ] LH := r2.comp φ₂
  -- Show `ιH ⟨(a, b), hlk⟩ ≫ Φ ≫ Ψ = Spec.map compAlg ≫ chartOpenImm P₁ hP₁ lb`
  have hlhs : ιH ⟨(a, b), hlk⟩ ≫ (Φ ≫ Ψ) =
      Spec.map (CommRingCat.ofHom compAlg.toRingHom) ≫ chartOpenImm P₁ hP₁ lb := by
    have h1 : ιH ⟨(a, b), hlk⟩ ≫ Φ =
        Spec.map (CommRingCat.ofHom α₁₂.toRingHom) ≫
          chartOpenImm P₂ hP₂ ⟨(mc₂.1.get b).1, hk₂ b⟩ := by
      have hfac : Spec.map (CommRingCat.ofHom (algebraMap A₁ LH)) =
          Spec.map (CommRingCat.ofHom r1.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A₁ (Localization.Away h₁A))) := by
        exact (spec_away_lift_comp h₁A (algebraMap A₁ LH) hh₁_u).symm
      change (Spec.map (CommRingCat.ofHom (algebraMap A₁ LH)) ≫ chartOpenImm P₁ hP₁ ka) ≫ Φ = _
      have hΦa := hΦ a (hk₁ a) (hl₁ a) (hpa a)
      rw [Category.assoc] at hΦa
      rw [hfac, Category.assoc, Category.assoc]; erw [hΦa]
      rw [← Category.assoc (Spec.map (CommRingCat.ofHom r1.toRingHom)), ← Spec.map_comp]
      have hch : ∀ (k' : Fin (P₂.1 + 1)) (hk' : k' = la),
          Spec.map (CommRingCat.ofHom
            (((r1.comp φ₁).comp
              (Ideal.quotientEquivAlgOfEq ℚ (show dehomogPresIdeal P₂ k' = dehomogPresIdeal P₂ la by
                  rw [hk'])).toAlgHom).toRingHom)) ≫
            chartOpenImm P₂ hP₂ k' =
          Spec.map (CommRingCat.ofHom φ₁.toRingHom ≫ CommRingCat.ofHom r1.toRingHom) ≫
            chartOpenImm P₂ hP₂ la := by
        intro k' hk'; subst hk'; apply congr_arg (· ≫ _); apply congr_arg Spec.map
        exact CommRingCat.hom_ext (RingHom.ext fun z => by
          obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective z; rfl)
      exact (hch ⟨(mc₂.1.get b).1, hk₂ b⟩ hkb_eq).symm
    have h2 : Spec.map (CommRingCat.ofHom α₁₂.toRingHom) =
        Spec.map (CommRingCat.ofHom r2.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away h₂A))) := by
      exact (spec_away_lift_comp h₂A α₁₂.toRingHom hh₂_u).symm
    have hΨb := hΨ b (hk₂ b) (hl₂ b) (hpb b)
    rw [Category.assoc] at hΨb
    rw [← Category.assoc, h1, h2, Category.assoc]; refine (Category.assoc _ _ _).trans ?_; erw [hΨb]
    exact (Category.assoc _ _ _).symm.trans (congr_arg (· ≫ _) (Spec.map_comp _ _).symm)
  change ιH ⟨(a, b), hlk⟩ ≫ (Φ ≫ Ψ) = ιH ⟨(a, b), hlk⟩ ≫ 𝟙 _
  rw [Category.comp_id, hlhs]
  symm
  let idAlg : A₁ →ₐ[ℚ] LH := IsScalarTower.toAlgHom ℚ A₁ LH
  change Spec.map (CommRingCat.ofHom idAlg.toRingHom) ≫ chartOpenImm P₁ hP₁ ka = _
  rw [spec_comp_chartOpenImm_eq_iff P₁ hP₁ ka lb idAlg compAlg]
  refine ⟨(checkUnitInAwayQ_iff hG₁ ka H _).mp ⟨_, huw⟩, fun j => ?_⟩
  have h0 : toLH (evalSP P₁.1 _) = 0 :=
    (checkZeroInAwayQ_iff hG₁ ka H _).mp ⟨_, hcws j.1 j.2⟩
  set P2j := Ps₂.getD j.1 []
  obtain ⟨uh2S, huh2S⟩ := hh2S_u
  set uDenC : LHˣ := uh₁ ^ (d₁ * spMaxDeg P₂.1 P2j) * uh2S ^ d₂
  have hdenC : toLH (evalSP P₁.1 (spMul P₁.1 (spPow P₁.1 h₁ (d₁ * spMaxDeg P₂.1 P2j))
      (spPow P₁.1 h2Sub d₂))) = (uDenC : LH) := by
    rw [evalSP_mul, evalSP_pow, evalSP_pow, map_mul, map_pow, map_pow]
    change algebraMap A₁ LH h₁A ^ _ * algebraMap A₁ LH (mk₁ (evalSP P₁.1 h2Sub)) ^ _ = _
    rw [← huh₁, ← huh2S]; rfl
  have hnumC : toLH (evalSP P₁.1 (spMul P₁.1 (spPow P₁.1 h₁ (d₁ * (d₂ * spMaxDeg P₂.1 h₂)))
      (spSubstFrac P₂.1 P₁.1 P2j Ps₁ h₁ d₁))) =
      compAlg (Ideal.Quotient.mk (dehomogPresIdeal P₁ lb) (MvPolynomial.X j)) * (uDenC : LH) := by
    rw [evalSP_mul, evalSP_pow, map_mul, map_pow, hα₁₂_subst P2j]
    have hX := congr_arg r2 (evalPatchAlgHom_X hG₂ hG₁ (mc₂.1.get b) (hpb b) (hk₂ b) (hl₂ b) j)
    have hr2_a : ∀ z, r2 (algebraMap _ (Localization.Away h₂A) z) = α₁₂ z :=
      IsLocalization.Away.lift_eq (S := Localization.Away h₂A) h₂A (g := α₁₂.toRingHom) hh₂_u
    rw [map_mul, map_pow, hr2_a, hr2_a] at hX
    have hsh : (uh2S : LH) = (uh₁ : LH) ^ (d₁ * spMaxDeg P₂.1 h₂) * α₁₂ h₂A := by
      rw [huh2S]; exact hα₁₂_subst h₂
    change algebraMap A₁ LH h₁A ^ _ * _ =
      r2 (φ₂ _) * ((uh₁ : LH) ^ (d₁ * spMaxDeg P₂.1 P2j) * (uh2S : LH) ^ d₂)
    rw [← huh₁, hsh, mul_pow, ← pow_mul, ← hX]
    have hexp : d₁ * spMaxDeg P₂.1 h₂ * d₂ = d₁ * (d₂ * spMaxDeg P₂.1 h₂) := by ring
    rw [hexp]; ring
  rw [evalSP_sub, map_sub, sub_eq_zero, evalSP_mul, map_mul, hnumC,
    evalSP_mul, map_mul, hdenC] at h0
  exact uDenC.mul_left_inj.mp (by
    calc compAlg (Ideal.Quotient.mk _ (MvPolynomial.X j)) *
            idAlg (mk₁ (evalSP P₁.1 (transDen P₁.1 ka.1 lb.1))) * (uDenC : LH)
        = compAlg (Ideal.Quotient.mk _ (MvPolynomial.X j)) * (uDenC : LH) *
            toLH (evalSP P₁.1 (transDen P₁.1 ka.1 lb.1)) := by
          change _ = _ * idAlg (mk₁ _); ring
      _ = idAlg (mk₁ (evalSP P₁.1 (transNum P₁.1 ka.1 lb.1 j.1))) * (uDenC : LH) := h0)

/-- Completeness of `checkMorphCert`: any `Spec ℚ`-morphism `projSubscheme P₁ ⟶ projSubscheme P₂`
admits a verified `MorphCertZ` whose gluing equals `Φ`. -/
private lemma exists_morphCert_of_hom {P₁ P₂ : ProjPresentation ℚ}
    (hP₁ : IsHomogeneousPres P₁) (hP₂ : IsHomogeneousPres P₂)
    {gens₁ gens₂ : List (List SPolyZ)} (hG₁ : IsChartGensFor P₁ gens₁)
    (hG₂ : IsChartGensFor P₂ gens₂) (Φ : projSubscheme P₁ ⟶ projSubscheme P₂)
    (hΦ_spec : Φ ≫ projSubschemeToSpec P₂ = projSubschemeToSpec P₁) :
    ∃ mc : MorphCertZ, checkMorphCert P₁.1 P₂.1 gens₁ gens₂ mc = true ∧
      ∀ (a : Fin mc.1.length) (hk : mc.1[a.1].1 < P₁.1 + 1) (hl : mc.1[a.1].2.1 < P₂.1 + 1)
        (hpa : checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ mc.1[a.1] = true),
        (Spec.map (CommRingCat.ofHom (algebraMap (chartQuot P₁ ⟨mc.1[a.1].1, hk⟩)
          (Localization.Away (Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨mc.1[a.1].1, hk⟩)
            (evalSP P₁.1 mc.1[a.1].2.2.1))))) ≫
          chartOpenImm P₁ hP₁ ⟨mc.1[a.1].1, hk⟩) ≫ Φ =
        Spec.map (CommRingCat.ofHom (evalPatchAlgHom hG₁ hG₂ mc.1[a.1] hpa hk hl).toRingHom) ≫
          chartOpenImm P₂ hP₂ ⟨mc.1[a.1].2.1, hl⟩ := by
  classical
  -- For each source chart `k` and each point `y : Spec (chartQuot P₁ k)`, build a valid patch
  -- containing `y` and representing `Φ`!
  have hchart : ∀ k : Fin (P₁.1 + 1),
      ∃ (ptsK : List MorphPatchZ) (cw : ℤ × List SPolyZ),
        (∀ pt ∈ ptsK, pt.1 = k.1 ∧ checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ pt = true ∧
          ∀ (hk : pt.1 < P₁.1 + 1) (hl : pt.2.1 < P₂.1 + 1)
            (hp : checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ pt = true),
            (Spec.map (CommRingCat.ofHom (algebraMap (chartQuot P₁ ⟨pt.1, hk⟩)
              (Localization.Away (Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨pt.1, hk⟩)
                (evalSP P₁.1 pt.2.2.1))))) ≫
              chartOpenImm P₁ hP₁ ⟨pt.1, hk⟩) ≫ Φ =
            Spec.map (CommRingCat.ofHom (evalPatchAlgHom hG₁ hG₂ pt hp hk hl).toRingHom) ≫
              chartOpenImm P₂ hP₂ ⟨pt.2.1, hl⟩) ∧
        spInIdealQ P₁.1 cw.1 (spConst P₁.1 1)
          ((ptsK.map fun pt => pt.2.2.1) ++ gens₁.getD k.1 []) cw.2 = true := by
    intro k
    let I₁ := dehomogPresIdeal P₁ k
    let A₁ := chartQuot P₁ k
    have hpt : ∀ y : PrimeSpectrum A₁, ∃ pt : MorphPatchZ,
        pt.1 = k.1 ∧ Ideal.Quotient.mk I₁ (evalSP P₁.1 pt.2.2.1) ∉ y.asIdeal ∧
        checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ pt = true ∧
        ∀ (hk : pt.1 < P₁.1 + 1) (hl : pt.2.1 < P₂.1 + 1)
          (hp : checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ pt = true),
          (Spec.map (CommRingCat.ofHom (algebraMap (chartQuot P₁ ⟨pt.1, hk⟩)
            (Localization.Away (Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨pt.1, hk⟩)
              (evalSP P₁.1 pt.2.2.1))))) ≫
            chartOpenImm P₁ hP₁ ⟨pt.1, hk⟩) ≫ Φ =
          Spec.map (CommRingCat.ofHom (evalPatchAlgHom hG₁ hG₂ pt hp hk hl).toRingHom) ≫
            chartOpenImm P₂ hP₂ ⟨pt.2.1, hl⟩ := by
      intro y
      have hΦy : Φ (chartOpenImm P₁ hP₁ k y) ∈
          (⨆ l : Fin (P₂.1 + 1), (chartOpenImm P₂ hP₂ l).opensRange) :=
        (iSup_chartOpenImm_opensRange P₂ hP₂).symm ▸ trivial
      obtain ⟨l, hl_mem⟩ := TopologicalSpace.Opens.mem_iSup.mp hΦy
      let V : TopologicalSpace.Opens (Spec (CommRingCat.of A₁)) :=
        (chartOpenImm P₁ hP₁ k ≫ Φ) ⁻¹ᵁ (chartOpenImm P₂ hP₂ l).opensRange
      have hyV : y ∈ V := hl_mem
      obtain ⟨_, ⟨r₀, rfl⟩, hy_r₀, hr₀_le⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hyV V.isOpen
      obtain ⟨h₀Q, hh₀Q⟩ := Ideal.Quotient.mk_surjective r₀
      obtain ⟨Dh, h₀, hDh, hh₀⟩ := clear_rat_poly P₁.1 h₀Q
      let h₀A : A₁ := Ideal.Quotient.mk I₁ (evalSP P₁.1 h₀)
      have hh₀A : h₀A = algebraMap ℚ A₁ (Dh : ℚ) * r₀ := by
        change Ideal.Quotient.mk I₁ (evalSP P₁.1 h₀) = _
        rw [hh₀, map_mul, hh₀Q]; rfl
      have hDh_ne : (Dh : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDh)
      have hy_h₀ : h₀A ∉ y.asIdeal := by
        intro hm
        have := Ideal.mul_mem_left y.asIdeal (algebraMap ℚ A₁ (Dh : ℚ)⁻¹) hm
        rw [hh₀A, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hDh_ne, map_one, one_mul] at this
        exact hy_r₀ this
      -- Lift `(Spec A₁[1/h₀] ⟶ Spec A₁ ⟶ P₁ ⟶ P₂)` through `chartOpenImm P₂ hP₂ l`!
      let j₀ : Spec (CommRingCat.of (Localization.Away h₀A)) ⟶ Spec (CommRingCat.of A₁) :=
        Spec.map (CommRingCat.ofHom (algebraMap A₁ (Localization.Away h₀A)))
      have hrange_sub : Set.range (j₀ ≫ chartOpenImm P₁ hP₁ k ≫ Φ) ⊆
          Set.range (chartOpenImm P₂ hP₂ l) := by
        rintro _ ⟨z, rfl⟩
        apply hr₀_le
        have hz : j₀ z ∈ PrimeSpectrum.basicOpen h₀A :=
          (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A₁) h₀A) ▸ ⟨z, rfl⟩
        change r₀ ∉ (j₀ z).asIdeal
        intro hrm
        exact hz (by
          convert Ideal.mul_mem_left (j₀ z).asIdeal (algebraMap ℚ A₁ (Dh : ℚ)) hrm using 1)
      let gSpec : Spec (CommRingCat.of (Localization.Away h₀A)) ⟶
          Spec (CommRingCat.of (chartQuot P₂ l)) :=
        IsOpenImmersion.lift (chartOpenImm P₂ hP₂ l) (j₀ ≫ chartOpenImm P₁ hP₁ k ≫ Φ) hrange_sub
      have hg_fac : gSpec ≫ chartOpenImm P₂ hP₂ l = j₀ ≫ chartOpenImm P₁ hP₁ k ≫ Φ :=
        IsOpenImmersion.lift_fac _ _ _
      obtain ⟨ψRing, hψRing⟩ : ∃ ψ : chartQuot P₂ l →+* Localization.Away h₀A,
          Spec.map (CommRingCat.ofHom ψ) = gSpec :=
        ⟨(Spec.preimage gSpec).hom, Spec.map_preimage gSpec⟩
      have hψ_comm : ∀ q : ℚ, ψRing (algebraMap ℚ _ q) = algebraMap ℚ _ q := by
        have hsp : Spec.map (CommRingCat.ofHom (ψRing.comp (algebraMap ℚ (chartQuot P₂ l)))) =
            Spec.map (CommRingCat.ofHom (algebraMap ℚ (Localization.Away h₀A))) := by
          have h1 : Spec.map (CommRingCat.ofHom (ψRing.comp (algebraMap ℚ _))) =
              gSpec ≫ chartOpenImm P₂ hP₂ l ≫ projSubschemeToSpec P₂ := by
            rw [chartOpenImm_toSpec, ← hψRing, ← Spec.map_comp]; rfl
          rw [h1, ← Category.assoc, hg_fac, Category.assoc, Category.assoc, hΦ_spec,
            chartOpenImm_toSpec P₁ hP₁ k, ← Spec.map_comp]
          rfl
        exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp (Spec.map_injective hsp))
      -- Express `ψRing (mk (X j))` over common denominator `h₀A^d` (`d ≥ 1`) and clear `ℚ`-denoms!
      have hX_frac : ∀ j : Fin P₂.1, ∃ (m : ℕ) (pQ : MvPolynomial (Fin P₁.1) ℚ),
          ψRing (Ideal.Quotient.mk (dehomogPresIdeal P₂ l) (MvPolynomial.X j)) *
            algebraMap A₁ (Localization.Away h₀A) (h₀A ^ m) =
          algebraMap A₁ (Localization.Away h₀A) (Ideal.Quotient.mk I₁ pQ) := by
        intro j
        rcases IsLocalization.exists_mk'_eq (Submonoid.powers h₀A)
          (ψRing (Ideal.Quotient.mk _ (MvPolynomial.X j))) with ⟨pA, sm, hpA⟩
        obtain ⟨m, hm_eq⟩ := sm.2
        obtain ⟨pQ, hpQ⟩ := Ideal.Quotient.mk_surjective pA
        refine ⟨m, pQ, ?_⟩
        dsimp only at hm_eq; rw [hpQ, hm_eq, ← hpA, mul_comm]
        exact IsLocalization.mk'_spec' (Localization.Away h₀A) pA sm
      choose mj pQj hpQj using hX_frac
      let d : ℕ := Finset.univ.sup mj + 1
      have hd_pos : 1 ≤ d := Nat.succ_pos _
      let pQj' : Fin P₂.1 → MvPolynomial (Fin P₁.1) ℚ :=
        fun j => pQj j * evalSP P₁.1 h₀ ^ (d - mj j)
      obtain ⟨DP, pSp0, hDP, hpSp0⟩ := clear_rat_poly_family P₁.1 P₂.1 pQj'
      have hDP_ne : (DP : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDP)
      let h : SPolyZ := spScale (DP : ℤ) h₀
      let Ps : List SPolyZ :=
        (List.range P₂.1).map fun j =>
          if hj : j < P₂.1 then spScale ((DP : ℤ) ^ (d - 1)) (pSp0 ⟨j, hj⟩) else []
      have hPs_len : Ps.length = P₂.1 := by simp [Ps]
      have hPs_get : ∀ j : Fin P₂.1, Ps.getD j.1 [] = spScale ((DP : ℤ) ^ (d - 1)) (pSp0 j) :=
        fun j => by simp [Ps, j.2]
      let hA : A₁ := Ideal.Quotient.mk I₁ (evalSP P₁.1 h)
      have hhA : hA = algebraMap ℚ A₁ (DP : ℚ) * h₀A := by
        change Ideal.Quotient.mk I₁ (evalSP P₁.1 (spScale (DP : ℤ) h₀)) = _
        rw [evalSP_scale, map_mul]; simp only [eq_intCast, Int.cast_natCast]; rfl
      have hy_h : hA ∉ y.asIdeal := fun hm => by
        have := Ideal.mul_mem_left y.asIdeal (algebraMap ℚ A₁ (DP : ℚ)⁻¹) hm
        rw [hhA, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hDP_ne, map_one, one_mul] at this
        exact hy_h₀ this
      have hh₀_u : IsUnit (algebraMap A₁ (Localization.Away hA) h₀A) := by
        have hu : IsUnit (algebraMap A₁ (Localization.Away hA) hA) :=
          IsLocalization.map_units _ (⟨hA, ⟨1, pow_one hA⟩⟩ : Submonoid.powers hA)
        exact (isUnit_of_map_eq_mul (algebraMap A₁ (Localization.Away hA)) hu hhA).2
      let r0 : Localization.Away h₀A →+* Localization.Away hA :=
        IsLocalization.Away.lift h₀A hh₀_u
      let ψ : chartQuot P₂ l →ₐ[ℚ] Localization.Away hA :=
        { r0.comp ψRing with
          commutes' := fun q => by
            change r0 (ψRing (algebraMap ℚ (chartQuot P₂ l) q)) = _
            rw [hψ_comm, IsScalarTower.algebraMap_apply ℚ A₁ (Localization.Away h₀A) q,
              IsLocalization.Away.lift_eq]
            exact (IsScalarTower.algebraMap_apply ℚ A₁ (Localization.Away hA) q).symm }
      obtain ⟨uh, huh⟩ := IsLocalization.map_units (Localization.Away hA)
        (⟨hA, ⟨1, pow_one hA⟩⟩ : Submonoid.powers hA)
      have hψ_X : ∀ j : Fin P₂.1,
          ψ (Ideal.Quotient.mk (dehomogPresIdeal P₂ l) (MvPolynomial.X j)) =
            algebraMap A₁ (Localization.Away hA)
              (Ideal.Quotient.mk I₁ (evalSP P₁.1 (Ps.getD j.1 []))) *
              (↑(uh ^ d)⁻¹ : Localization.Away hA) := by
        intro j
        apply (uh ^ d).mul_left_inj.mp
        have huh' : (uh : Localization.Away hA) = algebraMap A₁ (Localization.Away hA) hA := huh
        rw [mul_assoc, Units.inv_mul, mul_one, Units.val_pow_eq_pow_val, huh', ← map_pow]
        have hd_sp : d = mj j + (d - mj j) :=
          (Nat.add_sub_of_le (le_trans (Finset.le_sup (Finset.mem_univ j))
            (Nat.le_succ _))).symm
        have hPe : Ideal.Quotient.mk I₁ (evalSP P₁.1 (Ps.getD j.1 [])) =
            algebraMap ℚ A₁ (DP : ℚ) ^ d * Ideal.Quotient.mk I₁ (pQj' j) := by
          rw [hPs_get j, evalSP_scale, hpSp0 j, ← mul_assoc, ← map_mul, map_mul]
          congr 1
          have hdp_eq : (algebraMap ℤ ℚ ((DP : ℤ) ^ (d - 1))) * (DP : ℚ) = (DP : ℚ) ^ d := by
            simp only [eq_intCast]; push_cast; rw [← pow_succ, Nat.sub_add_cancel hd_pos]
          rw [hdp_eq, map_pow]; rfl
        have hr0_X := congr_arg r0 (hpQj j)
        rw [map_mul, IsLocalization.Away.lift_eq h₀A hh₀_u,
          IsLocalization.Away.lift_eq h₀A hh₀_u] at hr0_X
        change r0 (ψRing _) * _ = _
        have hhAd : algebraMap A₁ (Localization.Away hA) (hA ^ d) =
            algebraMap A₁ (Localization.Away hA) (algebraMap ℚ A₁ (DP : ℚ) ^ d) *
              algebraMap A₁ (Localization.Away hA) (h₀A ^ d) := by
          have e := congr_arg (fun z => algebraMap A₁ (Localization.Away hA) (z ^ d)) hhA
          exact (e.trans (by rw [mul_pow, map_mul]))
        rw [hPe, hhAd, map_mul, ← mul_assoc (r0 _), mul_right_comm (r0 _)]
        conv_lhs => rw [hd_sp, pow_add, map_mul, ← mul_assoc, hr0_X]
        simp only [pQj', map_mul, map_pow]
        have hdp_sp : algebraMap A₁ (Localization.Away hA) (algebraMap ℚ A₁ (DP : ℚ)) ^ d =
            algebraMap A₁ (Localization.Away hA) (algebraMap ℚ A₁ (DP : ℚ)) ^ mj j *
              algebraMap A₁ (Localization.Away hA) (algebraMap ℚ A₁ (DP : ℚ)) ^ (d - mj j) := by
          conv_lhs => rw [hd_sp, pow_add]
        rw [hdp_sp]; dsimp only [h₀A]; ring
      have haev_ψ : MvPolynomial.aeval (R := ℚ)
          (fun j : Fin P₂.1 =>
            algebraMap A₁ (Localization.Away hA)
              (Ideal.Quotient.mk I₁ (evalSP P₁.1 (Ps.getD j.1 []))) *
              (↑(uh ^ d)⁻¹ : Localization.Away hA)) =
          ψ.comp (Ideal.Quotient.mkₐ ℚ (dehomogPresIdeal P₂ l)) :=
        MvPolynomial.algHom_ext fun j => by simp [hψ_X j]
      have hrw_ex : ∀ idx : Fin (gens₂.getD l.1 []).length, ∃ zw : ℕ × ℤ × List SPolyZ,
          checkZeroInAwayQ P₁.1 (gens₁.getD k.1 []) h
            (spSubstFrac P₂.1 P₁.1 ((gens₂.getD l.1 []).getD idx.1 []) Ps h d) zw = true := by
        intro idx
        rw [checkZeroInAwayQ_iff hG₁ k h]
        let toLh : MvPolynomial (Fin P₁.1) ℚ →ₐ[ℚ] Localization.Away hA :=
          (IsScalarTower.toAlgHom ℚ A₁ (Localization.Away hA)).comp (Ideal.Quotient.mkₐ ℚ I₁)
        have hs := evalSP_substFrac P₂.1 P₁.1 ((gens₂.getD l.1 []).getD idx.1 []) Ps h d
          toLh uh huh.symm
        have hs' : algebraMap A₁ (Localization.Away hA)
            (Ideal.Quotient.mk I₁
              (evalSP P₁.1 (spSubstFrac P₂.1 P₁.1 ((gens₂.getD l.1 []).getD idx.1 []) Ps h d))) =
            (uh : Localization.Away hA) ^
              (d * spMaxDeg P₂.1 ((gens₂.getD l.1 []).getD idx.1 [])) *
            ψ (Ideal.Quotient.mk (dehomogPresIdeal P₂ l)
              (evalSP P₂.1 ((gens₂.getD l.1 []).getD idx.1 []))) :=
          hs.trans (congr_arg _ (AlgHom.congr_fun haev_ψ _))
        exact hs'.trans (by
        have hm : (evalSP P₂.1 ((gens₂.getD l.1 []).getD idx.1 []) : MvPolynomial (Fin P₂.1) ℚ) ∈
            dehomogPresIdeal P₂ l := by
          rw [hG₂ l]
          refine Ideal.subset_span ⟨(gens₂.getD l.1 [])[idx.1], List.getElem_mem idx.2, ?_⟩
          exact congr_arg (evalSP P₂.1) (by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.2]; rfl)
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero, mul_zero])
      choose rwFn hrwFn using hrw_ex
      let rwL := (List.range (gens₂.getD l.1 []).length).map fun i =>
        if hi : i < (gens₂.getD l.1 []).length then rwFn ⟨i, hi⟩ else (0, 0, [])
      let pt : MorphPatchZ := (k.1, l.1, h, d, Ps, rwL)
      have hpt_ok : checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ pt = true := by
        unfold checkMorphPatch
        simp only [pt, Bool.and_eq_true, foldl_and_true, List.mem_range, decide_eq_true_eq]
        refine ⟨⟨⟨⟨k.2, l.2⟩, hd_pos⟩, hPs_len⟩, fun i hi => ?_⟩
        simp only [rwL, getD_map_range _ _ _ i hi, dif_pos hi]
        exact hrwFn ⟨i, hi⟩
      refine ⟨pt, rfl, hy_h, hpt_ok, fun _ _ hp => ?_⟩
      have heval_eq : evalPatchAlgHom hG₁ hG₂ pt hp k.2 l.2 = ψ := by
        have hcomp_eq : (evalPatchAlgHom hG₁ hG₂ pt hp k.2 l.2).comp
            (Ideal.Quotient.mkₐ ℚ (dehomogPresIdeal P₂ l)) =
            ψ.comp (Ideal.Quotient.mkₐ ℚ (dehomogPresIdeal P₂ l)) :=
          MvPolynomial.algHom_ext fun j => by
            simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hψ_X j]
            apply (uh ^ d).mul_left_inj.mp
            have huh' : (uh : Localization.Away hA) = algebraMap A₁ (Localization.Away hA) hA := huh
            rw [mul_assoc, Units.inv_mul, mul_one, Units.val_pow_eq_pow_val, huh']
            exact evalPatchAlgHom_X hG₁ hG₂ pt hp k.2 l.2 j
        ext z
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact AlgHom.congr_fun hcomp_eq q
      have hψ_spec : Spec.map (CommRingCat.ofHom ψ.toRingHom) =
          Spec.map (CommRingCat.ofHom r0) ≫ gSpec := by
        rw [← hψRing, ← Spec.map_comp]; rfl
      symm
      change Spec.map (CommRingCat.ofHom (evalPatchAlgHom hG₁ hG₂ pt hp k.2 l.2).toRingHom) ≫
          chartOpenImm P₂ hP₂ l =
        (Spec.map (CommRingCat.ofHom (algebraMap A₁ (Localization.Away hA))) ≫
          chartOpenImm P₁ hP₁ k) ≫ Φ
      rw [heval_eq, hψ_spec, Category.assoc, hg_fac, ← Category.assoc, ← Category.assoc,
        Category.assoc _ (chartOpenImm P₁ hP₁ k) Φ]
      exact congr_arg (· ≫ (chartOpenImm P₁ hP₁ k ≫ Φ))
        (spec_away_lift_comp h₀A (algebraMap A₁ (Localization.Away hA)) hh₀_u)
    choose ptY hptY_k hptY_mem hptY_ok hptY_fac using hpt
    have hspan_top : Ideal.span
        (Set.range fun y : PrimeSpectrum A₁ =>
          Ideal.Quotient.mk I₁ (evalSP P₁.1 (ptY y).2.2.1)) = ⊤ := by
      by_contra hne
      obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal _ hne
      let ym : PrimeSpectrum A₁ := ⟨m, hm_max.isPrime⟩
      exact hptY_mem ym (hle (Ideal.subset_span ⟨ym, rfl⟩))
    rw [Ideal.eq_top_iff_one, Finsupp.mem_span_range_iff_exists_finsupp] at hspan_top
    obtain ⟨c, hc⟩ := hspan_top
    let ptsK : List MorphPatchZ := c.support.toList.map ptY
    have h1_in : (evalSP P₁.1 (spConst P₁.1 1) : MvPolynomial (Fin P₁.1) ℚ) ∈
        Ideal.span { q | ∃ f ∈ (ptsK.map fun pt => pt.2.2.1) ++ gens₁.getD k.1 [],
          q = evalSP P₁.1 f } := by
      rw [evalSP_const, map_one, map_one]
      let Jc : Ideal (MvPolynomial (Fin P₁.1) ℚ) :=
        Ideal.span { q | ∃ f ∈ (ptsK.map fun pt => pt.2.2.1) ++ gens₁.getD k.1 [],
          q = evalSP P₁.1 f }
      have hI_le : I₁ ≤ Jc := by
        change dehomogPresIdeal P₁ k ≤ Jc; rw [hG₁ k]
        exact Ideal.span_mono fun q ⟨f, hf, hq⟩ => ⟨f, List.mem_append_right _ hf, hq⟩
      choose cQ hcQ using fun y => Ideal.Quotient.mk_surjective (I := I₁) (c y)
      have hdiff : 1 - ∑ y ∈ c.support, cQ y * evalSP P₁.1 (ptY y).2.2.1 ∈ I₁ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_sum, sub_eq_zero]
        rw [← hc, Finsupp.sum]
        exact Finset.sum_congr rfl fun y _ => by rw [map_mul, hcQ y, smul_eq_mul]
      have hsum : ∑ y ∈ c.support, cQ y * evalSP P₁.1 (ptY y).2.2.1 ∈ Jc :=
        sum_mem fun y hy => Ideal.mul_mem_left _ _ <| Ideal.subset_span
          ⟨(ptY y).2.2.1, List.mem_append_left _
            (List.mem_map.mpr ⟨ptY y, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩, rfl⟩),
            rfl⟩
      have := add_mem (hI_le hdiff) hsum
      rwa [sub_add_cancel] at this
    obtain ⟨sc, cofc, hc_ok⟩ := (spInIdealQ_iff P₁.1 _ _).mpr h1_in
    refine ⟨ptsK, (sc, cofc), fun pt hpt => ?_, hc_ok⟩
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hpt
    exact ⟨hptY_k y, hptY_ok y, hptY_fac y⟩
  choose ptsK cwK hptsK hcwK using hchart
  let pts : List MorphPatchZ := (List.range (P₁.1 + 1)).flatMap fun k =>
    if hk : k < P₁.1 + 1 then ptsK ⟨k, hk⟩ else []
  have hpts_all : ∀ pt ∈ pts, checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ pt = true ∧
      ∀ (hk : pt.1 < P₁.1 + 1) (hl : pt.2.1 < P₂.1 + 1)
        (hp : checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ pt = true),
        (Spec.map (CommRingCat.ofHom (algebraMap (chartQuot P₁ ⟨pt.1, hk⟩)
          (Localization.Away (Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨pt.1, hk⟩)
            (evalSP P₁.1 pt.2.2.1))))) ≫
          chartOpenImm P₁ hP₁ ⟨pt.1, hk⟩) ≫ Φ =
        Spec.map (CommRingCat.ofHom (evalPatchAlgHom hG₁ hG₂ pt hp hk hl).toRingHom) ≫
          chartOpenImm P₂ hP₂ ⟨pt.2.1, hl⟩ := by
    intro pt hpt
    obtain ⟨k, hk_r, hpt_k⟩ := List.mem_flatMap.mp hpt
    have hk : k < P₁.1 + 1 := List.mem_range.mp hk_r
    rw [dif_pos hk] at hpt_k
    exact (hptsK ⟨k, hk⟩ pt hpt_k).2
  -- Pairwise overlap witnesses follow immediately from `checkPatchOverlap_iff`!
  have hov_pt : ∀ (pt₁ pt₂ : MorphPatchZ), pt₁ ∈ pts → pt₂ ∈ pts → ∃ ow : OverlapWitZ,
      checkPatchOverlap P₁.1 P₂.1 gens₁ pt₁ pt₂ ow = true := fun pt₁ pt₂ hm₁ hm₂ => by
    obtain ⟨hpa, hfa⟩ := hpts_all pt₁ hm₁
    obtain ⟨hpb, hfb⟩ := hpts_all pt₂ hm₂
    have hka : pt₁.1 < P₁.1 + 1 := (checkMorphPatch_bounds hpa).1
    have hla : pt₁.2.1 < P₂.1 + 1 := (checkMorphPatch_bounds hpa).2
    have hkb : pt₂.1 < P₁.1 + 1 := (checkMorphPatch_bounds hpb).1
    have hlb : pt₂.2.1 < P₂.1 + 1 := (checkMorphPatch_bounds hpb).2
    refine (checkPatchOverlap_iff hP₁ hP₂ hG₁ hG₂ pt₁ pt₂ hpa hpb hka hla hkb hlb).mpr ?_
    rw [← hfa hka hla hpa, ← hfb hkb hlb hpb, ← Category.assoc, ← Category.assoc]
    exact congr_arg (· ≫ Φ) pullback.condition
  have hov_ex : ∀ a b : Fin pts.length, ∃ ow : OverlapWitZ,
      checkPatchOverlap P₁.1 P₂.1 gens₁ (pts.get a) (pts.get b) ow = true := fun a b =>
    hov_pt (pts.get a) (pts.get b) (List.get_mem pts a) (List.get_mem pts b)
  choose owFn howFn using hov_ex
  let ovWits : List (List OverlapWitZ) :=
    (List.range pts.length).map fun a => (List.range pts.length).map fun b =>
      if h : a < pts.length ∧ b < pts.length then owFn ⟨a, h.1⟩ ⟨b, h.2⟩ else defOverlapWit
  -- Cover witnesses for each source chart `k`
  have hcov_ex : ∀ k : Fin (P₁.1 + 1), ∃ cw : ℤ × List SPolyZ,
      spInIdealQ P₁.1 cw.1 (spConst P₁.1 1)
        ((pts.filterMap fun pt => if pt.1 = k.1 then some pt.2.2.1 else none) ++
          gens₁.getD k.1 []) cw.2 = true := fun k => by
    suffices h1in : (evalSP P₁.1 (spConst P₁.1 1) : MvPolynomial (Fin P₁.1) ℚ) ∈
        Ideal.span { q | ∃ f ∈
          (pts.filterMap fun pt => if pt.1 = k.1 then some pt.2.2.1 else none) ++
          gens₁.getD k.1 [], q = evalSP P₁.1 f } by
      obtain ⟨s, qs, hs⟩ := (spInIdealQ_iff P₁.1 _ _).mpr h1in; exact ⟨(s, qs), hs⟩
    refine Ideal.span_mono ?_ ((spInIdealQ_iff P₁.1 _ _).mp ⟨_, _, hcwK k⟩)
    rintro _ ⟨f, hf, rfl⟩
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨pt, hptK, rfl⟩ := List.mem_map.mp hf
      have hpk : pt.1 = k.1 := (hptsK k pt hptK).1
      have hpt_in : pt ∈ pts := List.mem_flatMap.mpr
        ⟨k.1, List.mem_range.mpr k.2, by rw [dif_pos k.2]; exact hptK⟩
      exact ⟨pt.2.2.1, List.mem_append_left _
        (List.mem_filterMap.mpr ⟨pt, hpt_in, by simp [hpk]⟩), rfl⟩
    · exact ⟨f, List.mem_append_right _ hf, rfl⟩
  choose cwFn hcwFn using hcov_ex
  let covWits := (List.range (P₁.1 + 1)).map fun k =>
    if hk : k < P₁.1 + 1 then cwFn ⟨k, hk⟩ else (0, [])
  have hfac_get : ∀ (L : List MorphPatchZ),
      (∀ pt ∈ L, checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ pt = true ∧
        ∀ (hk : pt.1 < P₁.1 + 1) (hl : pt.2.1 < P₂.1 + 1)
          (hp : checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ pt = true),
          (Spec.map (CommRingCat.ofHom (algebraMap (chartQuot P₁ ⟨pt.1, hk⟩)
            (Localization.Away (Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨pt.1, hk⟩)
              (evalSP P₁.1 pt.2.2.1))))) ≫
            chartOpenImm P₁ hP₁ ⟨pt.1, hk⟩) ≫ Φ =
          Spec.map (CommRingCat.ofHom (evalPatchAlgHom hG₁ hG₂ pt hp hk hl).toRingHom) ≫
            chartOpenImm P₂ hP₂ ⟨pt.2.1, hl⟩) →
      ∀ (a : Fin L.length) (hk : (L.get a).1 < P₁.1 + 1) (hl : (L.get a).2.1 < P₂.1 + 1)
        (hp : checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ (L.get a) = true),
        (Spec.map (CommRingCat.ofHom (algebraMap (chartQuot P₁ ⟨(L.get a).1, hk⟩)
          (Localization.Away (Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨(L.get a).1, hk⟩)
            (evalSP P₁.1 (L.get a).2.2.1))))) ≫
          chartOpenImm P₁ hP₁ ⟨(L.get a).1, hk⟩) ≫ Φ =
        Spec.map (CommRingCat.ofHom (evalPatchAlgHom hG₁ hG₂ (L.get a) hp hk hl).toRingHom) ≫
          chartOpenImm P₂ hP₂ ⟨(L.get a).2.1, hl⟩ :=
    fun L hL a hk hl hp => (hL (L.get a) (List.get_mem L a)).2 hk hl hp
  refine ⟨(pts, covWits, ovWits), ?_, hfac_get pts hpts_all⟩
  unfold checkMorphCert
  simp only [Bool.and_eq_true, foldl_and_true, foldl2_and_true, List.mem_range]
  refine ⟨⟨fun pt hpt => (hpts_all pt hpt).1, fun k hk => ?_⟩, fun a ha b hb => ?_⟩
  · rw [getD_map_range (P₁.1 + 1) _ _ k hk, dif_pos hk]; exact hcwFn ⟨k, hk⟩
  · have hga : pts.getD a defMorphPatch = pts[a] := by simp [List.getD_eq_getElem?_getD, ha]
    have hgb : pts.getD b defMorphPatch = pts[b] := by simp [List.getD_eq_getElem?_getD, hb]
    have hgow : (ovWits.getD a []).getD b defOverlapWit = owFn ⟨a, ha⟩ ⟨b, hb⟩ := by
      simp [ovWits, ha, hb]
    rw [hga, hgb, hgow]; exact howFn ⟨a, ha⟩ ⟨b, hb⟩

/-- Completeness of `checkCompId`: if `Φ ≫ Ψ = 𝟙 (projSubscheme P₁)`, witnesses exist. -/
private lemma checkCompId_complete {P₁ P₂ : ProjPresentation ℚ}
    (hP₁ : IsHomogeneousPres P₁) (hP₂ : IsHomogeneousPres P₂)
    {gens₁ gens₂ : List (List SPolyZ)} (hG₁ : IsChartGensFor P₁ gens₁)
    (hG₂ : IsChartGensFor P₂ gens₂) (mc₁ mc₂ : MorphCertZ)
    (hok₁ : checkMorphCert P₁.1 P₂.1 gens₁ gens₂ mc₁ = true)
    (hok₂ : checkMorphCert P₂.1 P₁.1 gens₂ gens₁ mc₂ = true)
    (Φ : projSubscheme P₁ ⟶ projSubscheme P₂) (Ψ : projSubscheme P₂ ⟶ projSubscheme P₁)
    (hΦ : ∀ (a : Fin mc₁.1.length) (hk : (mc₁.1.get a).1 < P₁.1 + 1)
      (hl : (mc₁.1.get a).2.1 < P₂.1 + 1)
      (hpa : checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ (mc₁.1.get a) = true),
      (Spec.map (CommRingCat.ofHom (algebraMap (chartQuot P₁ ⟨(mc₁.1.get a).1, hk⟩)
        (Localization.Away (Ideal.Quotient.mk (dehomogPresIdeal P₁ ⟨(mc₁.1.get a).1, hk⟩)
          (evalSP P₁.1 (mc₁.1.get a).2.2.1))))) ≫
        chartOpenImm P₁ hP₁ ⟨(mc₁.1.get a).1, hk⟩) ≫ Φ =
      Spec.map (CommRingCat.ofHom (evalPatchAlgHom hG₁ hG₂ (mc₁.1.get a) hpa hk hl).toRingHom) ≫
        chartOpenImm P₂ hP₂ ⟨(mc₁.1.get a).2.1, hl⟩)
    (hΨ : ∀ (b : Fin mc₂.1.length) (hk : (mc₂.1.get b).1 < P₂.1 + 1)
      (hl : (mc₂.1.get b).2.1 < P₁.1 + 1)
      (hpb : checkMorphPatch P₂.1 P₁.1 gens₂ gens₁ (mc₂.1.get b) = true),
      (Spec.map (CommRingCat.ofHom (algebraMap (chartQuot P₂ ⟨(mc₂.1.get b).1, hk⟩)
        (Localization.Away (Ideal.Quotient.mk (dehomogPresIdeal P₂ ⟨(mc₂.1.get b).1, hk⟩)
          (evalSP P₂.1 (mc₂.1.get b).2.2.1))))) ≫
        chartOpenImm P₂ hP₂ ⟨(mc₂.1.get b).1, hk⟩) ≫ Ψ =
      Spec.map (CommRingCat.ofHom (evalPatchAlgHom hG₂ hG₁ (mc₂.1.get b) hpb hk hl).toRingHom) ≫
        chartOpenImm P₁ hP₁ ⟨(mc₂.1.get b).2.1, hl⟩)
    (hid : Φ ≫ Ψ = 𝟙 (projSubscheme P₁)) :
    ∃ wits : List (List OverlapWitZ),
      checkCompId P₁.1 P₂.1 gens₁ mc₁.1 mc₂.1 wits = true := by
  unfold checkMorphCert at hok₁ hok₂
  simp only [Bool.and_eq_true, foldl_and_true] at hok₁ hok₂
  have hpair_ex : ∀ (a : Fin mc₁.1.length) (b : Fin mc₂.1.length),
      ∃ ow : OverlapWitZ, checkCompPair P₁.1 P₂.1 gens₁ (mc₁.1.get a) (mc₂.1.get b) ow = true := by
    intro a b
    by_cases hlk : (mc₁.1.get a).2.1 = (mc₂.1.get b).1
    · unfold checkCompPair
      simp only [hlk, ↓reduceIte, Bool.and_eq_true, foldl_and_true, List.mem_range]
      have hpa : checkMorphPatch P₁.1 P₂.1 gens₁ gens₂ (mc₁.1.get a) = true :=
        hok₁.1.1 _ (List.get_mem mc₁.1 a)
      have hpb : checkMorphPatch P₂.1 P₁.1 gens₂ gens₁ (mc₂.1.get b) = true :=
        hok₂.1.1 _ (List.get_mem mc₂.1 b)
      have hk₁ : (mc₁.1.get a).1 < P₁.1 + 1 := by
        have h := hpa; unfold checkMorphPatch at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
      have hl₁ : (mc₁.1.get a).2.1 < P₂.1 + 1 := by
        have h := hpa; unfold checkMorphPatch at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2
      have hk₂ : (mc₂.1.get b).1 < P₂.1 + 1 := by
        have h := hpb; unfold checkMorphPatch at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
      have hl₂ : (mc₂.1.get b).2.1 < P₁.1 + 1 := by
        have h := hpb; unfold checkMorphPatch at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2
      let ka : Fin (P₁.1 + 1) := ⟨(mc₁.1.get a).1, hk₁⟩
      let la : Fin (P₂.1 + 1) := ⟨(mc₁.1.get a).2.1, hl₁⟩
      let kb : Fin (P₂.1 + 1) := ⟨(mc₂.1.get b).1, hk₂⟩
      let lb : Fin (P₁.1 + 1) := ⟨(mc₂.1.get b).2.1, hl₂⟩
      have hkb_eq : kb = la := Fin.ext hlk.symm
      let h₁ := (mc₁.1.get a).2.2.1; let d₁ := (mc₁.1.get a).2.2.2.1
      let Ps₁ := (mc₁.1.get a).2.2.2.2.1
      let h₂ := (mc₂.1.get b).2.2.1; let d₂ := (mc₂.1.get b).2.2.2.1
      let Ps₂ := (mc₂.1.get b).2.2.2.2.1
      let h2Sub := spSubstFrac P₂.1 P₁.1 h₂ Ps₁ h₁ d₁
      let H := spMul P₁.1 h₁ h2Sub
      let A₁ := chartQuot P₁ ka
      let mk₁ : MvPolynomial (Fin P₁.1) ℚ →ₐ[ℚ] A₁ := Ideal.Quotient.mkₐ ℚ (dehomogPresIdeal P₁ ka)
      let h₁A : A₁ := Ideal.Quotient.mk (dehomogPresIdeal P₁ ka) (evalSP P₁.1 h₁)
      let HA : A₁ := mk₁ (evalSP P₁.1 H)
      let LH := Localization.Away HA
      let toLH : MvPolynomial (Fin P₁.1) ℚ →ₐ[ℚ] LH := (IsScalarTower.toAlgHom ℚ A₁ LH).comp mk₁
      have hH_u : IsUnit (algebraMap A₁ LH HA) :=
        IsLocalization.map_units LH (⟨HA, ⟨1, pow_one HA⟩⟩ : Submonoid.powers HA)
      have hHA_mul : HA = h₁A * mk₁ (evalSP P₁.1 h2Sub) := by
        change mk₁ (evalSP P₁.1 (spMul P₁.1 h₁ h2Sub)) = _; rw [evalSP_mul, map_mul]; rfl
      have hh₁_u : IsUnit (algebraMap A₁ LH h₁A) := by
        exact (isUnit_of_map_eq_mul (algebraMap A₁ LH) hH_u hHA_mul).1
      have hh2S_u : IsUnit (algebraMap A₁ LH (mk₁ (evalSP P₁.1 h2Sub))) := by
        exact (isUnit_of_map_eq_mul (algebraMap A₁ LH) hH_u hHA_mul).2
      let r1 : Localization.Away h₁A →ₐ[ℚ] LH :=
        { IsLocalization.Away.lift h₁A hh₁_u with
          commutes' := fun q => by
            change IsLocalization.Away.lift h₁A hh₁_u (algebraMap A₁ _ (algebraMap ℚ A₁ q)) = _
            rw [IsLocalization.Away.lift_eq]; rfl }
      let φ₁ := evalPatchAlgHom hG₁ hG₂ (mc₁.1.get a) hpa hk₁ hl₁
      let α₁₂ : chartQuot P₂ kb →ₐ[ℚ] LH :=
        (r1.comp φ₁).comp (Ideal.quotientEquivAlgOfEq ℚ
          (show dehomogPresIdeal P₂ kb = dehomogPresIdeal P₂ la by rw [hkb_eq])).toAlgHom
      have hh₁_u_copy := hh₁_u; obtain ⟨uh₁, huh₁⟩ := hh₁_u_copy
      have hα₁₂_subst : ∀ f : SPolyZ,
          toLH (evalSP P₁.1 (spSubstFrac P₂.1 P₁.1 f Ps₁ h₁ d₁)) =
            (uh₁ : LH) ^ (d₁ * spMaxDeg P₂.1 f) *
              α₁₂ (Ideal.Quotient.mk (dehomogPresIdeal P₂ kb) (evalSP P₂.1 f)) := fun f => by
        refine (evalSP_substFrac P₂.1 P₁.1 f Ps₁ h₁ d₁ toLH uh₁ huh₁.symm).trans ?_
        congr 1
        have haev : MvPolynomial.aeval (R := ℚ)
            (fun j : Fin P₂.1 => toLH (evalSP P₁.1 (Ps₁.getD j.1 [])) * (↑(uh₁ ^ d₁)⁻¹ : LH)) =
            α₁₂.comp (Ideal.Quotient.mkₐ ℚ (dehomogPresIdeal P₂ kb)) := by
          refine MvPolynomial.algHom_ext fun j : Fin P₂.1 => ?_
          simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]
          apply (uh₁ ^ d₁).mul_left_inj.mp
          rw [mul_assoc, Units.inv_mul, mul_one, Units.val_pow_eq_pow_val, huh₁]
          have hr1_eq : ∀ z : A₁,
              r1 (algebraMap A₁ (Localization.Away h₁A) z) = algebraMap A₁ LH z :=
            IsLocalization.Away.lift_eq h₁A hh₁_u
          have hX := evalPatchAlgHom_X hG₁ hG₂ (mc₁.1.get a) hpa hk₁ hl₁ j
          calc toLH (evalSP P₁.1 (Ps₁.getD j.1 []))
              = r1 (algebraMap A₁ (Localization.Away h₁A) (mk₁ (evalSP P₁.1 (Ps₁.getD j.1 [])))) :=
                (hr1_eq _).symm
            _ = r1 (φ₁ (Ideal.Quotient.mk _ (MvPolynomial.X j)) *
                  algebraMap A₁ (Localization.Away h₁A) h₁A ^ d₁) := congr_arg r1 hX.symm
            _ = r1 (φ₁ (Ideal.Quotient.mk _ (MvPolynomial.X j))) *
                  r1 (algebraMap A₁ (Localization.Away h₁A) h₁A) ^ d₁ := by rw [map_mul, map_pow]
            _ = _ := by rw [hr1_eq]; rfl
        exact AlgHom.congr_fun haev (evalSP P₂.1 f)
      let h₂A := Ideal.Quotient.mk (dehomogPresIdeal P₂ kb) (evalSP P₂.1 h₂)
      have hh₂_u : IsUnit (α₁₂ h₂A) := by
        have h1 : IsUnit (toLH (evalSP P₁.1 h2Sub)) := hh2S_u
        rw [hα₁₂_subst h₂] at h1; exact isUnit_of_mul_isUnit_right h1
      let r2 : Localization.Away h₂A →ₐ[ℚ] LH :=
        { IsLocalization.Away.lift (S := Localization.Away h₂A) h₂A
            (g := α₁₂.toRingHom) hh₂_u with
          commutes' := fun q => by
            rw [IsScalarTower.algebraMap_apply ℚ (chartQuot P₂ kb) (Localization.Away h₂A)]
            exact (IsLocalization.Away.lift_eq (S := Localization.Away h₂A) h₂A
              (g := α₁₂.toRingHom) hh₂_u _).trans (α₁₂.commutes q) }
      let φ₂ := evalPatchAlgHom hG₂ hG₁ (mc₂.1.get b) hpb hk₂ hl₂
      let compAlg : chartQuot P₁ lb →ₐ[ℚ] LH := r2.comp φ₂
      let idAlg : A₁ →ₐ[ℚ] LH := IsScalarTower.toAlgHom ℚ A₁ LH
      have hspec_eq : Spec.map (CommRingCat.ofHom idAlg.toRingHom) ≫ chartOpenImm P₁ hP₁ ka =
          Spec.map (CommRingCat.ofHom compAlg.toRingHom) ≫ chartOpenImm P₁ hP₁ lb := by
        have h1 : (Spec.map (CommRingCat.ofHom idAlg.toRingHom) ≫ chartOpenImm P₁ hP₁ ka) ≫ Φ =
            Spec.map (CommRingCat.ofHom α₁₂.toRingHom) ≫ chartOpenImm P₂ hP₂ kb := by
          have hf1 : Spec.map (CommRingCat.ofHom idAlg.toRingHom) =
              Spec.map (CommRingCat.ofHom r1.toRingHom) ≫
                Spec.map (CommRingCat.ofHom (algebraMap A₁ (Localization.Away h₁A))) := by
            exact (spec_away_lift_comp h₁A (algebraMap A₁ LH) hh₁_u).symm
          have hΦa := hΦ a hk₁ hl₁ hpa
          rw [Category.assoc] at hΦa
          rw [hf1, Category.assoc, Category.assoc]; erw [hΦa]
          rw [← Category.assoc (Spec.map (CommRingCat.ofHom r1.toRingHom)), ← Spec.map_comp]
          have hch : ∀ (k' : Fin (P₂.1 + 1)) (hk' : k' = la),
              Spec.map (CommRingCat.ofHom
                (((r1.comp φ₁).comp (Ideal.quotientEquivAlgOfEq ℚ
                  (show dehomogPresIdeal P₂ k' = dehomogPresIdeal P₂ la by
                    rw [hk'])).toAlgHom).toRingHom)) ≫ chartOpenImm P₂ hP₂ k' =
              Spec.map (CommRingCat.ofHom φ₁.toRingHom ≫ CommRingCat.ofHom r1.toRingHom) ≫
                chartOpenImm P₂ hP₂ la := by
            intro k' hk'; subst hk'; apply congr_arg (· ≫ _); apply congr_arg Spec.map
            exact CommRingCat.hom_ext (RingHom.ext fun z => by
              obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective z; rfl)
          exact (hch kb hkb_eq).symm
        have hf2 : Spec.map (CommRingCat.ofHom α₁₂.toRingHom) =
            Spec.map (CommRingCat.ofHom r2.toRingHom) ≫
              Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away h₂A))) := by
          exact (spec_away_lift_comp h₂A α₁₂.toRingHom hh₂_u).symm
        calc Spec.map (CommRingCat.ofHom idAlg.toRingHom) ≫ chartOpenImm P₁ hP₁ ka
            = ((Spec.map (CommRingCat.ofHom idAlg.toRingHom) ≫ chartOpenImm P₁ hP₁ ka) ≫ Φ) ≫
                Ψ := by rw [Category.assoc, hid, Category.comp_id]
          _ = Spec.map (CommRingCat.ofHom compAlg.toRingHom) ≫ chartOpenImm P₁ hP₁ lb := by
              have hΨb := hΨ b hk₂ hl₂ hpb
              rw [Category.assoc] at hΨb
              rw [h1, hf2, Category.assoc, Category.assoc, hΨb,
                ← Category.assoc, ← Spec.map_comp]; rfl
      obtain ⟨hu, hcoords⟩ :=
        (spec_comp_chartOpenImm_eq_iff P₁ hP₁ ka lb idAlg compAlg).mp hspec_eq
      obtain ⟨uw, huw⟩ := (checkUnitInAwayQ_iff hG₁ ka H _).mpr hu
      obtain ⟨uh2S, huh2S⟩ := hh2S_u
      have hzw_ex : ∀ j : Fin P₁.1, ∃ zw : ℕ × ℤ × List SPolyZ,
          checkZeroInAwayQ P₁.1 (gens₁.getD ka.1 []) H
            (spSub
              (spMul P₁.1
                (spMul P₁.1 (spPow P₁.1 h₁ (d₁ * (d₂ * spMaxDeg P₂.1 h₂)))
                  (spSubstFrac P₂.1 P₁.1 (Ps₂.getD j.1 []) Ps₁ h₁ d₁))
                (transDen P₁.1 ka.1 lb.1))
              (spMul P₁.1 (transNum P₁.1 ka.1 lb.1 j.1)
                (spMul P₁.1 (spPow P₁.1 h₁ (d₁ * spMaxDeg P₂.1 (Ps₂.getD j.1 [])))
                  (spPow P₁.1 h2Sub d₂)))) zw = true := fun j => by
        rw [checkZeroInAwayQ_iff hG₁ ka H]
        change toLH (evalSP P₁.1 _) = 0
        set P2j := Ps₂.getD j.1 []
        set uDenC : LHˣ := uh₁ ^ (d₁ * spMaxDeg P₂.1 P2j) * uh2S ^ d₂
        have hdenC : toLH (evalSP P₁.1 (spMul P₁.1 (spPow P₁.1 h₁ (d₁ * spMaxDeg P₂.1 P2j))
            (spPow P₁.1 h2Sub d₂))) = (uDenC : LH) := by
          rw [evalSP_mul, evalSP_pow, evalSP_pow, map_mul, map_pow, map_pow]
          change algebraMap A₁ LH h₁A ^ _ * algebraMap A₁ LH (mk₁ (evalSP P₁.1 h2Sub)) ^ _ = _
          rw [← huh₁, ← huh2S]; rfl
        have hnumC : toLH (evalSP P₁.1 (spMul P₁.1
            (spPow P₁.1 h₁ (d₁ * (d₂ * spMaxDeg P₂.1 h₂)))
            (spSubstFrac P₂.1 P₁.1 P2j Ps₁ h₁ d₁))) =
            compAlg (Ideal.Quotient.mk (dehomogPresIdeal P₁ lb) (MvPolynomial.X j)) *
              (uDenC : LH) := by
          rw [evalSP_mul, evalSP_pow, map_mul, map_pow, hα₁₂_subst P2j]
          have hX := congr_arg r2 (evalPatchAlgHom_X hG₂ hG₁ (mc₂.1.get b) hpb hk₂ hl₂ j)
          have hr2_a : ∀ z, r2 (algebraMap _ (Localization.Away h₂A) z) = α₁₂ z :=
            IsLocalization.Away.lift_eq (S := Localization.Away h₂A) h₂A
              (g := α₁₂.toRingHom) hh₂_u
          rw [map_mul, map_pow, hr2_a, hr2_a] at hX
          have hsh : (uh2S : LH) = (uh₁ : LH) ^ (d₁ * spMaxDeg P₂.1 h₂) * α₁₂ h₂A := by
            rw [huh2S]; exact hα₁₂_subst h₂
          change algebraMap A₁ LH h₁A ^ _ * _ =
            r2 (φ₂ _) * ((uh₁ : LH) ^ (d₁ * spMaxDeg P₂.1 P2j) * (uh2S : LH) ^ d₂)
          rw [← huh₁, hsh, mul_pow, ← pow_mul, ← hX]
          have hexp : d₁ * spMaxDeg P₂.1 h₂ * d₂ = d₁ * (d₂ * spMaxDeg P₂.1 h₂) := by ring
          rw [hexp]; ring
        rw [evalSP_sub, map_sub, sub_eq_zero, evalSP_mul, map_mul, hnumC,
          evalSP_mul, map_mul, hdenC]
        calc compAlg (Ideal.Quotient.mk _ (MvPolynomial.X j)) * (uDenC : LH) *
                toLH (evalSP P₁.1 (transDen P₁.1 ka.1 lb.1))
            = (compAlg (Ideal.Quotient.mk _ (MvPolynomial.X j)) *
                idAlg (mk₁ (evalSP P₁.1 (transDen P₁.1 ka.1 lb.1)))) * (uDenC : LH) := by
              change _ * idAlg (mk₁ _) = _; ring
          _ = toLH (evalSP P₁.1 (transNum P₁.1 ka.1 lb.1 j.1)) * (uDenC : LH) := by
              exact congr_arg (· * (uDenC : LH)) (hcoords j)
      choose zwFn hzwFn using hzw_ex
      refine ⟨(uw, (List.range P₁.1).map fun j =>
        if hj : j < P₁.1 then zwFn ⟨j, hj⟩ else (0, 0, [])), huw, fun j hj => ?_⟩
      rw [getD_map_range P₁.1 _ _ j hj, dif_pos hj]; exact hzwFn ⟨j, hj⟩
    · refine ⟨defOverlapWit, ?_⟩; unfold checkCompPair; simp only [hlk, ↓reduceIte]
  choose owFn howFn using hpair_ex
  refine ⟨(List.range mc₁.1.length).map fun a => (List.range mc₂.1.length).map fun b =>
    if h : a < mc₁.1.length ∧ b < mc₂.1.length then owFn ⟨a, h.1⟩ ⟨b, h.2⟩ else defOverlapWit,
    ?_⟩
  unfold checkCompId
  rw [foldl2_and_true]
  simp only [List.mem_range]
  intro a ha b hb
  have hga : mc₁.1.getD a defMorphPatch = mc₁.1[a] := by simp [List.getD_eq_getElem?_getD, ha]
  have hgb : mc₂.1.getD b defMorphPatch = mc₂.1[b] := by simp [List.getD_eq_getElem?_getD, hb]
  rw [hga, hgb]
  simp only [getD_map_range, ha, hb, and_self, ↓reduceDIte]
  exact howFn ⟨a, ha⟩ ⟨b, hb⟩

/-- Main theorem of Part 4: `checkIsoCert` is sound and complete for `Spec ℚ`-scheme isomorphism
between `projSubscheme P₁` and `projSubscheme P₂`. -/
private lemma checkIsoCert_iff {P₁ P₂ : ProjPresentation ℚ}
    (hP₁ : IsHomogeneousPres P₁) (hP₂ : IsHomogeneousPres P₂)
    {gens₁ gens₂ : List (List SPolyZ)} (hG₁ : IsChartGensFor P₁ gens₁)
    (hG₂ : IsChartGensFor P₂ gens₂) :
    (∃ ic : IsoCertZ, checkIsoCert P₁.1 P₂.1 gens₁ gens₂ ic = true) ↔
    ∃ e : projSubscheme P₁ ≅ projSubscheme P₂,
      e.hom ≫ projSubschemeToSpec P₂ = projSubschemeToSpec P₁ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨mc₁, mc₂, w₁, w₂⟩, hok⟩
    unfold checkIsoCert at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨hm₁, hm₂⟩, hc₁⟩, hc₂⟩
    obtain ⟨Φ, hΦ_sp, hΦ⟩ := glue_morphCert hP₁ hP₂ hG₁ hG₂ mc₁ hm₁
    obtain ⟨Ψ, _, hΨ⟩ := glue_morphCert hP₂ hP₁ hG₂ hG₁ mc₂ hm₂
    exact ⟨{ hom := Φ, inv := Ψ,
             hom_inv_id := checkCompId_sound hP₁ hP₂ hG₁ hG₂ mc₁ mc₂ hm₁ hm₂ Φ Ψ hΦ hΨ w₁ hc₁,
             inv_hom_id := checkCompId_sound hP₂ hP₁ hG₂ hG₁ mc₂ mc₁ hm₂ hm₁ Ψ Φ hΨ hΦ w₂ hc₂ },
           hΦ_sp⟩
  · rintro ⟨e, he⟩
    have he_inv : e.inv ≫ projSubschemeToSpec P₁ = projSubschemeToSpec P₂ := by
      rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
    obtain ⟨mc₁, hm₁, hΦ⟩ := exists_morphCert_of_hom hP₁ hP₂ hG₁ hG₂ e.hom he
    obtain ⟨mc₂, hm₂, hΨ⟩ := exists_morphCert_of_hom hP₂ hP₁ hG₂ hG₁ e.inv he_inv
    obtain ⟨w₁, hw₁⟩ := checkCompId_complete hP₁ hP₂ hG₁ hG₂ mc₁ mc₂ hm₁ hm₂ e.hom e.inv
      hΦ hΨ e.hom_inv_id
    obtain ⟨w₂, hw₂⟩ := checkCompId_complete hP₂ hP₁ hG₂ hG₁ mc₂ mc₁ hm₂ hm₁ e.inv e.hom
      hΨ hΦ e.inv_hom_id
    exact ⟨(mc₁, mc₂, w₁, w₂), by simp [checkIsoCert, hm₁, hm₂, hw₁, hw₂]⟩

end IsoCert

-- Part 5: Partial Recursive Search Algorithm and Main Theorem
section MainAlgorithm

private abbrev FullCertZ : Type :=
  List ChartSmoothCertZ × IsoCertZ

private instance instPrimcodableFullCertZ : Primcodable FullCertZ := inferInstance

private def verifyModel (p : ℕ) (X : ProjPresentation ℚ) (M : ProjPresentation ℤ)
    (fc : FullCertZ) : Bool :=
  checkHomogPres M &&
  checkAllChartsSmooth p M fc.1 &&
  checkIsoCert M.1 X.1 (intChartGensList M) (ratChartGensList X) fc.2

private def searchStep (inp : ℕ × ProjPresentation ℚ) (step : ℕ) : Option (ProjPresentation ℤ) :=
  (Encodable.decode (α := ProjPresentation ℤ × FullCertZ) step).bind fun cand =>
    if verifyModel inp.1 inp.2 cand.1 cand.2 then some cand.1 else none

private def computeModel (inp : ℕ × ProjPresentation ℚ) : Part (ProjPresentation ℤ) :=
  Nat.rfindOpt (searchStep inp)

private lemma primrec_verifyModel {γ : Type} [Primcodable γ]
    {fp : γ → ℕ} {fX : γ → ProjPresentation ℚ}
    {fM : γ → ProjPresentation ℤ} {ffc : γ → FullCertZ}
    (hp : Primrec fp) (hX : Primrec fX) (hM : Primrec fM) (hfc : Primrec ffc) :
    Primrec (fun c => verifyModel (fp c) (fX c) (fM c) (ffc c)) := by
  exact Primrec₂.comp Primrec.and
    (Primrec₂.comp Primrec.and
      (Primrec.comp primrec_checkHomogPres hM)
      (primrec_checkAllChartsSmooth hp hM (Primrec.comp Primrec.fst hfc)))
    (primrec_checkIsoCert
      (Primrec.comp Primrec.fst hM) (Primrec.comp Primrec.fst hX)
      (Primrec.comp primrec_intChartGensList hM)
      (Primrec.comp primrec_ratChartGensList hX)
      (Primrec.comp Primrec.snd hfc))

private lemma partrec_computeModel : Partrec computeModel := by
  have hstep : Primrec₂ searchStep :=
    Primrec.option_bind (Primrec.comp Primrec.decode Primrec.snd)
      (Primrec.ite
        (PrimrecRel.comp Primrec.eq
          (primrec_verifyModel
            (Primrec.comp Primrec.fst (Primrec.comp Primrec.fst Primrec.fst))
            (Primrec.comp Primrec.snd (Primrec.comp Primrec.fst Primrec.fst))
            (Primrec.comp Primrec.fst Primrec.snd)
            (Primrec.comp Primrec.snd Primrec.snd))
          (Primrec.const true))
        (Primrec.comp Primrec.option_some (Primrec.comp Primrec.fst Primrec.snd))
        (Primrec.const none))
  exact Partrec.rfindOpt hstep.to_comp

private lemma mapPresentation_homog {S : Type} [CommRing S] (φ : ℤ →+* S)
    {M : ProjPresentation ℤ} (hM : IsHomogeneousPres M) :
    IsHomogeneousPres (mapPresentation φ M) := by
  intro sp hsp
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hsp
  obtain ⟨hlen, d, hd⟩ := hM f hf
  refine ⟨fun t ht => ?_, d, ?_⟩
  · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht; exact hlen t0 ht0
  · rw [evalSparsePoly_map φ]; exact hd.map φ

private lemma verifyModel_iff (p : ℕ) [Fact p.Prime] (X : ProjPresentation ℚ)
    (hX : IsHomogeneousPres X) (M : ProjPresentation ℤ) :
    (∃ fc : FullCertZ, verifyModel p X M fc = true) ↔
      IsHomogeneousPres M ∧
      IsSmoothProjectiveModel p X
        (projSubschemeToSpec (mapPresentation (algebraMap ℤ (ZLoc p)) M)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨sc, ic⟩, hok⟩
    unfold verifyModel at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨hM_b, hsm_b⟩, hiso_b⟩
    have hM : IsHomogeneousPres M := (checkHomogPres_iff M).mp hM_b
    have hsm : Smooth (projSubschemeToSpec (mapPresentation (algebraMap ℤ (ZLoc p)) M)) :=
      (checkAllChartsSmooth_iff p M hM).mp ⟨sc, hsm_b⟩
    have hMQ : IsHomogeneousPres (mapPresentation (algebraMap ℤ ℚ) M) :=
      mapPresentation_homog (algebraMap ℤ ℚ) hM
    obtain ⟨eIso, heIso⟩ :=
      (checkIsoCert_iff hMQ hX (isChartGensFor_int M) (isChartGensFor_rat X)).mp ⟨ic, hiso_b⟩
    obtain ⟨eGen, heGen⟩ := genericFiber_iso_ratPres p M hM
    refine ⟨hM, hsm, isProjectiveOverSpec_projSubschemeToSpec _, eGen ≪≫ eIso, ?_⟩
    rw [Iso.trans_hom, Category.assoc, heIso, heGen]
  · rintro ⟨hM, hsm, _, eMod, heMod⟩
    obtain ⟨sc, hsc⟩ := (checkAllChartsSmooth_iff p M hM).mpr hsm
    obtain ⟨eGen, heGen⟩ := genericFiber_iso_ratPres p M hM
    have hMQ : IsHomogeneousPres (mapPresentation (algebraMap ℤ ℚ) M) :=
      mapPresentation_homog (algebraMap ℤ ℚ) hM
    let eQ : projSubscheme (mapPresentation (algebraMap ℤ ℚ) M) ≅ projSubscheme X :=
      eGen.symm ≪≫ eMod
    have heQ : eQ.hom ≫ projSubschemeToSpec X =
        projSubschemeToSpec (mapPresentation (algebraMap ℤ ℚ) M) := by
      dsimp only [eQ, Iso.trans_hom]
      rw [Category.assoc, heMod, ← heGen, ← Category.assoc, Iso.symm_hom,
        eGen.inv_hom_id, Category.id_comp]
    obtain ⟨ic, hic⟩ :=
      (checkIsoCert_iff hMQ hX (isChartGensFor_int M) (isChartGensFor_rat X)).mpr ⟨eQ, heQ⟩
    refine ⟨(sc, ic), ?_⟩
    have hh : checkHomogPres M = true := (checkHomogPres_iff M).mpr hM
    have hic' : checkIsoCert M.1 X.1 (intChartGensList M) (ratChartGensList X) ic = true := hic
    rw [verifyModel, hh, hsc, hic']; rfl

end MainAlgorithm

end Mo368878

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_368878.main := by
  refine ⟨Mo368878.computeModel, Mo368878.partrec_computeModel, ?_⟩
  intro p hp X hX ⟨calX, f, hf_sm, hf_proj, eGen, heGen⟩
  obtain ⟨M₀, hM₀, e₀, he₀⟩ := Mo368878.exists_int_pres_of_projective p f hf_proj
  let MR₀ := OMA.S_mo_368878.mapPresentation (algebraMap ℤ (OMA.S_mo_368878.ZLoc p)) M₀
  have hfac₀ : e₀.inv ≫ f = OMA.S_mo_368878.projSubschemeToSpec MR₀ := by
    rw [← he₀, ← CategoryTheory.Category.assoc, e₀.inv_hom_id, CategoryTheory.Category.id_comp]
  have hsm₀ : AlgebraicGeometry.Smooth (OMA.S_mo_368878.projSubschemeToSpec MR₀) := by
    rw [← hfac₀]
    exact CategoryTheory.MorphismProperty.comp_mem _ _ _ inferInstance hf_sm
  let ePB : CategoryTheory.Limits.pullback (OMA.S_mo_368878.projSubschemeToSpec MR₀)
      (OMA.S_mo_368878.specRatToZLoc p) ≅
      CategoryTheory.Limits.pullback f (OMA.S_mo_368878.specRatToZLoc p) :=
    { hom := CategoryTheory.Limits.pullback.map
        (OMA.S_mo_368878.projSubschemeToSpec MR₀) (OMA.S_mo_368878.specRatToZLoc p)
        f (OMA.S_mo_368878.specRatToZLoc p) e₀.inv (𝟙 _) (𝟙 _)
        (by rw [CategoryTheory.Category.comp_id, hfac₀])
        (by rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id])
      inv := CategoryTheory.Limits.pullback.map
        f (OMA.S_mo_368878.specRatToZLoc p)
        (OMA.S_mo_368878.projSubschemeToSpec MR₀) (OMA.S_mo_368878.specRatToZLoc p)
        e₀.hom (𝟙 _) (𝟙 _)
        (by rw [CategoryTheory.Category.comp_id, he₀])
        (by rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id])
      hom_inv_id := by
        apply CategoryTheory.Limits.pullback.hom_ext
        · rw [CategoryTheory.Category.assoc, CategoryTheory.Limits.pullback.lift_fst,
            CategoryTheory.Limits.pullback.lift_fst_assoc, CategoryTheory.Category.assoc,
            e₀.inv_hom_id,
            CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
        · rw [CategoryTheory.Category.assoc, CategoryTheory.Limits.pullback.lift_snd,
            CategoryTheory.Limits.pullback.lift_snd_assoc,
            CategoryTheory.Category.comp_id, CategoryTheory.Category.comp_id,
            CategoryTheory.Category.id_comp]
      inv_hom_id := by
        apply CategoryTheory.Limits.pullback.hom_ext
        · rw [CategoryTheory.Category.assoc, CategoryTheory.Limits.pullback.lift_fst,
            CategoryTheory.Limits.pullback.lift_fst_assoc, CategoryTheory.Category.assoc,
            e₀.hom_inv_id,
            CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
        · rw [CategoryTheory.Category.assoc, CategoryTheory.Limits.pullback.lift_snd,
            CategoryTheory.Limits.pullback.lift_snd_assoc,
            CategoryTheory.Category.comp_id, CategoryTheory.Category.comp_id,
            CategoryTheory.Category.id_comp] }
  have hePB_snd : ePB.hom ≫ CategoryTheory.Limits.pullback.snd f
      (OMA.S_mo_368878.specRatToZLoc p) =
      CategoryTheory.Limits.pullback.snd (OMA.S_mo_368878.projSubschemeToSpec MR₀)
        (OMA.S_mo_368878.specRatToZLoc p) := by
    exact (CategoryTheory.Limits.pullback.lift_snd _ _ _).trans
      (CategoryTheory.Category.comp_id _)
  have hmod₀ : OMA.S_mo_368878.IsSmoothProjectiveModel p X
      (OMA.S_mo_368878.projSubschemeToSpec MR₀) :=
    ⟨hsm₀, Mo368878.isProjectiveOverSpec_projSubschemeToSpec MR₀, ePB ≪≫ eGen, by
      rw [CategoryTheory.Iso.trans_hom, CategoryTheory.Category.assoc, heGen, hePB_snd]⟩
  obtain ⟨fc₀, hfc₀⟩ := (Mo368878.verifyModel_iff p X hX.1 M₀).mpr ⟨hM₀, hmod₀⟩
  have hmem₀ : M₀ ∈ Mo368878.searchStep (p, X) (Encodable.encode (M₀, fc₀)) := by
    have hdec : Encodable.decode (α := OMA.S_mo_368878.ProjPresentation ℤ × Mo368878.FullCertZ)
        (Encodable.encode (M₀, fc₀)) = some (M₀, fc₀) := Encodable.encodek (M₀, fc₀)
    unfold Mo368878.searchStep
    rw [hdec, Option.bind_some, if_pos hfc₀]
    rfl
  have hdom : (Mo368878.computeModel (p, X)).Dom :=
    Nat.rfindOpt_dom.mpr ⟨Encodable.encode (M₀, fc₀), M₀, hmem₀⟩
  let M := (Mo368878.computeModel (p, X)).get hdom
  have hM_mem : M ∈ Mo368878.computeModel (p, X) := Part.get_mem hdom
  obtain ⟨step, hstep⟩ := Nat.rfindOpt_spec hM_mem
  simp only [Mo368878.searchStep, Option.mem_def, Option.bind_eq_some_iff] at hstep
  obtain ⟨⟨M', fc⟩, _, hif⟩ := hstep
  by_cases hv : Mo368878.verifyModel p X M' fc = true
  · rw [if_pos hv] at hif
    have hMM : M' = M := Option.some.inj hif
    rw [← hMM] at hM_mem
    exact ⟨M', hM_mem, (Mo368878.verifyModel_iff p X hX.1 M').mp ⟨fc, hv⟩⟩
  · rw [if_neg hv] at hif
    cases hif
