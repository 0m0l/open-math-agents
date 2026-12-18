import OMAReductions.R_arxiv_2501_17383_R1
import Mathlib

/-!
# Mixed degrees with at most one surviving variable
Credit: @qixingyiguan

The minor argument of the parent reduction is applied to an arbitrary
selection of n-1 linear forms. Extra generators can have any degrees.
Only pure powers of the last variable can be missing from the initial
ideal, and these are the least monomials of their degree. This proves H1.
-/

namespace OMA.R_arxiv_2501_17383_R1_H3_R1
open OMA.S_arxiv_2501_17383
open OMA.R_arxiv_2501_17383_R1 (degRevLexLT_irrefl degRevLexLT_trans
  degRevLexLT_of_le_of_ne initialExponents_mono initialExponents_upward single_one_le
  linear_core dense_of_exists)

/-- One nonzero minor suffices, regardless of the degrees outside the selection. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (n s : ℕ) (d : Fin s → ℕ),
    (∃ e : Fin (n - 1) ↪ Fin s, ∀ i, d (e i) = 1) →
    ∃ P : MvPolynomial (Parameter n s d) K, P ≠ 0 ∧
      ∀ (a : Parameter n s d → K) (f : Fin s → MvPolynomial (Fin n) K),
        MvPolynomial.eval a P ≠ 0 →
        (∀ i, (f i).IsHomogeneous (d i)) →
        (∀ z : Parameter n s d, (f z.1).coeff z.2.val = a z) →
        WeaklyReverseLexicographic (initialExponents (Ideal.span (Set.range f)))

/-- Remaining mixed systems have at most n-2 linear forms. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (n s : ℕ), 3 ≤ n → 2 ≤ s →
    ∀ d : Fin s → ℕ, (∀ i, 1 ≤ d i) → (∃ i, 2 ≤ d i) →
      (¬ ∃ e : Fin (n - 1) ↪ Fin s, ∀ i, d (e i) = 1) →
      ∀ Q : MvPolynomial (Parameter n s d) K, Q ≠ 0 →
        ∃ (a : Parameter n s d → K) (f : Fin s → MvPolynomial (Fin n) K),
          MvPolynomial.eval a Q ≠ 0 ∧
          (∀ i, (f i).IsHomogeneous (d i)) ∧
          (∀ z : Parameter n s d, (f z.1).coeff z.2.val = a z) ∧
          WeaklyReverseLexicographic (initialExponents (Ideal.span (Set.range f)))

theorem one_axis {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (hn : n - 1 ≤ n)
    (hall : ∀ j : Fin (n-1), Finsupp.single (Fin.castLE hn j) 1 ∈ initialExponents I) :
    WeaklyReverseLexicographic (initialExponents I) := by
  intro a _ _ b same lt
  by_contra absent
  have zero (j : Fin n) (hj : j.val < n-1) : b j = 0 := by
    by_contra ne
    exact absent (initialExponents_upward I (hall ⟨j.val, hj⟩) (single_one_le ne))
  have step := lt
  rcases step with h | ⟨_, i, hi, tailEq⟩
  · exact (ne_of_lt h) same
  have back : b ≤ a := by
    intro j
    by_cases hj : j.val < n-1
    · rw [zero j hj]; exact Nat.zero_le _
    rcases lt_or_eq_of_le (show i ≤ j by omega) with ij | rfl
    · exact (tailEq j ij).symm.le
    · exact hi.le
  have ne : b ≠ a := fun h => (ne_of_lt hi) (congrArg (fun z : Exponent n => z i) h)
  exact degRevLexLT_irrefl a (degRevLexLT_trans lt (degRevLexLT_of_le_of_ne back ne))

theorem mixed_minor : H1 := by
  classical
  intro K _ n s d sel
  obtain ⟨e, he⟩ := sel
  let m := n - 1
  have hn : m ≤ n := Nat.sub_le _ _
  let j : Fin m → Fin n := Fin.castLE hn
  have deg (i l : Fin m) : (Finsupp.single (j l) 1 : Exponent n).degree = d (e i) := by
    rw [Finsupp.degree_single, he]
  let z : Fin m × Fin m → Parameter n s d :=
    fun p => ⟨e p.1, ⟨Finsupp.single (j p.2) 1, deg p.1 p.2⟩⟩
  have inj : Function.Injective z := by
    intro p q eq
    have row : e p.1 = e q.1 := congrArg Sigma.fst eq
    have cell : (Finsupp.single (j p.2) 1 : Exponent n) (j p.2) =
        (Finsupp.single (j q.2) 1 : Exponent n) (j p.2) :=
      congrArg (fun t : Parameter n s d => t.2.val (j p.2)) eq
    refine Prod.ext (e.injective row) (Fin.castLE_injective hn ?_)
    change j p.2 = j q.2
    by_contra h
    simp [Finsupp.single_apply, Ne.symm h] at cell
  let M := Matrix.mvPolynomialX (Fin m) (Fin m) K
  refine ⟨MvPolynomial.rename z M.det, ?_, ?_⟩
  · intro h
    exact Matrix.det_mvPolynomialX_ne_zero (m := Fin m) (R := K)
      (MvPolynomial.rename_injective z inj (h.trans (map_zero _).symm))
  intro a f hP hom coef
  let A := Matrix.of fun i l : Fin m => a (z (i,l))
  have eval : MvPolynomial.eval a (MvPolynomial.rename z M.det) = A.det := by
    rw [MvPolynomial.eval_rename, RingHom.map_det]
    exact congrArg Matrix.det (Matrix.mvPolynomialX_mapMatrix_eval A)
  rw [eval] at hP
  have lin (i : Fin m) : (f (e i)).IsHomogeneous 1 := by
    have h := hom (e i)
    rwa [he i] at h
  have core := (linear_core hn (fun i => f (e i)) lin A
    (fun i l => (coef (z (i,l))).symm) hP).1
  have sub : Ideal.span (Set.range (fun i => f (e i))) ≤ Ideal.span (Set.range f) :=
    Ideal.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨e i,rfl⟩)
  exact one_axis _ hn fun i => initialExponents_mono sub (core i)

theorem main : H1 → H2 → OMA.R_arxiv_2501_17383_R1.H3 := by
  intro h1 h2 K _ _ n s hn hs d hd mix
  by_cases sel : ∃ e : Fin (n - 1) ↪ Fin s, ∀ i, d (e i) = 1
  · exact dense_of_exists d (h1 K n s d sel)
  · exact h2 K n s hn hs d hd mix sel

end OMA.R_arxiv_2501_17383_R1_H3_R1
