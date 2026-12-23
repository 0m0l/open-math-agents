import OMAReductions.R_mo_496608_R2
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open FirstOrder FirstOrder.Language FirstOrder.Ring
open scoped BigOperators

namespace UnitDiffTransfer

def Fits (K : Type*) [Field K] (n m : ℕ) : Prop :=
  ∃ x : Fin m → Fin n → K, ∀ i j, i ≠ j →
    (∏ k, (x i k - x j k)) = 1 ∨ (∏ k, (x i k - x j k)) = -1

private noncomputable def differenceTerm (n m : ℕ) (i j : Fin m) :
    Language.ring.Term (Fin m × Fin n) :=
  termOfFreeCommRing (∏ k : Fin n, (FreeCommRing.of (i,k) - FreeCommRing.of (j,k)))

private noncomputable def cliqueFormula (n m : ℕ) : Language.ring.Formula (Fin m × Fin n) :=
  Formula.iInf fun q : {q : Fin m × Fin m // q.1 ≠ q.2} ↦
    let t := differenceTerm n m q.1.1 q.1.2
    t.equal 1 ⊔ t.equal (-1)

noncomputable def cliqueSentence (n m : ℕ) : Language.ring.Sentence :=
  Formula.iExs (Fin m × Fin n) ((cliqueFormula n m).relabel Sum.inr)

private theorem realize_differenceTerm (K : Type*) [Field K] [CompatibleRing K]
    (n m : ℕ) (i j : Fin m) (v : Fin m × Fin n → K) :
    (differenceTerm n m i j).realize v = ∏ k, (v (i,k) - v (j,k)) := by
  simp [differenceTerm, map_prod]

theorem realize_cliqueSentence (K : Type*) [Field K] [CompatibleRing K] (n m : ℕ) :
    (K ⊨ cliqueSentence n m) ↔ Fits K n m := by
  classical
  simp only [cliqueSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel,
    Sum.elim_comp_inr, cliqueFormula, Formula.realize_iInf, Formula.realize_sup,
    Formula.realize_equal, realize_differenceTerm, realize_one, realize_neg]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨fun i k ↦ v (i,k), fun i j hij ↦ hv ⟨(i,j), hij⟩⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun q ↦ x q.1 q.2, fun q ↦ hx q.1.1 q.1.2 q.2⟩

end UnitDiffTransfer

open FirstOrder Language Field Ring

namespace UnitDiffTransfer

/-- A ring sentence true in the field of algebraic numbers holds in all algebraically closed
fields of characteristic zero and sufficiently large positive characteristic. -/
private theorem eventually_models (φ : Language.ring.Sentence)
    (h : letI := compatibleRingOfRing (AlgebraicClosure ℚ); (AlgebraicClosure ℚ) ⊨ φ) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [IsAlgClosed K] [CompatibleRing K],
      ringChar K = 0 ∨ B < ringChar K → K ⊨ φ := by
  classical
  letI := compatibleRingOfRing (AlgebraicClosure ℚ)
  have h0 := (ACF_isComplete (Or.inr rfl)).realize_sentence_iff φ (AlgebraicClosure ℚ) |>.mp h
  have hf := finite_ACF_prime_not_realize_of_ACF_zero_realize φ h0
  obtain ⟨B,hB⟩ := (hf.image (fun p : Nat.Primes => (p : ℕ))).bddAbove
  refine ⟨B,?_⟩
  intro K _ _ _ hchar
  have hp := CharP.char_is_prime_or_zero K (ringChar K)
  apply ((ACF_isComplete hp).realize_sentence_iff φ K).mpr
  rcases hchar with hz | hlarge
  · simpa only [hz] using h0
  · rcases hp with hprime | hz
    · by_contra hbad
      exact (Nat.not_le_of_gt hlarge) (hB ⟨⟨_,hprime⟩,hbad,rfl⟩)
    · omega

/-- For each pair of sizes the entire feasibility question stabilizes in both
directions. The exceptional characteristics may depend on both parameters. -/
theorem stabilizes (n m : ℕ) : ∃ B : ℕ, ∀ (K : Type) [Field K] [IsAlgClosed K],
    ringChar K = 0 ∨ B < ringChar K → (Fits K n m ↔ Fits (AlgebraicClosure ℚ) n m) := by
  classical
  letI := compatibleRingOfRing (AlgebraicClosure ℚ)
  by_cases h : Fits (AlgebraicClosure ℚ) n m
  · obtain ⟨B,hB⟩ := eventually_models (cliqueSentence n m) ((realize_cliqueSentence (AlgebraicClosure ℚ) n m).mpr h)
    refine ⟨B,?_⟩
    intro K _ _ hc
    letI := compatibleRingOfRing K
    exact iff_of_true ((realize_cliqueSentence K n m).mp (hB K hc)) h
  · obtain ⟨B,hB⟩ := eventually_models (cliqueSentence n m).not
      ((Sentence.realize_not (AlgebraicClosure ℚ)).mpr (fun hf => h ((realize_cliqueSentence (AlgebraicClosure ℚ) n m).mp hf)))
    refine ⟨B,?_⟩
    intro K _ _ hc
    letI := compatibleRingOfRing K
    exact iff_of_false (fun hf => (Sentence.realize_not K).mp (hB K hc)
      ((realize_cliqueSentence K n m).mpr hf)) h

end UnitDiffTransfer

-- Apply Mathlib’s completeness and characteristic-transfer theorems for ACF.
theorem OMA.solution : OMA.R_mo_496608_R2.H2 := UnitDiffTransfer.stabilizes
