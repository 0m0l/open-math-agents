import OMAStatements.S_arxiv_2509_02841
import Mathlib

namespace OMA.R_arxiv_2509_02841_R1
open OMA.S_arxiv_2509_02841
open Finset MvPolynomial

/-- Integer counting certificates for the census range and all posets of height at most two.
The matrix counts zero-one arrays with prescribed row sums and column sums. -/
def H1 : Prop := ∀ (V : Type) [PartialOrder V] [Fintype V], IsThreePlusOneFree V →
    (Fintype.card V ≤ 10 ∨ ¬ ∃ x y z : V, x < y ∧ y < z) →
    let n := Fintype.card V
    let table := fun μ : n.Partition => Nat.card {T : Cells μ ≃ V // IsStrong T}
    let entry := fun (μ : n.Partition) (d : Fin n →₀ ℕ) =>
      let l := μ.parts.sort (· ≥ ·)
      Nat.card {f : (i : Fin l.length) → {s : Finset (Fin n) // s.card = l[i.val]} //
        (∑ i, ∑ a ∈ (f i).val, Finsupp.single a 1) = d}
    ∃ slack : n.Partition → ℕ, ∀ d : Fin n →₀ ℕ,
      (Nat.card {c : V → Fin n //
        (∀ x y, Incomparable x y → c x ≠ c y) ∧
          (∑ x, Finsupp.single (c x) 1) = d} : ℤ) =
        ∑ μ, ((table μ : ℤ) + (slack μ : ℤ)) * (entry μ d : ℤ)

/-- For higher orders containing a three-chain, the same finite coefficient system must
have a solution with nonnegative integer excess over the strong-tableau counts. -/
def H2 : Prop := ∀ (V : Type) [PartialOrder V] [Fintype V], IsThreePlusOneFree V →
    (10 < Fintype.card V ∧ ∃ x y z : V, x < y ∧ y < z) →
    let n := Fintype.card V
    let table := fun μ : n.Partition => Nat.card {T : Cells μ ≃ V // IsStrong T}
    let entry := fun (μ : n.Partition) (d : Fin n →₀ ℕ) =>
      let l := μ.parts.sort (· ≥ ·)
      Nat.card {f : (i : Fin l.length) → {s : Finset (Fin n) // s.card = l[i.val]} //
        (∑ i, ∑ a ∈ (f i).val, Finsupp.single a 1) = d}
    ∃ slack : n.Partition → ℕ, ∀ d : Fin n →₀ ℕ,
      (Nat.card {c : V → Fin n //
        (∀ x y, Incomparable x y → c x ≠ c y) ∧
          (∑ x, Finsupp.single (c x) 1) = d} : ℤ) =
        ∑ μ, ((table μ : ℤ) + (slack μ : ℤ)) * (entry μ d : ℤ)

/-- A proper coloring with a prescribed vector of color multiplicities contributes one. -/
theorem coloringEntry (V : Type) [PartialOrder V] [Fintype V]
    (d : Fin (Fintype.card V) →₀ ℕ) :
    coeff d (chromaticPolynomial V) =
      (Nat.card {c : V → Fin (Fintype.card V) //
        (∀ x y, Incomparable x y → c x ≠ c y) ∧
        (∑ x, Finsupp.single (c x) 1) = d} : ℤ) := by
  classical
  have term (c : V → Fin (Fintype.card V)) :
      (∏ x, X (c x) : MvPolynomial _ ℤ) =
        monomial (∑ x, Finsupp.single (c x) 1) 1 := by
    simpa only [← X_pow_eq_monomial, pow_one] using
      (monomial_sum_one (R := ℤ) (univ : Finset V) (fun x => Finsupp.single (c x) 1)).symm
  rw [chromaticPolynomial, coeff_sum, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : ∀ x y, Incomparable x y → c x ≠ c y
  · rw [if_pos h, term, coeff_monomial]
    split_ifs <;> simp_all
  · rw [if_neg h, if_neg (fun hh => h hh.1), coeff_zero]

theorem countFiber {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) (d : β) :
    (∑ a, if f a = d then (1 : ℤ) else 0) = (Nat.card {a // f a = d} : ℤ) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rfl

set_option maxHeartbeats 800000 in
/-- A product of elementary functions chooses one squarefree set for each indexed row. -/
theorem elementaryEntry {n : ℕ} (μ : n.Partition) (d : Fin n →₀ ℕ) :
    coeff d (esymmPart (Fin n) ℤ μ) =
      (let l := μ.parts.sort (· ≥ ·)
       Nat.card {f : (i : Fin l.length) → {s : Finset (Fin n) // s.card = l[i.val]} //
         (∑ i, ∑ a ∈ (f i).val, Finsupp.single a 1) = d} : ℤ) := by
  classical
  let l := μ.parts.sort (· ≥ ·)
  let rows := fun i : Fin l.length => {s : Finset (Fin n) // s.card = l[i.val]}
  have expansion : esymmPart (Fin n) ℤ μ =
      ∑ f : (i : Fin l.length) → rows i,
        monomial (∑ i, ∑ a ∈ (f i).val, Finsupp.single a 1) 1 := by
    calc
      esymmPart (Fin n) ℤ μ = ∏ i : Fin l.length, esymm (Fin n) ℤ l[i.val] := by
        rw [Fin.prod_univ_fun_getElem, esymmPart]
        have hh : (l : Multiset ℕ) = μ.parts := by simp [l]
        rw [← hh]
        rfl
      _ = ∑ f : (i : Fin l.length) → rows i, ∏ i, ∏ a ∈ (f i).val, X a := by
        simp_rw [esymm_eq_sum_subtype]
        exact Fintype.prod_sum _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro f _
        rw [monomial_sum_one]
        apply Finset.prod_congr rfl
        intro i _
        rw [monomial_sum_one]
        rfl
  change coeff d _ =
    (Nat.card {f : (i : Fin l.length) → rows i //
      (∑ i, ∑ a ∈ (f i).val, Finsupp.single a 1) = d} : ℤ)
  rw [expansion, coeff_sum]
  simp only [coeff_monomial]
  exact countFiber _ _

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_02841.main := by
  classical
  intro low high V _ _ hp
  have data : let n := Fintype.card V
    let table := fun μ : n.Partition => Nat.card {T : Cells μ ≃ V // IsStrong T}
    let entry := fun (μ : n.Partition) (d : Fin n →₀ ℕ) =>
      let l := μ.parts.sort (· ≥ ·)
      Nat.card {f : (i : Fin l.length) → {s : Finset (Fin n) // s.card = l[i.val]} //
        (∑ i, ∑ a ∈ (f i).val, Finsupp.single a 1) = d}
    ∃ slack : n.Partition → ℕ, ∀ d : Fin n →₀ ℕ,
      (Nat.card {c : V → Fin n //
        (∀ x y, Incomparable x y → c x ≠ c y) ∧
          (∑ x, Finsupp.single (c x) 1) = d} : ℤ) =
        ∑ μ, ((table μ : ℤ) + (slack μ : ℤ)) * (entry μ d : ℤ) := by
    by_cases known : Fintype.card V ≤ 10 ∨ ¬ ∃ x y z : V, x < y ∧ y < z
    · exact low V hp known
    · push Not at known
      exact high V hp known
  obtain ⟨slack, entries⟩ := data
  let c := fun μ : (Fintype.card V).Partition =>
    (Nat.card {T : Cells μ ≃ V // IsStrong T} : ℤ) + (slack μ : ℤ)
  refine ⟨c, ?_, ?_⟩
  · apply MvPolynomial.ext
    intro d
    rw [coloringEntry, coeff_sum]
    simp only [coeff_C_mul, elementaryEntry, c]
    exact entries d
  · intro μ
    dsimp [c]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)

end OMA.R_arxiv_2509_02841_R1
