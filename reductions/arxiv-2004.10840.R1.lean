-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2004_10840

/-!
# Cardinality Reduction for the Hein-Spinas Conjecture (arXiv:2004.10840)

Reduction of `OMA.S_arxiv_2004_10840.main` (additivity of the splitting-tree ideal:
`add(I_SP) ≤ 𝔟`).

We first prove unconditionally (`not_countable_of_unbounded`) that every eventually unbounded
family `U : Set (ℕ → ℕ)` is uncountable, via an explicit diagonal bounding function
`g n = ∑ i ∈ Finset.range (n + 1), seq i n`.

We then split uncountable eventually unbounded families `U` according to whether the Cantor space
`ℕ → Bool` embeds into `U`:
* `H1`: eventually unbounded families `U` admitting an injection `(ℕ → Bool) ↪ U` (the continuum
  regime, establishing `add(I_SP) ≤ cov(I_SP) ≤ 𝔠` and resolving the full conjecture under CH).
* `H2`: uncountable eventually unbounded families `U` admitting no injection `(ℕ → Bool) ↪ U`
  (the strictly sub-continuum uncountable regime, capturing the open ZFC core).
-/

namespace OMA.R_arxiv_2004_10840_R1

open Filter
open OMA.S_arxiv_2004_10840 (IsSPMeager)

/-- Every eventually unbounded family `U : Set (ℕ → ℕ)` is uncountable. -/
private lemma not_countable_of_unbounded (U : Set (ℕ → ℕ))
    (hU : ¬ ∃ g : ℕ → ℕ, ∀ f ∈ U, ∀ᶠ n in atTop, f n ≤ g n) :
    ¬ U.Countable := by
  intro hcount
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact hU ⟨fun _ => 0, fun _ hf => False.elim hf⟩
  · obtain ⟨seq, hseq⟩ := hcount.exists_eq_range hne
    refine hU ⟨fun n => ∑ i ∈ Finset.range (n + 1), seq i n, ?_⟩
    intro f hf
    rw [hseq] at hf
    obtain ⟨k, rfl⟩ := hf
    refine eventually_atTop.mpr ⟨k, fun n hn => ?_⟩
    dsimp only
    exact Finset.single_le_sum (f := fun i => seq i n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

/-- Continuum-sized regime: every eventually unbounded family `U : Set (ℕ → ℕ)` admitting an
injection `(ℕ → Bool) ↪ U` indexes a family of splitting-tree meager sets whose union is not
splitting-tree meager. -/
def H1 : Prop :=
  ∀ U : Set (ℕ → ℕ),
    (¬ ∃ g : ℕ → ℕ, ∀ f ∈ U, ∀ᶠ n in atTop, f n ≤ g n) →
    Nonempty ((ℕ → Bool) ↪ U) →
    ∃ A : U → Set (ℕ → Bool), (∀ f, IsSPMeager (A f)) ∧
      ¬ IsSPMeager (⋃ f, A f)

/-- Strictly sub-continuum uncountable regime: every uncountable eventually unbounded family
`U : Set (ℕ → ℕ)` with no injection `(ℕ → Bool) ↪ U` indexes a family of splitting-tree meager
sets whose union is not splitting-tree meager. -/
def H2 : Prop :=
  ∀ U : Set (ℕ → ℕ),
    (¬ ∃ g : ℕ → ℕ, ∀ f ∈ U, ∀ᶠ n in atTop, f n ≤ g n) →
    (¬ U.Countable ∧ IsEmpty ((ℕ → Bool) ↪ U)) →
    ∃ A : U → Set (ℕ → Bool), (∀ f, IsSPMeager (A f)) ∧
      ¬ IsSPMeager (⋃ f, A f)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2004_10840.main := by
  intro h1 h2 U hU
  have hunc : ¬ U.Countable := not_countable_of_unbounded U hU
  by_cases he : Nonempty ((ℕ → Bool) ↪ U)
  · exact h1 U hU he
  · exact h2 U hU ⟨hunc, not_nonempty_iff.mp he⟩

end OMA.R_arxiv_2004_10840_R1
