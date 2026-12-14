import OMAStatements.S_arxiv_2607_24637
import Mathlib

namespace OMA.S_arxiv_2607_24637

open scoped BigOperators

private theorem main_proof : ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (P : Matrix X X ℝ) (Q : Matrix Y Y ℝ) (f : X → Y) (π : X → ℝ),
    P ∈ Matrix.rowStochastic ℝ X → Q ∈ Matrix.rowStochastic ℝ Y →
    Function.Surjective f →
    (∀ x y, (∑ z ∈ Finset.univ.filter (fun z => f z = y), P x z) = Q (f x) y) →
    Stationary P π →
    let μ : Y → ℝ := fun y => ∑ x ∈ Finset.univ.filter (fun x => f x = y), π x
    Stationary Q μ ∧
      ((∀ x, π x = (Fintype.card X : ℝ)⁻¹) →
        ∀ y, μ y = ((Finset.univ.filter (fun x => f x = y)).card : ℝ) / Fintype.card X) ∧
      (∀ ν, Stationary Q ν → (∀ ρ, Stationary Q ρ → ρ = ν) → μ = ν) := by
  intro X Y _ _ _ _ P Q f π _ _ _ hlump hstat
  intro μ
  have hμ_stat : Stationary Q μ := by
    refine ⟨?_, ?_, ?_⟩
    · intro y
      exact Finset.sum_nonneg fun x _ => hstat.1 x
    · dsimp only [μ]
      rw [Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (f x))]
      exact hstat.2.1
    · ext y
      simp only [Matrix.vecMul, dotProduct, μ]
      have h1 : ∑ y' : Y, (∑ x ∈ Finset.univ.filter (fun x => f x = y'), π x) * Q y' y =
          ∑ y' : Y, ∑ x ∈ Finset.univ.filter (fun x => f x = y'), π x * Q (f x) y := by
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.1 hx).2]
      rw [h1, Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (f x))]
      have h2 : ∑ x : X, π x * Q (f x) y =
          ∑ x : X, ∑ z ∈ Finset.univ.filter (fun z => f z = y), π x * P x z := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hlump x y, Finset.mul_sum]
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hrow := congrFun hstat.2.2 z
      simpa [Matrix.vecMul, dotProduct] using hrow
  refine ⟨hμ_stat, ?_, ?_⟩
  · intro hunif y
    simp only [μ, hunif, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · intro ν _ huniq
    exact huniq μ hμ_stat

end OMA.S_arxiv_2607_24637

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_24637.main := OMA.S_arxiv_2607_24637.main_proof
