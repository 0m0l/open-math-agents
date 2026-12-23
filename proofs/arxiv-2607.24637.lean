import OMAStatements.S_arxiv_2607_24637
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_2607_24637

private lemma collectFiber {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y) (g : X → Y → ℝ) :
    (∑ y, ∑ x ∈ Finset.univ.filter (fun x => f x = y), g x y) = ∑ x, g x (f x) := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_24637.main := by
  intro X Y _ _ _ _ P Q f π _ _ _ hl hπ
  dsimp only
  let μ := fun y => ∑ x ∈ Finset.univ.filter (fun x => f x = y), π x
  have hs : Stationary Q μ := by
    refine ⟨fun y => Finset.sum_nonneg (fun x _ => hπ.1 x), ?_, ?_⟩
    · exact (collectFiber f (fun x _ => π x)).trans hπ.2.1
    · funext y
      change (∑ b, (∑ x ∈ Finset.univ.filter (fun x => f x = b), π x) * Q b y) = μ y
      simp_rw [Finset.sum_mul]
      rw [collectFiber f (fun x b => π x * Q b y)]
      simp_rw [← hl, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      exact congrFun hπ.2.2 z
  refine ⟨hs, ?_, fun ν _ h => h μ hs⟩
  intro hu y
  simp [hu, div_eq_mul_inv]
