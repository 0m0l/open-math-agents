import OMAStatements.S_mo_242129
import Mathlib

-- Credit: @Oceanswave
open Filter MeasureTheory OMA.S_mo_242129
open scoped BigOperators ENNReal Topology
open scoped Classical
namespace OMA.R_mo_242129_R1

private lemma edgeProduct {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → ℝ) :
    (∏ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ G.Adj ij.1 ij.2),
      a ij.1 * a ij.2) = ∏ v, a v ^ Nat.card (G.neighborSet v) := by
  classical
  let E := Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ G.Adj ij.1 ij.2)
  let upper := fun v => (G.neighborFinset v).filter (v < ·)
  let lower := fun v => (G.neighborFinset v).filter (· < v)
  have h₁ (p : Fin n × Fin n) : p ∈ E ↔ p.1 ∈ Finset.univ ∧ p.2 ∈ upper p.1 := by
    simp [E, upper, and_comm]
  have h₂ (p : Fin n × Fin n) : p ∈ E ↔ p.2 ∈ Finset.univ ∧ p.1 ∈ lower p.2 := by
    simp [E, lower, G.adj_comm p.2 p.1, and_comm]
  change (∏ ij ∈ E, a ij.1 * a ij.2) = _
  rw [Finset.prod_mul_distrib, Finset.prod_finset_product E _ upper h₁,
    Finset.prod_finset_product_right E _ lower h₂, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  simp only [Finset.prod_const, ← pow_add]
  congr 1
  have dis : Disjoint (upper v) (lower v) := by
    simp only [Finset.disjoint_left, upper, lower, Finset.mem_filter]
    exact fun j h k => (lt_asymm h.2 k.2)
  have covers : upper v ∪ lower v = G.neighborFinset v := by
    ext j
    simp only [upper, lower, Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h
      rcases lt_or_gt_of_ne h.ne with lt|gt
      · exact Or.inl ⟨h,lt⟩
      · exact Or.inr ⟨h,gt⟩
  rw [← Finset.card_union_of_disjoint dis, covers, G.card_neighborFinset_eq_degree,
    Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

private lemma rankOne {n : ℕ} (G : SimpleGraph (Fin n)) (f : ℝ → ℝ) :
    density G (fun z => f z.1 * f z.2) =
      ∏ v, ∫ x, f x ^ Nat.card (G.neighborSet v) ∂unitLaw := by
  classical
  unfold density sampleLaw
  have factor (x : Fin n → ℝ) := edgeProduct G (fun i => f (x i))
  simp_rw [factor]
  letI : IsFiniteMeasure unitLaw := by unfold unitLaw; infer_instance
  exact integral_fintype_prod_eq_prod (fun v x => f x ^ Nat.card (G.neighborSet v))

private lemma uniformMoment (k : ℕ) : ∫ x, x ^ k ∂unitLaw = 1 / ((k : ℝ) + 1) := by
  unfold unitLaw
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_pow]
  simp

/-- Edge-scale limit for the bipartite graphs with and without their matching. -/
def H1 : Prop := ∀ W : Kernel, IsGraphon W → ∀ omitMatching : Bool,
    Tendsto (fun n : ℕ => (bipartiteDensity omitMatching W n) ^ (1 / (n : ℝ)^2))
      atTop (𝓝 (essSup W (unitLaw.prod unitLaw)))

/-- The clique free energy for graphons bounded away from zero. -/
def H2 : Prop := ∀ W : Kernel, IsGraphon W →
    (∃ δ : ℝ, 0 < δ ∧ ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z) →
    Tendsto (fun n : ℕ => Real.log (density (⊤ : SimpleGraph (Fin n)) W) / (n.choose 2 : ℝ))
      atTop (𝓝 (cliqueEnergy W))

theorem main : H1 → H2 → type_of% @OMA.S_mo_242129.main := by
  intro bipartite clique
  refine ⟨fun W h => ⟨bipartite W h,clique W h⟩, fun _ G f _ _ => rankOne G f, ?_⟩
  intro n G
  simp only [rankOne G (fun x => x), uniformMoment]
end OMA.R_mo_242129_R1
