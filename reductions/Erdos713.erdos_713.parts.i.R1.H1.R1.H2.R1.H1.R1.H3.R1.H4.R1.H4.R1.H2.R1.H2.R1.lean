import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1

/-!
The mixed-triple supersaturation argument has two parts. Above the critical
degree scale, a capped incidence graph has a linear-sized symmetric relation
of strong pairs. Within each strong neighborhood, every sufficiently large
subset has a positive density of accepted pairs in the root's link. A finite
hypergraph embedding theorem for these links then supplies the mixed triples.
-/

open SimpleGraph Finset Filter
open scoped Classical Topology

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-- Extraction of strong pairs and positive link densities in the actual host. -/
def H1 : Prop := ∀ (s : ℕ) (η Λ : ℝ), 0<η → 0<Λ → ∃ σ δ : ℝ, 0<σ ∧ 0<δ ∧
    ∀ τ : ℝ, 0<τ → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card = 3} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)).Free G → (∀ v, (G.degree v : ℝ) ≤ Λ*(n : ℝ)^(2/3 : ℝ)) →
    (1+η)*(n : ℝ)^(5/3 : ℝ) < 2*(G.edgeFinset.card : ℝ) →
    let E := (univ.powersetCard 3).filter (fun T : Finset (Fin n) =>
      3 ≤ (univ.filter (fun w => ∀ u ∈ T, G.Adj u w)).card)
    ∃ (A : Finset (Fin n)) (R : SimpleGraph (Fin n)), (σ*(n:ℝ) ≤ A.card) ∧ ∀ x ∈ A,
      let W := A ∩ R.neighborFinset x
      σ*(n:ℝ) ≤ W.card ∧ ∀ Z ⊆ W, τ*(n:ℝ) ≤ Z.card →
        δ*(Z.card:ℝ)^2 ≤ (((Z.powersetCard 2).filter (fun e => insert x e ∈ E)).card:ℝ)

/-- Supersaturation of a complete mixed base under dense links on a
symmetric system of partner sets. The density thresholds are fixed before
the smallest relative subset size is chosen. -/
def H2 : Prop := ∀ (s : ℕ) (b : Fin s → Bool) (σ δ : ℝ), 0<σ → 0<δ →
    ∃ τ : ℝ, 0<τ ∧ ∃ k N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ (E : Finset (Finset (Fin n))),
    E ⊆ univ.powersetCard 3 → ∀ (A : Finset (Fin n)) (R : SimpleGraph (Fin n)),
    ((σ*(n:ℝ) ≤ A.card) ∧ ∀ x ∈ A,
      let W := A ∩ R.neighborFinset x
      σ*(n:ℝ) ≤ W.card ∧ ∀ Z ⊆ W, τ*(n:ℝ) ≤ Z.card →
        δ*(Z.card:ℝ)^2 ≤ (((Z.powersetCard 2).filter (fun e => insert x e ∈ E)).card:ℝ)) →
    ∃ U : Finset (Fin s → Fin n), n^s ≤ k*U.card ∧ ∀ f ∈ U, Function.Injective f ∧
      ∀ e : Finset (Fin s), (e.card=3 ∧ (∃ i ∈ e, b i=true) ∧ ∃ i ∈ e, b i=false) → e.image f ∈ E

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro extract count s b η Λ he hc
  obtain ⟨σ,δ,hs,hd,hosts⟩ := extract s η Λ he hc
  obtain ⟨τ,ht,k,N,force⟩ := count s b σ δ hs hd
  refine ⟨k,?_⟩
  filter_upwards [hosts τ ht,eventually_ge_atTop N] with n setup hn
  intro G free cap dense
  let E := (univ.powersetCard 3).filter (fun T : Finset (Fin n) =>
      3 ≤ (univ.filter (fun w => ∀ u ∈ T, G.Adj u w)).card)
  obtain ⟨A,R,geometry⟩ := setup G free cap dense
  have uniform : (σ*(n:ℝ) ≤ A.card) ∧ ∀ x ∈ A,
      let W := A ∩ R.neighborFinset x
      σ*(n:ℝ) ≤ W.card ∧ ∀ Z ⊆ W, τ*(n:ℝ) ≤ Z.card →
        δ*(Z.card:ℝ)^2 ≤ (((Z.powersetCard 2).filter (fun e => insert x e ∈ E)).card:ℝ) := geometry
  obtain ⟨U,size,good⟩ := force n hn E (filter_subset ..) A R uniform
  refine ⟨U,size,?_⟩
  intro f hf
  obtain ⟨inj,all⟩ := good f hf
  refine ⟨inj,?_⟩
  intro e he
  have h := (mem_filter.mp (all e he)).2
  change 3 ≤ (univ.filter (fun w => ∀ u ∈ e.image f, G.Adj u w)).card at h
  simpa only [forall_mem_image] using h

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
