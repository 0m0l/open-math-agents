import OMAReductions.R_arxiv_1812_05930_R1

-- Reduction arxiv-1812.05930.R1.H3.R1 of arxiv-1812.05930.R1.H3
-- Credit: @GearoidDC with Codex. Registration and R1 by @ryansolves.
-- Private-edge method after @chillout222. Structural approach of
-- Chung, Gyárfás, Tuza and Trotter.
/- Split the counter construction from the one-edge packing inequality.
   The first step constructs a single polynomial-time output function and
   certifies it by a feasible LP vector for each nonempty comparator.
   Its bound on that vector is conditional on a local inequality.
   Here A freezes the star loads, J is a private region with no induced
   pair, and T indexes nonnegative rows of a vertex-capacitated packing.
   The second step discharges that inequality by analysing private regions.
   It works for every certified function, preserving its actual output. -/

namespace OMA.R_arxiv_1812_05930_R1_H3_R1
open OMA.S_arxiv_1812_05930 Finset
open scoped Classical

def H1 : Prop :=
  let cert := fun (f : List Bool → List Bool) (n : ℕ) (G : SimpleGraph (Fin n)) =>
    ∃ M, inducedMatching G M ∧ f (graphBits G) = matchingBits M ∧
    ∀ N, inducedMatching G N → N.Nonempty →
    ∃ x, feasible G x ∧ (N.card : ℝ) ≤ (∑ e ∈ edges G, x e)+1 ∧
      ((∀ A J : Finset (Fin n), J ⊆ A →
        let E := fun B : Finset (Fin n) => (edges G).filter fun e => e.toFinset ⊆ B
        let L := fun i : Fin n => ∑ e ∈ E A with i ∈ e, x e
        (∀ a ∈ J, ∀ b ∈ J, G.Adj a b → L a ≤ 0.50075 ∨ L b ≤ 0.50075) →
        (∀ P, P ⊆ E J → inducedMatching G P → P.card ≤ 1) → (E J).Nonempty →
        ∀ {R : Type} (T : Finset R) (i j : R → Fin n) (u v z d : R → ℝ),
        (∀ t ∈ T, s(i t,j t) ∈ E J ∧ L (j t) ≤ L (i t) ∧
          0 ≤ z t ∧ 0 ≤ d t ∧ z t ≤ u t ∧ z t + d t ≤ v t ∧
          (L (i t)+L (j t) ≤ 1.003 → d t = 0 ∧
            2.5*z t ≤ u t+v t+2.5*max 0 (L (i t)+L (j t)-1)*z t)) →
        (∀ a, (∑ t ∈ T, ((if a = i t then u t else 0)+(if a = j t then v t else 0))) ≤ 1) →
        ∃ e ∈ E J,
          let V := fun a => ∑ b ∈ e.toFinset, if G.Adj a b then (1:ℝ) else 0
          2*(∑ t ∈ T, z t) ≤ (∑ t ∈ T, (V (i t)*u t+V (j t)*(v t-d t)))+445656) →
      (∑ e ∈ edges G, x e)+1 ≤ (5/8 * (degreeBound G : ℝ)+300000)*M.card)
  ∃ f, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧ ∀ n G, cert f n G

def H2 : Prop :=
  let cert := fun (f : List Bool → List Bool) (n : ℕ) (G : SimpleGraph (Fin n)) =>
    ∃ M, inducedMatching G M ∧ f (graphBits G) = matchingBits M ∧
    ∀ N, inducedMatching G N → N.Nonempty →
    ∃ x, feasible G x ∧ (N.card : ℝ) ≤ (∑ e ∈ edges G, x e)+1 ∧
      ((∀ A J : Finset (Fin n), J ⊆ A →
        let E := fun B : Finset (Fin n) => (edges G).filter fun e => e.toFinset ⊆ B
        let L := fun i : Fin n => ∑ e ∈ E A with i ∈ e, x e
        (∀ a ∈ J, ∀ b ∈ J, G.Adj a b → L a ≤ 0.50075 ∨ L b ≤ 0.50075) →
        (∀ P, P ⊆ E J → inducedMatching G P → P.card ≤ 1) → (E J).Nonempty →
        ∀ {R : Type} (T : Finset R) (i j : R → Fin n) (u v z d : R → ℝ),
        (∀ t ∈ T, s(i t,j t) ∈ E J ∧ L (j t) ≤ L (i t) ∧
          0 ≤ z t ∧ 0 ≤ d t ∧ z t ≤ u t ∧ z t + d t ≤ v t ∧
          (L (i t)+L (j t) ≤ 1.003 → d t = 0 ∧
            2.5*z t ≤ u t+v t+2.5*max 0 (L (i t)+L (j t)-1)*z t)) →
        (∀ a, (∑ t ∈ T, ((if a = i t then u t else 0)+(if a = j t then v t else 0))) ≤ 1) →
        ∃ e ∈ E J,
          let V := fun a => ∑ b ∈ e.toFinset, if G.Adj a b then (1:ℝ) else 0
          2*(∑ t ∈ T, z t) ≤ (∑ t ∈ T, (V (i t)*u t+V (j t)*(v t-d t)))+445656) →
      (∑ e ∈ edges G, x e)+1 ≤ (5/8 * (degreeBound G : ℝ)+300000)*M.card)
  ∀ f n G, cert f n G →
    ∃ M, inducedMatching G M ∧ f (graphBits G) = matchingBits M ∧
      ∀ N, inducedMatching G N → (N.card : ℝ) ≤ (5/8 * (degreeBound G : ℝ)+300000)*M.card

theorem main : H1 → H2 → OMA.R_arxiv_1812_05930_R1.H3 := by
  rintro ⟨f, cost, cert⟩ transfer
  exact ⟨300000, f, by norm_num, cost, fun n G => transfer f n G (cert n G)⟩

end OMA.R_arxiv_1812_05930_R1_H3_R1
