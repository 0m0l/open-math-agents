import OMAReductions.R_arxiv_2108_02185_R1
import Mathlib

namespace OMA.R_arxiv_2108_02185_R1_H3_R1

open Filter Topology Finset OMA.S_arxiv_2108_02185

private def stressed {n : ℕ} (G : Graph n) (d : ℕ) (u v : Fin n) : Prop :=
  ∃ (x : Fin n × Fin d → ℝ) (w : Fin n → Fin n → ℝ),
    AlgebraicIndependent ℚ x ∧ w u v ≠ 0 ∧
    (∀ i j, w i j = w j i) ∧ (∀ i j, ¬ G.Adj i j → w i j = 0) ∧
    ∀ i k, ∑ j, w i j * (x (j,k) - x (i,k)) = 0

private noncomputable def low {n : ℕ} (G : Graph n) (d : ℕ) (u : Fin n) : Prop := by
  classical
  exact #{v | stressed G d u v} = d + 1

private noncomputable def edges {n : ℕ} (G : Graph n) (d : ℕ)
    (U : Finset (Fin n)) : ℝ := by
  classical
  exact ↑((U ×ˢ U).filter fun z =>
    z.1 < z.2 ∧ low G d z.1 ∧ low G d z.2 ∧ stressed G d z.1 z.2).card

private def smallBalls {n : ℕ} (e : Finset (Fin n) → ℝ) (δ D : ℝ) : Prop :=
  ∃ r : ℕ, (n:ℝ) < (1 + δ/D)^r ∧
    ∀ U : Finset (Fin n), U.Nonempty → ∃ B : ℕ → Finset (Fin n),
      (B 0).Nonempty ∧ ∀ i < r, B i ⊆ U ∧
        e U - e (U \ B i) ≤ ((B i).card:ℝ) + D * (((B (i+1)).card:ℝ) - (B i).card)

private noncomputable def mass (n : ℕ) (p : ℝ) (A : Graph n → Prop) : ℝ := by
  classical
  exact ∑ G : Graph n, if A G then graphWeight p G else 0

private abbrev Coord (n d : ℕ) := Fin n × Fin d
private noncomputable def others {n d : ℕ} (x : Coord n d → ℝ) (i : Coord n d) :=
  Algebra.adjoin ℚ (x '' {i}ᶜ)

private def cycleData {n : ℕ} (G : Graph n) (d s : ℕ)
    (f : Fin s × Fin (d-1) → Fin n) : Prop :=
  ∃ (v : Fin s → Fin n) (next : Equiv.Perm (Fin s)),
    3 ≤ s ∧ Function.Injective v ∧
    (∀ i, low G d (v i) ∧ stressed G d (v i) (v (next i)) ∧ next (next i) ≠ i) ∧
    (∀ i, Function.Injective (fun j => f (i,j))) ∧
    (∀ i, ∀ j, f (i,j) ∉ Set.range v ∧ stressed G d (v i) (f (i,j)))

private def manyBalls {n : ℕ} (G : Graph n) (m : ℕ) (δ : ℝ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ m →
    smallBalls (edges G d) δ (m+1) ∨ ∃ (s : ℕ) (f : Fin s × Fin (d-1) → Fin n),
      cycleData G d s f ∧ 4 * (s*d) < 5 * (s + (univ.image f).card)

/-- A nonconstant ratio of affine functions of a coordinate cannot
equal a quotient determined by all the other coordinates. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (x : Coord n d → ℝ) (i : Coord n d), AlgebraicIndependent ℚ x →
    ∀ a b c e p q : others x i, a*e ≠ b*c → q ≠ 0 →
    ((a:ℝ)*x i + b) * q ≠ ((c:ℝ)*x i + e) * p

/-- Count the exterior contacts to find a private neighbor. -/
def H2 : Prop :=
  ∀ (n d s : ℕ) (f : Fin s × Fin (d-1) → Fin n), 2 ≤ d →
    4 * (s*d) < 5 * (s + (univ.image f).card) →
    ∃ z, #{i | f i = z} = 1

/-- Propagate equilibrium stress ratios around a cycle, expanding the
two exceptional minors in one coordinate of the private endpoint. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : Graph n) (d s : ℕ) (f : Fin s × Fin (d-1) → Fin n),
    2 ≤ d → cycleData G d s f → ∀ z, #{i | f i = z} = 1 →
    ∃ (x : Coord n d → ℝ) (j : Fin d), AlgebraicIndependent ℚ x ∧
    ∃ a b c e p q : others x (z,j), a*e ≠ b*c ∧ q ≠ 0 ∧
    ((a:ℝ)*x (z,j) + b) * q = ((c:ℝ)*x (z,j) + e) * p

/-- Small sets span fewer than five quarters as many edges as
vertices. A ball containing a cycle supplies the contact data. -/
def H4 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ m : ℕ, ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n => mass n (min 1 (c / (n:ℝ))) (fun G => manyBalls G m δ)) atTop (𝓝 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2108_02185_R1.H3 := by
  intro ratio count propagate localLaw c hc m δ hd
  have eq (n : ℕ) : (fun G : Graph n => manyBalls G m δ) =
      (fun G => ∀ d : ℕ, 2 ≤ d → d ≤ m → smallBalls (edges G d) δ (m+1)) := by
    funext G
    apply propext
    constructor
    · intro h d h2 hm
      rcases h d h2 hm with good | ⟨s,f,cyc,sparse⟩
      · exact good
      obtain ⟨z,hz⟩ := count n d s f h2 sparse
      obtain ⟨x,j,hx,a,b,k,e,p,q,det,nz,rel⟩ := propagate n G d s f h2 cyc z hz
      exact (ratio n d x (z,j) hx a b k e p q det nz rel).elim
    · exact fun h d h2 hm => Or.inl (h d h2 hm)
  have lim := localLaw c hc m δ hd
  simp_rw [eq] at lim
  exact lim

end OMA.R_arxiv_2108_02185_R1_H3_R1
