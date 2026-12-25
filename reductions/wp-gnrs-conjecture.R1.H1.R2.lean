import OMAReductions.R_wp_gnrs_conjecture_R1

/-!
A row is either a demand on an ordered pair or a price on an oriented edge.
A pure strategy is one cut of weight B, fixed in scale before the demands and
prices are chosen. Mixing the cuts makes all lower and upper bounds hold at
once. Given a feasible cut packing one may take B to be its total weight and
sample a cut proportionally to its weight (the zero packing uses B = 0).
-/

namespace OMA.R_wp_gnrs_conjecture_R1_H1_R2

open OMA.S_wp_gnrs_conjecture
open scoped Classical

/-- Find one cut passing each weighted demand and edge-price test. -/
def H1 : Prop :=
  ∀ t : ℕ, ∃ c : ℝ, 1 ≤ c ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G → G.Connected →
    ∀ z : Sym2 (Fin n) → ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (d : Fin n × Fin n → ℝ) (p : {e : Fin n × Fin n // G.Adj e.1 e.2} → ℝ),
        (∀ e, 0 ≤ d e) → (∀ e, 0 ≤ p e) → ∃ s : Fin n → Bool,
          0 ≤ (∑ e, d e * ((if s e.1 = s e.2 then 0 else B) -
                  weightedDist G (fun j => (z j : ℝ)) e.1 e.2)) +
              ∑ e, p e * (c * z s(e.val.1, e.val.2) -
                  (if s e.val.1 = s e.val.2 then 0 else B))

/-- Finite minimax, in its feasibility form. -/
def H2 : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (M : I → J → ℝ),
    (∀ d : I → ℝ, (∀ i, 0 ≤ d i) → ∃ j, 0 ≤ ∑ i, d i * M i j) →
    ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      ∀ i, 0 ≤ ∑ j, w j * M i j

theorem main : H1 → H2 → OMA.R_wp_gnrs_conjecture_R1.H1 := by
  classical
  intro oneCut minimax t
  obtain ⟨c, hc, test⟩ := oneCut t
  refine ⟨c, hc, ?_⟩
  intro n G hminor hconn z
  obtain ⟨B, hB, oracle⟩ := test n G hminor hconn z
  let P := Fin n × Fin n
  let E := {e : Fin n × Fin n // G.Adj e.1 e.2}
  let C := Fin n → Bool
  let sep (s : C) (e : P) : ℝ := if s e.1 = s e.2 then 0 else B
  let dist (e : P) := weightedDist G (fun j => (z j : ℝ)) e.1 e.2
  let cap (e : E) := c * z s(e.val.1, e.val.2)
  let M : P ⊕ E → C → ℝ := Sum.elim
    (fun e s => sep s e - dist e) (fun e s => cap e - sep s e.val)
  obtain ⟨w, hw, hsum, hrow⟩ := minimax (P ⊕ E) C M (by
    intro d hd
    obtain ⟨s, hs⟩ := oracle (fun e => d (.inl e)) (fun e => d (.inr e))
      (fun e => hd (.inl e)) (fun e => hd (.inr e))
    exact ⟨s, by simpa [Fintype.sum_sum_type, M, sep, dist, cap, P, E] using hs⟩)
  let index : C ↪ ℕ := (Fintype.equivFin C).toEmbedding.trans Fin.valEmbedding
  let cut := Function.extend index id (fun _ _ => false)
  let a := Function.extend index (fun s => w s * B) (fun _ => 0)
  refine ⟨Finset.univ.map index, cut, a, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hk
    simpa [a, index.injective.extend_apply] using mul_nonneg (hw s) hB
  · intro u v
    have h := hrow (Sum.inl (u,v))
    change 0 ≤ ∑ s, w s * (sep s (u,v) - dist (u,v)) at h
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul,
      sub_nonneg] at h
    simpa [cut, a, Finset.sum_map, index.injective.extend_apply, sep, dist,
      mul_ite] using h
  · intro u v huv
    have h := hrow (Sum.inr (⟨(u,v), huv⟩ : E))
    change 0 ≤ ∑ s, w s * (cap ⟨(u,v),huv⟩ - sep s (u,v)) at h
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul,
      sub_nonneg] at h
    simpa [cut, a, Finset.sum_map, index.injective.extend_apply, sep, cap,
      mul_ite] using h

end OMA.R_wp_gnrs_conjecture_R1_H1_R2
