import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1
import Mathlib

/-!
# The degree-eight branch at order twenty-three

Jin's three-colourability threshold and the Chen–Jin–Koh result for dense three-colourable graphs
are the two inputs. The latter is used only to map into the eighth Andrásfai graph. On a proper
image, rotate a missing label to zero and descend by identifying the two adjacent pairs at the
block boundaries. On a full image, maximality makes the original graph the complete blow-up.

The rotation-and-collapse argument uses the vertex-deletion observation in Durocher, Gunderson,
Li and Skala, Cycle-maximal triangle-free graphs, Section 2.
Credit: @Nutcasey
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem template_properties :
    ∀ r : Fin 6,
      let m := 3 * r.val + 8
      let k := r.val + 3
      let edge (i j : Fin m) :=
        let gap := (j.val + m - i.val) % m
        k ≤ gap ∧ gap < 2 * k
      (∀ i j, edge i j → edge j i) ∧
      (∀ i, ¬edge i i) ∧
      (∀ i j q, edge i j → edge i q → ¬edge j q) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem omit_and_descend :
    ∀ r : Fin 6,
      let m := 3 * r.val + 8
      let k := r.val + 3
      let lower := 3 * r.val + 5
      ∀ p : Fin m, ∃ descend : Fin m → Fin lower,
        ∀ i j, i ≠ p → j ≠ p →
          (let gap := (j.val + m - i.val) % m
           k ≤ gap ∧ gap < 2 * k) →
          let gap := ((descend j).val + lower - (descend i).val) % lower
          k - 1 ≤ gap ∧ gap < 2 * (k - 1) := by
  intro r m k lower p
  let collapse (x : Fin m) : Fin lower :=
    let a := (x - p).val
    ⟨(a - 1 - (if k ≤ a then 1 else 0) - (if 2 * k ≤ a then 1 else 0)) % lower,
      Nat.mod_lt _ (by dsimp [lower]; omega)⟩
  refine ⟨collapse, ?_⟩
  revert p
  fin_cases r <;> decide +kernel

/-- Maximality fills every pair allowed by the triangle-free template. -/
private theorem reflect_template {W : Finset (Fin 25)} {K : SimpleGraph (Fin 25)}
    (support : ∀ i j, K.Adj i j → i ∈ W ∧ j ∈ W)
    (maximal : ∀ H : SimpleGraph (Fin 25), K ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i ∈ W ∧ j ∈ W) → H = K)
    (r : Fin 6) (f : Fin 25 → Fin (3 * r.val + 8))
    (preserves : ∀ i j, K.Adj i j →
      let gap := ((f j).val + (3 * r.val + 8) - (f i).val) % (3 * r.val + 8)
      r.val + 3 ≤ gap ∧ gap < 2 * (r.val + 3)) :
    ∀ i ∈ W, ∀ j ∈ W, K.Adj i j ↔
      let gap := ((f j).val + (3 * r.val + 8) - (f i).val) % (3 * r.val + 8)
      r.val + 3 ≤ gap ∧ gap < 2 * (r.val + 3) := by
  let m := 3 * r.val + 8
  let k := r.val + 3
  let edge (i j : Fin m) :=
    let gap := (j.val + m - i.val) % m
    k ≤ gap ∧ gap < 2 * k
  obtain ⟨symm, loopless, triangleFree⟩ := template_properties r
  let H : SimpleGraph (Fin 25) := {
    Adj := fun i j => i ∈ W ∧ j ∈ W ∧ edge (f i) (f j)
    symm.symm := fun i j h => ⟨h.2.1, h.1, symm (f i) (f j) h.2.2⟩
    loopless.irrefl := fun i h => loopless (f i) h.2.2 }
  have leH : K ≤ H := fun i j h => ⟨(support i j h).1, (support i j h).2, preserves i j h⟩
  have triangle : H.CliqueFree 3 := by
    intro S clique
    obtain ⟨i, j, q, _, _, _, rfl⟩ := Finset.card_eq_three.mp clique.card_eq
    obtain ⟨ij, iq, jq⟩ := is3Clique_triple_iff.mp clique
    exact triangleFree (f i) (f j) (f q) ij.2.2 iq.2.2 jq.2.2
  have same := maximal H leH triangle (fun _ _ h => ⟨h.1, h.2.1⟩)
  intro i hi j hj
  refine ⟨preserves i j, ?_⟩
  intro edgeIJ
  exact same ▸ (show H.Adj i j from ⟨hi, hj, edgeIJ⟩)

private theorem pentagon_relabel :
    ∀ i j : Fin 5,
      2 ≤ (j.val + 5 - i.val) % 5 → (j.val + 5 - i.val) % 5 < 4 →
      i * 3 + 1 = j * 3 ∨ j * 3 + 1 = i * 3 := by decide +kernel

private theorem from_template {W : Finset (Fin 25)} {K : SimpleGraph (Fin 25)}
    (support : ∀ i j, K.Adj i j → i ∈ W ∧ j ∈ W)
    (maximal : ∀ H : SimpleGraph (Fin 25), K ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i ∈ W ∧ j ∈ W) → H = K)
    (n : ℕ) (bound : n ≤ 6)
    (f : Fin 25 → Fin (3 * n + 5))
    (preserves : ∀ i j, K.Adj i j →
      let gap := ((f j).val + (3 * n + 5) - (f i).val) % (3 * n + 5)
      n + 2 ≤ gap ∧ gap < 2 * (n + 2)) :
    (∃ g : Fin 25 → Fin 5, ∀ i j, K.Adj i j → g i + 1 = g j ∨ g j + 1 = g i) ∨
    ∃ r : Fin 6, let m := 3 * r.val + 8
      let k := r.val + 3
      ∃ g : Fin 25 → Fin m, (∀ a, ∃ u ∈ W, g u = a) ∧
        ∀ i ∈ W, ∀ j ∈ W, K.Adj i j ↔
          let gap := ((g j).val + m - (g i).val) % m
          k ≤ gap ∧ gap < 2 * k := by
  induction n with
  | zero =>
    exact Or.inl ⟨fun i => f i * 3, fun i j h =>
      pentagon_relabel (f i) (f j) (preserves i j h).1 (preserves i j h).2⟩
  | succ n ih =>
    let r : Fin 6 := ⟨n, by omega⟩
    let m := 3 * r.val + 8
    let g : Fin 25 → Fin m := f
    have hg (i j : Fin 25) (h : K.Adj i j) :
        let gap := ((g j).val + m - (g i).val) % m
        r.val + 3 ≤ gap ∧ gap < 2 * (r.val + 3) :=
      preserves i j h
    by_cases hit : ∀ a, ∃ u ∈ W, g u = a
    · exact Or.inr ⟨r, g, hit, reflect_template support maximal r g hg⟩
    · push Not at hit
      obtain ⟨p, missed⟩ := hit
      obtain ⟨descend, hdescend⟩ := omit_and_descend r p
      apply ih (by omega) (fun i => descend (g i))
      intro i j h
      exact hdescend (g i) (g j) (missed i (support i j h).1) (missed j (support i j h).2)
        (hg i j h)

open scoped Classical in
/-- The order-twenty-three instance of Jin's three-colourability result. -/
def H1 : Prop := ∀ K : SimpleGraph (Fin 23), K.CliqueFree 3 →
  (∀ i, 8 ≤ K.degree i) → K.Colorable 3

open scoped Classical in
/-- The Chen–Jin–Koh graph homomorphism bound at this order. -/
def H2 : Prop := ∀ K : SimpleGraph (Fin 23), K.CliqueFree 3 →
  (∀ i, 8 ≤ K.degree i) → K.Colorable 3 →
  ∃ f : Fin 23 → Fin 23, ∀ i j, K.Adj i j →
    let gap := ((f j).val + 23 - (f i).val) % 23
    8 ≤ gap ∧ gap < 16

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1.H2 := by
  classical
  intro colour hom W size K free support maximal degree
  let e : Fin 23 ≃ W := (Fintype.equivFinOfCardEq (by simpa using size : Fintype.card W = 23)).symm
  let incl := e.toEmbedding.trans (Function.Embedding.subtype (fun i : Fin 25 => i ∈ W))
  let J := K.comap incl
  have freeJ : J.CliqueFree 3 := CliqueFree.comap (Embedding.comap incl K).isContained free
  have degreeJ (i : Fin 23) : 8 ≤ J.degree i := by
    have eq : J.degree i = (W.filter (K.Adj (e i))).card := by
      rw [← J.card_neighborFinset_eq_degree, J.neighborFinset_eq_filter, Finset.card_filter]
      calc
        _ = ∑ j : W, if K.Adj (e i) j then (1 : ℕ) else 0 :=
          Equiv.sum_comp e (fun j : W => if K.Adj (e i) j then (1 : ℕ) else 0)
        _ = ∑ j ∈ W, if K.Adj (e i) j then (1 : ℕ) else 0 :=
          Finset.sum_coe_sort W (fun j : Fin 25 => if K.Adj (e i) j then (1 : ℕ) else 0)
        _ = _ := (Finset.card_filter _ _).symm
    rw [eq]
    exact degree _ (e i).property
  obtain ⟨f, hf⟩ := hom J freeJ degreeJ (colour J freeJ degreeJ)
  let g (i : Fin 25) : Fin 23 := if h : i ∈ W then f (e.symm ⟨i, h⟩) else 0
  apply from_template support maximal 6 (by decide) g
  intro i j h
  obtain ⟨hi, hj⟩ := support i j h
  have hJ : J.Adj (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩) := by
    change K.Adj (e (e.symm ⟨i, hi⟩)) (e (e.symm ⟨j, hj⟩))
    simpa using h
  simpa [g, hi, hj] using hf _ _ hJ

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1_H2_R1
