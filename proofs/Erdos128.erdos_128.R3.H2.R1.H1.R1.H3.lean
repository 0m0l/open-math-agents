import OMAReductions.R_Erdos128_erdos_128_R3_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Fintype.Sum

import Mathlib.Data.Real.Basic

import Mathlib.Data.Set.Card

import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Tactic

/-!
# Standalone Proof of `R3.H2.R1.H1.R1.H3` (`q >= 2` Vega Sparse Half)

Pure Mathlib single-file proof `<= 512 KiB`, standard axioms only.
-/

/-
# Canonical Vega Graph Homomorphism Interface (`VegaHom`)

Shared interface between:
- `BrandtThomasse` (`R3.H2.R1.H1.R1.H1`): every finite triangle-free non-3-colourable graph
  with `delta(G) > n / 3` has a surjective homomorphism onto a Vega graph `Upsilon_{q+1}^{delY, delLastGreen}` (`q >= 1`).
- `VegaQ1SparseHalf` (`R3.H2.R1.H1.R1.H2`): every graph with `VegaHom V G` (`q = 1`),
  even order, and `delta(G) >= n / 3` has a half-set spanning at most `n^2 / 50` edges.
- `VegaGeQ2SparseHalf` (`R3.H2.R1.H1.R1.H3`): every triangle-free graph with `VegaHom V G`
  (`q >= 2`), even order, and `delta(G) >= n / 3` has a half-set spanning at most `n^2 / 50` edges.
-/

namespace OMA.R3H2.VegaHomInterface

/-- Adjacency of the Andrasfai graph `And(q)` (`q >= 1`, `N = 3*q + 2`, i.e. `Gamma_{q+1}`). -/
def vegaAndAdj (q : ℕ) (i j : Fin (3 * q + 2)) : Prop :=
  q + 1 ≤ (j.1 + (3 * q + 2) - i.1) % (3 * q + 2) ∧
  (j.1 + (3 * q + 2) - i.1) % (3 * q + 2) ≤ 2 * q + 1

instance (q : ℕ) : DecidableRel (vegaAndAdj q) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Canonical 3-colouring of `And(q)`: `{0..q} -> 0`, `{q+1..2q+1} -> 1`, `{2q+2..3q+1} -> 2`. -/
def vegaInnerCol (q : ℕ) (k : Fin (3 * q + 2)) : Fin 3 :=
  if k.1 ≤ q then 0 else if k.1 ≤ 2 * q + 1 then 1 else 2

/-- Vertex set of the full Vega graph `Upsilon_{q+1}^{00}` (`3*q + 10` vertices, `q >= 1`). -/
inductive VegaVertex (q : ℕ) where
  | inner (k : Fin (3 * q + 2))
  | hexA (c : Fin 3)
  | hexB (c : Fin 3)
  | apexX
  | apexY
  deriving DecidableEq

/-- Equivalence between `VegaVertex q` and `Fin (3 * q + 2) ⊕ (Fin 3 ⊕ Fin 3 ⊕ Bool)` for `Fintype`. -/
def vegaVertexEquiv (q : ℕ) : VegaVertex q ≃ Fin (3 * q + 2) ⊕ (Fin 3 ⊕ Fin 3 ⊕ Bool) where
  toFun
    | .inner k => Sum.inl k
    | .hexA c  => Sum.inr (Sum.inl c)
    | .hexB c  => Sum.inr (Sum.inr (Sum.inl c))
    | .apexX   => Sum.inr (Sum.inr (Sum.inr false))
    | .apexY   => Sum.inr (Sum.inr (Sum.inr true))
  invFun
    | Sum.inl k => .inner k
    | Sum.inr (Sum.inl c) => .hexA c
    | Sum.inr (Sum.inr (Sum.inl c)) => .hexB c
    | Sum.inr (Sum.inr (Sum.inr false)) => .apexX
    | Sum.inr (Sum.inr (Sum.inr true)) => .apexY
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with k | c | c | b
    · rfl
    · rfl
    · rfl
    · cases b <;> rfl

instance (q : ℕ) : Fintype (VegaVertex q) :=
  Fintype.ofEquiv _ (vegaVertexEquiv q).symm

/-- Symmetric adjacency of `Upsilon_{q+1}^{00}` (`q >= 1`). -/
def vegaAdj (q : ℕ) : VegaVertex q → VegaVertex q → Prop
  | .inner k, .inner l => vegaAndAdj q k l
  | .hexA c,  .inner k => vegaInnerCol q k = c
  | .inner k, .hexA c  => vegaInnerCol q k = c
  | .hexB c,  .inner k => vegaInnerCol q k = c
  | .inner k, .hexB c  => vegaInnerCol q k = c
  | .hexA c,  .hexB d  => c ≠ d
  | .hexB d,  .hexA c  => c ≠ d
  | .apexX,   .hexA _  => True
  | .hexA _,  .apexX   => True
  | .apexY,   .hexB _  => True
  | .hexB _,  .apexY   => True
  | .apexX,   .apexY   => True
  | .apexY,   .apexX   => True
  | _,        _        => False

instance (q : ℕ) : DecidableRel (vegaAdj q) := fun u v => by
  cases u <;> cases v <;> unfold vegaAdj <;> infer_instance

/-- Present vertices of `Upsilon_{q+1}^{delY, delLastGreen}`:
`delY = true` deletes `apexY`; `delLastGreen = true` deletes `inner ⟨2*q + 1, _⟩`. -/
def vegaPresent (q : ℕ) (delY delLastGreen : Bool) : VegaVertex q → Prop
  | .apexY   => delY = false
  | .inner k => delLastGreen = false ∨ k.1 ≠ 2 * q + 1
  | _        => True

instance (q : ℕ) (delY delLastGreen : Bool) : DecidablePred (vegaPresent q delY delLastGreen) :=
  fun u => by cases u <;> unfold vegaPresent <;> infer_instance

/-- Output of Brandt-Thomasse: surjective homomorphism of `G` onto `Upsilon_{q+1}^{delY, delLastGreen}` (`q >= 1`). -/
structure VegaHom (V : Type) (G : SimpleGraph V) where
  q : ℕ
  hq : 1 ≤ q
  delY : Bool
  delLastGreen : Bool
  φ : V → VegaVertex q
  hAdj : ∀ u v : V, G.Adj u v → vegaAdj q (φ u) (φ v)
  hPresent : ∀ v : V, vegaPresent q delY delLastGreen (φ v)
  hSurj : ∀ t : VegaVertex q, vegaPresent q delY delLastGreen t → ∃ v : V, φ v = t

end OMA.R3H2.VegaHomInterface

namespace OMA.R3H2.VegaInlineBridge

open OMA.R3H2.VegaHomInterface

private def inlineToVegaVertex (q : ℕ) : Fin (3 * q + 2) ⊕ (Bool × Fin 3) ⊕ Bool → VegaVertex q
  | Sum.inl k => .inner k
  | Sum.inr (Sum.inl (false, c)) => .hexA c
  | Sum.inr (Sum.inl (true, c)) => .hexB c
  | Sum.inr (Sum.inr false) => .apexX
  | Sum.inr (Sum.inr true) => .apexY

private def vegaVertexToInline (q : ℕ) : VegaVertex q → Fin (3 * q + 2) ⊕ (Bool × Fin 3) ⊕ Bool
  | .inner k => Sum.inl k
  | .hexA c => Sum.inr (Sum.inl (false, c))
  | .hexB c => Sum.inr (Sum.inl (true, c))
  | .apexX => Sum.inr (Sum.inr false)
  | .apexY => Sum.inr (Sum.inr true)

def inlineToVegaHom {V : Type} {G : SimpleGraph V} (q : ℕ) (hq : 1 ≤ q)
    (delY delG : Bool) (φ : V → Fin (3 * q + 2) ⊕ (Bool × Fin 3) ⊕ Bool)
    (hAdj : ∀ u v, G.Adj u v →
      match φ u, φ v with
      | Sum.inl k, Sum.inl l =>
          q + 1 ≤ (l.1 + (3 * q + 2) - k.1) % (3 * q + 2) ∧ (l.1 + (3 * q + 2) - k.1) % (3 * q + 2) ≤ 2 * q + 1
      | Sum.inl k, Sum.inr (Sum.inl (_, c)) | Sum.inr (Sum.inl (_, c)), Sum.inl k =>
          (if k.1 ≤ q then (0 : Fin 3) else if k.1 ≤ 2 * q + 1 then 1 else 2) = c
      | Sum.inr (Sum.inl (b1, c1)), Sum.inr (Sum.inl (b2, c2)) => b1 ≠ b2 ∧ c1 ≠ c2
      | Sum.inr (Sum.inl (b1, _)), Sum.inr (Sum.inr b2) | Sum.inr (Sum.inr b2), Sum.inr (Sum.inl (b1, _)) => b1 = b2
      | Sum.inr (Sum.inr b1), Sum.inr (Sum.inr b2) => b1 ≠ b2
      | _, _ => False)
    (hPresSurj : ∀ t, (match t with
      | Sum.inr (Sum.inr true) => delY = false
      | Sum.inl k => delG = false ∨ k.1 ≠ 2 * q + 1
      | _ => True) ↔ ∃ v, φ v = t) :
    VegaHom V G where
  q := q
  hq := hq
  delY := delY
  delLastGreen := delG
  φ v := inlineToVegaVertex q (φ v)
  hAdj u v huv := by
    have h := hAdj u v huv
    cases h1 : φ u with
    | inl k =>
      cases h2 : φ v with
      | inl l => rw [h1, h2] at h; exact h
      | inr r2 =>
        cases r2 with
        | inl p2 => rcases p2 with ⟨b2, c2⟩; rw [h1, h2] at h; cases b2 <;> exact h
        | inr b2 => rw [h1, h2] at h; cases h
    | inr r1 =>
      cases r1 with
      | inl p1 =>
        rcases p1 with ⟨b1, c1⟩
        cases h2 : φ v with
        | inl l => rw [h1, h2] at h; cases b1 <;> exact h
        | inr r2 =>
          cases r2 with
          | inl p2 =>
            rcases p2 with ⟨b2, c2⟩; rw [h1, h2] at h
            cases b1 <;> cases b2 <;> simp [inlineToVegaVertex, vegaAdj] at h ⊢
            · exact h
            · exact fun e => h e.symm
          | inr b2 =>
            rw [h1, h2] at h; cases b1 <;> cases b2 <;> simp [inlineToVegaVertex, vegaAdj] at h ⊢
      | inr b1 =>
        cases h2 : φ v with
        | inl l => rw [h1, h2] at h; cases h
        | inr r2 =>
          cases r2 with
          | inl p2 =>
            rcases p2 with ⟨b2, c2⟩; rw [h1, h2] at h
            cases b1 <;> cases b2 <;> simp [inlineToVegaVertex, vegaAdj] at h ⊢
          | inr b2 =>
            rw [h1, h2] at h; cases b1 <;> cases b2 <;> simp [inlineToVegaVertex, vegaAdj] at h ⊢
  hPresent v := by
    have h := (hPresSurj (φ v)).mpr ⟨v, rfl⟩
    cases hv : φ v with
    | inl k => rw [hv] at h; exact h
    | inr r =>
      cases r with
      | inl p => rcases p with ⟨b, c⟩; cases b <;> trivial
      | inr b => rw [hv] at h; cases b; trivial; exact h
  hSurj t ht := by
    have ht' : match vegaVertexToInline q t with
        | Sum.inr (Sum.inr true) => delY = false
        | Sum.inl k => delG = false ∨ k.1 ≠ 2 * q + 1
        | _ => True := by
      cases t <;> exact ht
    rcases (hPresSurj (vegaVertexToInline q t)).mp ht' with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    rw [hv]
    cases t <;> rfl

end OMA.R3H2.VegaInlineBridge

namespace OMA.BelowThird.LargeIndepExplicitHalves
open SimpleGraph Finset
section CoreDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed quadratic edge cost `∑_{u, v} [u ~ v] * x u * x v`. -/
def dirCost (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0

/-- Undirected fractional edge energy `(1 / (2 * n^2)) * dirCost G f`. -/
noncomputable def fracEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : ℝ :=
  dirCost G f / (2 * (Fintype.card V : ℝ) ^ 2)

/-- Directed edge count `2 * |E(G[S])|` inside a subset `S`. -/
def dirEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then 1 else 0

/-- Vertex degree in `G`. -/
def vDeg (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (Finset.univ.filter (G.Adj v)).card

/-- Normalized unordered edge density `|E(G)| / n^2 = dirCost G 1 / (2 * n^2)`. -/
noncomputable def edgeDensity (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  fracEnergy G (fun _ => 1)

/-- Normalized cross-edge density `(1 / n^2) * ∑_{u ~ v} x u * y v`. -/
noncomputable def crossEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → ℝ) : ℝ :=
  (∑ u : V, ∑ v : V, if G.Adj u v then x u * y v else 0) / (Fintype.card V : ℝ) ^ 2

/-- Low-degree vertex set `L_θ = {v : V | deg_G(v) / n <= θ}`. -/
noncomputable def lowDegSet (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) : Finset V :=
  Finset.univ.filter fun v => (vDeg G v : ℝ) / (Fintype.card V : ℝ) ≤ θ

lemma dirCost_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) : 0 ≤ dirCost G x :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
    split_ifs; exact mul_nonneg (hx u) (hx v); exact le_rfl

lemma dirCost_indep_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {I : Finset V} (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    {x : V → ℝ} (hsupp : ∀ v, v ∉ I → x v = 0) :
    dirCost G x = 0 := by
  unfold dirCost
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  by_cases hu : u ∈ I
  · by_cases hv : v ∈ I
    · rw [if_neg (hI u hu v hv)]
    · rw [hsupp v hv, mul_zero, ite_self]
  · rw [hsupp u hu, zero_mul, ite_self]

lemma crossEnergy_symm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → ℝ) :
    crossEnergy G x y = crossEnergy G y x := by
  unfold crossEnergy
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v
  · rw [if_pos h, if_pos h.symm, mul_comm]
  · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
    rw [if_neg h, if_neg h']

lemma fracEnergy_add (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → ℝ) :
    fracEnergy G (fun v => x v + y v) = fracEnergy G x + crossEnergy G x y + fracEnergy G y := by
  unfold fracEnergy crossEnergy dirCost
  have hsum : (∑ u : V, ∑ v : V, if G.Adj u v then (x u + y u) * (x v + y v) else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * y v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) := by
    have hpt : ∀ u v : V,
        (if G.Adj u v then (x u + y u) * (x v + y v) else 0) =
        (if G.Adj u v then x u * x v else 0) +
        ((if G.Adj u v then x u * y v else 0) + (if G.Adj u v then y u * x v else 0)) +
        (if G.Adj u v then y u * y v else 0) := fun u v => by
      by_cases h : G.Adj u v <;> simp [h]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have hswap : (∑ u : V, ∑ v : V, if G.Adj u v then y u * x v else 0) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * y v else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : G.Adj u v
      · rw [if_pos h, if_pos h.symm, mul_comm]
      · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
        rw [if_neg h, if_neg h']
    rw [hswap]
    ring
  rw [hsum]
  ring

lemma fracEnergy_smul (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (x : V → ℝ) :
    fracEnergy G (fun v => c * x v) = c ^ 2 * fracEnergy G x := by
  unfold fracEnergy dirCost
  have hsum : (∑ u : V, ∑ v : V, if G.Adj u v then c * x u * (c * x v) else 0) =
      c ^ 2 * ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [hsum]
  ring

lemma crossEnergy_smul_right (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (x y : V → ℝ) :
    crossEnergy G x (fun v => c * y v) = c * crossEnergy G x y := by
  unfold crossEnergy
  have hsum : (∑ u : V, ∑ v : V, if G.Adj u v then x u * (c * y v) else 0) =
      c * ∑ u : V, ∑ v : V, if G.Adj u v then x u * y v else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [hsum]
  ring

lemma crossEnergy_one_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    crossEnergy G x (fun _ => 1) =
      (∑ u : V, x u * (vDeg G u : ℝ)) / (Fintype.card V : ℝ) ^ 2 := by
  unfold crossEnergy vDeg
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp

lemma crossEnergy_add_right (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V → ℝ) :
    crossEnergy G x (fun v => y v + z v) = crossEnergy G x y + crossEnergy G x z := by
  unfold crossEnergy
  have hsum : (∑ u : V, ∑ v : V, if G.Adj u v then x u * (y v + z v) else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * y v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * z v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [hsum, add_div]

lemma neigh_indep_of_cliqueFree3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (v : V) :
    ∀ a ∈ Finset.univ.filter (G.Adj v), ∀ b ∈ Finset.univ.filter (G.Adj v), ¬ G.Adj a b := by
  intro a ha b hb hab
  have hva : G.Adj v a := (Finset.mem_filter.mp ha).2
  have hvb : G.Adj v b := (Finset.mem_filter.mp hb).2
  exact hTF {v, a, b} (by
    have h1 : v ≠ a := G.ne_of_adj hva
    have h2 : v ≠ b := G.ne_of_adj hvb
    have h3 : a ≠ b := G.ne_of_adj hab
    refine ⟨?_, ?_⟩
    · intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact (hpq rfl).elim
      · exact hva
      · exact hvb
      · exact hva.symm
      · exact (hpq rfl).elim
      · exact hab
      · exact hvb.symm
      · exact hab.symm
      · exact (hpq rfl).elim
    · rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton])

/-- Self-contained concave two-vertex rounding: any fractional half `f : V -> ℝ` with
`0 <= f v <= 1` and `∑ v, f v = n / 2` rounds to an integral subset `S : Finset V` of size
`Fintype.card V / 2` with `dirEdgeCount G S <= dirCost G f` (and therefore
`dirEdgeCount G S / (2 * n^2) <= fracEnergy G f`). Works for both even and odd `n`. -/
theorem fractional_half_to_finset (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ v, f v ≤ 1)
    (hsum : (∑ v : V, f v) = (Fintype.card V : ℝ) / 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      (dirEdgeCount G S : ℝ) ≤ dirCost G f := by
  classical
  -- Step 1: reduce `f` to sum `⌊n / 2⌋` by scaling by `⌊n / 2⌋ / (n / 2) <= 1`.
  let k : ℕ := Fintype.card V / 2
  have hk_le : (k : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
    have h2k : 2 * k ≤ Fintype.card V := Nat.mul_div_le (Fintype.card V) 2
    have h2kr : (2 : ℝ) * (k : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2k
    linarith
  by_cases hk0 : k = 0
  · refine ⟨∅, by simp [k, hk0], ?_⟩
    simp [dirEdgeCount]
    exact dirCost_nonneg G hf0
  · have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      have : 0 < k := Nat.pos_of_ne_zero hk0
      have : 0 < Fintype.card V := by
        have := Nat.mul_div_le (Fintype.card V) 2; omega
      exact_mod_cast this
    let c : ℝ := (k : ℝ) / ((Fintype.card V : ℝ) / 2)
    have hc0 : 0 ≤ c := div_nonneg (Nat.cast_nonneg k) (by linarith)
    have hc1 : c ≤ 1 := (div_le_one (by linarith)).mpr hk_le
    let f0 : V → ℝ := fun v => c * f v
    have hf0_0 : ∀ v, 0 ≤ f0 v := fun v => mul_nonneg hc0 (hf0 v)
    have hf0_1 : ∀ v, f0 v ≤ 1 := fun v => by
      dsimp only [f0]
      calc c * f v ≤ 1 * 1 := mul_le_mul hc1 (hf1 v) (hf0 v) (by norm_num)
        _ = 1 := one_mul 1
    have hf0_sum : (∑ v : V, f0 v) = (k : ℝ) := by
      dsimp only [f0, c]
      rw [← Finset.mul_sum, hsum]
      field_simp [ne_of_gt hn_pos]
    have hf0_cost : dirCost G f0 ≤ dirCost G f := by
      have hsc : dirCost G f0 = c ^ 2 * dirCost G f := by
        unfold dirCost
        dsimp only [f0]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [hsc]
      have hc2 : c ^ 2 ≤ 1 := by nlinarith
      nlinarith [dirCost_nonneg G hf0]
    -- Step 2: strong induction on the number of strictly fractional vertices `0 < g v < 1`.
    have hround : ∀ (m : ℕ) (g : V → ℝ),
        (∀ v, 0 ≤ g v) → (∀ v, g v ≤ 1) → (∑ v : V, g v) = (k : ℝ) →
        (Finset.univ.filter fun v => 0 < g v ∧ g v < 1).card ≤ m →
        ∃ S : Finset V, S.card = k ∧ (dirEdgeCount G S : ℝ) ≤ dirCost G g := by
      intro m
      induction m with
      | zero =>
        intro g hg0 hg1 hgs hcard
        have h01 : ∀ v : V, g v = 0 ∨ g v = 1 := fun v => by
          have hemp : (Finset.univ.filter fun w => 0 < g w ∧ g w < 1) = ∅ :=
            Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
          have hnot : ¬ (0 < g v ∧ g v < 1) := by
            intro h
            have hmem : v ∈ Finset.univ.filter fun w => 0 < g w ∧ g w < 1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
            rw [hemp] at hmem
            exact Finset.notMem_empty v hmem
          rcases eq_or_lt_of_le (hg0 v) with h0 | hpos
          · exact Or.inl h0.symm
          · rcases eq_or_lt_of_le (hg1 v) with h1 | hlt
            · exact Or.inr h1
            · exact (hnot ⟨hpos, hlt⟩).elim
        let S : Finset V := Finset.univ.filter fun v => g v = 1
        have hS_ind : ∀ v : V, g v = if v ∈ S then 1 else 0 := fun v => by
          by_cases hv : v ∈ S
          · rw [if_pos hv]; exact (Finset.mem_filter.mp hv).2
          · rw [if_neg hv]
            rcases h01 v with h0 | h1
            · exact h0
            · exact (hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)).elim
        have hS_card : S.card = k := by
          have hr : (S.card : ℝ) = (k : ℝ) := by
            rw [← hgs]
            calc (S.card : ℝ) = ∑ v ∈ S, (1 : ℝ) := by simp
              _ = ∑ v : V, if v ∈ S then (1 : ℝ) else 0 := by rw [Finset.sum_ite_mem, Finset.univ_inter]
              _ = ∑ v : V, g v := Finset.sum_congr rfl fun v _ => (hS_ind v).symm
          exact_mod_cast hr
        have hS_cost : (dirEdgeCount G S : ℝ) = dirCost G g := by
          unfold dirEdgeCount dirCost
          push_cast
          have h1 : (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (1 : ℝ) else 0) =
              ∑ u : V, ∑ v : V, if u ∈ S ∧ v ∈ S ∧ G.Adj u v then (1 : ℝ) else 0 := by
            symm
            refine (Finset.sum_subset (Finset.subset_univ S) fun u _ hu =>
              Finset.sum_eq_zero fun v _ => by simp [hu]).symm.trans ?_
            refine Finset.sum_congr rfl fun u hu => ?_
            refine (Finset.sum_subset (Finset.subset_univ S) fun v _ hv => by simp [hv]).symm.trans ?_
            exact Finset.sum_congr rfl fun v hv => by simp [hu, hv]
          rw [h1]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [hS_ind u, hS_ind v]
          by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hadj : G.Adj u v <;>
            simp [hu, hv, hadj]
        exact ⟨S, hS_card, le_of_eq hS_cost⟩
      | succ m ih =>
        intro g hg0 hg1 hgs hcard
        let F : Finset V := Finset.univ.filter fun v => 0 < g v ∧ g v < 1
        by_cases hF_le : F.card ≤ m
        · exact ih g hg0 hg1 hgs hF_le
        · -- Since `∑ g = k ∈ ℕ`, `F` cannot have cardinality 1; pick two distinct `a, b ∈ F`!
          have hF_ge2 : 2 ≤ F.card := by
            by_contra hlt
            have hF1 : F.card = 1 := by omega
            rcases Finset.card_eq_one.mp hF1 with ⟨a, hFa⟩
            have haF : a ∈ F := by rw [hFa]; exact Finset.mem_singleton_self a
            have ha_frac : 0 < g a ∧ g a < 1 := (Finset.mem_filter.mp haF).2
            let S1 : Finset V := (Finset.univ.erase a).filter fun v => g v = 1
            have hrest : (∑ v ∈ Finset.univ.erase a, g v) = (S1.card : ℝ) := by
              have h01 : ∀ v ∈ Finset.univ.erase a, g v = if v ∈ S1 then 1 else 0 := fun v hv => by
                have hva : v ≠ a := (Finset.mem_erase.mp hv).1
                have hvnotF : v ∉ F := by rw [hFa]; simp [hva]
                have hnot : ¬ (0 < g v ∧ g v < 1) := fun h => hvnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
                by_cases h1 : g v = 1
                · rw [if_pos (Finset.mem_filter.mpr ⟨hv, h1⟩), h1]
                · have hvnotS1 : v ∉ S1 := fun h => h1 (Finset.mem_filter.mp h).2
                  rw [if_neg hvnotS1]
                  rcases eq_or_lt_of_le (hg0 v) with h0 | hpos
                  · exact h0.symm
                  · rcases eq_or_lt_of_le (hg1 v) with heq | hlt1
                    · exact (h1 heq).elim
                    · exact (hnot ⟨hpos, hlt1⟩).elim
              calc ∑ v ∈ Finset.univ.erase a, g v
                  = ∑ v ∈ Finset.univ.erase a, if v ∈ S1 then (1 : ℝ) else 0 :=
                    Finset.sum_congr rfl h01
                _ = (S1.card : ℝ) := by
                    rw [← Finset.sum_filter]
                    have hfilt : (Finset.univ.erase a).filter (fun v => v ∈ S1) = S1 := by
                      ext v; simp [S1]
                    rw [hfilt]; simp
            have hsum_a : g a + (S1.card : ℝ) = (k : ℝ) := by
              rw [← hrest, Finset.add_sum_erase Finset.univ g (Finset.mem_univ a), hgs]
            have hlt_k : (S1.card : ℝ) < (k : ℝ) := by linarith
            have hgt_k : (k : ℝ) < (S1.card : ℝ) + 1 := by linarith
            have hlt_nat : S1.card < k := by exact_mod_cast hlt_k
            have hgt_nat : k < S1.card + 1 := by exact_mod_cast hgt_k
            omega
          rcases Finset.one_lt_card.mp (by omega : 1 < F.card) with ⟨a, haF, b, hbF, hab⟩
          have ha_frac := (Finset.mem_filter.mp haF).2
          have hb_frac := (Finset.mem_filter.mp hbF).2
          -- Transfer `δ` from `b` to `a` (`+δ1`) or from `a` to `b` (`-δ2`).
          -- Energy along `t ↦ g + t*(1_a - 1_b)` is `E0 + L*t - 2*[a ~ b]*t^2` (concave!).
          let δ1 : ℝ := min (1 - g a) (g b)
          let δ2 : ℝ := min (g a) (1 - g b)
          have hδ1_pos : 0 < δ1 := lt_min (by linarith) hb_frac.1
          have hδ2_pos : 0 < δ2 := lt_min ha_frac.1 (by linarith)
          let g1 : V → ℝ := fun v => if v = a then g a + δ1 else if v = b then g b - δ1 else g v
          let g2 : V → ℝ := fun v => if v = a then g a - δ2 else if v = b then g b + δ2 else g v
          have hconc : ∀ (t : ℝ),
              dirCost G (fun v => if v = a then g a + t else if v = b then g b - t else g v) =
              dirCost G g +
              2 * t * ((∑ v : V, if G.Adj a v then g v else 0) - (∑ v : V, if G.Adj b v then g v else 0)) -
              2 * t ^ 2 * (if G.Adj a b then 1 else 0) := by
            intro t
            let gt : V → ℝ := fun v => if v = a then g a + t else if v = b then g b - t else g v
            let d : V → ℝ := fun v => if v = a then t else if v = b then -t else 0
            have hgt_eq : ∀ v, gt v = g v + d v := fun v => by
              dsimp only [gt, d]
              by_cases hva : v = a
              · subst hva; simp
              · by_cases hvb : v = b
                · subst hvb; simp [hab.symm]; ring
                · simp [hva, hvb]
            unfold dirCost
            change (∑ u : V, ∑ v : V, if G.Adj u v then gt u * gt v else 0) = _
            have hexp : ∀ u v : V,
                (if G.Adj u v then gt u * gt v else 0) =
                (if G.Adj u v then g u * g v else 0) +
                (if G.Adj u v then d u * g v else 0) +
                (if G.Adj u v then g u * d v else 0) +
                (if G.Adj u v then d u * d v else 0) := fun u v => by
              rw [hgt_eq u, hgt_eq v]; split_ifs <;> ring
            simp_rw [hexp, Finset.sum_add_distrib]
            have hdg1 : (∑ u : V, ∑ v : V, if G.Adj u v then d u * g v else 0) =
                t * ((∑ v : V, if G.Adj a v then g v else 0) - (∑ v : V, if G.Adj b v then g v else 0)) := by
              have hzero : ∀ u : V, u ≠ a → u ≠ b → (∑ v : V, if G.Adj u v then d u * g v else 0) = 0 :=
                fun u hua hub => Finset.sum_eq_zero fun v _ => by simp [d, hua, hub]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
                  ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
              have hrem : (∑ u ∈ (Finset.univ.erase a).erase b, ∑ v : V, if G.Adj u v then d u * g v else 0) = 0 :=
                Finset.sum_eq_zero fun u hu => hzero u (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 (Finset.mem_erase.mp hu).1
              rw [hrem, add_zero]
              have ha_term : (∑ v : V, if G.Adj a v then d a * g v else 0) =
                  t * ∑ v : V, if G.Adj a v then g v else 0 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by simp [d]
              have hb_term : (∑ v : V, if G.Adj b v then d b * g v else 0) =
                  (-t) * ∑ v : V, if G.Adj b v then g v else 0 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by simp [d, hab.symm]
              rw [ha_term, hb_term]; ring
            have hdg2 : (∑ u : V, ∑ v : V, if G.Adj u v then g u * d v else 0) =
                ∑ u : V, ∑ v : V, if G.Adj u v then d u * g v else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              by_cases h : G.Adj u v
              · rw [if_pos h, if_pos h.symm, mul_comm]
              · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
                rw [if_neg h, if_neg h']
            have hdd : (∑ u : V, ∑ v : V, if G.Adj u v then d u * d v else 0) =
                -2 * t ^ 2 * (if G.Adj a b then 1 else 0) := by
              have hzero : ∀ u : V, u ≠ a → u ≠ b → (∑ v : V, if G.Adj u v then d u * d v else 0) = 0 :=
                fun u hua hub => Finset.sum_eq_zero fun v _ => by simp [d, hua, hub]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
                  ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
              have hrem : (∑ u ∈ (Finset.univ.erase a).erase b, ∑ v : V, if G.Adj u v then d u * d v else 0) = 0 :=
                Finset.sum_eq_zero fun u hu => hzero u (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 (Finset.mem_erase.mp hu).1
              rw [hrem, add_zero]
              have ha_t : (∑ v : V, if G.Adj a v then d a * d v else 0) =
                  if G.Adj a b then -t ^ 2 else 0 := by
                rw [Finset.sum_eq_single b]
                · simp [d, hab.symm]; split_ifs <;> ring
                · intro v _ hvb
                  by_cases hva : v = a
                  · rw [hva]; simp [G.loopless.irrefl a]
                  · simp [d, hva, hvb]
                · intro h; exact (h (Finset.mem_univ b)).elim
              have hb_t : (∑ v : V, if G.Adj b v then d b * d v else 0) =
                  if G.Adj a b then -t ^ 2 else 0 := by
                rw [Finset.sum_eq_single a]
                · simp [d, hab.symm, G.adj_comm]; split_ifs <;> ring
                · intro v _ hva
                  by_cases hvb : v = b
                  · rw [hvb]; simp [G.loopless.irrefl b]
                  · simp [d, hva, hvb]
                · intro h; exact (h (Finset.mem_univ a)).elim
              rw [ha_t, hb_t]; split_ifs <;> ring
            rw [hdg2, hdg1, hdd]; ring
          have hcost_min : dirCost G g1 ≤ dirCost G g ∨ dirCost G g2 ≤ dirCost G g := by
            have h1 := hconc δ1
            have h2 := hconc (-δ2)
            have hg2_eq : (fun v => if v = a then g a + -δ2 else if v = b then g b - -δ2 else g v) = g2 := by
              funext v; dsimp only [g2]; split_ifs <;> ring
            rw [hg2_eq] at h2
            set L : ℝ := (∑ v : V, if G.Adj a v then g v else 0) - (∑ v : V, if G.Adj b v then g v else 0)
            have hq_nn : (0 : ℝ) ≤ if G.Adj a b then 1 else 0 := by split_ifs <;> norm_num
            by_cases hL : L ≤ 0
            · left; nlinarith [sq_nonneg δ1]
            · right; nlinarith [sq_nonneg δ2]
          rcases hcost_min with hc1' | hc2'
          · -- Apply IH to `g1` (which turns either `a` to 1 or `b` to 0!).
            have hg1_0 : ∀ v, 0 ≤ g1 v := fun v => by
              dsimp only [g1]
              by_cases hva : v = a
              · rw [hva]; simp; linarith [ha_frac.1]
              · by_cases hvb : v = b
                · rw [hvb]; simp [hab.symm]; linarith [min_le_right (1 - g a) (g b)]
                · simp [hva, hvb]; exact hg0 v
            have hg1_1 : ∀ v, g1 v ≤ 1 := fun v => by
              dsimp only [g1]
              by_cases hva : v = a
              · rw [hva]; simp; linarith [min_le_left (1 - g a) (g b)]
              · by_cases hvb : v = b
                · rw [hvb]; simp [hab.symm]; linarith [hb_frac.2]
                · simp [hva, hvb]; exact hg1 v
            have hg1_sum : (∑ v : V, g1 v) = (k : ℝ) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
                  ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
              have hrest : (∑ v ∈ (Finset.univ.erase a).erase b, g1 v) = ∑ v ∈ (Finset.univ.erase a).erase b, g v :=
                Finset.sum_congr rfl fun v hv => by
                  have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
                  have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
                  simp [g1, hva, hvb]
              rw [hrest]
              have hg_split : g a + (g b + ∑ v ∈ (Finset.univ.erase a).erase b, g v) = (k : ℝ) := by
                rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
                    Finset.add_sum_erase _ _ (Finset.mem_univ a), hgs]
              simp only [g1, ↓reduceIte, hab.symm]
              linarith
            have hF1_lt : (Finset.univ.filter fun v => 0 < g1 v ∧ g1 v < 1).card ≤ m := by
              have hsub : (Finset.univ.filter fun v => 0 < g1 v ∧ g1 v < 1) ⊂ F := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun v hv => ?_, fun heq => ?_⟩
                · have hv' := (Finset.mem_filter.mp hv).2
                  by_cases hva : v = a
                  · subst hva; exact haF
                  · by_cases hvb : v = b
                    · subst hvb; exact hbF
                    · simp [g1, hva, hvb] at hv'
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
                · rcases le_total (1 - g a) (g b) with hle | hle
                  · have ha1 : g1 a = 1 := by dsimp only [g1, δ1]; rw [if_pos rfl, min_eq_left hle]; ring
                    have ha_in : a ∈ Finset.univ.filter fun v => 0 < g1 v ∧ g1 v < 1 := heq ▸ haF
                    have := (Finset.mem_filter.mp ha_in).2.2; linarith
                  · have hb0 : g1 b = 0 := by dsimp only [g1, δ1]; rw [if_neg hab.symm, if_pos rfl, min_eq_right hle]; ring
                    have hb_in : b ∈ Finset.univ.filter fun v => 0 < g1 v ∧ g1 v < 1 := heq ▸ hbF
                    have := (Finset.mem_filter.mp hb_in).2.1; linarith
              have hFc : F.card ≤ m + 1 := hcard
              have := Finset.card_lt_card hsub; omega
            rcases ih g1 hg1_0 hg1_1 hg1_sum hF1_lt with ⟨S, hSc, hSbd⟩
            exact ⟨S, hSc, le_trans hSbd hc1'⟩
          · -- Apply IH to `g2` (which turns either `a` to 0 or `b` to 1!).
            have hg2_0 : ∀ v, 0 ≤ g2 v := fun v => by
              dsimp only [g2]
              by_cases hva : v = a
              · rw [hva]; simp; linarith [min_le_left (g a) (1 - g b)]
              · by_cases hvb : v = b
                · rw [hvb]; simp [hab.symm]; linarith [hb_frac.1]
                · simp [hva, hvb]; exact hg0 v
            have hg2_1 : ∀ v, g2 v ≤ 1 := fun v => by
              dsimp only [g2]
              by_cases hva : v = a
              · rw [hva]; simp; linarith [ha_frac.2]
              · by_cases hvb : v = b
                · rw [hvb]; simp [hab.symm]; linarith [min_le_right (g a) (1 - g b)]
                · simp [hva, hvb]; exact hg1 v
            have hg2_sum : (∑ v : V, g2 v) = (k : ℝ) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
                  ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
              have hrest : (∑ v ∈ (Finset.univ.erase a).erase b, g2 v) = ∑ v ∈ (Finset.univ.erase a).erase b, g v :=
                Finset.sum_congr rfl fun v hv => by
                  have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
                  have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
                  simp [g2, hva, hvb]
              rw [hrest]
              have hg_split : g a + (g b + ∑ v ∈ (Finset.univ.erase a).erase b, g v) = (k : ℝ) := by
                rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
                    Finset.add_sum_erase _ _ (Finset.mem_univ a), hgs]
              simp only [g2, ↓reduceIte, hab.symm]
              linarith
            have hF2_lt : (Finset.univ.filter fun v => 0 < g2 v ∧ g2 v < 1).card ≤ m := by
              have hsub : (Finset.univ.filter fun v => 0 < g2 v ∧ g2 v < 1) ⊂ F := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun v hv => ?_, fun heq => ?_⟩
                · have hv' := (Finset.mem_filter.mp hv).2
                  by_cases hva : v = a
                  · subst hva; exact haF
                  · by_cases hvb : v = b
                    · subst hvb; exact hbF
                    · simp [g2, hva, hvb] at hv'
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
                · rcases le_total (g a) (1 - g b) with hle | hle
                  · have ha0 : g2 a = 0 := by dsimp only [g2, δ2]; rw [if_pos rfl, min_eq_left hle]; ring
                    have ha_in : a ∈ Finset.univ.filter fun v => 0 < g2 v ∧ g2 v < 1 := heq ▸ haF
                    have := (Finset.mem_filter.mp ha_in).2.1; linarith
                  · have hb1 : g2 b = 1 := by dsimp only [g2, δ2]; rw [if_neg hab.symm, if_pos rfl, min_eq_right hle]; ring
                    have hb_in : b ∈ Finset.univ.filter fun v => 0 < g2 v ∧ g2 v < 1 := heq ▸ hbF
                    have := (Finset.mem_filter.mp hb_in).2.2; linarith
              have hFc : F.card ≤ m + 1 := hcard
              have := Finset.card_lt_card hsub; omega
            rcases ih g2 hg2_0 hg2_1 hg2_sum hF2_lt with ⟨S, hSc, hSbd⟩
            exact ⟨S, hSc, le_trans hSbd hc2'⟩
    rcases hround (Fintype.card V) f0 hf0_0 hf0_1 hf0_sum
      (by exact Finset.card_le_univ _) with ⟨S, hSc, hSbd⟩
    exact ⟨S, hSc, le_trans hSbd hf0_cost⟩

set_option maxHeartbeats 800000 in
/-- Weighted independent-set fractional half bound (Razborov / `independence_two_fifths.md`):
in a triangle-free graph `G` with nonnegative vertex weights `p` summing to `1`, if there is an
independent set `I0` of weight `>= a0` with `1 / 4 <= a0 <= 1 / 2`, then there exists a fractional
half `f : V -> ℝ` (`0 <= f v <= 1`, `∑ v, p v * f v = 1 / 2`) with
`dirCost G (fun v => p v * f v) <= a0 * (1 / 2 - a0)`. -/
theorem weighted_indep_fractional_half (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3)
    (p : V → ℝ) (hp0 : ∀ v, 0 ≤ p v) (hp1 : (∑ v : V, p v) = 1)
    {a0 : ℝ} (ha0_lo : 1 / 4 ≤ a0) (ha0_hi : a0 ≤ 1 / 2)
    (I0 : Finset V) (hI0_ind : ∀ u ∈ I0, ∀ v ∈ I0, ¬ G.Adj u v)
    (hI0_mass : a0 ≤ ∑ v ∈ I0, p v) :
    ∃ f : V → ℝ, (∀ v, 0 ≤ f v) ∧ (∀ v, f v ≤ 1) ∧
      (∑ v : V, p v * f v) = 1 / 2 ∧
      dirCost G (fun v => p v * f v) ≤ a0 * (1 / 2 - a0) := by
  classical
  let indSets : Finset (Finset V) := Finset.univ.filter fun J => ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v
  have hind_ne : indSets.Nonempty := ⟨I0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI0_ind⟩⟩
  rcases Finset.exists_max_image indSets (fun J => ∑ v ∈ J, p v) hind_ne with ⟨A, hA_mem, hA_max⟩
  have hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := (Finset.mem_filter.mp hA_mem).2
  set α : ℝ := ∑ v ∈ A, p v
  have hα_max : ∀ J : Finset V, (∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v) → (∑ v ∈ J, p v) ≤ α := fun J hJ =>
    hA_max J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)
  have hα_ge : a0 ≤ α := le_trans hI0_mass (hα_max I0 hI0_ind)
  have hα_pos : 0 < α := by linarith
  by_cases hα_half : 1 / 2 ≤ α
  · -- Take `f v = (1 / (2 * α))` on `A`, `0` outside `A`: zero edge cost!
    let f : V → ℝ := fun v => if v ∈ A then (1 / 2) / α else 0
    refine ⟨f, fun v => by dsimp only [f]; split_ifs; exact div_nonneg (by norm_num) (le_of_lt hα_pos); exact le_rfl,
      fun v => by
        dsimp only [f]; split_ifs
        · exact (div_le_one hα_pos).mpr hα_half
        · norm_num, ?_, ?_⟩
    · dsimp only [f]
      have h1 : (∑ v : V, p v * (if v ∈ A then (1 / 2) / α else 0)) =
          ∑ v ∈ A, p v * ((1 / 2) / α) := by
        symm
        exact (Finset.sum_congr rfl fun v hv => by simp [hv]).trans
          (Finset.sum_subset (Finset.subset_univ A) fun v _ hv => by simp [hv])
      rw [h1, ← Finset.sum_mul]
      change α * ((1 / 2) / α) = 1 / 2
      field_simp [ne_of_gt hα_pos]
    · have hz : dirCost G (fun v => p v * f v) = 0 :=
        dirCost_indep_eq_zero G hA_ind fun v hv => by simp [f, hv]
      rw [hz]; nlinarith
  · push_neg at hα_half
    have hquad_mono : α * (1 / 2 - α) ≤ a0 * (1 / 2 - a0) := by nlinarith
    set t : ℝ := 1 / 2 - α
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    have hdeg_le : ∀ v : V, (∑ u : V, if G.Adj v u then p u else 0) ≤ α := fun v => by
      rw [← Finset.sum_filter]
      exact hα_max (Finset.univ.filter (G.Adj v)) (neigh_indep_of_cliqueFree3 G hTF v)
    let J : Finset V := (Finset.univ \ A).filter fun y => α / 2 < ∑ x ∈ A, if G.Adj y x then p x else 0
    let F : Finset V := (Finset.univ \ A) \ J
    have hJ_ind : ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v := by
      intro u hu v hv huv
      have huA := (Finset.mem_filter.mp hu).2
      have hvA := (Finset.mem_filter.mp hv).2
      have hdisj : Disjoint (A.filter (G.Adj u)) (A.filter (G.Adj v)) := by
        rw [Finset.disjoint_left]
        intro x hxu hxv
        have h1 := (Finset.mem_filter.mp hxu).2
        have h2 := (Finset.mem_filter.mp hxv).2
        exact neigh_indep_of_cliqueFree3 G hTF x u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm⟩)
          v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.symm⟩) huv
      have hsum_le : (∑ x ∈ A, if G.Adj u x then p x else 0) + (∑ x ∈ A, if G.Adj v x then p x else 0) ≤ α := by
        rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_union hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          fun x _ _ => hp0 x
      linarith
    have hJ_mass_le : (∑ v ∈ J, p v) ≤ α := hα_max J hJ_ind
    have hpart_sum : (∑ v ∈ A, p v) + (∑ v ∈ J, p v) + (∑ v ∈ F, p v) = 1 := by
      have hdisj1 : Disjoint A J := by
        rw [Finset.disjoint_left]; intro x hxA hxJ
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxJ).1).2 hxA
      have hdisj2 : Disjoint (A ∪ J) F := by
        rw [Finset.disjoint_left]; intro x hxAJ hxF
        rcases Finset.mem_union.mp hxAJ with hxA | hxJ
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxF).1).2 hxA
        · exact (Finset.mem_sdiff.mp hxF).2 hxJ
      have hunion : (A ∪ J) ∪ F = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, F, J, Finset.mem_sdiff, Finset.mem_filter]
        tauto
      rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hunion, hp1]
    set mJ : ℝ := ∑ v ∈ J, p v
    set mF : ℝ := ∑ v ∈ F, p v
    have hmF_ge : 2 * t ≤ mF := by dsimp only [t]; linarith
    have hmF_pos : 0 < mF := by linarith
    -- Check if some `i ∈ A` has neighbour mass `>= t` inside `F`!
    by_cases hbig : ∃ i ∈ A, t ≤ ∑ y ∈ F, if G.Adj i y then p y else 0
    · rcases hbig with ⟨i, hiA, hiF⟩
      let NFi : Finset V := F.filter (G.Adj i)
      have hNFi_ind : ∀ u ∈ NFi, ∀ v ∈ NFi, ¬ G.Adj u v := fun u hu v hv =>
        neigh_indep_of_cliqueFree3 G hTF i u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
          v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
      have hNFi_disj : Disjoint A NFi := by
        rw [Finset.disjoint_left]; intro x hxA hxN
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxN).1).1).2 hxA
      set mN : ℝ := ∑ y ∈ NFi, p y
      have hmN_ge : t ≤ mN := by dsimp only [mN, NFi]; rw [Finset.sum_filter]; exact hiF
      have hmN_pos : 0 < mN := lt_of_lt_of_le ht_pos hmN_ge
      let f : V → ℝ := fun v => if v ∈ A then 1 else if v ∈ NFi then t / mN else 0
      refine ⟨f, fun v => by dsimp only [f]; split_ifs; norm_num; exact div_nonneg (le_of_lt ht_pos) (le_of_lt hmN_pos); exact le_rfl,
        fun v => by dsimp only [f]; split_ifs; exact le_rfl; exact (div_le_one hmN_pos).mpr hmN_ge; norm_num, ?_, ?_⟩
      · have h1 : (∑ v : V, p v * f v) = (∑ v ∈ A, p v) + ∑ v ∈ NFi, p v * (t / mN) := by
          have hsub : (∑ v : V, p v * f v) = ∑ v ∈ A ∪ NFi, p v * f v :=
            (Finset.sum_subset (Finset.subset_univ (A ∪ NFi)) fun v _ hv => by
              simp only [Finset.mem_union, not_or] at hv
              simp [f, hv.1, hv.2]).symm
          rw [hsub, Finset.sum_union hNFi_disj]
          congr 1
          · exact Finset.sum_congr rfl fun v hv => by simp [f, hv]
          · exact Finset.sum_congr rfl fun v hv => by
              have hvA : v ∉ A := Finset.disjoint_right.mp hNFi_disj hv
              simp [f, hvA, hv]
        rw [h1, ← Finset.sum_mul]
        change α + mN * (t / mN) = 1 / 2
        field_simp [ne_of_gt hmN_pos]
        dsimp only [t]; ring
      · -- Every `y ∈ NFi ⊆ F` sees at most `α / 2` in `A`, and both `A` and `NFi` are independent!
        have hy_le : ∀ y ∈ NFi, (∑ x ∈ A, if G.Adj y x then p x else 0) ≤ α / 2 := fun y hy => by
          have hyF : y ∈ F := (Finset.mem_filter.mp hy).1
          have hyNotJ : y ∉ J := (Finset.mem_sdiff.mp hyF).2
          have hyUA : y ∈ Finset.univ \ A := (Finset.mem_sdiff.mp hyF).1
          by_contra hgt; push_neg at hgt
          exact hyNotJ (Finset.mem_filter.mpr ⟨hyUA, hgt⟩)
        have hcost_eq : dirCost G (fun v => p v * f v) =
            2 * (t / mN) * ∑ y ∈ NFi, p y * ∑ x ∈ A, if G.Adj y x then p x else 0 := by
          unfold dirCost
          have hsupp : ∀ u v : V, u ∉ A ∪ NFi ∨ v ∉ A ∪ NFi →
              (if G.Adj u v then (p u * f u) * (p v * f v) else 0) = 0 := fun u v hor => by
            rcases hor with hu | hv
            · simp only [Finset.mem_union, not_or] at hu; simp [f, hu.1, hu.2]
            · simp only [Finset.mem_union, not_or] at hv; simp [f, hv.1, hv.2]
          have hrest : (∑ u : V, ∑ v : V, if G.Adj u v then (p u * f u) * (p v * f v) else 0) =
              ∑ u ∈ A ∪ NFi, ∑ v ∈ A ∪ NFi, if G.Adj u v then (p u * f u) * (p v * f v) else 0 := by
            symm
            exact (Finset.sum_congr rfl fun u _ =>
              Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hsupp u v (Or.inr hv)).trans
              (Finset.sum_subset (Finset.subset_univ _) fun u _ hu =>
                Finset.sum_eq_zero fun v _ => hsupp u v (Or.inl hu))
          rw [hrest, Finset.sum_union hNFi_disj]
          have hAA : (∑ u ∈ A, ∑ v ∈ A, if G.Adj u v then (p u * f u) * (p v * f v) else 0) = 0 :=
            Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => if_neg (hA_ind u hu v hv)
          have hNN : (∑ u ∈ NFi, ∑ v ∈ NFi, if G.Adj u v then (p u * f u) * (p v * f v) else 0) = 0 :=
            Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => if_neg (hNFi_ind u hu v hv)
          have h1 : (∑ u ∈ A, ∑ v ∈ A ∪ NFi, if G.Adj u v then (p u * f u) * (p v * f v) else 0) =
              ∑ u ∈ A, ∑ v ∈ NFi, if G.Adj u v then (p u * f u) * (p v * f v) else 0 := by
            simp_rw [Finset.sum_union hNFi_disj, Finset.sum_add_distrib, hAA, zero_add]
          have h2 : (∑ u ∈ NFi, ∑ v ∈ A ∪ NFi, if G.Adj u v then (p u * f u) * (p v * f v) else 0) =
              ∑ u ∈ NFi, ∑ v ∈ A, if G.Adj u v then (p u * f u) * (p v * f v) else 0 := by
            simp_rw [Finset.sum_union hNFi_disj, Finset.sum_add_distrib, hNN, add_zero]
          have hsym : (∑ u ∈ A, ∑ v ∈ NFi, if G.Adj u v then (p u * f u) * (p v * f v) else 0) =
              ∑ y ∈ NFi, ∑ x ∈ A, if G.Adj y x then (p y * f y) * (p x * f x) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
            by_cases h : G.Adj x y
            · rw [if_pos h, if_pos h.symm, mul_comm]
            · have h' : ¬ G.Adj y x := fun hyx => h hyx.symm
              rw [if_neg h, if_neg h']
          rw [h1, h2, hsym]
          have hterm : (∑ y ∈ NFi, ∑ x ∈ A, if G.Adj y x then (p y * f y) * (p x * f x) else 0) =
              (t / mN) * ∑ y ∈ NFi, p y * ∑ x ∈ A, if G.Adj y x then p x else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y hy => ?_
            have hyA : y ∉ A := Finset.disjoint_right.mp hNFi_disj hy
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx => ?_
            simp only [f, hyA, hy, hx, ↓reduceIte]; split_ifs <;> ring
          rw [hterm]; ring
        have hsum_bd : (∑ y ∈ NFi, p y * ∑ x ∈ A, if G.Adj y x then p x else 0) ≤ mN * (α / 2) := by
          calc ∑ y ∈ NFi, p y * (∑ x ∈ A, if G.Adj y x then p x else 0)
              ≤ ∑ y ∈ NFi, p y * (α / 2) :=
                Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hy_le y hy) (hp0 y)
            _ = mN * (α / 2) := by rw [← Finset.sum_mul]
        have hcost_le : dirCost G (fun v => p v * f v) ≤ α * t := by
          rw [hcost_eq]
          have hmul := mul_le_mul_of_nonneg_left hsum_bd
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg (le_of_lt ht_pos) (le_of_lt hmN_pos)))
          have hcancel : 2 * (t / mN) * (mN * (α / 2)) = α * t := by field_simp [ne_of_gt hmN_pos]
          linarith
        dsimp only [t] at hcost_le; exact le_trans hcost_le hquad_mono
    · -- Otherwise `e(A, F) <= α * t`; mix `A + r * F` and `J + q * F`!
      push_neg at hbig
      have heAF : (∑ x ∈ A, ∑ y ∈ F, if G.Adj x y then p x * p y else 0) ≤ α * t := by
        calc ∑ x ∈ A, ∑ y ∈ F, (if G.Adj x y then p x * p y else 0)
            = ∑ x ∈ A, p x * ∑ y ∈ F, if G.Adj x y then p y else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
          _ ≤ ∑ x ∈ A, p x * t := Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (le_of_lt (hbig x hx)) (hp0 x)
          _ = α * t := by rw [← Finset.sum_mul]
      set r : ℝ := t / mF
      set q : ℝ := (1 / 2 - mJ) / mF
      have hr0 : 0 < r := div_pos ht_pos hmF_pos
      have hr1 : r ≤ 1 / 2 := (div_le_iff₀ hmF_pos).mpr (by linarith)
      have hq_ge : r ≤ q := div_le_div_of_nonneg_right (by dsimp only [t]; linarith) (le_of_lt hmF_pos)
      have hq0 : 0 < q := lt_of_lt_of_le hr0 hq_ge
      have hrq_sum : r + q = 1 := by
        dsimp only [r, q, t]
        have : 1 / 2 - α + (1 / 2 - mJ) = mF := by linarith
        rw [← add_div, this, div_self (ne_of_gt hmF_pos)]
      have hq1 : q ≤ 1 := by linarith
      let f1 : V → ℝ := fun v => if v ∈ A then 1 else if v ∈ F then r else 0
      let f2 : V → ℝ := fun v => if v ∈ J then 1 else if v ∈ F then q else 0
      have hdisj_AF : Disjoint A F := by
        rw [Finset.disjoint_left]; intro x hxA hxF
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxF).1).2 hxA
      have hdisj_JF : Disjoint J F := Finset.disjoint_sdiff
      have hdisj_AJ : Disjoint A J := by
        rw [Finset.disjoint_left]; intro x hxA hxJ
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxJ).1).2 hxA
      have hpart_disj : ∀ x : V, (x ∈ A ∧ x ∉ J ∧ x ∉ F) ∨ (x ∉ A ∧ x ∈ J ∧ x ∉ F) ∨ (x ∉ A ∧ x ∉ J ∧ x ∈ F) := fun x => by
        by_cases hxA : x ∈ A
        · exact Or.inl ⟨hxA, Finset.disjoint_left.mp hdisj_AJ hxA, Finset.disjoint_left.mp hdisj_AF hxA⟩
        · by_cases hxJ : x ∈ J
          · exact Or.inr (Or.inl ⟨hxA, hxJ, Finset.disjoint_left.mp hdisj_JF hxJ⟩)
          · exact Or.inr (Or.inr ⟨hxA, hxJ, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩, hxJ⟩⟩)
      have hf1_sum : (∑ v : V, p v * f1 v) = 1 / 2 := by
        have h1 : (∑ v : V, p v * f1 v) = (∑ v ∈ A, p v) + ∑ v ∈ F, p v * r := by
          have hsub : (∑ v : V, p v * f1 v) = ∑ v ∈ A ∪ F, p v * f1 v :=
            (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by
              simp only [Finset.mem_union, not_or] at hv; simp [f1, hv.1, hv.2]).symm
          rw [hsub, Finset.sum_union hdisj_AF]
          congr 1
          · exact Finset.sum_congr rfl fun v hv => by simp [f1, hv]
          · exact Finset.sum_congr rfl fun v hv => by simp [f1, Finset.disjoint_right.mp hdisj_AF hv, hv]
        rw [h1, ← Finset.sum_mul]
        change α + mF * (t / mF) = 1 / 2
        field_simp [ne_of_gt hmF_pos]; dsimp only [t]; ring
      have hf2_sum : (∑ v : V, p v * f2 v) = 1 / 2 := by
        have h1 : (∑ v : V, p v * f2 v) = (∑ v ∈ J, p v) + ∑ v ∈ F, p v * q := by
          have hsub : (∑ v : V, p v * f2 v) = ∑ v ∈ J ∪ F, p v * f2 v :=
            (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by
              simp only [Finset.mem_union, not_or] at hv; simp [f2, hv.1, hv.2]).symm
          rw [hsub, Finset.sum_union hdisj_JF]
          congr 1
          · exact Finset.sum_congr rfl fun v hv => by simp [f2, hv]
          · exact Finset.sum_congr rfl fun v hv => by simp [f2, Finset.disjoint_right.mp hdisj_JF hv, hv]
        rw [h1, ← Finset.sum_mul]
        change mJ + mF * ((1 / 2 - mJ) / mF) = 1 / 2
        field_simp [ne_of_gt hmF_pos]; ring
      -- Convex combination: `q * (1 + r) * dirCost(p * f1) + r^2 * dirCost(p * f2) <= α * t`!
      -- Check coefficient sum: `q * (1 + r) + r^2 = (1 - r)*(1 + r) + r^2 = 1`!
      -- On every ordered edge `(u, v)`:
      -- `A × F` / `F × A`: `q*(1+r)*r = r*q + r^2*q` -> wait: check exact identity!
      -- `q*(1+r) * f1 u * f1 v + r^2 * f2 u * f2 v`:
      -- - `(A, A)` and `(J, J)`: 0 (independent)
      -- - `(A, J)` / `(J, A)`: 0 (neither `f1` nor `f2` supports both)
      -- - `(F, F)`: `q*(1+r)*r^2 + r^2*q^2 = r^2*q*(1 + r + q) = 2*r^2*q`!
      -- - `(F, J)` / `(J, F)`: `r^2*q`!
      -- - `(F, A)` / `(A, F)`: `q*(1+r)*r = r^2*q + r*q`!
      -- Total directed sum = `r^2*q * (2*∑_{F×F} + ∑_{F×J} + ∑_{J×F} + ∑_{F×A} + ∑_{A×F}) + r*q*(∑_{A×F} + ∑_{F×A})`
      -- `= 2*r^2*q * (∑_{x ∈ F} p x * deg_p(x)) + 2*r*q * (∑_{x ∈ A, y ∈ F} [x~y] p x p y)`
      -- `<= 2*r^2*q * (mF * α) + 2*r*q * (α * t) = 2*r*q*(r*mF*α + α*t) = 4*r*q*α*t <= α*t` (since `4*r*q <= (r+q)^2 = 1`)!!
      have hmix : q * (1 + r) * dirCost G (fun v => p v * f1 v) +
          r ^ 2 * dirCost G (fun v => p v * f2 v) ≤ α * t := by
        have hLHS : q * (1 + r) * dirCost G (fun v => p v * f1 v) +
            r ^ 2 * dirCost G (fun v => p v * f2 v) =
            r ^ 2 * q * ((∑ u ∈ F, ∑ v : V, if G.Adj u v then p u * p v else 0) +
                         (∑ u : V, ∑ v ∈ F, if G.Adj u v then p u * p v else 0)) +
            r * q * ((∑ u ∈ A, ∑ v ∈ F, if G.Adj u v then p u * p v else 0) +
                     (∑ u ∈ F, ∑ v ∈ A, if G.Adj u v then p u * p v else 0)) := by
          unfold dirCost
          have hr1_eq : ∀ (x : V → V → ℝ),
              (∑ u ∈ F, ∑ v : V, x u v) = ∑ u : V, ∑ v : V, if u ∈ F then x u v else 0 := fun x => by
            symm
            refine (Finset.sum_subset (Finset.subset_univ F) fun u _ hu =>
              Finset.sum_eq_zero fun v _ => by simp [hu]).symm.trans ?_
            exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => by simp [hu]
          have hr2_eq : ∀ (x : V → V → ℝ),
              (∑ u : V, ∑ v ∈ F, x u v) = ∑ u : V, ∑ v : V, if v ∈ F then x u v else 0 := fun x =>
            Finset.sum_congr rfl fun u _ =>
              ((Finset.sum_subset (Finset.subset_univ F) fun v _ hv => by simp [hv]).symm.trans
                (Finset.sum_congr rfl fun v hv => by simp [hv])).symm
          have hr3_eq : ∀ (x : V → V → ℝ),
              (∑ u ∈ A, ∑ v ∈ F, x u v) = ∑ u : V, ∑ v : V, if u ∈ A ∧ v ∈ F then x u v else 0 := fun x => by
            symm
            refine (Finset.sum_subset (Finset.subset_univ A) fun u _ hu =>
              Finset.sum_eq_zero fun v _ => by simp [hu]).symm.trans ?_
            exact Finset.sum_congr rfl fun u hu =>
              (Finset.sum_subset (Finset.subset_univ F) fun v _ hv => by simp [hv]).symm.trans
                (Finset.sum_congr rfl fun v hv => by simp [hu, hv])
          have hr4_eq : ∀ (x : V → V → ℝ),
              (∑ u ∈ F, ∑ v ∈ A, x u v) = ∑ u : V, ∑ v : V, if u ∈ F ∧ v ∈ A then x u v else 0 := fun x => by
            symm
            refine (Finset.sum_subset (Finset.subset_univ F) fun u _ hu =>
              Finset.sum_eq_zero fun v _ => by simp [hu]).symm.trans ?_
            exact Finset.sum_congr rfl fun u hu =>
              (Finset.sum_subset (Finset.subset_univ A) fun v _ hv => by simp [hv]).symm.trans
                (Finset.sum_congr rfl fun v hv => by simp [hu, hv])
          rw [hr1_eq, hr2_eq, hr3_eq, hr4_eq, mul_add (r ^ 2 * q), mul_add (r * q)]
          have hpull : ∀ (c : ℝ) (f : V → V → ℝ),
              c * ∑ u : V, ∑ v : V, f u v = ∑ u : V, ∑ v : V, c * f u v := fun c f => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
          rw [hpull, hpull, hpull, hpull, hpull, hpull]
          repeat rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          repeat rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hadj : G.Adj u v
          · rcases hpart_disj u with ⟨huA, huJ, huF⟩ | ⟨huA, huJ, huF⟩ | ⟨huA, huJ, huF⟩ <;>
              rcases hpart_disj v with ⟨hvA, hvJ, hvF⟩ | ⟨hvA, hvJ, hvF⟩ | ⟨hvA, hvJ, hvF⟩
            · exact (hA_ind u huA v hvA hadj).elim
            · simp [hadj, f1, f2, huA, huJ, huF, hvA, hvJ, hvF]
            · simp [hadj, f1, f2, huA, huJ, huF, hvA, hvJ, hvF]; ring
            · simp [hadj, f1, f2, huA, huJ, huF, hvA, hvJ, hvF]
            · exact (hJ_ind u huJ v hvJ hadj).elim
            · simp [hadj, f1, f2, huA, huJ, huF, hvA, hvJ, hvF]; ring
            · simp [hadj, f1, f2, huA, huJ, huF, hvA, hvJ, hvF]; ring
            · simp [hadj, f1, f2, huA, huJ, huF, hvA, hvJ, hvF]; ring
            · simp [hadj, f1, f2, huA, huJ, huF, hvA, hvJ, hvF]
              have h2 : 1 + r + q = 2 := by linarith
              calc q * (1 + r) * (p u * r * (p v * r)) + r ^ 2 * (p u * q * (p v * q))
                  = r ^ 2 * q * (1 + r + q) * (p u * p v) := by ring
                _ = r ^ 2 * q * 2 * (p u * p v) := by rw [h2]
                _ = r ^ 2 * q * (p u * p v) + r ^ 2 * q * (p u * p v) := by ring
          · simp [hadj]
        have hF_deg : (∑ u ∈ F, ∑ v : V, if G.Adj u v then p u * p v else 0) ≤ mF * α := by
          calc ∑ u ∈ F, ∑ v : V, (if G.Adj u v then p u * p v else 0)
              = ∑ u ∈ F, p u * ∑ v : V, if G.Adj u v then p v else 0 := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
            _ ≤ ∑ u ∈ F, p u * α := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hdeg_le u) (hp0 u)
            _ = mF * α := by rw [← Finset.sum_mul]
        have hF_deg2 : (∑ u : V, ∑ v ∈ F, if G.Adj u v then p u * p v else 0) =
            ∑ u ∈ F, ∑ v : V, if G.Adj u v then p u * p v else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases h : G.Adj v u
          · rw [if_pos h, if_pos h.symm, mul_comm]
          · have h' : ¬ G.Adj u v := fun huv => h huv.symm
            rw [if_neg h, if_neg h']
        have heFA : (∑ u ∈ F, ∑ v ∈ A, if G.Adj u v then p u * p v else 0) =
            ∑ u ∈ A, ∑ v ∈ F, if G.Adj u v then p u * p v else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases h : G.Adj v u
          · rw [if_pos h, if_pos h.symm, mul_comm]
          · have h' : ¬ G.Adj u v := fun huv => h huv.symm
            rw [if_neg h, if_neg h']
        rw [hLHS, hF_deg2, heFA]
        have hrmF : r * mF = t := by dsimp only [r]; field_simp [ne_of_gt hmF_pos]
        have h4rq : 4 * r * q ≤ 1 := by nlinarith [sq_nonneg (r - q)]
        have hr2q0 : 0 ≤ r ^ 2 * q := by positivity
        have hrq0 : 0 ≤ r * q := by positivity
        have hstep1 : r ^ 2 * q * (2 * (mF * α)) + r * q * (2 * (α * t)) = 4 * r * q * (α * t) := by
          have : r ^ 2 * q * (2 * (mF * α)) = 2 * r * q * ((r * mF) * α) := by ring
          rw [this, hrmF]; ring
        have hstep2 : r ^ 2 * q * ((∑ u ∈ F, ∑ v : V, if G.Adj u v then p u * p v else 0) +
              (∑ u ∈ F, ∑ v : V, if G.Adj u v then p u * p v else 0)) +
            r * q * ((∑ u ∈ A, ∑ v ∈ F, if G.Adj u v then p u * p v else 0) +
              (∑ u ∈ A, ∑ v ∈ F, if G.Adj u v then p u * p v else 0)) ≤
            r ^ 2 * q * (2 * (mF * α)) + r * q * (2 * (α * t)) := by
          linarith [mul_le_mul_of_nonneg_left (by linarith : (∑ u ∈ F, ∑ v : V, if G.Adj u v then p u * p v else 0) +
              (∑ u ∈ F, ∑ v : V, if G.Adj u v then p u * p v else 0) ≤ 2 * (mF * α)) hr2q0,
            mul_le_mul_of_nonneg_left (by linarith : (∑ u ∈ A, ∑ v ∈ F, if G.Adj u v then p u * p v else 0) +
              (∑ u ∈ A, ∑ v ∈ F, if G.Adj u v then p u * p v else 0) ≤ 2 * (α * t)) hrq0]
        nlinarith [mul_pos hα_pos ht_pos]
      have hcoef_sum : q * (1 + r) + r ^ 2 = 1 := by nlinarith
      by_cases h1le : dirCost G (fun v => p v * f1 v) ≤ α * t
      · refine ⟨f1, fun v => by dsimp only [f1]; split_ifs <;> linarith,
          fun v => by dsimp only [f1]; split_ifs <;> linarith, hf1_sum, ?_⟩
        dsimp only [t] at h1le; exact le_trans h1le hquad_mono
      · push_neg at h1le
        have h2le : dirCost G (fun v => p v * f2 v) ≤ α * t := by
          have hq1r_pos : 0 < q * (1 + r) := by positivity
          have hr2_pos : 0 < r ^ 2 := by positivity
          by_contra hgt; push_neg at hgt
          have h1' := mul_lt_mul_of_pos_left h1le hq1r_pos
          have h2' := mul_lt_mul_of_pos_left hgt hr2_pos
          have h3' : q * (1 + r) * (α * t) + r ^ 2 * (α * t) = α * t := by
            rw [← add_mul, hcoef_sum, one_mul]
          linarith
        refine ⟨f2, fun v => by dsimp only [f2]; split_ifs <;> linarith,
          fun v => by dsimp only [f2]; split_ifs <;> linarith, hf2_sum, ?_⟩
        dsimp only [t] at h2le; exact le_trans h2le hquad_mono

end CoreDefs
end OMA.BelowThird.LargeIndepExplicitHalves

/-
# Sparse Halves for Every Weighted Blow-Up of Every Andrasfai Graph

Self-contained elementary proof of Bedenknecht-Mota-Reiher-Schacht Theorem 1.2 for every
weighted blow-up of every Andrasfai graph `And(q)` (`q >= 1`, `N = 3*q + 2` vertices with
clockwise adjacency differences in `{q+1, ..., 2*q+1}`):

Every nonnegative weighting `w : Fin (3*q + 2) -> R` summing to `C > 0` has a fractional half
`f : Fin (3*q + 2) -> R` (`0 <= f i <= w i`, `∑ f = C / 2`) of unordered edge energy at most
`C^2 / 50`.

Proof overview (zero measure theory, zero integrals, zero compactness):
- Let `A` be the maximum weight of any `(q + 1)`-vertex consecutive independent arc.
- If `A >= (2/5) * C`, `weighted_indep_fractional_half` (from `LargeIndepExplicitHalves`)
  immediately gives undirected edge energy `<= C^2 / 50`.
- If `A < (2/5) * C`, `A^2 / 8 < C^2 / 50` strictly. Add a single tiny uniform perturbation
  `eps > 0` to each slot (placed on `[i, i + 1/6]`) and dummy mass `eps` on each gap
  `[i + 1/6, i + 1]`. The cumulative mass `Phi` on `[0, 4*N]` is strictly increasing and
  continuous. Applying `intermediate_value_Icc` with shift `L = q + 2/3` yields an arc `[x, y]`
  and shifted arc `[x + L, y + L]` both of `Phi`-mass `C'' / 2`. Their discrete `And(q)` energies
  sum to at most `(A' + N * eps)^2 / 4`, so one half has energy `<= (A' + N * eps)^2 / 8`.
  Clipping to `w` and adjusting mass to `C / 2` costs at most `2 * N * eps * C`, giving `<= C^2 / 50`.
-/

namespace OMA.BelowThird.AndrasfaiSparseHalf

open SimpleGraph Finset

section AndrasfaiGraph

/-- Adjacency of the Andrasfai graph `And(q)` on `3 * q + 2` vertices (`q >= 1`). -/
def andAdj (q : ℕ) (i j : Fin (3 * q + 2)) : Prop :=
  q + 1 ≤ (j.1 + (3 * q + 2) - i.1) % (3 * q + 2) ∧
  (j.1 + (3 * q + 2) - i.1) % (3 * q + 2) ≤ 2 * q + 1

instance (q : ℕ) : DecidableRel (andAdj q) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

lemma andAdj_irrefl (q : ℕ) (i : Fin (3 * q + 2)) : ¬ andAdj q i i := by
  unfold andAdj
  have h0 : (i.1 + (3 * q + 2) - i.1) % (3 * q + 2) = 0 := by
    rw [show i.1 + (3 * q + 2) - i.1 = 3 * q + 2 by omega, Nat.mod_self]
  rw [h0]; omega

private lemma nat_mod_add_cancel {N k x y : ℕ} (hN : 0 < N) (hx : x < N) (hy : y < N)
    (h : (k + x) % N = (k + y) % N) : x = y := by
  have hk : k % N < N := Nat.mod_lt k hN
  let r := k % N
  have hr : r < N := hk
  have h1 : (r + x) % N = (r + y) % N := by
    dsimp only [r]
    rw [Nat.add_mod (k % N), Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod (k % N) y, Nat.mod_mod, ← Nat.add_mod]
    exact h
  rcases lt_or_ge (r + x) N with c1 | c1 <;> rcases lt_or_ge (r + y) N with c2 | c2
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
  · rw [Nat.mod_eq_of_lt c1, show r + y = (r + y - N) + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show r + y - N < N by omega)] at h1; omega
  · rw [show r + x = (r + x - N) + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show r + x - N < N by omega), Nat.mod_eq_of_lt c2] at h1; omega
  · rw [show r + x = (r + x - N) + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show r + x - N < N by omega),
        show r + y = (r + y - N) + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show r + y - N < N by omega)] at h1; omega

private lemma nat_mod_sub_add (N k x : ℕ) (hk : k < N) :
    (k + (x + N - k) % N) % N = x % N := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show k + (x + N - k) = x + N by omega, Nat.add_mod_right]

private lemma nat_mod_tri_sum (N a b c : ℕ) :
    (a % N + b % N + c % N) % N = (a + b + c) % N := by
  have h1 : (a % N + b % N) % N = (a + b) % N := (Nat.add_mod a b N).symm
  rw [Nat.add_mod (a % N + b % N), h1, Nat.mod_mod, ← Nat.add_mod]

lemma andAdj_symm (q : ℕ) {i j : Fin (3 * q + 2)} (h : andAdj q i j) : andAdj q j i := by
  unfold andAdj at h ⊢
  let N := 3 * q + 2
  have hi : i.1 < N := i.2
  have hj : j.1 < N := j.2
  have h1_ge : q + 1 ≤ (j.1 + N - i.1) % N := h.1
  have h1_le : (j.1 + N - i.1) % N ≤ 2 * q + 1 := h.2
  have hsum : (j.1 + N - i.1) % N + (i.1 + N - j.1) % N = N := by
    by_cases hle : i.1 ≤ j.1
    · have h1 : (j.1 + N - i.1) % N = j.1 - i.1 := by
        rw [show j.1 + N - i.1 = (j.1 - i.1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hne : i.1 ≠ j.1 := by
        intro heq; rw [heq] at h1_ge; rw [heq, Nat.sub_self] at h1; omega
      have h2 : (i.1 + N - j.1) % N = i.1 + N - j.1 := Nat.mod_eq_of_lt (by omega)
      omega
    · have h1 : (j.1 + N - i.1) % N = j.1 + N - i.1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (i.1 + N - j.1) % N = i.1 - j.1 := by
        rw [show i.1 + N - j.1 = (i.1 - j.1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  change q + 1 ≤ (i.1 + N - j.1) % N ∧ (i.1 + N - j.1) % N ≤ 2 * q + 1
  omega

/-- The Andrasfai simple graph `And(q)` on `Fin (3 * q + 2)`. -/
def andGraph (q : ℕ) : SimpleGraph (Fin (3 * q + 2)) where
  Adj := andAdj q
  symm := ⟨fun _ _ h => andAdj_symm q h⟩
  loopless := ⟨andAdj_irrefl q⟩

instance (q : ℕ) : DecidableRel (andGraph q).Adj := fun _ _ => inferInstanceAs (Decidable (andAdj q _ _))

/-- Every Andrasfai graph `And(q)` is triangle-free! -/
lemma andGraph_cliqueFree3 (q : ℕ) : (andGraph q).CliqueFree 3 := by
  intro s hs
  rcases Finset.card_eq_three.mp hs.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have h1 : andAdj q a b := hs.1 (by simp) (by simp) hab
  have h2 : andAdj q b c := hs.1 (by simp) (by simp) hbc
  have h3 : andAdj q c a := hs.1 (by simp) (by simp) hac.symm
  unfold andAdj at h1 h2 h3
  let N := 3 * q + 2
  let d1 := (b.1 + N - a.1) % N
  let d2 := (c.1 + N - b.1) % N
  let d3 := (a.1 + N - c.1) % N
  have ha := a.2; have hb := b.2; have hc := c.2
  have hmod : (d1 + d2 + d3) % N = 0 := by
    have hsum_mod : ((b.1 + N - a.1) + (c.1 + N - b.1) + (a.1 + N - c.1)) % N = 0 := by
      have heq : (b.1 + N - a.1) + (c.1 + N - b.1) + (a.1 + N - c.1) = 3 * N := by omega
      rw [heq, Nat.mul_mod_left]
    calc (d1 + d2 + d3) % N
        = ((b.1 + N - a.1) % N + (c.1 + N - b.1) % N + (a.1 + N - c.1) % N) % N := rfl
      _ = ((b.1 + N - a.1) + (c.1 + N - b.1) + (a.1 + N - c.1)) % N := nat_mod_tri_sum N _ _ _
      _ = 0 := hsum_mod
  have h1' : q + 1 ≤ d1 ∧ d1 ≤ 2 * q + 1 := h1
  have h2' : q + 1 ≤ d2 ∧ d2 ≤ 2 * q + 1 := h2
  have h3' : q + 1 ≤ d3 ∧ d3 ≤ 2 * q + 1 := h3
  have hgt : N < d1 + d2 + d3 := by omega
  have hlt : d1 + d2 + d3 < 2 * N := by omega
  have hrem : (d1 + d2 + d3) % N = d1 + d2 + d3 - N := by
    calc (d1 + d2 + d3) % N = ((d1 + d2 + d3 - N) + N) % N := by congr 1; omega
      _ = (d1 + d2 + d3 - N) % N := Nat.add_mod_right _ _
      _ = d1 + d2 + d3 - N := Nat.mod_eq_of_lt (by omega)
  omega

/-- Consecutive `(q + 1)`-arc starting at `k : Fin (3 * q + 2)`. -/
def consecArc (q : ℕ) (k : Fin (3 * q + 2)) : Finset (Fin (3 * q + 2)) :=
  Finset.univ.filter fun j => (j.1 + (3 * q + 2) - k.1) % (3 * q + 2) < q + 1

/-- Every consecutive `(q + 1)`-arc is an independent set of `And(q)`! -/
lemma consecArc_indep (q : ℕ) (k : Fin (3 * q + 2)) :
    ∀ u ∈ consecArc q k, ∀ v ∈ consecArc q k, ¬ andAdj q u v := by
  intro u hu v hv huv
  have hu' : (u.1 + (3 * q + 2) - k.1) % (3 * q + 2) < q + 1 := (Finset.mem_filter.mp hu).2
  have hv' : (v.1 + (3 * q + 2) - k.1) % (3 * q + 2) < q + 1 := (Finset.mem_filter.mp hv).2
  unfold andAdj at huv
  let N := 3 * q + 2
  let du := (u.1 + N - k.1) % N
  let dv := (v.1 + N - k.1) % N
  have hk := k.2; have hu2 := u.2; have hv2 := v.2
  have hdu_lt : du < q + 1 := hu'
  have hdv_lt : dv < q + 1 := hv'
  have hdiff : (v.1 + N - u.1) % N = (dv + N - du) % N := by
    apply nat_mod_add_cancel (N := N) (k := u.1) (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    rw [nat_mod_sub_add N u.1 v.1 hu2]
    have hku : (k.1 + du) % N = u.1 % N := nat_mod_sub_add N k.1 u.1 hk
    have hkv : (k.1 + dv) % N = v.1 % N := nat_mod_sub_add N k.1 v.1 hk
    calc v.1 % N = (k.1 + dv) % N := hkv.symm
      _ = (k.1 + (du + (dv + N - du) % N) % N) % N := by
            rw [nat_mod_sub_add N du dv (by omega), Nat.add_mod k.1 (dv % N), Nat.mod_mod, ← Nat.add_mod]
      _ = ((k.1 + du) + (dv + N - du) % N) % N := by
            rw [Nat.add_mod k.1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      _ = (u.1 + (dv + N - du) % N) % N := by
            rw [Nat.add_mod (k.1 + du), hku, ← Nat.add_mod]
  have hbd : q + 1 ≤ (dv + N - du) % N ∧ (dv + N - du) % N ≤ 2 * q + 1 := by
    rw [← hdiff]; exact huv
  by_cases hle : du ≤ dv
  · rw [show dv + N - du = (dv - du) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hbd
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hbd
    omega

/-- The neighbourhood of vertex `v` in `And(q)` is EXACTLY `consecArc q ⟨(v + q + 1) % N⟩`! -/
lemma andAdj_iff_mem_consecArc (q : ℕ) (v j : Fin (3 * q + 2)) :
    andAdj q v j ↔ j ∈ consecArc q ⟨(v.1 + (q + 1)) % (3 * q + 2), Nat.mod_lt _ (by omega)⟩ := by
  let N := 3 * q + 2
  let k : Fin N := ⟨(v.1 + (q + 1)) % N, Nat.mod_lt _ (by omega)⟩
  simp only [andAdj, consecArc, Finset.mem_filter, Finset.mem_univ, true_and]
  have hv := v.2; have hj := j.2; have hk := k.2
  have hdk : (j.1 + N - k.1) % N = ((j.1 + N - v.1) % N + N - (q + 1)) % N := by
    apply nat_mod_add_cancel (N := N) (k := k.1) (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    rw [nat_mod_sub_add N k.1 j.1 hk]
    have h1 : (k.1 + ((j.1 + N - v.1) % N + N - (q + 1)) % N) % N =
        ((v.1 + (q + 1)) + ((j.1 + N - v.1) % N + N - (q + 1))) % N := by
      have hk_eq : k.1 = (v.1 + (q + 1)) % N := rfl
      rw [hk_eq, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, show v.1 + (q + 1) + ((j.1 + N - v.1) % N + N - (q + 1)) =
        (v.1 + (j.1 + N - v.1) % N) + N by omega, Nat.add_mod_right, nat_mod_sub_add N v.1 j.1 hv]
  change (q + 1 ≤ (j.1 + N - v.1) % N ∧ (j.1 + N - v.1) % N ≤ 2 * q + 1) ↔ (j.1 + N - k.1) % N < q + 1
  rw [hdk]
  set d := (j.1 + N - v.1) % N
  have hd : d < 3 * q + 2 := Nat.mod_lt _ (by omega)
  by_cases hge : q + 1 ≤ d
  · have hmod_d : (d + (3 * q + 2) - (q + 1)) % (3 * q + 2) = d - (q + 1) := by
      calc (d + (3 * q + 2) - (q + 1)) % (3 * q + 2)
          = ((d - (q + 1)) + (3 * q + 2)) % (3 * q + 2) := by congr 1; omega
        _ = (d - (q + 1)) % (3 * q + 2) := Nat.add_mod_right _ _
        _ = d - (q + 1) := Nat.mod_eq_of_lt (by omega)
    change (q + 1 ≤ d ∧ d ≤ 2 * q + 1) ↔ (d + (3 * q + 2) - (q + 1)) % (3 * q + 2) < q + 1
    rw [hmod_d]; omega
  · have hmod_d : (d + (3 * q + 2) - (q + 1)) % (3 * q + 2) = d + (3 * q + 2) - (q + 1) :=
      Nat.mod_eq_of_lt (by omega)
    change (q + 1 ≤ d ∧ d ≤ 2 * q + 1) ↔ (d + (3 * q + 2) - (q + 1)) % (3 * q + 2) < q + 1
    rw [hmod_d]; omega

end AndrasfaiGraph

noncomputable section

section PiecewiseLinearCircle

/-- Fraction of `[t, t + 1/6]` inside `[a, b]`. -/
def slotFracOn (t a b : ℝ) : ℝ :=
  6 * max 0 (min (t + 1 / 6) b - max t a)

/-- Fraction of `[t + 1/6, t + 1]` inside `[a, b]`. -/
def gapFracOn (t a b : ℝ) : ℝ :=
  (6 / 5 : ℝ) * max 0 (min (t + 1) b - max (t + 1 / 6) a)

private lemma interval_overlap_add (l u a b c : ℝ) (_hlu : l ≤ u) (hab : a ≤ b) (hbc : b ≤ c) :
    max 0 (min u b - max l a) + max 0 (min u c - max l b) = max 0 (min u c - max l a) := by
  by_cases h1 : b ≤ l
  · have hm1 : min u b - max l a ≤ 0 := by linarith [min_le_right u b, le_max_left l a]
    have hm2 : max l b = l := max_eq_left h1
    have hm3 : max l a = l := max_eq_left (le_trans hab h1)
    rw [max_eq_left hm1, zero_add, hm2, hm3]
  · push Not at h1
    by_cases h2 : u ≤ b
    · have hm1 : min u b = u := min_eq_left h2
      have hm2 : min u c = u := min_eq_left (le_trans h2 hbc)
      have hm3 : min u c - max l b ≤ 0 := by linarith [min_le_left u c, le_max_right l b]
      rw [max_eq_left hm3, hm1, hm2, add_zero]
    · push Not at h2
      have hm1 : min u b = b := min_eq_right (le_of_lt h2)
      have hm2 : max l b = b := max_eq_right (le_of_lt h1)
      have hge1 : 0 ≤ b - max l a := by
        rw [sub_nonneg]; exact max_le (le_of_lt h1) hab
      have hge2 : 0 ≤ min u c - b := by
        rw [sub_nonneg]; exact le_min (le_of_lt h2) hbc
      have hge3 : 0 ≤ min u c - max l a := by linarith
      rw [hm1, hm2, max_eq_right hge1, max_eq_right hge2, max_eq_right hge3]; ring

lemma slotFracOn_add (t a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    slotFracOn t a b + slotFracOn t b c = slotFracOn t a c := by
  unfold slotFracOn; rw [← mul_add, interval_overlap_add t (t + 1 / 6) a b c (by linarith) hab hbc]

lemma gapFracOn_add (t a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    gapFracOn t a b + gapFracOn t b c = gapFracOn t a c := by
  unfold gapFracOn; rw [← mul_add, interval_overlap_add (t + 1 / 6) (t + 1) a b c (by linarith) hab hbc]

lemma slotFracOn_nonneg (t a b : ℝ) : 0 ≤ slotFracOn t a b := by
  unfold slotFracOn; exact mul_nonneg (by norm_num) (le_max_left _ _)

lemma slotFracOn_le_one (t a b : ℝ) : slotFracOn t a b ≤ 1 := by
  unfold slotFracOn
  have h1 : min (t + 1 / 6) b - max t a ≤ 1 / 6 := by
    linarith [min_le_left (t + 1 / 6) b, le_max_left t a]
  have h2 : max 0 (min (t + 1 / 6) b - max t a) ≤ 1 / 6 := max_le (by norm_num) h1
  linarith

lemma slotFracOn_eq_zero_of_le (t a b : ℝ) (h : b ≤ t ∨ t + 1 / 6 ≤ a) : slotFracOn t a b = 0 := by
  unfold slotFracOn
  have hle : min (t + 1 / 6) b - max t a ≤ 0 := by
    rcases h with hb | ha
    · linarith [min_le_right (t + 1 / 6) b, le_max_left t a]
    · linarith [min_le_left (t + 1 / 6) b, le_max_right t a]
  rw [max_eq_left hle, mul_zero]

lemma slotFracOn_eq_one_of_sub (t a b : ℝ) (ha : a ≤ t) (hb : t + 1 / 6 ≤ b) : slotFracOn t a b = 1 := by
  unfold slotFracOn
  rw [min_eq_left hb, max_eq_left ha]
  norm_num

lemma slotFracOn_pos_iff (t a b : ℝ) : 0 < slotFracOn t a b ↔ t < b ∧ a < t + 1 / 6 ∧ a < b := by
  unfold slotFracOn
  constructor
  · intro h
    have hm : 0 < max 0 (min (t + 1 / 6) b - max t a) := by linarith
    have hp : 0 < min (t + 1 / 6) b - max t a := by
      by_contra hle; push Not at hle; rw [max_eq_left hle] at hm; linarith
    have hlt := lt_min_iff.mp (sub_pos.mp hp)
    exact ⟨(max_lt_iff.mp hlt.2).1, (max_lt_iff.mp hlt.1).2, (max_lt_iff.mp hlt.2).2⟩
  · rintro ⟨h1, h2, h3⟩
    have hp : 0 < min (t + 1 / 6) b - max t a := by
      rw [sub_pos, lt_min_iff, max_lt_iff, max_lt_iff]
      exact ⟨⟨by linarith, h2⟩, ⟨h1, h3⟩⟩
    rw [max_eq_right (le_of_lt hp)]; linarith

lemma gapFracOn_nonneg (t a b : ℝ) : 0 ≤ gapFracOn t a b := by
  unfold gapFracOn; exact mul_nonneg (by norm_num) (le_max_left _ _)

lemma gapFracOn_le_one (t a b : ℝ) : gapFracOn t a b ≤ 1 := by
  unfold gapFracOn
  have h1 : min (t + 1) b - max (t + 1 / 6) a ≤ 5 / 6 := by
    linarith [min_le_left (t + 1) b, le_max_left (t + 1 / 6) a]
  have h2 : max 0 (min (t + 1) b - max (t + 1 / 6) a) ≤ 5 / 6 := max_le (by norm_num) h1
  linarith

lemma gapFracOn_eq_zero_of_le (t a b : ℝ) (h : b ≤ t + 1 / 6 ∨ t + 1 ≤ a) : gapFracOn t a b = 0 := by
  unfold gapFracOn
  have hle : min (t + 1) b - max (t + 1 / 6) a ≤ 0 := by
    rcases h with hb | ha
    · linarith [min_le_right (t + 1) b, le_max_left (t + 1 / 6) a]
    · linarith [min_le_left (t + 1) b, le_max_right (t + 1 / 6) a]
  rw [max_eq_left hle, mul_zero]

lemma gapFracOn_eq_one_of_sub (t a b : ℝ) (ha : a ≤ t + 1 / 6) (hb : t + 1 ≤ b) : gapFracOn t a b = 1 := by
  unfold gapFracOn
  rw [min_eq_left hb, max_eq_left ha]
  norm_num

/-- Total overlap fraction of periodic slot `i : Fin (3*q + 2)` (copies `k = 0, 1, 2, 3`) with `[a, b]`. -/
def circSlot (q : ℕ) (i : Fin (3 * q + 2)) (a b : ℝ) : ℝ :=
  ∑ k : Fin 4, slotFracOn ((k.1 * (3 * q + 2) + i.1 : ℕ) : ℝ) a b

/-- Total overlap fraction of periodic gap `i : Fin (3*q + 2)` (copies `k = 0, 1, 2, 3`) with `[a, b]`. -/
def circGap (q : ℕ) (i : Fin (3 * q + 2)) (a b : ℝ) : ℝ :=
  ∑ k : Fin 4, gapFracOn ((k.1 * (3 * q + 2) + i.1 : ℕ) : ℝ) a b

/-- Cumulative piecewise-linear mass `Phi` on `[0, 4*N]` with perturbed slot weights `w'` and gap weight `η`. -/
def circPhi (q : ℕ) (w' : Fin (3 * q + 2) → ℝ) (η x : ℝ) : ℝ :=
  (∑ i : Fin (3 * q + 2), w' i * circSlot q i 0 x) + η * ∑ i : Fin (3 * q + 2), circGap q i 0 x

lemma circSlot_add (q : ℕ) (i : Fin (3 * q + 2)) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    circSlot q i a b + circSlot q i b c = circSlot q i a c := by
  unfold circSlot; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => slotFracOn_add _ a b c hab hbc

lemma circGap_add (q : ℕ) (i : Fin (3 * q + 2)) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    circGap q i a b + circGap q i b c = circGap q i a c := by
  unfold circGap; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => gapFracOn_add _ a b c hab hbc

lemma circPhi_sub (q : ℕ) (w' : Fin (3 * q + 2) → ℝ) (η : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    circPhi q w' η b - circPhi q w' η a =
      (∑ i : Fin (3 * q + 2), w' i * circSlot q i a b) + η * ∑ i : Fin (3 * q + 2), circGap q i a b := by
  unfold circPhi
  have h1 : (∑ i : Fin (3 * q + 2), w' i * circSlot q i 0 a) +
      (∑ i : Fin (3 * q + 2), w' i * circSlot q i a b) =
      ∑ i : Fin (3 * q + 2), w' i * circSlot q i 0 b := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_add, circSlot_add q i ha hab]
  have h2 : (∑ i : Fin (3 * q + 2), circGap q i 0 a) +
      (∑ i : Fin (3 * q + 2), circGap q i a b) =
      ∑ i : Fin (3 * q + 2), circGap q i 0 b := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => circGap_add q i ha hab
  have h2' := congrArg (η * ·) h2
  linarith [h1, h2']

lemma circPhi_continuous (q : ℕ) (w' : Fin (3 * q + 2) → ℝ) (η : ℝ) :
    Continuous (circPhi q w' η) := by
  unfold circPhi circSlot circGap slotFracOn gapFracOn
  fun_prop

/-- Periodicity on `[0, 3*N]`: `circSlot q i a (a + N) = 1` and `circGap q i a (a + N) = 1`! -/
lemma circSlot_full_period (q : ℕ) (i : Fin (3 * q + 2)) {a : ℝ} (ha0 : 0 ≤ a)
    (ha3 : a ≤ 3 * ((3 * q + 2 : ℕ) : ℝ)) :
    circSlot q i a (a + ((3 * q + 2 : ℕ) : ℝ)) = 1 := by
  let N : ℕ := 3 * q + 2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpair : ∀ t : ℝ, a ≤ t + (N : ℝ) → t ≤ a →
      slotFracOn t a (a + (N : ℝ)) + slotFracOn (t + (N : ℝ)) a (a + (N : ℝ)) = 1 := fun t hle1 hle2 => by
    by_cases h1 : t + 1 / 6 ≤ a
    · rw [slotFracOn_eq_zero_of_le t a _ (Or.inr h1), zero_add]
      exact slotFracOn_eq_one_of_sub (t + N) a (a + N) (by linarith) (by linarith)
    · push Not at h1
      unfold slotFracOn
      have ha1 : min (t + 1 / 6) (a + N) = t + 1 / 6 := min_eq_left (by linarith)
      have ha2 : max t a = a := max_eq_right hle2
      have ha3' : min (t + N + 1 / 6) (a + N) = a + N := min_eq_right (by linarith)
      have ha4 : max (t + N) a = t + N := max_eq_left hle1
      rw [ha1, ha2, ha3', ha4,
          max_eq_right (show 0 ≤ t + 1 / 6 - a by linarith),
          max_eq_right (show 0 ≤ a + N - (t + N) by linarith)]
      ring
  unfold circSlot
  rw [Fin.sum_univ_four]
  let r0 : ℝ := (i.1 : ℝ)
  have hi_lt : r0 + 1 ≤ (N : ℝ) := by
    have : (i.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show i.1 + 1 ≤ N by omega)
    exact this
  have hi_nn : 0 ≤ r0 := by positivity
  have hcast : ((0 * N + i.1 : ℕ) : ℝ) = r0 ∧
               ((1 * N + i.1 : ℕ) : ℝ) = r0 + (N : ℝ) ∧
               ((2 * N + i.1 : ℕ) : ℝ) = r0 + 2 * (N : ℝ) ∧
               ((3 * N + i.1 : ℕ) : ℝ) = r0 + 3 * (N : ℝ) := by
    refine ⟨by simp [r0], by push_cast [r0]; ring, by push_cast [r0]; ring, by push_cast [r0]; ring⟩
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  change slotFracOn ((0 * N + i.1 : ℕ) : ℝ) a (a + N) + slotFracOn ((1 * N + i.1 : ℕ) : ℝ) a (a + N) +
    slotFracOn ((2 * N + i.1 : ℕ) : ℝ) a (a + N) + slotFracOn ((3 * N + i.1 : ℕ) : ℝ) a (a + N) = 1
  rw [hcast.1, hcast.2.1, hcast.2.2.1, hcast.2.2.2]
  by_cases c0 : a < r0
  · rw [slotFracOn_eq_one_of_sub r0 a (a + N) (le_of_lt c0) (by linarith),
        slotFracOn_eq_zero_of_le (r0 + N) a (a + N) (Or.inl (by linarith)),
        slotFracOn_eq_zero_of_le (r0 + 2 * N) a (a + N) (Or.inl (by linarith)),
        slotFracOn_eq_zero_of_le (r0 + 3 * N) a (a + N) (Or.inl (by linarith))]
    ring
  · push Not at c0
    by_cases c1 : a < r0 + N
    · rw [slotFracOn_eq_zero_of_le (r0 + 2 * N) a (a + N) (Or.inl (by linarith)),
          slotFracOn_eq_zero_of_le (r0 + 3 * N) a (a + N) (Or.inl (by linarith))]
      linarith [hpair r0 (le_of_lt c1) c0]
    · push Not at c1
      by_cases c2 : a < r0 + 2 * N
      · rw [slotFracOn_eq_zero_of_le r0 a (a + N) (Or.inr (by linarith)),
            slotFracOn_eq_zero_of_le (r0 + 3 * N) a (a + N) (Or.inl (by linarith))]
        have hp := hpair (r0 + N) (by linarith) c1
        rw [show r0 + N + N = r0 + 2 * N by ring] at hp
        linarith
      · push Not at c2
        rw [slotFracOn_eq_zero_of_le r0 a (a + N) (Or.inr (by linarith)),
            slotFracOn_eq_zero_of_le (r0 + N) a (a + N) (Or.inr (by linarith))]
        have hp := hpair (r0 + 2 * N) (by linarith) c2
        rw [show r0 + 2 * N + N = r0 + 3 * N by ring] at hp
        linarith

lemma circGap_full_period (q : ℕ) (i : Fin (3 * q + 2)) {a : ℝ} (ha0 : 0 ≤ a)
    (ha3 : a ≤ 3 * ((3 * q + 2 : ℕ) : ℝ)) :
    circGap q i a (a + ((3 * q + 2 : ℕ) : ℝ)) = 1 := by
  let N : ℕ := 3 * q + 2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpair : ∀ t : ℝ, a ≤ t + (N : ℝ) + 1 / 6 → t + 1 / 6 ≤ a →
      gapFracOn t a (a + (N : ℝ)) + gapFracOn (t + (N : ℝ)) a (a + (N : ℝ)) = 1 := fun t hle1 hle2 => by
    by_cases h1 : t + 1 ≤ a
    · rw [gapFracOn_eq_zero_of_le t a _ (Or.inr h1), zero_add]
      exact gapFracOn_eq_one_of_sub (t + N) a (a + N) (by linarith) (by linarith)
    · push Not at h1
      unfold gapFracOn
      have ha1 : min (t + 1) (a + N) = t + 1 := min_eq_left (by linarith)
      have ha2 : max (t + 1 / 6) a = a := max_eq_right hle2
      have ha3' : min (t + N + 1) (a + N) = a + N := min_eq_right (by linarith)
      have ha4 : max (t + N + 1 / 6) a = t + N + 1 / 6 := max_eq_left hle1
      rw [ha1, ha2, ha3', ha4,
          max_eq_right (show 0 ≤ t + 1 - a by linarith),
          max_eq_right (show 0 ≤ a + N - (t + N + 1 / 6) by linarith)]
      ring
  unfold circGap
  rw [Fin.sum_univ_four]
  let r0 : ℝ := (i.1 : ℝ)
  have hi_lt : r0 + 1 ≤ (N : ℝ) := by
    have : (i.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show i.1 + 1 ≤ N by omega)
    exact this
  have hi_nn : 0 ≤ r0 := by positivity
  have hcast : ((0 * N + i.1 : ℕ) : ℝ) = r0 ∧
               ((1 * N + i.1 : ℕ) : ℝ) = r0 + (N : ℝ) ∧
               ((2 * N + i.1 : ℕ) : ℝ) = r0 + 2 * (N : ℝ) ∧
               ((3 * N + i.1 : ℕ) : ℝ) = r0 + 3 * (N : ℝ) := by
    refine ⟨by simp [r0], by push_cast [r0]; ring, by push_cast [r0]; ring, by push_cast [r0]; ring⟩
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  change gapFracOn ((0 * N + i.1 : ℕ) : ℝ) a (a + N) + gapFracOn ((1 * N + i.1 : ℕ) : ℝ) a (a + N) +
    gapFracOn ((2 * N + i.1 : ℕ) : ℝ) a (a + N) + gapFracOn ((3 * N + i.1 : ℕ) : ℝ) a (a + N) = 1
  rw [hcast.1, hcast.2.1, hcast.2.2.1, hcast.2.2.2]
  by_cases c0 : a < r0 + 1 / 6
  · rw [gapFracOn_eq_one_of_sub r0 a (a + N) (le_of_lt c0) (by linarith),
        gapFracOn_eq_zero_of_le (r0 + N) a (a + N) (Or.inl (by linarith)),
        gapFracOn_eq_zero_of_le (r0 + 2 * N) a (a + N) (Or.inl (by linarith)),
        gapFracOn_eq_zero_of_le (r0 + 3 * N) a (a + N) (Or.inl (by linarith))]
    ring
  · push Not at c0
    by_cases c1 : a < r0 + N + 1 / 6
    · rw [gapFracOn_eq_zero_of_le (r0 + 2 * N) a (a + N) (Or.inl (by linarith)),
          gapFracOn_eq_zero_of_le (r0 + 3 * N) a (a + N) (Or.inl (by linarith))]
      linarith [hpair r0 (le_of_lt c1) c0]
    · push Not at c1
      by_cases c2 : a < r0 + 2 * N + 1 / 6
      · rw [gapFracOn_eq_zero_of_le r0 a (a + N) (Or.inr (by linarith)),
            gapFracOn_eq_zero_of_le (r0 + 3 * N) a (a + N) (Or.inl (by linarith))]
        have hp := hpair (r0 + N) (by linarith) c1
        rw [show r0 + N + N = r0 + 2 * N by ring] at hp
        linarith
      · push Not at c2
        rw [gapFracOn_eq_zero_of_le r0 a (a + N) (Or.inr (by linarith)),
            gapFracOn_eq_zero_of_le (r0 + N) a (a + N) (Or.inr (by linarith))]
        have hp := hpair (r0 + 2 * N) (by linarith) c2
        rw [show r0 + 2 * N + N = r0 + 3 * N by ring] at hp
        linarith

/-- `circPhi` increases strictly on `[0, 4*N]` whenever `w' i > 0` and `η > 0`! -/
lemma circPhi_strictMono_on (q : ℕ) {w' : Fin (3 * q + 2) → ℝ} {η : ℝ}
    (hw' : ∀ i, 0 < w' i) (hη : 0 < η) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb4 : b ≤ 4 * ((3 * q + 2 : ℕ) : ℝ)) :
    circPhi q w' η a < circPhi q w' η b := by
  let N : ℕ := 3 * q + 2
  rw [← sub_pos, circPhi_sub q w' η ha0 (le_of_lt hab)]
  -- Pick integer `m = ⌊a⌋` (`0 <= m < 4*N`)!
  set m : ℕ := Int.toNat ⌊a⌋
  have hm_le : (m : ℝ) ≤ a := by
    have hfl : (0 : ℤ) ≤ ⌊a⌋ := Int.floor_nonneg.mpr ha0
    have := Int.floor_le a
    have hcast : (m : ℝ) = (⌊a⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hfl
    linarith
  have ha_lt : a < (m : ℝ) + 1 := by
    have hfl : (0 : ℤ) ≤ ⌊a⌋ := Int.floor_nonneg.mpr ha0
    have := Int.lt_floor_add_one a
    have hcast : (m : ℝ) = (⌊a⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hfl
    linarith
  have hm_lt : m < 4 * N := by
    by_contra hge
    have hge_r : (4 * N : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 4 * N ≤ m by omega)
    have : (4 * N : ℝ) = 4 * (N : ℝ) := by ring
    linarith
  let k0 : Fin 4 := ⟨m / N, Nat.div_lt_of_lt_mul (by omega : m < N * 4)⟩
  let i0 : Fin (3 * q + 2) := ⟨m % N, Nat.mod_lt _ (by omega)⟩
  have hki : ((k0.1 * N + i0.1 : ℕ) : ℝ) = (m : ℝ) := by
    have : k0.1 * N + i0.1 = m := by
      dsimp only [k0, i0]; rw [Nat.mul_comm]; exact Nat.div_add_mod m N
    exact_mod_cast this
  have hslot_nn : 0 ≤ ∑ i : Fin (3 * q + 2), w' i * circSlot q i a b :=
    Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hw' i))
      (Finset.sum_nonneg fun k _ => slotFracOn_nonneg _ a b)
  have hgap_nn : 0 ≤ ∑ i : Fin (3 * q + 2), circGap q i a b :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => gapFracOn_nonneg _ a b
  by_cases ha_slot : a < (m : ℝ) + 1 / 6
  · have hpos : 0 < slotFracOn (m : ℝ) a b := (slotFracOn_pos_iff (m : ℝ) a b).mpr ⟨by linarith, ha_slot, hab⟩
    have hle1 : slotFracOn (m : ℝ) a b ≤ circSlot q i0 a b := by
      unfold circSlot
      have := Finset.single_le_sum (f := fun k : Fin 4 => slotFracOn ((k.1 * (3 * q + 2) + i0.1 : ℕ) : ℝ) a b)
        (fun k _ => slotFracOn_nonneg _ a b) (Finset.mem_univ k0)
      rw [hki] at this; exact this
    have hle2 : w' i0 * circSlot q i0 a b ≤ ∑ i : Fin (3 * q + 2), w' i * circSlot q i a b :=
      Finset.single_le_sum (f := fun i : Fin (3 * q + 2) => w' i * circSlot q i a b)
        (fun i _ => mul_nonneg (le_of_lt (hw' i))
          (Finset.sum_nonneg fun k _ => slotFracOn_nonneg _ a b)) (Finset.mem_univ i0)
    have h1 : 0 < w' i0 * circSlot q i0 a b := mul_pos (hw' i0) (lt_of_lt_of_le hpos hle1)
    nlinarith only [h1, hle2, hgap_nn, hη]
  · push Not at ha_slot
    have hpos : 0 < gapFracOn (m : ℝ) a b := by
      unfold gapFracOn
      have hp : 0 < min ((m : ℝ) + 1) b - max ((m : ℝ) + 1 / 6) a := by
        rw [sub_pos, lt_min_iff, max_lt_iff, max_lt_iff]
        exact ⟨⟨by linarith, ha_lt⟩, ⟨by linarith, hab⟩⟩
      rw [max_eq_right (le_of_lt hp)]; linarith
    have hle1 : gapFracOn (m : ℝ) a b ≤ circGap q i0 a b := by
      unfold circGap
      have := Finset.single_le_sum (f := fun k : Fin 4 => gapFracOn ((k.1 * (3 * q + 2) + i0.1 : ℕ) : ℝ) a b)
        (fun k _ => gapFracOn_nonneg _ a b) (Finset.mem_univ k0)
      rw [hki] at this; exact this
    have hle2 : circGap q i0 a b ≤ ∑ i : Fin (3 * q + 2), circGap q i a b :=
      Finset.single_le_sum (f := fun i : Fin (3 * q + 2) => circGap q i a b)
        (fun i _ => Finset.sum_nonneg fun k _ => gapFracOn_nonneg _ a b) (Finset.mem_univ i0)
    nlinarith only [hpos, hle1, hle2, hslot_nn, hη]

/-- Any arc `[a, b]` of length `<= q + 1` in `[0, 4*N]` has `w'`-mass at most the maximum
`(q + 1)`-consecutive-arc weight `A'`! -/
lemma circSlot_short_arc_le (q : ℕ) {w' : Fin (3 * q + 2) → ℝ} (hw' : ∀ i, 0 ≤ w' i)
    {A' : ℝ} (hA' : ∀ k : Fin (3 * q + 2), (∑ i ∈ consecArc q k, w' i) ≤ A')
    {a b : ℝ} (ha0 : 0 ≤ a) (_hab : a ≤ b) (hlen : b - a ≤ (q + 1 : ℝ))
    (_hb4 : b ≤ 4 * ((3 * q + 2 : ℕ) : ℝ)) :
    (∑ i : Fin (3 * q + 2), w' i * circSlot q i a b) ≤ A' := by
  let N : ℕ := 3 * q + 2
  set m : ℕ := Int.toNat ⌊a⌋
  have hm_le : (m : ℝ) ≤ a := by
    have hfl : (0 : ℤ) ≤ ⌊a⌋ := Int.floor_nonneg.mpr ha0
    have hcast : (m : ℝ) = (⌊a⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hfl
    linarith [Int.floor_le a]
  have ha_lt : a < (m : ℝ) + 1 := by
    have hfl : (0 : ℤ) ≤ ⌊a⌋ := Int.floor_nonneg.mpr ha0
    have hcast : (m : ℝ) = (⌊a⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hfl
    linarith [Int.lt_floor_add_one a]
  set t : ℝ := min (6 * (a - (m : ℝ))) 1
  have ht0 : 0 ≤ t := le_min (by linarith) (by norm_num)
  have ht1 : t ≤ 1 := min_le_right _ _
  let k0 : Fin N := ⟨m % N, Nat.mod_lt _ (by omega)⟩
  let k1 : Fin N := ⟨(m + 1) % N, Nat.mod_lt _ (by omega)⟩
  have hpt : ∀ i : Fin N,
      circSlot q i a b ≤ (if i ∈ consecArc q k0 then 1 - t else 0) + (if i ∈ consecArc q k1 then t else 0) := by
    intro i
    have huniq : ∀ k1' k2' : Fin 4,
        0 < slotFracOn ((k1'.1 * N + i.1 : ℕ) : ℝ) a b →
        0 < slotFracOn ((k2'.1 * N + i.1 : ℕ) : ℝ) a b → k1' = k2' := by
      intro k1' k2' hp1 hp2
      rw [slotFracOn_pos_iff] at hp1 hp2
      by_contra hne
      have hdiff : N ≤ (k1'.1 * N + i.1) - (k2'.1 * N + i.1) ∨ N ≤ (k2'.1 * N + i.1) - (k1'.1 * N + i.1) := by
        have hne' : k1'.1 ≠ k2'.1 := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · right
          have h1 : k1'.1 + 1 ≤ k2'.1 := hlt
          have h2 : (k1'.1 + 1) * N ≤ k2'.1 * N := Nat.mul_le_mul_right N h1
          rw [Nat.add_mul, Nat.one_mul] at h2; omega
        · left
          have h1 : k2'.1 + 1 ≤ k1'.1 := hgt
          have h2 : (k2'.1 + 1) * N ≤ k1'.1 * N := Nat.mul_le_mul_right N h1
          rw [Nat.add_mul, Nat.one_mul] at h2; omega
      have hN_gt : (q + 1 : ℝ) + 1 / 6 < (N : ℝ) := by
        have : (q + 1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show q + 2 ≤ N by omega)
        linarith
      rcases hdiff with hd | hd
      · have : (N : ℝ) ≤ ((k1'.1 * N + i.1 : ℕ) : ℝ) - ((k2'.1 * N + i.1 : ℕ) : ℝ) := by
          have hle : k2'.1 * N + i.1 ≤ k1'.1 * N + i.1 := by omega
          have := (Nat.cast_sub hle (R := ℝ))
          have h1 : (N : ℝ) ≤ (((k1'.1 * N + i.1) - (k2'.1 * N + i.1) : ℕ) : ℝ) := by exact_mod_cast hd
          linarith
        linarith
      · have : (N : ℝ) ≤ ((k2'.1 * N + i.1 : ℕ) : ℝ) - ((k1'.1 * N + i.1 : ℕ) : ℝ) := by
          have hle : k1'.1 * N + i.1 ≤ k2'.1 * N + i.1 := by omega
          have := (Nat.cast_sub hle (R := ℝ))
          have h1 : (N : ℝ) ≤ (((k2'.1 * N + i.1) - (k1'.1 * N + i.1) : ℕ) : ℝ) := by exact_mod_cast hd
          linarith
        linarith
    by_cases hex : ∃ k : Fin 4, 0 < slotFracOn ((k.1 * N + i.1 : ℕ) : ℝ) a b
    · rcases hex with ⟨k, hk_pos⟩
      have hcirc_eq : circSlot q i a b = slotFracOn ((k.1 * N + i.1 : ℕ) : ℝ) a b := by
        unfold circSlot
        rw [Finset.sum_eq_single k]
        · intro k' _ hne
          by_contra hnz
          have hp : 0 < slotFracOn ((k'.1 * N + i.1 : ℕ) : ℝ) a b :=
            lt_of_le_of_ne (slotFracOn_nonneg _ a b) (Ne.symm hnz)
          exact hne (huniq k' k hp hk_pos)
        · intro h; exact (h (Finset.mem_univ k)).elim
      rw [hcirc_eq]
      set r : ℕ := k.1 * N + i.1
      have hr_pos := (slotFracOn_pos_iff (r : ℝ) a b).mp hk_pos
      have hm_le_r : m ≤ r := by
        by_contra hlt
        have : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show r + 1 ≤ m by omega)
        linarith
      have hr_le_mq1 : r ≤ m + q + 1 := by
        by_contra hgt
        have : (m : ℝ) + (q + 1 : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (show m + q + 2 ≤ r by omega)
        linarith
      have hmod_r : ∀ s : ℕ, s ≤ q + 1 → r = m + s →
          ((i.1 + N - k0.1) % N = s) ∧
          (s ≥ 1 → (i.1 + N - k1.1) % N = s - 1) := by
        intro s hs hreq
        have hi_mod : i.1 % N = (m + s) % N := by
          have : (k.1 * N + i.1) % N = i.1 % N := by rw [Nat.mul_comm, Nat.mul_add_mod]
          rw [← this]; exact congrArg (· % N) hreq
        have h1 : (i.1 + N - k0.1) % N = s := by
          apply nat_mod_add_cancel (N := N) (k := k0.1) (by omega) (Nat.mod_lt _ (by omega)) (by omega)
          rw [nat_mod_sub_add N k0.1 i.1 k0.2]
          have hk0 : k0.1 = m % N := rfl
          rw [hk0, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hi_mod]
        refine ⟨h1, fun hs1 => ?_⟩
        apply nat_mod_add_cancel (N := N) (k := k1.1) (by omega) (Nat.mod_lt _ (by omega)) (by omega)
        rw [nat_mod_sub_add N k1.1 i.1 k1.2]
        have hk1 : k1.1 = (m + 1) % N := rfl
        rw [hk1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show m + 1 + (s - 1) = m + s by omega, ← hi_mod]
      by_cases hr0 : r = m
      · have hmem0 : i ∈ consecArc q k0 := by
          simp only [consecArc, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(hmod_r 0 (by omega) (by omega)).1]; omega
        have hle_1mt : slotFracOn (r : ℝ) a b ≤ 1 - t := by
          rw [hr0]; unfold slotFracOn
          have h1 : min ((m : ℝ) + 1 / 6) b - max (m : ℝ) a ≤ (m : ℝ) + 1 / 6 - a := by
            linarith [min_le_left ((m : ℝ) + 1 / 6) b, le_max_right (m : ℝ) a]
          have h2 : 6 * max 0 (min ((m : ℝ) + 1 / 6) b - max (m : ℝ) a) ≤ 1 - t := by
            by_cases h6 : 6 * (a - (m : ℝ)) ≤ 1
            · rw [show t = 6 * (a - (m : ℝ)) from min_eq_left h6]
              have : max 0 (min ((m : ℝ) + 1 / 6) b - max (m : ℝ) a) ≤ (m : ℝ) + 1 / 6 - a :=
                max_le (by linarith) h1
              linarith
            · push Not at h6
              rw [show t = 1 from min_eq_right (le_of_lt h6), sub_self]
              have : min ((m : ℝ) + 1 / 6) b - max (m : ℝ) a ≤ 0 := by linarith
              rw [max_eq_left this]; norm_num
          exact h2
        rw [if_pos hmem0]
        have : 0 ≤ (if i ∈ consecArc q k1 then t else 0) := by split_ifs; exact ht0; exact le_rfl
        linarith
      · by_cases hrq : r = m + q + 1
        · have hmem1 : i ∈ consecArc q k1 := by
            simp only [consecArc, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [(hmod_r (q + 1) le_rfl (by omega)).2 (by omega)]; omega
          have hle_t : slotFracOn (r : ℝ) a b ≤ t := by
            have hrcast : (r : ℝ) = (m : ℝ) + (q + 1 : ℝ) := by exact_mod_cast hrq
            rw [hrcast]
            have h1 : slotFracOn ((m : ℝ) + (q + 1 : ℝ)) a b ≤ 1 := slotFracOn_le_one _ a b
            have h2 : slotFracOn ((m : ℝ) + (q + 1 : ℝ)) a b ≤ 6 * (a - (m : ℝ)) := by
              unfold slotFracOn
              have hb_le : b ≤ a + (q + 1 : ℝ) := by linarith
              have hm_le_b : min ((m : ℝ) + (q + 1 : ℝ) + 1 / 6) b - max ((m : ℝ) + (q + 1 : ℝ)) a ≤ a - (m : ℝ) := by
                linarith [min_le_right ((m : ℝ) + (q + 1 : ℝ) + 1 / 6) b, le_max_left ((m : ℝ) + (q + 1 : ℝ)) a]
              have : max 0 (min ((m : ℝ) + (q + 1 : ℝ) + 1 / 6) b - max ((m : ℝ) + (q + 1 : ℝ)) a) ≤ a - (m : ℝ) :=
                max_le (by linarith) hm_le_b
              linarith
            exact le_min h2 h1
          rw [if_pos hmem1]
          have : 0 ≤ (if i ∈ consecArc q k0 then 1 - t else 0) := by split_ifs; linarith; exact le_rfl
          linarith
        · -- `m + 1 <= r <= m + q`: `i` lies in BOTH `consecArc q k0` and `consecArc q k1`!
          have hs_le : r - m ≤ q := by omega
          have hs_ge : 1 ≤ r - m := by omega
          have hmem0 : i ∈ consecArc q k0 := by
            simp only [consecArc, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [(hmod_r (r - m) (by omega) (by omega)).1]; omega
          have hmem1 : i ∈ consecArc q k1 := by
            simp only [consecArc, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [(hmod_r (r - m) (by omega) (by omega)).2 hs_ge]; omega
          rw [if_pos hmem0, if_pos hmem1]
          linarith [slotFracOn_le_one (r : ℝ) a b]
    · push Not at hex
      have h0 : circSlot q i a b = 0 := Finset.sum_eq_zero fun k _ =>
        le_antisymm (hex k) (slotFracOn_nonneg _ a b)
      rw [h0]
      have h1 : 0 ≤ (if i ∈ consecArc q k0 then 1 - t else 0) := by split_ifs; linarith; exact le_rfl
      have h2 : 0 ≤ (if i ∈ consecArc q k1 then t else 0) := by split_ifs; exact ht0; exact le_rfl
      linarith
  calc (∑ i : Fin N, w' i * circSlot q i a b)
      ≤ ∑ i : Fin N, w' i * ((if i ∈ consecArc q k0 then 1 - t else 0) + (if i ∈ consecArc q k1 then t else 0)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hw' i)
    _ = (1 - t) * (∑ i ∈ consecArc q k0, w' i) + t * (∑ i ∈ consecArc q k1, w' i) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · have hfilt : Finset.univ.filter (fun i : Fin N => i ∈ consecArc q k0) = consecArc q k0 := by
            ext i; simp
          rw [Finset.mul_sum, ← hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> ring
        · have hfilt : Finset.univ.filter (fun i : Fin N => i ∈ consecArc q k1) = consecArc q k1 := by
            ext i; simp
          rw [Finset.mul_sum, ← hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> ring
    _ ≤ (1 - t) * A' + t * A' := by
        nlinarith [hA' k0, hA' k1]
    _ = A' := by ring

end PiecewiseLinearCircle

section MainAndrasfaiTheorem

set_option maxHeartbeats 1200000 in
/-- **Bedenknecht-Mota-Reiher-Schacht Theorem 1.2 for every weighted blow-up of `And(q)`**:
Every nonnegative weight vector `w : Fin (3*q + 2) -> R` summing to `C > 0` has a fractional half
`f : Fin (3*q + 2) -> R` (`0 <= f i <= w i`, `∑ f = C / 2`) of unordered edge energy `<= C^2 / 50`. -/
theorem andrasfai_blowup_sparse_half (q : ℕ) (hq : 1 ≤ q)
    (w : Fin (3 * q + 2) → ℝ) (hw : ∀ i, 0 ≤ w i) (hC_pos : 0 < ∑ i, w i) :
    let C := ∑ i, w i
    ∃ f : Fin (3 * q + 2) → ℝ,
      (∀ i, 0 ≤ f i ∧ f i ≤ w i) ∧
      (∑ i, f i) = C / 2 ∧
      (1 / 2 : ℝ) * (∑ i, ∑ j, if andAdj q i j then f i * f j else 0) ≤ C ^ 2 / 50 := by
  intro C
  let N : ℕ := 3 * q + 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Compute `A = max_{k : Fin N} ∑_{i ∈ consecArc q k} w i`!
  have hneN : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (fun k : Fin N => ∑ i ∈ consecArc q k, w i) hneN with
    ⟨kmax, _, hkmax⟩
  let A : ℝ := ∑ i ∈ consecArc q kmax, w i
  have hA_ge : ∀ k : Fin N, (∑ i ∈ consecArc q k, w i) ≤ A := fun k => hkmax k (Finset.mem_univ k)
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ => hw i
  by_cases hA_big : (2 / 5 : ℝ) * C ≤ A
  · -- Branch 1: `consecArc q kmax` is an independent set of normalized mass `A / C >= 2 / 5`!
    let p : Fin N → ℝ := fun i => w i / C
    have hp0 : ∀ i, 0 ≤ p i := fun i => div_nonneg (hw i) (le_of_lt hC_pos)
    have hp1 : (∑ i : Fin N, p i) = 1 := by
      dsimp only [p]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hC_pos)
    have hI_ge : (2 / 5 : ℝ) ≤ ∑ i ∈ consecArc q kmax, p i := by
      dsimp only [p]; rw [← Finset.sum_div, le_div_iff₀ hC_pos]; exact hA_big
    rcases OMA.BelowThird.LargeIndepExplicitHalves.weighted_indep_fractional_half
        (andGraph q) (andGraph_cliqueFree3 q) p hp0 hp1 (a0 := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
        (consecArc q kmax) (consecArc_indep q kmax) hI_ge with ⟨g, hg0, hg1, hgsum, hgcost⟩
    refine ⟨fun i => w i * g i, fun i => ⟨mul_nonneg (hw i) (hg0 i), by nlinarith [hw i, hg1 i]⟩, ?_, ?_⟩
    · have hC_ne : C ≠ 0 := ne_of_gt hC_pos
      have : (∑ i : Fin N, w i * g i) = C * ∑ i : Fin N, p i * g i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [p]; field_simp [hC_ne]
      rw [this, hgsum]; ring
    · have hC_ne : C ≠ 0 := ne_of_gt hC_pos
      have hE : (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then (w i * g i) * (w j * g j) else 0) =
          C ^ 2 * OMA.BelowThird.LargeIndepExplicitHalves.dirCost (andGraph q) (fun i => p i * g i) := by
        unfold OMA.BelowThird.LargeIndepExplicitHalves.dirCost
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : andAdj q i j
        · have h' : (andGraph q).Adj i j := h
          rw [if_pos h, if_pos h']; dsimp only [p]; field_simp [hC_ne]
        · have h' : ¬ (andGraph q).Adj i j := h
          rw [if_neg h, if_neg h']; ring
      rw [hE]
      have h125 : (2 / 5 : ℝ) * (1 / 2 - 2 / 5) = 1 / 25 := by norm_num
      rw [h125] at hgcost
      nlinarith [sq_nonneg C]
  · -- Branch 2: `A < (2 / 5) * C`, so `A^2 / 8 < C^2 / 50` strictly!
    push Not at hA_big
    have hgap_pos : 0 < C ^ 2 / 50 - A ^ 2 / 8 := by nlinarith
    let denom : ℝ := (N : ℝ) * (A + C + (N : ℝ) + 1)
    have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
    let eps : ℝ := min ((C ^ 2 / 50 - A ^ 2 / 8) / (8 * denom)) (min ((C / 20) / (N : ℝ)) 1)
    have heps_pos : 0 < eps := lt_min (div_pos hgap_pos (by linarith)) (lt_min (div_pos (by linarith) hN_pos) (by norm_num))
    have heps_le1 : eps ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
    have heps_N : (N : ℝ) * eps ≤ C / 20 := by
      have h1 : eps ≤ (C / 20) / (N : ℝ) := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 := (le_div_iff₀ hN_pos).mp h1
      linarith
    have heps_gap : eps * (8 * denom) ≤ C ^ 2 / 50 - A ^ 2 / 8 :=
      (le_div_iff₀ (by linarith)).mp (min_le_left _ _)
    let w' : Fin N → ℝ := fun i => w i + eps
    have hw'_pos : ∀ i, 0 < w' i := fun i => by dsimp only [w']; linarith [hw i]
    have hw'_nn : ∀ i, 0 ≤ w' i := fun i => le_of_lt (hw'_pos i)
    let C' : ℝ := C + (N : ℝ) * eps
    let C'' : ℝ := C' + (N : ℝ) * eps
    have hC''_pos : 0 < C'' := by dsimp only [C'', C']; positivity
    have hw'_sum : (∑ i : Fin N, w' i) = C' := by
      dsimp only [w', C', C]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    let A' : ℝ := A + ((q + 1 : ℕ) : ℝ) * eps
    have hconsec_card : ∀ k : Fin N, (consecArc q k).card = q + 1 := fun k => by
      let e : Fin (q + 1) ↪ Fin N := ⟨fun r => ⟨(k.1 + r.1) % N, Nat.mod_lt _ (by omega)⟩, fun r1 r2 heq => by
        have hv : (k.1 + r1.1) % N = (k.1 + r2.1) % N := congrArg Fin.val heq
        exact Fin.ext (nat_mod_add_cancel (by omega) (by have := r1.2; omega) (by have := r2.2; omega) hv)⟩
      have himg : (Finset.univ : Finset (Fin (q + 1))).map e = consecArc q k := by
        ext j; simp only [Finset.mem_map, Finset.mem_univ, true_and, consecArc, Finset.mem_filter]
        constructor
        · rintro ⟨r, rfl⟩
          change ((k.1 + r.1) % N + N - k.1) % N < q + 1
          have h1 : ((k.1 + r.1) % N + N - k.1) % N = r.1 := by
            apply nat_mod_add_cancel (N := N) (k := k.1) (by omega) (Nat.mod_lt _ (by omega)) (by have := r.2; omega)
            rw [nat_mod_sub_add N k.1 ((k.1 + r.1) % N) k.2, Nat.mod_mod]
          rw [h1]; exact r.2
        · intro hj
          have hj' : (j.1 + N - k.1) % N < q + 1 := hj
          refine ⟨⟨(j.1 + N - k.1) % N, hj'⟩, Fin.ext ?_⟩
          change (k.1 + (j.1 + N - k.1) % N) % N = j.1
          rw [nat_mod_sub_add N k.1 j.1 k.2, Nat.mod_eq_of_lt j.2]
      rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hA'_ge : ∀ k : Fin N, (∑ i ∈ consecArc q k, w' i) ≤ A' := fun k => by
      dsimp only [w', A']
      rw [Finset.sum_add_distrib, Finset.sum_const, hconsec_card k, nsmul_eq_mul]
      linarith [hA_ge k]
    -- Define `Phi(x) := circPhi q w' eps x`: strictly increasing, continuous, period `C''`!
    let Phi : ℝ → ℝ := circPhi q w' eps
    have hPhi_cont : Continuous Phi := circPhi_continuous q w' eps
    have hPhi_per : ∀ a : ℝ, 0 ≤ a → a ≤ 3 * (N : ℝ) → Phi (a + (N : ℝ)) - Phi a = C'' := fun a ha0 ha3 => by
      dsimp only [Phi, C'']
      rw [circPhi_sub q w' eps ha0 (by linarith)]
      have hs : (∑ i : Fin N, w' i * circSlot q i a (a + N)) = C' := by
        rw [← hw'_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [circSlot_full_period q i ha0 ha3, mul_one]
      have hg : (∑ i : Fin N, circGap q i a (a + N)) = (N : ℝ) := by
        calc (∑ i : Fin N, circGap q i a (a + N)) = ∑ _i : Fin N, (1 : ℝ) :=
              Finset.sum_congr rfl fun i _ => circGap_full_period q i ha0 ha3
          _ = (N : ℝ) := by simp
      rw [hs, hg]; ring
    -- For every `x ∈ [0, N]`, there exists a UNIQUE `y(x) ∈ [x, x + N]` with `Phi (y x) - Phi x = C'' / 2`!
    have hex_y : ∀ x : ℝ, 0 ≤ x → x ≤ (N : ℝ) →
        ∃ y : ℝ, x ≤ y ∧ y ≤ x + (N : ℝ) ∧ Phi y - Phi x = C'' / 2 := fun x hx0 hxN => by
      have hN : Phi (x + (N : ℝ)) - Phi x = C'' := hPhi_per x hx0 (by linarith)
      have hmem : Phi x + C'' / 2 ∈ Set.Icc (Phi x) (Phi (x + (N : ℝ))) := ⟨by linarith, by linarith⟩
      rcases intermediate_value_Icc (show x ≤ x + (N : ℝ) by linarith) hPhi_cont.continuousOn hmem with
        ⟨y, hyIcc, hyEq⟩
      exact ⟨y, hyIcc.1, hyIcc.2, by linarith⟩
    let yFn : ℝ → ℝ := fun x =>
      if h : 0 ≤ x ∧ x ≤ (N : ℝ) then Classical.choose (hex_y x h.1 h.2) else x
    have hyFn_spec : ∀ x : ℝ, 0 ≤ x → x ≤ (N : ℝ) →
        x ≤ yFn x ∧ yFn x ≤ x + (N : ℝ) ∧ Phi (yFn x) - Phi x = C'' / 2 := fun x hx0 hxN => by
      dsimp only [yFn]; rw [dif_pos ⟨hx0, hxN⟩]; exact Classical.choose_spec (hex_y x hx0 hxN)
    have hyFn_cont : ContinuousOn yFn (Set.Icc 0 (N : ℝ)) := by
      intro x hx
      rw [Metric.continuousWithinAt_iff]
      intro δ hδ
      have hyx := hyFn_spec x hx.1 hx.2
      have hx_lt_y : x < yFn x := by
        by_contra hle; have heq : yFn x = x := le_antisymm (not_lt.mp hle) hyx.1
        rw [heq, sub_self] at hyx; linarith
      have hy_lt_xN : yFn x < x + (N : ℝ) := by
        by_contra hle; have heq : yFn x = x + (N : ℝ) := le_antisymm hyx.2.1 (not_lt.mp hle)
        have hper := hPhi_per x hx.1 (by linarith [hx.2])
        rw [heq] at hyx; linarith
      let δ' : ℝ := min δ (min (yFn x - x) (x + (N : ℝ) - yFn x)) / 2
      have hδ'_pos : 0 < δ' := by dsimp only [δ']; positivity
      have hδ'_le_yx : δ' ≤ yFn x - x := by
        have h1 : min δ (min (yFn x - x) (x + (N : ℝ) - yFn x)) ≤ yFn x - x :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        dsimp only [δ']; linarith
      have hδ'_le_xNy : δ' ≤ x + (N : ℝ) - yFn x := by
        have h1 : min δ (min (yFn x - x) (x + (N : ℝ) - yFn x)) ≤ x + (N : ℝ) - yFn x :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        dsimp only [δ']; linarith
      have hlo_lt : Phi (yFn x - δ') < Phi (yFn x) :=
        circPhi_strictMono_on q hw'_pos heps_pos (by linarith [hx.1, hδ'_le_yx])
          (by linarith) (by linarith [hyx.2.1, hx.2])
      have hhi_gt : Phi (yFn x) < Phi (yFn x + δ') :=
        circPhi_strictMono_on q hw'_pos heps_pos (by linarith [hx.1, hyx.1]) (by linarith)
          (by linarith [hyx.2.1, hx.2, hδ'_le_xNy])
      let γ : ℝ := min (Phi (yFn x) - Phi (yFn x - δ')) (Phi (yFn x + δ') - Phi (yFn x))
      have hγ_pos : 0 < γ := lt_min (by linarith) (by linarith)
      rcases Metric.continuousAt_iff.mp (hPhi_cont.continuousAt (x := x)) γ hγ_pos with ⟨η0, hη0_pos, hη0⟩
      refine ⟨η0, hη0_pos, fun x' hx' hdist => ?_⟩
      have hPhi_close : |Phi x' - Phi x| < γ := by simpa [Real.dist_eq] using hη0 hdist
      have hyx' := hyFn_spec x' hx'.1 hx'.2
      have hlt_hi : yFn x' < yFn x + δ' := by
        by_contra hge; push Not at hge
        have hmono : Phi (yFn x + δ') ≤ Phi (yFn x') := by
          rcases eq_or_lt_of_le hge with heq | hlt
          · rw [heq]
          · exact le_of_lt (circPhi_strictMono_on q hw'_pos heps_pos (by linarith [hx.1, hyx.1]) hlt
              (by linarith [hyx'.2.1, hx'.2]))
        have habs := abs_lt.mp hPhi_close
        have hγ_le : γ ≤ Phi (yFn x + δ') - Phi (yFn x) := min_le_right _ _
        linarith
      have hgt_lo : yFn x - δ' < yFn x' := by
        by_contra hle; push Not at hle
        have hmono : Phi (yFn x') ≤ Phi (yFn x - δ') := by
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [heq]
          · exact le_of_lt (circPhi_strictMono_on q hw'_pos heps_pos (by linarith [hx'.1, hyx'.1]) hlt
              (by linarith [hyx.2.1, hx.2]))
        have habs := abs_lt.mp hPhi_close
        have hγ_le : γ ≤ Phi (yFn x) - Phi (yFn x - δ') := min_le_left _ _
        linarith
      rw [Real.dist_eq, abs_lt]
      have hδ'_lt : δ' < δ := by
        have : min δ (min (yFn x - x) (x + (N : ℝ) - yFn x)) ≤ δ := min_le_left _ _
        dsimp only [δ']; linarith
      exact ⟨by linarith, by linarith⟩
    -- Apply `intermediate_value_Icc` to `g(x) = Phi (yFn x + L) - Phi (x + L) - C'' / 2` on `[0, yFn 0]`!
    let L : ℝ := (q : ℝ) + 2 / 3
    let gFn : ℝ → ℝ := fun x => Phi (yFn x + L) - Phi (x + L) - C'' / 2
    have hy0_spec := hyFn_spec 0 le_rfl (by positivity)
    have hg_cont : ContinuousOn gFn (Set.Icc 0 (yFn 0)) := by
      have hsub : Set.Icc 0 (yFn 0) ⊆ Set.Icc 0 (N : ℝ) := fun x hx => ⟨hx.1, le_trans hx.2 (by linarith [hy0_spec.2.1])⟩
      have h1 : ContinuousOn (fun x => Phi (yFn x + L)) (Set.Icc 0 (yFn 0)) :=
        hPhi_cont.comp_continuousOn ((hyFn_cont.mono hsub).add continuousOn_const)
      have h2 : ContinuousOn (fun x => Phi (x + L)) (Set.Icc 0 (yFn 0)) :=
        hPhi_cont.comp_continuousOn (continuousOn_id.add continuousOn_const)
      exact (h1.sub h2).sub continuousOn_const
    -- At `x = yFn 0`, `yFn (yFn 0) = N` (since `Phi N - Phi (yFn 0) = C'' - C''/2 = C''/2`)!
    have hyy0 : yFn (yFn 0) = (N : ℝ) := by
      have hy0_leN : yFn 0 ≤ (N : ℝ) := by linarith [hy0_spec.2.1]
      have hyy := hyFn_spec (yFn 0) hy0_spec.1 hy0_leN
      have hper0 := hPhi_per 0 le_rfl (by positivity)
      rw [zero_add] at hper0
      have hPhi_eq : Phi (yFn (yFn 0)) = Phi (N : ℝ) := by linarith [hy0_spec.2.2, hyy.2.2]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := circPhi_strictMono_on q hw'_pos heps_pos (by linarith [hy0_spec.1, hyy.1]) hlt (by linarith)
        linarith
      · have := circPhi_strictMono_on q hw'_pos heps_pos (by positivity) hgt (by linarith [hyy.2.1, hy0_leN])
        linarith
    have hg_opp : gFn (yFn 0) = - gFn 0 := by
      dsimp only [gFn]
      rw [hyy0, zero_add]
      have hperL := hPhi_per L (by dsimp only [L]; positivity) (by
        have : (q : ℝ) + 2 / 3 ≤ 3 * (N : ℝ) := by
          have : (q : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show q + 1 ≤ N by omega)
          linarith
        exact this)
      rw [add_comm L (N : ℝ)] at hperL
      linarith
    have hex_x0 : ∃ x0 ∈ Set.Icc 0 (yFn 0), gFn x0 = 0 := by
      rcases le_total (gFn 0) 0 with hle | hge
      · have hmem : (0 : ℝ) ∈ Set.Icc (gFn 0) (gFn (yFn 0)) := ⟨hle, by linarith⟩
        exact intermediate_value_Icc hy0_spec.1 hg_cont hmem
      · have hmem : (0 : ℝ) ∈ Set.Icc (gFn (yFn 0)) (gFn 0) := ⟨by linarith, hge⟩
        exact intermediate_value_Icc' hy0_spec.1 hg_cont hmem
    rcases hex_x0 with ⟨x0, hx0_Icc, hgx0⟩
    set y0 : ℝ := yFn x0
    have hx0_leN : x0 ≤ (N : ℝ) := le_trans hx0_Icc.2 (by linarith [hy0_spec.2.1])
    have hy0' := hyFn_spec x0 hx0_Icc.1 hx0_leN
    have hPhi1 : Phi y0 - Phi x0 = C'' / 2 := hy0'.2.2
    have hPhi2 : Phi (y0 + L) - Phi (x0 + L) = C'' / 2 := by dsimp only [gFn] at hgx0; linarith
    -- Prove strict length bounds `x0 + L < y0 < x0 + N - L`!
    have hshort_Phi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b - a ≤ (q + 1 : ℝ) → a ≤ 3 * (N : ℝ) →
        Phi b - Phi a < C'' / 2 := fun a b ha0 hab hlen ha3 => by
      dsimp only [Phi]
      rw [circPhi_sub q w' eps ha0 hab]
      have hq1_le_N : (q + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show q + 1 ≤ N by omega)
      have hb4 : b ≤ 4 * (N : ℝ) := by linarith
      have hsl := circSlot_short_arc_le q hw'_nn hA'_ge ha0 hab hlen hb4
      have hgp : (∑ i : Fin N, circGap q i a b) ≤ (N : ℝ) := by
        calc (∑ i : Fin N, circGap q i a b)
            ≤ ∑ i : Fin N, circGap q i a (a + (N : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hadd := circGap_add q i hab (by linarith : b ≤ a + (N : ℝ))
              have hnn : 0 ≤ circGap q i b (a + (N : ℝ)) :=
                Finset.sum_nonneg fun k _ => gapFracOn_nonneg _ _ _
              linarith
          _ = ∑ _i : Fin N, (1 : ℝ) :=
              Finset.sum_congr rfl fun i _ => circGap_full_period q i ha0 ha3
          _ = (N : ℝ) := by simp
      have hq1_eps : ((q + 1 : ℕ) : ℝ) * eps ≤ (N : ℝ) * eps := by
        have h1 : ((q + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show q + 1 ≤ N by omega)
        nlinarith
      have hgp_eps : eps * (∑ i : Fin N, circGap q i a b) ≤ eps * (N : ℝ) := by nlinarith
      dsimp only [A', C'', C'] at *
      linarith
    have hx0L_lt_y0 : x0 + L < y0 := by
      by_contra hle; push Not at hle
      have hlt := hshort_Phi x0 y0 hx0_Icc.1 hy0'.1 (by dsimp only [L] at hle; linarith) (by linarith)
      linarith
    have hy0_lt_x0NL : y0 < x0 + (N : ℝ) - L := by
      by_contra hle; push Not at hle
      have hper := hPhi_per x0 hx0_Icc.1 (by linarith)
      have hlt := hshort_Phi y0 (x0 + (N : ℝ)) (by linarith [hx0_Icc.1, hy0'.1]) hy0'.2.1
        (by dsimp only [L] at hle; linarith) (by linarith [hy0'.2.1, hx0_leN])
      linarith
    -- All 5 landmarks are strictly ordered inside `[0, 2*N]`: `x0 < x0 + L < y0 < y0 + L < x0 + N`!
    have hL_pos : (0 : ℝ) < L := by dsimp only [L]; positivity
    have hx0L_le_y0 : x0 + L ≤ y0 := le_of_lt hx0L_lt_y0
    have hy0L_le_x0N : y0 + L ≤ x0 + (N : ℝ) := by linarith
    -- Key natural-difference characterization of `andAdj q i j`!
    have hand_of_diff : ∀ (k1 k2 : Fin 4) (i j : Fin N),
        let t1 : ℕ := k1.1 * N + i.1
        let t2 : ℕ := k2.1 * N + j.1
        t1 ≤ t2 → t2 - t1 < N → (andAdj q i j ↔ q + 1 ≤ t2 - t1 ∧ t2 - t1 ≤ 2 * q + 1) := by
      intro k1 k2 i j t1 t2 hle hlt
      have hd_eq : t2 - t1 = (j.1 + N - i.1) % N := by
        apply nat_mod_add_cancel (N := N) (k := i.1) (by omega) hlt (Nat.mod_lt _ (by omega))
        rw [nat_mod_sub_add N i.1 j.1 i.2]
        have h1 : t1 + (t2 - t1) = t2 := by omega
        have h2 : (t1 + (t2 - t1)) % N = t2 % N := congrArg (· % N) h1
        have ht1 : t1 % N = i.1 % N := by
          dsimp only [t1]; rw [Nat.mul_add_mod_self_right]
        have ht2 : t2 % N = j.1 % N := by
          dsimp only [t2]; rw [Nat.mul_add_mod_self_right]
        rw [Nat.add_mod, ht1, ← Nat.add_mod, ht2] at h2
        exact h2
      unfold andAdj; rw [← hd_eq]
    have hslot_wit : ∀ (i : Fin N) (a b : ℝ), 0 < circSlot q i a b →
        ∃ k : Fin 4, ((k.1 * N + i.1 : ℕ) : ℝ) < b ∧ a < ((k.1 * N + i.1 : ℕ) : ℝ) + 1 / 6 := by
      intro i a b hpos
      by_contra hall; push Not at hall
      have hzero : circSlot q i a b = 0 := Finset.sum_eq_zero fun k _ => by
        by_contra hne
        have hlt : 0 < slotFracOn ((k.1 * N + i.1 : ℕ) : ℝ) a b :=
          lt_of_le_of_ne (slotFracOn_nonneg _ a b) (Ne.symm hne)
        have hspec := (slotFracOn_pos_iff _ a b).mp hlt
        linarith [hall k hspec.1]
      linarith
    -- Any interval `[a, b]` of width `< q + 5/6` supports NO `andAdj` edges!
    have hshort_indep : ∀ (a b : ℝ), b - a < (q : ℝ) + 5 / 6 →
        ∀ i j : Fin N, 0 < circSlot q i a b → 0 < circSlot q j a b → ¬ andAdj q i j := by
      intro a b hwid i j hi hj hadj
      rcases hslot_wit i a b hi with ⟨k1, h1b, h1a⟩
      rcases hslot_wit j a b hj with ⟨k2, h2b, h2a⟩
      set t1 : ℕ := k1.1 * N + i.1
      set t2 : ℕ := k2.1 * N + j.1
      rcases le_total t1 t2 with h12 | h21
      · have hdiff_r : ((t2 - t1 : ℕ) : ℝ) < (q : ℝ) + 1 := by
          have : ((t2 - t1 : ℕ) : ℝ) = (t2 : ℝ) - (t1 : ℝ) := Nat.cast_sub h12
          linarith
        have hdiff_n : t2 - t1 < q + 1 := by exact_mod_cast hdiff_r
        have hge := ((hand_of_diff k1 k2 i j h12 (by omega)).mp hadj).1
        omega
      · have hdiff_r : ((t1 - t2 : ℕ) : ℝ) < (q : ℝ) + 1 := by
          have : ((t1 - t2 : ℕ) : ℝ) = (t1 : ℝ) - (t2 : ℝ) := Nat.cast_sub h21
          linarith
        have hdiff_n : t1 - t2 < q + 1 := by exact_mod_cast hdiff_r
        have hge := ((hand_of_diff k2 k1 j i h21 (by omega)).mp (andAdj_symm q hadj)).1
        omega
    -- Define the 4 pieces (`u1`, `ov`, `u2`, `gp`) and the 2 arcs (`f1 = u1 + ov`, `f2 = ov + u2`)!
    let u1 : Fin N → ℝ := fun i => w' i * circSlot q i x0 (x0 + L)
    let ov : Fin N → ℝ := fun i => w' i * circSlot q i (x0 + L) y0
    let u2 : Fin N → ℝ := fun i => w' i * circSlot q i y0 (y0 + L)
    let gp : Fin N → ℝ := fun i => w' i * circSlot q i (y0 + L) (x0 + (N : ℝ))
    let f1 : Fin N → ℝ := fun i => w' i * circSlot q i x0 y0
    let f2 : Fin N → ℝ := fun i => w' i * circSlot q i (x0 + L) (y0 + L)
    have hcirc_nn : ∀ i a b, 0 ≤ circSlot q i a b := fun i a b =>
      Finset.sum_nonneg fun k _ => slotFracOn_nonneg _ a b
    have hu1_nn : ∀ i, 0 ≤ u1 i := fun i => mul_nonneg (hw'_nn i) (hcirc_nn i _ _)
    have hov_nn : ∀ i, 0 ≤ ov i := fun i => mul_nonneg (hw'_nn i) (hcirc_nn i _ _)
    have hu2_nn : ∀ i, 0 ≤ u2 i := fun i => mul_nonneg (hw'_nn i) (hcirc_nn i _ _)
    have hgp_nn : ∀ i, 0 ≤ gp i := fun i => mul_nonneg (hw'_nn i) (hcirc_nn i _ _)
    have hf1_eq : ∀ i, f1 i = u1 i + ov i := fun i => by
      dsimp only [f1, u1, ov]; rw [← mul_add, circSlot_add q i (by linarith) hx0L_le_y0]
    have hf2_eq : ∀ i, f2 i = ov i + u2 i := fun i => by
      dsimp only [f2, ov, u2]; rw [← mul_add, circSlot_add q i hx0L_le_y0 (by linarith)]
    have hpart_eq : ∀ i, u1 i + ov i + u2 i + gp i = w' i := fun i => by
      dsimp only [u1, ov, u2, gp]
      have h12 := circSlot_add q i (show x0 ≤ x0 + L by linarith) hx0L_le_y0
      have h123 := circSlot_add q i hy0'.1 (show y0 ≤ y0 + L by linarith)
      have h1234 := circSlot_add q i (show x0 ≤ y0 + L by linarith) hy0L_le_x0N
      have hfull := circSlot_full_period q i hx0_Icc.1 (by linarith)
      have hsum1 : circSlot q i x0 (x0 + L) + circSlot q i (x0 + L) y0 +
          circSlot q i y0 (y0 + L) + circSlot q i (y0 + L) (x0 + (N : ℝ)) = 1 := by linarith
      calc w' i * circSlot q i x0 (x0 + L) + w' i * circSlot q i (x0 + L) y0 +
            w' i * circSlot q i y0 (y0 + L) + w' i * circSlot q i (y0 + L) (x0 + (N : ℝ))
          = w' i * (circSlot q i x0 (x0 + L) + circSlot q i (x0 + L) y0 +
            circSlot q i y0 (y0 + L) + circSlot q i (y0 + L) (x0 + (N : ℝ))) := by ring
        _ = w' i * 1 := by rw [hsum1]
        _ = w' i := mul_one _
    -- Independence of `u1`, `ov`, `u2`!
    have hu1_indep : ∀ i j, andAdj q i j → u1 i * u1 j = 0 := fun i j hadj => by
      by_contra hne
      have hi : 0 < circSlot q i x0 (x0 + L) := by
        rcases eq_or_lt_of_le (hcirc_nn i x0 (x0 + L)) with h0 | hpos
        · exfalso; apply hne; dsimp only [u1]; rw [← h0]; ring
        · exact hpos
      have hj : 0 < circSlot q j x0 (x0 + L) := by
        rcases eq_or_lt_of_le (hcirc_nn j x0 (x0 + L)) with h0 | hpos
        · exfalso; apply hne; dsimp only [u1]; rw [← h0]; ring
        · exact hpos
      exact hshort_indep x0 (x0 + L) (by dsimp only [L]; linarith) i j hi hj hadj
    have hov_indep : ∀ i j, andAdj q i j → ov i * ov j = 0 := fun i j hadj => by
      by_contra hne
      have hi : 0 < circSlot q i (x0 + L) y0 := by
        rcases eq_or_lt_of_le (hcirc_nn i (x0 + L) y0) with h0 | hpos
        · exfalso; apply hne; dsimp only [ov]; rw [← h0]; ring
        · exact hpos
      have hj : 0 < circSlot q j (x0 + L) y0 := by
        rcases eq_or_lt_of_le (hcirc_nn j (x0 + L) y0) with h0 | hpos
        · exfalso; apply hne; dsimp only [ov]; rw [← h0]; ring
        · exact hpos
      have hN_cast : (N : ℝ) = 3 * (q : ℝ) + 2 := by dsimp only [N]; push_cast; ring
      exact hshort_indep (x0 + L) y0 (by dsimp only [L] at hy0_lt_x0NL ⊢; linarith) i j hi hj hadj
    have hu2_indep : ∀ i j, andAdj q i j → u2 i * u2 j = 0 := fun i j hadj => by
      by_contra hne
      have hi : 0 < circSlot q i y0 (y0 + L) := by
        rcases eq_or_lt_of_le (hcirc_nn i y0 (y0 + L)) with h0 | hpos
        · exfalso; apply hne; dsimp only [u2]; rw [← h0]; ring
        · exact hpos
      have hj : 0 < circSlot q j y0 (y0 + L) := by
        rcases eq_or_lt_of_le (hcirc_nn j y0 (y0 + L)) with h0 | hpos
        · exfalso; apply hne; dsimp only [u2]; rw [← h0]; ring
        · exact hpos
      exact hshort_indep y0 (y0 + L) (by dsimp only [L]; linarith) i j hi hj hadj
    -- Every `i` with `0 < ov i` is adjacent to every `j` with `0 < gp j`!
    have hov_gp_adj : ∀ i j : Fin N, 0 < ov i → 0 < gp j → andAdj q i j := by
      intro i j hi hj
      have hi' : 0 < circSlot q i (x0 + L) y0 := by
        rcases eq_or_lt_of_le (hcirc_nn i (x0 + L) y0) with h0 | hpos
        · exfalso; dsimp only [ov] at hi; rw [← h0, mul_zero] at hi; exact lt_irrefl 0 hi
        · exact hpos
      have hj' : 0 < circSlot q j (y0 + L) (x0 + (N : ℝ)) := by
        rcases eq_or_lt_of_le (hcirc_nn j (y0 + L) (x0 + (N : ℝ))) with h0 | hpos
        · exfalso; dsimp only [gp] at hj; rw [← h0, mul_zero] at hj; exact lt_irrefl 0 hj
        · exact hpos
      rcases hslot_wit i (x0 + L) y0 hi' with ⟨k1, h1b, h1a⟩
      rcases hslot_wit j (y0 + L) (x0 + (N : ℝ)) hj' with ⟨k2, h2b, h2a⟩
      set t1 : ℕ := k1.1 * N + i.1
      set t2 : ℕ := k2.1 * N + j.1
      have hN_cast : (N : ℝ) = 3 * (q : ℝ) + 2 := by dsimp only [N]; push_cast; ring
      have hlt_r : (t1 : ℝ) + (q : ℝ) + 1 / 2 < (t2 : ℝ) := by dsimp only [L] at h2a; linarith
      have hgt_r : (t2 : ℝ) < (t1 : ℝ) + 2 * (q : ℝ) + 3 / 2 := by dsimp only [L] at h1a; linarith
      have h12 : t1 ≤ t2 := by
        by_contra hlt; have : (t2 : ℝ) < (t1 : ℝ) := by exact_mod_cast (show t2 < t1 by omega)
        linarith
      have hdiff_lo_r : (q : ℝ) + 1 / 2 < ((t2 - t1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub h12]; linarith
      have hdiff_hi_r : ((t2 - t1 : ℕ) : ℝ) < 2 * (q : ℝ) + 3 / 2 := by
        rw [Nat.cast_sub h12]; linarith
      have hdiff_lo : q + 1 ≤ t2 - t1 := by
        by_contra hlt
        have : ((t2 - t1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show t2 - t1 ≤ q by omega)
        linarith
      have hdiff_hi : t2 - t1 ≤ 2 * q + 1 := by
        by_contra hgt
        have : (2 * q + 2 : ℝ) ≤ ((t2 - t1 : ℕ) : ℝ) := by exact_mod_cast (show 2 * q + 2 ≤ t2 - t1 by omega)
        linarith
      exact (hand_of_diff k1 k2 i j h12 (by omega)).mpr ⟨hdiff_lo, hdiff_hi⟩
    -- Compute `E(f1)` and `E(f2)` as clean cross sums!
    have hE1_eq : (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then f1 i * f1 j else 0) =
        ∑ i : Fin N, ov i * ∑ j : Fin N, if andAdj q i j then u1 j else 0 := by
      have hsplit : (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then f1 i * f1 j else 0) =
          (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then u1 i * ov j else 0) +
          (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then ov i * u1 j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hadj
        · rw [hf1_eq i, hf1_eq j]
          have h1 := hu1_indep i j hadj
          have h2 := hov_indep i j hadj
          linarith [show (u1 i + ov i) * (u1 j + ov j) =
            u1 i * u1 j + u1 i * ov j + ov i * u1 j + ov i * ov j by ring]
        · ring
      have hsym : (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then u1 i * ov j else 0) =
          (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then ov i * u1 j else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hadj : andAdj q j i
        · rw [if_pos hadj, if_pos (andAdj_symm q hadj)]; ring
        · rw [if_neg hadj, if_neg (fun h => hadj (andAdj_symm q h))]
      rw [hsplit, hsym]
      have hpull : (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then ov i * u1 j else 0) =
          ∑ i : Fin N, ov i * ∑ j : Fin N, if andAdj q i j then u1 j else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      linarith
    have hE2_eq : (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then f2 i * f2 j else 0) =
        ∑ i : Fin N, ov i * ∑ j : Fin N, if andAdj q i j then u2 j else 0 := by
      have hsplit : (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then f2 i * f2 j else 0) =
          (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then ov i * u2 j else 0) +
          (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then u2 i * ov j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hadj
        · rw [hf2_eq i, hf2_eq j]
          have h1 := hov_indep i j hadj
          have h2 := hu2_indep i j hadj
          linarith [show (ov i + u2 i) * (ov j + u2 j) =
            ov i * ov j + ov i * u2 j + u2 i * ov j + u2 i * u2 j by ring]
        · ring
      have hsym : (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then u2 i * ov j else 0) =
          (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then ov i * u2 j else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hadj : andAdj q j i
        · rw [if_pos hadj, if_pos (andAdj_symm q hadj)]; ring
        · rw [if_neg hadj, if_neg (fun h => hadj (andAdj_symm q h))]
      rw [hsplit, hsym]
      have hpull : (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then ov i * u2 j else 0) =
          ∑ i : Fin N, ov i * ∑ j : Fin N, if andAdj q i j then u2 j else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      linarith
    -- For every `i` with `0 < ov i`, `∑_{j ~ i} (u1 j + u2 j) <= A' - ∑ gp`!
    set O : ℝ := ∑ i : Fin N, ov i
    set G : ℝ := ∑ i : Fin N, gp i
    have hO_nn : 0 ≤ O := Finset.sum_nonneg fun i _ => hov_nn i
    have hrow_bd : ∀ i : Fin N, 0 < ov i →
        (∑ j : Fin N, if andAdj q i j then u1 j else 0) +
        (∑ j : Fin N, if andAdj q i j then u2 j else 0) ≤ A' - G := by
      intro i hi
      have hle_w' : (∑ j : Fin N, if andAdj q i j then u1 j else 0) +
          (∑ j : Fin N, if andAdj q i j then u2 j else 0) + G ≤
          ∑ j : Fin N, if andAdj q i j then w' j else 0 := by
        dsimp only [G]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hadj : andAdj q i j
        · rw [if_pos hadj, if_pos hadj, if_pos hadj]
          linarith [hpart_eq j, hov_nn j]
        · rw [if_neg hadj, if_neg hadj, if_neg hadj]
          have hgp0 : gp j = 0 := by
            rcases eq_or_lt_of_le (hgp_nn j) with h0 | hpos
            · exact h0.symm
            · exact absurd (hov_gp_adj i j hi hpos) hadj
          linarith
      have hconsec : (∑ j : Fin N, if andAdj q i j then w' j else 0) =
          ∑ j ∈ consecArc q ⟨(i.1 + q + 1) % N, Nat.mod_lt _ (by omega)⟩, w' j := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact andAdj_iff_mem_consecArc q i j
      linarith [hA'_ge ⟨(i.1 + q + 1) % N, Nat.mod_lt _ (by omega)⟩]
    -- Bound the sums of `f1`, `f2`, and hence `O - G <= N * eps`!
    have hf1_bounds : C / 2 ≤ (∑ i : Fin N, f1 i) ∧ (∑ i : Fin N, f1 i) ≤ C / 2 + (N : ℝ) * eps := by
      have hsub := circPhi_sub q w' eps hx0_Icc.1 hy0'.1
      have hgp_nn_sum : 0 ≤ ∑ i : Fin N, circGap q i x0 y0 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => gapFracOn_nonneg _ _ _
      have hgp_le_N : (∑ i : Fin N, circGap q i x0 y0) ≤ (N : ℝ) := by
        calc (∑ i : Fin N, circGap q i x0 y0)
            ≤ ∑ i : Fin N, circGap q i x0 (x0 + (N : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hadd := circGap_add q i hy0'.1 hy0'.2.1
              have hnn : 0 ≤ circGap q i y0 (x0 + (N : ℝ)) :=
                Finset.sum_nonneg fun k _ => gapFracOn_nonneg _ _ _
              linarith
          _ = ∑ _i : Fin N, (1 : ℝ) :=
              Finset.sum_congr rfl fun i _ => circGap_full_period q i hx0_Icc.1 (by linarith)
          _ = (N : ℝ) := by simp
      have hEq : (∑ i : Fin N, f1 i) + eps * (∑ i : Fin N, circGap q i x0 y0) = C / 2 + (N : ℝ) * eps := by
        dsimp only [Phi, C'', C'] at hPhi1
        dsimp only [f1]
        linarith only [hPhi1, hsub]
      constructor <;> nlinarith only [hEq, hgp_nn_sum, hgp_le_N, heps_pos]
    have hf2_bounds : C / 2 ≤ (∑ i : Fin N, f2 i) ∧ (∑ i : Fin N, f2 i) ≤ C / 2 + (N : ℝ) * eps := by
      have hsub := circPhi_sub q w' eps (a := x0 + L) (b := y0 + L) (by linarith [hx0_Icc.1, hL_pos]) (by linarith [hy0'.1])
      have hgp_nn_sum : 0 ≤ ∑ i : Fin N, circGap q i (x0 + L) (y0 + L) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => gapFracOn_nonneg _ _ _
      have hgp_le_N : (∑ i : Fin N, circGap q i (x0 + L) (y0 + L)) ≤ (N : ℝ) := by
        have hx0L_le3N : x0 + L ≤ 3 * (N : ℝ) := by
          have : (q : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show q + 1 ≤ N by omega)
          dsimp only [L]; linarith
        calc (∑ i : Fin N, circGap q i (x0 + L) (y0 + L))
            ≤ ∑ i : Fin N, circGap q i (x0 + L) ((x0 + L) + (N : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hadd := circGap_add q i (a := x0 + L) (b := y0 + L) (c := (x0 + L) + (N : ℝ))
                (by linarith [hy0'.1]) (by linarith [hy0'.2.1])
              have hnn : 0 ≤ circGap q i (y0 + L) ((x0 + L) + (N : ℝ)) :=
                Finset.sum_nonneg fun k _ => gapFracOn_nonneg _ _ _
              linarith
          _ = ∑ _i : Fin N, (1 : ℝ) :=
              Finset.sum_congr rfl fun i _ => circGap_full_period q i (by linarith [hx0_Icc.1]) hx0L_le3N
          _ = (N : ℝ) := by simp
      have hEq : (∑ i : Fin N, f2 i) + eps * (∑ i : Fin N, circGap q i (x0 + L) (y0 + L)) = C / 2 + (N : ℝ) * eps := by
        dsimp only [Phi, C'', C'] at hPhi2
        dsimp only [f2]
        linarith only [hPhi2, hsub]
      constructor <;> nlinarith only [hEq, hgp_nn_sum, hgp_le_N, heps_pos]
    have hO_sub_G : O - G ≤ (N : ℝ) * eps := by
      have hsum_eq : (∑ i : Fin N, f1 i) + (∑ i : Fin N, f2 i) = C' + O - G := by
        have h1 : (∑ i : Fin N, (u1 i + ov i + u2 i + gp i)) = C' := by
          rw [← hw'_sum]; exact Finset.sum_congr rfl fun i _ => hpart_eq i
        have h2 : (∑ i : Fin N, f1 i) + (∑ i : Fin N, f2 i) + G =
            (∑ i : Fin N, (u1 i + ov i + u2 i + gp i)) + O := by
          dsimp only [O, G]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hf1_eq i, hf2_eq i]; ring
        linarith
      dsimp only [C'] at hsum_eq
      linarith [hf1_bounds.2, hf2_bounds.2]
    -- Sum of both energies `E(f1) + E(f2) <= O * (A' - G) <= (A' + N * eps)^2 / 4`!
    have hE_sum :
        (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then f1 i * f1 j else 0) +
        (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then f2 i * f2 j else 0) ≤
        (A' + (N : ℝ) * eps) ^ 2 / 4 := by
      rw [hE1_eq, hE2_eq, ← Finset.sum_add_distrib]
      have h1 : (∑ i : Fin N,
            (ov i * (∑ j : Fin N, if andAdj q i j then u1 j else 0) +
             ov i * (∑ j : Fin N, if andAdj q i j then u2 j else 0))) ≤
          ∑ i : Fin N, ov i * (A' - G) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_add]
        rcases eq_or_lt_of_le (hov_nn i) with h0 | hpos
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (hrow_bd i hpos) (le_of_lt hpos)
      rw [← Finset.sum_mul] at h1
      have h2 : O * (A' - G) ≤ O * (A' + (N : ℝ) * eps - O) := by nlinarith
      have h3 : O * (A' + (N : ℝ) * eps - O) ≤ (A' + (N : ℝ) * eps) ^ 2 / 4 := by
        nlinarith [sq_nonneg ((A' + (N : ℝ) * eps) - 2 * O)]
      linarith
    -- Pick the better of `f1`, `f2`!
    have hex_fstar : ∃ fstar : Fin N → ℝ,
        (∀ i, 0 ≤ fstar i ∧ fstar i ≤ w' i) ∧
        C / 2 ≤ (∑ i : Fin N, fstar i) ∧
        (∑ i : Fin N, fstar i) ≤ C / 2 + (N : ℝ) * eps ∧
        (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then fstar i * fstar j else 0) ≤
          (A' + (N : ℝ) * eps) ^ 2 / 8 := by
      have hf1_bd : ∀ i, 0 ≤ f1 i ∧ f1 i ≤ w' i := fun i => by
        rw [hf1_eq i]; exact ⟨by linarith [hu1_nn i, hov_nn i], by linarith [hpart_eq i, hu2_nn i, hgp_nn i]⟩
      have hf2_bd : ∀ i, 0 ≤ f2 i ∧ f2 i ≤ w' i := fun i => by
        rw [hf2_eq i]; exact ⟨by linarith [hov_nn i, hu2_nn i], by linarith [hpart_eq i, hu1_nn i, hgp_nn i]⟩
      by_cases hle :
          (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then f1 i * f1 j else 0) ≤
          (A' + (N : ℝ) * eps) ^ 2 / 8
      · exact ⟨f1, hf1_bd, hf1_bounds.1, hf1_bounds.2, hle⟩
      · exact ⟨f2, hf2_bd, hf2_bounds.1, hf2_bounds.2, by linarith⟩
    rcases hex_fstar with ⟨fstar, hfstar_bd, hfstar_lo, hfstar_hi, hfstar_E⟩
    -- Clip `fstar` to `w` and adjust mass to exact `C / 2`!
    let fc : Fin N → ℝ := fun i => min (fstar i) (w i)
    have hfc_nn : ∀ i, 0 ≤ fc i := fun i => le_min (hfstar_bd i).1 (hw i)
    have hfc_le_w : ∀ i, fc i ≤ w i := fun i => min_le_right _ _
    have hfc_le_fstar : ∀ i, fc i ≤ fstar i := fun i => min_le_left _ _
    have hfc_ge_sub : ∀ i, fstar i - eps ≤ fc i := fun i => by
      refine le_min (by linarith) ?_
      have h2 := (hfstar_bd i).2; dsimp only [w'] at h2; linarith
    have hfc_E : (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then fc i * fc j else 0) ≤
        (A' + (N : ℝ) * eps) ^ 2 / 8 := by
      have hle : (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then fc i * fc j else 0) ≤
          ∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then fstar i * fstar j else 0 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact mul_le_mul (hfc_le_fstar i) (hfc_le_fstar j) (hfc_nn j) (hfstar_bd i).1
        · exact le_rfl
      linarith
    set Sc : ℝ := ∑ i : Fin N, fc i
    have hSc_lo : C / 2 - (N : ℝ) * eps ≤ Sc := by
      have h1 : (∑ i : Fin N, (fstar i - eps)) ≤ Sc := Finset.sum_le_sum fun i _ => hfc_ge_sub i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith
    have hSc_le_C : Sc ≤ C := Finset.sum_le_sum fun i _ => hfc_le_w i
    -- Final analytic margin: `(A' + N * eps)^2 / 8 + N * eps * C <= C^2 / 50`!
    have hmargin : (A' + (N : ℝ) * eps) ^ 2 / 8 + (N : ℝ) * eps * C ≤ C ^ 2 / 50 := by
      have hq1_le_N : ((q + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show q + 1 ≤ N by omega)
      have hA'_le : A' + (N : ℝ) * eps ≤ A + 2 * (N : ℝ) * eps := by
        dsimp only [A']; nlinarith only [hq1_le_N, heps_pos]
      have hsq : (A' + (N : ℝ) * eps) ^ 2 ≤ (A + 2 * (N : ℝ) * eps) ^ 2 := by
        have h0 : 0 ≤ A' + (N : ℝ) * eps := by dsimp only [A']; positivity
        nlinarith only [hA'_le, h0]
      have heps_sq : ((N : ℝ) * eps) ^ 2 ≤ (N : ℝ) * (N : ℝ) * eps := by
        nlinarith only [heps_pos, heps_le1, hN_pos]
      have hden_eq : denom = (N : ℝ) * (A + C + (N : ℝ) + 1) := rfl
      have hne_nn : 0 ≤ (N : ℝ) * eps := mul_nonneg (le_of_lt hN_pos) (le_of_lt heps_pos)
      have hne_mul : (N : ℝ) * eps * (A + C + (N : ℝ)) ≤ eps * denom := by
        rw [hden_eq]; nlinarith only [hne_nn]
      nlinarith only [hsq, heps_sq, hne_mul, heps_gap, hA_nn, hC_pos, hN_pos, heps_pos, hdenom_pos]
    by_cases hSc_ge : C / 2 ≤ Sc
    · -- Case 1: `Sc >= C / 2`, scale `fc` down by `t = (C / 2) / Sc ∈ (0, 1]`!
      have hSc_pos : 0 < Sc := by linarith only [hSc_ge, hC_pos]
      set t : ℝ := (C / 2) / Sc
      have ht0 : 0 ≤ t := div_nonneg (by linarith only [hC_pos]) (le_of_lt hSc_pos)
      have ht1 : t ≤ 1 := (div_le_one hSc_pos).mpr hSc_ge
      refine ⟨fun i => t * fc i, fun i => ⟨mul_nonneg ht0 (hfc_nn i), ?_⟩, ?_, ?_⟩
      · calc t * fc i ≤ 1 * fc i := mul_le_mul_of_nonneg_right ht1 (hfc_nn i)
          _ = fc i := one_mul _
          _ ≤ w i := hfc_le_w i
      · rw [← Finset.mul_sum]; dsimp only [t]
        change (C / 2 / Sc) * Sc = C / 2
        exact div_mul_cancel₀ (C / 2) (ne_of_gt hSc_pos)
      · have hE : (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then (t * fc i) * (t * fc j) else 0) =
            t ^ 2 * (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then fc i * fc j else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [hE]
        have hE_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then fc i * fc j else 0 :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
            split_ifs; exact mul_nonneg (hfc_nn i) (hfc_nn j); exact le_rfl
        have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
        have h1 : (1 / 2 : ℝ) * (t ^ 2 * ∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then fc i * fc j else 0) ≤
            (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then fc i * fc j else 0) := by
          nlinarith only [ht2, hE_nn]
        have hne_nn : 0 ≤ (N : ℝ) * eps * C := by positivity
        linarith only [h1, hfc_E, hmargin, hne_nn]
    · -- Case 2: `Sc < C / 2`, refill proportionally from `w - fc`!
      push Not at hSc_ge
      have hrem_pos : 0 < C - Sc := by linarith only [hSc_ge, hC_pos]
      set δ : ℝ := (C / 2 - Sc) / (C - Sc)
      have hδ0 : 0 ≤ δ := div_nonneg (by linarith only [hSc_ge]) (le_of_lt hrem_pos)
      have hδ1 : δ ≤ 1 := (div_le_one hrem_pos).mpr
        (by linarith only [hC_pos, show 0 ≤ Sc from Finset.sum_nonneg fun i _ => hfc_nn i])
      let h : Fin N → ℝ := fun i => δ * (w i - fc i)
      let f : Fin N → ℝ := fun i => fc i + h i
      have hh_nn : ∀ i, 0 ≤ h i := fun i => mul_nonneg hδ0 (by linarith only [hfc_le_w i])
      have hf_le_w : ∀ i, f i ≤ w i := fun i => by
        dsimp only [f, h]; nlinarith only [hδ1, hfc_le_w i]
      have hh_sum : (∑ i : Fin N, h i) = C / 2 - Sc := by
        dsimp only [h]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        change ((C / 2 - Sc) / (C - Sc)) * (C - Sc) = C / 2 - Sc
        exact div_mul_cancel₀ (C / 2 - Sc) (ne_of_gt hrem_pos)
      refine ⟨f, fun i => ⟨by dsimp only [f]; linarith only [hfc_nn i, hh_nn i], hf_le_w i⟩, ?_, ?_⟩
      · dsimp only [f]; rw [Finset.sum_add_distrib, hh_sum]; dsimp only [Sc]; ring
      · have hdiff : (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then f i * f j else 0) -
            (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then fc i * fc j else 0) ≤
            2 * (∑ i : Fin N, h i) * C := by
          have h1 : (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then f i * f j else 0) -
              (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then fc i * fc j else 0) =
              ∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then (h i * f j + fc i * h j) else 0 := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs
            · dsimp only [f]; ring
            · ring
          rw [h1]
          calc (∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then (h i * f j + fc i * h j) else 0)
              ≤ ∑ i : Fin N, ∑ j : Fin N, (h i * w j + w i * h j) := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                have hnn_rhs : 0 ≤ h i * w j + w i * h j := by
                  nlinarith only [hh_nn i, hh_nn j, hw i, hw j]
                split_ifs
                · nlinarith only [hh_nn i, hh_nn j, hf_le_w j, hfc_le_w i]
                · exact hnn_rhs
            _ = (∑ i : Fin N, h i) * (∑ j : Fin N, w j) + (∑ i : Fin N, w i) * (∑ j : Fin N, h j) := by
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
            _ = 2 * (∑ i : Fin N, h i) * C := by dsimp only [C]; ring
        have hhs_le : (∑ i : Fin N, h i) ≤ (N : ℝ) * eps := by linarith only [hh_sum, hSc_lo]
        have hmul : (∑ i : Fin N, h i) * C ≤ (N : ℝ) * eps * C := by nlinarith only [hhs_le, hC_pos]
        linarith only [hdiff, hfc_E, hmargin, hmul]

end MainAndrasfaiTheorem

section HomomorphismCorollaries

/-- **Homomorphism corollary (full finite graph)**:
If `H` on a finite vertex set `V` has a graph homomorphism `φ : V -> Fin (3*q + 2)` into `And(q)` (`q >= 1`),
then EVERY nonnegative weight vector `wt : V -> R` summing to `C > 0` has a fractional half
`g : V -> R` (`0 <= g v <= wt v`, `∑ g = C / 2`) of unordered edge energy `<= C^2 / 50`. -/
theorem andrasfai_hom_sparse_half {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (q : ℕ) (hq : 1 ≤ q)
    (φ : V → Fin (3 * q + 2))
    (hφ : ∀ u v : V, H.Adj u v → andAdj q (φ u) (φ v))
    (wt : V → ℝ) (hwt : ∀ v, 0 ≤ wt v) (hC_pos : 0 < ∑ v, wt v) :
    let C := ∑ v, wt v
    ∃ g : V → ℝ,
      (∀ v, 0 ≤ g v ∧ g v ≤ wt v) ∧
      (∑ v, g v) = C / 2 ∧
      (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, if H.Adj u v then g u * g v else 0) ≤ C ^ 2 / 50 := by
  intro C
  let N : ℕ := 3 * q + 2
  let w : Fin N → ℝ := fun i => ∑ v ∈ Finset.univ.filter (fun v : V => φ v = i), wt v
  have hw : ∀ i, 0 ≤ w i := fun i => Finset.sum_nonneg fun v _ => hwt v
  have hw_sum : (∑ i : Fin N, w i) = C := by
    dsimp only [w, C]
    exact Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ (φ v)) wt
  rcases andrasfai_blowup_sparse_half q hq w hw (by rw [hw_sum]; exact hC_pos) with
    ⟨f, hf_bd, hf_sum, hf_E⟩
  rw [hw_sum] at hf_sum hf_E
  let g : V → ℝ := fun v => if w (φ v) = 0 then 0 else (f (φ v) / w (φ v)) * wt v
  have hg_bd : ∀ v, 0 ≤ g v ∧ g v ≤ wt v := fun v => by
    dsimp only [g]
    split_ifs with h0
    · exact ⟨le_rfl, hwt v⟩
    · have hw_pos : 0 < w (φ v) := lt_of_le_of_ne (hw (φ v)) (Ne.symm h0)
      have hrat0 : 0 ≤ f (φ v) / w (φ v) := div_nonneg (hf_bd (φ v)).1 (le_of_lt hw_pos)
      have hrat1 : f (φ v) / w (φ v) ≤ 1 := (div_le_one hw_pos).mpr (hf_bd (φ v)).2
      exact ⟨mul_nonneg hrat0 (hwt v), by nlinarith [hwt v]⟩
  have hg_fiber : ∀ i : Fin N, (∑ v ∈ Finset.univ.filter (fun v : V => φ v = i), g v) = f i := fun i => by
    by_cases h0 : w i = 0
    · have hf0 : f i = 0 := le_antisymm (by linarith [(hf_bd i).2]) (hf_bd i).1
      rw [hf0]
      refine Finset.sum_eq_zero fun v hv => ?_
      have hφv : φ v = i := (Finset.mem_filter.mp hv).2
      dsimp only [g]; rw [hφv, if_pos h0]
    · have hsum : (∑ v ∈ Finset.univ.filter (fun v : V => φ v = i), g v) =
          (f i / w i) * ∑ v ∈ Finset.univ.filter (fun v : V => φ v = i), wt v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hφv : φ v = i := (Finset.mem_filter.mp hv).2
        dsimp only [g]; rw [hφv, if_neg h0]
      rw [hsum]
      change (f i / w i) * w i = f i
      exact div_mul_cancel₀ _ h0
  refine ⟨g, hg_bd, ?_, ?_⟩
  · calc (∑ v : V, g v)
        = ∑ i : Fin N, ∑ v ∈ Finset.univ.filter (fun v : V => φ v = i), g v :=
          (Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ (φ v)) g).symm
      _ = ∑ i : Fin N, f i := Finset.sum_congr rfl fun i _ => hg_fiber i
      _ = C / 2 := hf_sum
  · have hE_le : (∑ u : V, ∑ v : V, if H.Adj u v then g u * g v else 0) ≤
        ∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then f i * f j else 0 := by
      calc (∑ u : V, ∑ v : V, if H.Adj u v then g u * g v else 0)
          ≤ ∑ u : V, ∑ v : V, if andAdj q (φ u) (φ v) then g u * g v else 0 := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd (hφ u v h1) h2
            · exact mul_nonneg (hg_bd u).1 (hg_bd v).1
            · exact le_rfl
        _ = ∑ i : Fin N, ∑ u ∈ Finset.univ.filter (fun u : V => φ u = i),
              ∑ v : V, if andAdj q (φ u) (φ v) then g u * g v else 0 :=
            (Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ _ => Finset.mem_univ _) _).symm
        _ = ∑ i : Fin N, ∑ u ∈ Finset.univ.filter (fun u : V => φ u = i),
              ∑ j : Fin N, ∑ v ∈ Finset.univ.filter (fun v : V => φ v = j),
                if andAdj q (φ u) (φ v) then g u * g v else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
            exact (Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ _ => Finset.mem_univ _) _).symm
        _ = ∑ i : Fin N, ∑ j : Fin N, if andAdj q i j then f i * f j else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hadj : andAdj q i j
            · rw [if_pos hadj]
              calc (∑ u ∈ Finset.univ.filter (fun u : V => φ u = i),
                      ∑ v ∈ Finset.univ.filter (fun v : V => φ v = j),
                        if andAdj q (φ u) (φ v) then g u * g v else 0)
                  = ∑ u ∈ Finset.univ.filter (fun u : V => φ u = i),
                      ∑ v ∈ Finset.univ.filter (fun v : V => φ v = j), g u * g v := by
                    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
                    rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2, if_pos hadj]
                _ = (∑ u ∈ Finset.univ.filter (fun u : V => φ u = i), g u) *
                    (∑ v ∈ Finset.univ.filter (fun v : V => φ v = j), g v) := by
                    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
                _ = f i * f j := by rw [hg_fiber i, hg_fiber j]
            · rw [if_neg hadj]
              refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
              rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2, if_neg hadj]
    linarith

/-- **Subset homomorphism corollary** (ready for direct use on induced subgraphs `S : Finset V`, e.g. the
core `P ∪ Q ∪ Z` in `SingleDiagonalSparseHalf.lean`):
If `H[S]` has a homomorphism `φ : V -> Fin (3*q + 2)` into `And(q)` (`q >= 1`), then any nonnegative
weights `wt : V -> R` with `C = ∑_{v ∈ S} wt v > 0` yield `g : V -> R` supported on `S`
(`∀ v ∉ S, g v = 0`, `∀ v ∈ S, 0 ≤ g v ≤ wt v`, `∑_{v ∈ S} g v = C / 2`) of unordered `S`-energy `<= C^2 / 50`. -/
theorem andrasfai_hom_subset_sparse_half {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) (q : ℕ) (hq : 1 ≤ q)
    (φ : V → Fin (3 * q + 2))
    (hφ : ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → andAdj q (φ u) (φ v))
    (wt : V → ℝ) (hwt : ∀ v ∈ S, 0 ≤ wt v) (hC_pos : 0 < ∑ v ∈ S, wt v) :
    let C := ∑ v ∈ S, wt v
    ∃ g : V → ℝ,
      (∀ v, v ∉ S → g v = 0) ∧
      (∀ v ∈ S, 0 ≤ g v ∧ g v ≤ wt v) ∧
      (∑ v ∈ S, g v) = C / 2 ∧
      (1 / 2 : ℝ) * (∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then g u * g v else 0) ≤ C ^ 2 / 50 := by
  intro C
  let HS : SimpleGraph {v : V // v ∈ S} :=
    { Adj := fun a b => H.Adj a.1 b.1
      symm := ⟨fun a b h => (H.adj_comm a.1 b.1).mp h⟩
      loopless := ⟨fun a h => H.loopless.irrefl a.1 h⟩ }
  let instDecHS : DecidableRel HS.Adj := fun a b => inferInstanceAs (Decidable (H.Adj a.1 b.1))
  have hC_sub : (∑ a : {v : V // v ∈ S}, wt a.1) = C := Finset.sum_coe_sort S wt
  rcases @andrasfai_hom_sparse_half {v : V // v ∈ S} _ _ HS instDecHS q hq (fun a => φ a.1)
      (fun a b h => hφ a.1 a.2 b.1 b.2 h) (fun a => wt a.1) (fun a => hwt a.1 a.2)
      (by rw [hC_sub]; exact hC_pos) with ⟨g0, hg0_bd, hg0_sum, hg0_E⟩
  rw [hC_sub] at hg0_sum hg0_E
  let g : V → ℝ := fun v => if hv : v ∈ S then g0 ⟨v, hv⟩ else 0
  refine ⟨g, fun v hv => by dsimp only [g]; rw [dif_neg hv],
    fun v hv => by dsimp only [g]; rw [dif_pos hv]; exact hg0_bd ⟨v, hv⟩, ?_, ?_⟩
  · calc (∑ v ∈ S, g v)
        = ∑ a : {v : V // v ∈ S}, g a.1 := (Finset.sum_coe_sort S g).symm
      _ = ∑ a : {v : V // v ∈ S}, g0 a := Finset.sum_congr rfl fun a _ => by dsimp only [g]; rw [dif_pos a.2]
      _ = C / 2 := hg0_sum
  · have hE : (∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then g u * g v else 0) =
        ∑ a : {v : V // v ∈ S}, ∑ b : {v : V // v ∈ S}, if HS.Adj a b then g0 a * g0 b else 0 := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [g, HS]; rw [dif_pos a.2, dif_pos b.2]
    rw [hE]; exact hg0_E

end HomomorphismCorollaries

end

end OMA.BelowThird.AndrasfaiSparseHalf

namespace OMA.R3H2.VegaLargeSparseHalf
open Finset

private lemma two_mul_induce_edgeSet_ncard_local {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, (S.filter (G.Adj u)).card := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = (G.induce (S : Set V)).edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => (S.filter (G.Adj u)).card)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1; ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩; exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩; exact ⟨v, hv, hadj, rfl⟩

/-- A fractional half `f : V -> [0, 1]` of total weight at least `n / 2` and
directed edge cost at most `n^2 / 25` yields a genuine half-set `S` with
`2 * |S| + 1 >= n` and `50 * e(G[S]) <= n^2`. -/
theorem fractional_sparse_half_to_set {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : 2 ∣ Fintype.card V)
    (f : V → ℝ)
    (h0 : ∀ v, 0 ≤ f v)
    (h1 : ∀ v, f v ≤ 1)
    (hsum : (Fintype.card V : ℝ) / 2 ≤ ∑ v, f v)
    (hcost : (∑ x, ∑ y, if G.Adj x y then f x * f y else 0) ≤ (Fintype.card V : ℝ) ^ 2 / 25) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_cases hn0 : Fintype.card V = 0
  · refine ⟨∅, by simp [hn0], ?_⟩
    have hempty : (G.induce (∅ : Set V)).edgeSet = ∅ := by
      ext e; simp only [Set.mem_empty_iff_false, iff_false]
      intro he; rcases e with ⟨u, _⟩; exact u.2
    rw [hempty, Set.ncard_empty]; simp
  · have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    set s : ℝ := ∑ v : V, f v
    have hs_pos : 0 < s := by linarith
    let c : ℝ := ((Fintype.card V : ℝ) / 2) / s
    have hc0 : 0 ≤ c := div_nonneg (by linarith) (le_of_lt hs_pos)
    have hc1 : c ≤ 1 := (div_le_one hs_pos).mpr hsum
    let f' : V → ℝ := fun v => c * f v
    have hf'0 : ∀ v, 0 ≤ f' v := fun v => mul_nonneg hc0 (h0 v)
    have hf'1 : ∀ v, f' v ≤ 1 := fun v => by
      dsimp only [f']
      calc c * f v ≤ 1 * 1 := mul_le_mul hc1 (h1 v) (h0 v) (by norm_num)
        _ = 1 := one_mul 1
    have hf'sum : (∑ v : V, f' v) = (Fintype.card V : ℝ) / 2 := by
      dsimp only [f', c]; rw [← Finset.mul_sum]; change ((Fintype.card V : ℝ) / 2 / s) * s = _
      exact div_mul_cancel₀ _ (ne_of_gt hs_pos)
    have hf'cost : OMA.BelowThird.LargeIndepExplicitHalves.dirCost G f' ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
      have hsc : OMA.BelowThird.LargeIndepExplicitHalves.dirCost G f' =
          c ^ 2 * OMA.BelowThird.LargeIndepExplicitHalves.dirCost G f := by
        unfold OMA.BelowThird.LargeIndepExplicitHalves.dirCost; dsimp only [f']
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      rw [hsc]
      have hnn : 0 ≤ OMA.BelowThird.LargeIndepExplicitHalves.dirCost G f :=
        OMA.BelowThird.LargeIndepExplicitHalves.dirCost_nonneg G h0
      have hc2 : c ^ 2 ≤ 1 := by nlinarith
      have hcf : OMA.BelowThird.LargeIndepExplicitHalves.dirCost G f ≤ (Fintype.card V : ℝ) ^ 2 / 25 := hcost
      nlinarith
    rcases OMA.BelowThird.LargeIndepExplicitHalves.fractional_half_to_finset G f' hf'0 hf'1 hf'sum with ⟨S, hScard, hSedge⟩
    refine ⟨(S : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, hScard]; rcases heven with ⟨m, hm⟩; omega
    · have hdir_eq : OMA.BelowThird.LargeIndepExplicitHalves.dirEdgeCount G S =
          2 * (G.induce (S : Set V)).edgeSet.ncard := by
        rw [two_mul_induce_edgeSet_ncard_local G S]
        unfold OMA.BelowThird.LargeIndepExplicitHalves.dirEdgeCount
        refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
      have hreal : (50 : ℝ) * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
        have h2 : (2 : ℝ) * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
          have hcast : ((OMA.BelowThird.LargeIndepExplicitHalves.dirEdgeCount G S : ℕ) : ℝ) =
              (2 : ℝ) * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) := by
            rw [hdir_eq]; push_cast; ring
          linarith
        linarith
      exact_mod_cast (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hreal :
        ((50 * (G.induce (S : Set V)).edgeSet.ncard : ℕ) : ℝ) ≤ ((Fintype.card V ^ 2 : ℕ) : ℝ))

/-- Double-counting control-weight identity on any finite template graph `T`:
if weights `omega : T -> R` satisfy `sum_v omega_v = 3k - 1` and
`sum_{u ~ v} omega_u = k` for every `v : T`, and `w : T -> R` is a probability
distribution (`sum_v w_v = 1`), then `sum_v omega_v * (deg_w(v) - 1/3) = 1/3`. -/
theorem control_weight_identity {T : Type*} [Fintype T] [DecidableEq T]
    (adj : T → T → Prop) [DecidableRel adj] (hsym : ∀ u v, adj u v ↔ adj v u)
    (omega w : T → ℝ) (k : ℝ)
    (homega_sum : ∑ v : T, omega v = 3 * k - 1)
    (homega_nbr : ∀ v : T, (∑ u : T, if adj u v then omega u else 0) = k)
    (hw_sum : ∑ v : T, w v = 1) :
    (∑ v : T, omega v * ((∑ u : T, if adj v u then w u else 0) - 1 / 3)) = 1 / 3 := by
  have h1 : (∑ v : T, omega v * (∑ u : T, if adj v u then w u else 0)) = k := by
    calc (∑ v : T, omega v * (∑ u : T, if adj v u then w u else 0))
        = ∑ v : T, ∑ u : T, if adj v u then omega v * w u else 0 := by
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
          split_ifs <;> ring
      _ = ∑ u : T, ∑ v : T, if adj v u then omega v * w u else 0 := Finset.sum_comm
      _ = ∑ u : T, (∑ v : T, if adj v u then omega v else 0) * w u := by
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro v _
          split_ifs <;> ring
      _ = ∑ u : T, k * w u := by
          apply Finset.sum_congr rfl; intro u _
          rw [homega_nbr u]
      _ = k := by rw [← Finset.mul_sum, hw_sum, mul_one]
  have h2 : (∑ v : T, omega v * ((∑ u : T, if adj v u then w u else 0) - 1 / 3)) =
      (∑ v : T, omega v * (∑ u : T, if adj v u then w u else 0)) - (1 / 3) * (∑ v : T, omega v) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro v _; ring
  rw [h2, h1, homega_sum]; ring

/-- Consequence of `control_weight_identity`: if `deg_w(v) >= 1/3` for all `v`
and `omega v >= m > 0` on a subset `O` of outer vertices, then
`m * sum_{v in O} (deg_w(v) - 1/3) <= 1/3`. -/
theorem control_weight_outer_excess_le {T : Type*} [Fintype T] [DecidableEq T]
    (adj : T → T → Prop) [DecidableRel adj] (hsym : ∀ u v, adj u v ↔ adj v u)
    (omega w : T → ℝ) (k m : ℝ) (O : Finset T)
    (homega_nonneg : ∀ v, 0 ≤ omega v)
    (homega_sum : ∑ v : T, omega v = 3 * k - 1)
    (homega_nbr : ∀ v : T, (∑ u : T, if adj u v then omega u else 0) = k)
    (hw_sum : ∑ v : T, w v = 1)
    (hdeg : ∀ v : T, 1 / 3 ≤ ∑ u : T, if adj v u then w u else 0)
    (hO : ∀ v ∈ O, m ≤ omega v) :
    m * (∑ v ∈ O, ((∑ u : T, if adj v u then w u else 0) - 1 / 3)) ≤ 1 / 3 := by
  have hid := control_weight_identity adj hsym omega w k homega_sum homega_nbr hw_sum
  calc m * (∑ v ∈ O, ((∑ u : T, if adj v u then w u else 0) - 1 / 3))
      = ∑ v ∈ O, m * ((∑ u : T, if adj v u then w u else 0) - 1 / 3) := Finset.mul_sum ..
    _ ≤ ∑ v ∈ O, omega v * ((∑ u : T, if adj v u then w u else 0) - 1 / 3) := by
        apply Finset.sum_le_sum; intro v hv
        exact mul_le_mul_of_nonneg_right (hO v hv) (sub_nonneg.mpr (hdeg v))
    _ ≤ ∑ v : T, omega v * ((∑ u : T, if adj v u then w u else 0) - 1 / 3) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro v _ _; exact mul_nonneg (homega_nonneg v) (sub_nonneg.mpr (hdeg v))
    _ = 1 / 3 := hid

/- ## Section 2: Vega Partition Model and Outer Degree Identities -/

/-- The 11 coarse parts of a Vega blowup:
`0, 1, 2` are `A_0, A_1, A_2`; `3, 4, 5` are `B_0, B_1, B_2`;
`6, 7, 8` are internal independent color classes `C_0, C_1, C_2`;
`9` is apex `X`; `10` is apex `Y`. -/
def vegaCoarseAdj : Fin 11 → Fin 11 → Bool
  | 0, 4 | 4, 0 | 0, 5 | 5, 0 | 0, 6 | 6, 0 | 0, 9 | 9, 0 => true
  | 1, 3 | 3, 1 | 1, 5 | 5, 1 | 1, 7 | 7, 1 | 1, 9 | 9, 1 => true
  | 2, 3 | 3, 2 | 2, 4 | 4, 2 | 2, 8 | 8, 2 | 2, 9 | 9, 2 => true
  | 3, 6 | 6, 3 | 3, 10 | 10, 3 => true
  | 4, 7 | 7, 4 | 4, 10 | 10, 4 => true
  | 5, 8 | 8, 5 | 5, 10 | 10, 5 => true
  | 6, 7 | 7, 6 | 6, 8 | 8, 6 | 7, 8 | 8, 7 => true
  | 9, 10 | 10, 9 => true
  | _, _ => false

/-- A Vega partition of `G` into the 11 coarse classes `A_0..2, B_0..2, C_0..2, X, Y`,
satisfying the outer Vega adjacency constraints and `deg_{G_0}(v) >= n / 3` on the
present outer/apex classes. -/
structure VegaData (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  cls : V → Fin 11
  hsub : ∀ u v : V, G.Adj u v → vegaCoarseAdj (cls u) (cls v) = true
  hn : 0 < Fintype.card V
  hxi : 1 / 3 ≤ ((Finset.univ.filter fun v => cls v = 0 ∨ cls v = 1 ∨ cls v = 2 ∨ cls v = 10).card : ℝ) / Fintype.card V
  hA0 : 1 / 3 ≤ ((Finset.univ.filter fun v => cls v = 4 ∨ cls v = 5 ∨ cls v = 6 ∨ cls v = 9).card : ℝ) / Fintype.card V
  hA1 : 1 / 3 ≤ ((Finset.univ.filter fun v => cls v = 3 ∨ cls v = 5 ∨ cls v = 7 ∨ cls v = 9).card : ℝ) / Fintype.card V
  hA2 : 1 / 3 ≤ ((Finset.univ.filter fun v => cls v = 3 ∨ cls v = 4 ∨ cls v = 8 ∨ cls v = 9).card : ℝ) / Fintype.card V
  hB0 : 1 / 3 ≤ ((Finset.univ.filter fun v => cls v = 1 ∨ cls v = 2 ∨ cls v = 6 ∨ cls v = 10).card : ℝ) / Fintype.card V
  hB1 : 1 / 3 ≤ ((Finset.univ.filter fun v => cls v = 0 ∨ cls v = 2 ∨ cls v = 7 ∨ cls v = 10).card : ℝ) / Fintype.card V
  hB2 : 1 / 3 ≤ ((Finset.univ.filter fun v => cls v = 0 ∨ cls v = 1 ∨ cls v = 8 ∨ cls v = 10).card : ℝ) / Fintype.card V

namespace VegaData

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Normalized class mass `w(i) = |cls^{-1}(i)| / n`. -/
noncomputable def w (D : VegaData V G) (i : Fin 11) : ℝ :=
  ((Finset.univ.filter fun v => D.cls v = i).card : ℝ) / Fintype.card V

lemma n_pos (D : VegaData V G) : (0 : ℝ) < Fintype.card V := by exact_mod_cast D.hn

lemma w_nonneg (D : VegaData V G) (i : Fin 11) : 0 ≤ D.w i := by
  unfold w; positivity

lemma sum_w (D : VegaData V G) : ∑ i : Fin 11, D.w i = 1 := by
  unfold w
  rw [← Finset.sum_div]
  have hcard : ∑ i : Fin 11, (Finset.univ.filter fun v : V => D.cls v = i).card = Fintype.card V := by
    have := Finset.card_eq_sum_card_fiberwise (f := D.cls) (s := Finset.univ) (t := Finset.univ)
      (fun v _ => Finset.mem_univ _)
    simpa [Finset.card_univ] using this.symm
  have hcast : (∑ i : Fin 11, ((Finset.univ.filter fun v : V => D.cls v = i).card : ℝ)) = Fintype.card V := by
    exact_mod_cast hcard
  rw [hcast, div_self (ne_of_gt D.n_pos)]

lemma sum_fin11_explicit (z : Fin 11 → ℝ) :
    (∑ i : Fin 11, z i) = z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7 + z 8 + z 9 + z 10 := by
  have hu : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [hu]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

lemma sum_w_explicit (D : VegaData V G) :
    D.w 0 + D.w 1 + D.w 2 + D.w 3 + D.w 4 + D.w 5 + D.w 6 + D.w 7 + D.w 8 + D.w 9 + D.w 10 = 1 := by
  rw [← sum_fin11_explicit, D.sum_w]

private lemma filter_four_card (D : VegaData V G) {a b c d : Fin 11}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ((Finset.univ.filter fun v => D.cls v = a ∨ D.cls v = b ∨ D.cls v = c ∨ D.cls v = d).card : ℝ) / Fintype.card V =
      D.w a + D.w b + D.w c + D.w d := by
  unfold w
  have hU : (Finset.univ.filter fun v => D.cls v = a ∨ D.cls v = b ∨ D.cls v = c ∨ D.cls v = d) =
      (Finset.univ.filter fun v => D.cls v = a) ∪ (Finset.univ.filter fun v => D.cls v = b) ∪
      (Finset.univ.filter fun v => D.cls v = c) ∪ (Finset.univ.filter fun v => D.cls v = d) := by
    ext v; simp [or_assoc]
  have hd : ∀ i j : Fin 11, i ≠ j → Disjoint (Finset.univ.filter fun v => D.cls v = i) (Finset.univ.filter fun v => D.cls v = j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hij (h1.symm.trans h2)
  rw [hU, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · push_cast; ring
  · exact hd a b hab
  · exact Finset.disjoint_union_left.mpr ⟨hd a c hac, hd b c hbc⟩
  · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd a d had, hd b d hbd⟩, hd c d hcd⟩

/-- Outer excess `exA_j = deg_{G_0}(A_j)/n - 1/3`, `exB_j = deg_{G_0}(B_j)/n - 1/3`. -/
noncomputable def P (D : VegaData V G) : ℝ := D.w 0 + D.w 1 + D.w 2
noncomputable def Q (D : VegaData V G) : ℝ := D.w 3 + D.w 4 + D.w 5
noncomputable def C (D : VegaData V G) : ℝ := D.w 6 + D.w 7 + D.w 8
noncomputable def xi (D : VegaData V G) : ℝ := D.P + D.w 10 - 1 / 3
noncomputable def eta (D : VegaData V G) : ℝ := D.Q + D.w 9 - 1 / 3
noncomputable def exA0 (D : VegaData V G) : ℝ := D.w 4 + D.w 5 + D.w 6 + D.w 9 - 1 / 3
noncomputable def exA1 (D : VegaData V G) : ℝ := D.w 3 + D.w 5 + D.w 7 + D.w 9 - 1 / 3
noncomputable def exA2 (D : VegaData V G) : ℝ := D.w 3 + D.w 4 + D.w 8 + D.w 9 - 1 / 3
noncomputable def exB0 (D : VegaData V G) : ℝ := D.w 1 + D.w 2 + D.w 6 + D.w 10 - 1 / 3
noncomputable def exB1 (D : VegaData V G) : ℝ := D.w 0 + D.w 2 + D.w 7 + D.w 10 - 1 / 3
noncomputable def exB2 (D : VegaData V G) : ℝ := D.w 0 + D.w 1 + D.w 8 + D.w 10 - 1 / 3
noncomputable def HA (D : VegaData V G) : ℝ := D.exA0 + D.exA1 + D.exA2
noncomputable def HB (D : VegaData V G) : ℝ := D.exB0 + D.exB1 + D.exB2
noncomputable def H (D : VegaData V G) : ℝ := D.HA + D.HB

lemma xi_nonneg (D : VegaData V G) : 0 ≤ D.xi := by
  have h := D.hxi
  rw [D.filter_four_card (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at h
  unfold xi P; linarith

lemma exA0_nonneg (D : VegaData V G) : 0 ≤ D.exA0 := by
  have h := D.hA0
  rw [D.filter_four_card (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at h
  unfold exA0; linarith

lemma exA1_nonneg (D : VegaData V G) : 0 ≤ D.exA1 := by
  have h := D.hA1
  rw [D.filter_four_card (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at h
  unfold exA1; linarith

lemma exA2_nonneg (D : VegaData V G) : 0 ≤ D.exA2 := by
  have h := D.hA2
  rw [D.filter_four_card (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at h
  unfold exA2; linarith

lemma exB0_nonneg (D : VegaData V G) : 0 ≤ D.exB0 := by
  have h := D.hB0
  rw [D.filter_four_card (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at h
  unfold exB0; linarith

lemma exB1_nonneg (D : VegaData V G) : 0 ≤ D.exB1 := by
  have h := D.hB1
  rw [D.filter_four_card (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at h
  unfold exB1; linarith

lemma exB2_nonneg (D : VegaData V G) : 0 ≤ D.exB2 := by
  have h := D.hB2
  rw [D.filter_four_card (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at h
  unfold exB2; linarith

lemma outer_identities (D : VegaData V G) :
    D.w 0 = D.w 6 + D.xi - D.exB0 ∧
    D.w 1 = D.w 7 + D.xi - D.exB1 ∧
    D.w 2 = D.w 8 + D.xi - D.exB2 ∧
    D.w 3 = D.w 6 + D.eta - D.exA0 ∧
    D.w 4 = D.w 7 + D.eta - D.exA1 ∧
    D.w 5 = D.w 8 + D.eta - D.exA2 ∧
    D.C = 1 / 3 - D.xi - D.eta ∧
    D.w 9 = D.xi - D.eta + D.HA ∧
    D.w 10 = D.eta - D.xi + D.HB ∧
    D.w 9 + D.w 10 = D.H := by
  have hsum := D.sum_w_explicit
  unfold H HA HB xi eta P Q C exA0 exA1 exA2 exB0 exB1 exB2
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Upper bound on the directed cost of a class-constant weight `alpha : Fin 11 -> [0, 1]`. -/
lemma class_const_cost_le (D : VegaData V G) [DecidableRel G.Adj]
    (α : Fin 11 → ℝ) (hα0 : ∀ i, 0 ≤ α i) :
    (∑ u : V, ∑ v : V, if G.Adj u v then α (D.cls u) * α (D.cls v) else 0) ≤
      (Fintype.card V : ℝ) ^ 2 *
        ∑ i : Fin 11, ∑ j : Fin 11,
          if vegaCoarseAdj i j then (α i * D.w i) * (α j * D.w j) else 0 := by
  have h1 : (∑ u : V, ∑ v : V, if G.Adj u v then α (D.cls u) * α (D.cls v) else 0) ≤
      ∑ u : V, ∑ v : V, if vegaCoarseAdj (D.cls u) (D.cls v) then α (D.cls u) * α (D.cls v) else 0 := by
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro v _
    split_ifs with hG hC
    · exact le_refl _
    · exfalso; exact hC (D.hsub u v hG)
    · exact mul_nonneg (hα0 _) (hα0 _)
    · exact le_refl 0
  refine h1.trans_eq ?_
  have hpart : ∀ (g : Fin 11 → ℝ),
      (∑ u : V, g (D.cls u)) = (Fintype.card V : ℝ) * ∑ i : Fin 11, g i * D.w i := by
    intro g
    have hfib := Finset.sum_fiberwise_of_maps_to (g := D.cls) (s := Finset.univ) (t := Finset.univ)
      (fun u _ => Finset.mem_univ _) (fun u => g (D.cls u))
    rw [← hfib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have hcon : ∑ u ∈ Finset.univ.filter (fun u => D.cls u = i), g (D.cls u) =
        ((Finset.univ.filter fun u => D.cls u = i).card : ℝ) * g i := by
      rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]), Finset.sum_const, nsmul_eq_mul]
    rw [hcon, w]
    have hn0 : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt D.n_pos
    field_simp [hn0]
  calc (∑ u : V, ∑ v : V, if vegaCoarseAdj (D.cls u) (D.cls v) then α (D.cls u) * α (D.cls v) else 0)
      = ∑ u : V, (Fintype.card V : ℝ) *
          ∑ j : Fin 11, (if vegaCoarseAdj (D.cls u) j then α (D.cls u) * α j else 0) * D.w j := by
        apply Finset.sum_congr rfl; intro u _
        exact hpart (fun j => if vegaCoarseAdj (D.cls u) j then α (D.cls u) * α j else 0)
    _ = (Fintype.card V : ℝ) * ∑ u : V,
          ∑ j : Fin 11, (if vegaCoarseAdj (D.cls u) j then α (D.cls u) * α j else 0) * D.w j := by
        rw [← Finset.mul_sum]
    _ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) *
          ∑ i : Fin 11, (∑ j : Fin 11, (if vegaCoarseAdj i j then α i * α j else 0) * D.w j) * D.w i) := by
        rw [hpart (fun i => ∑ j : Fin 11, (if vegaCoarseAdj i j then α i * α j else 0) * D.w j)]
    _ = (Fintype.card V : ℝ) ^ 2 *
          ∑ i : Fin 11, ∑ j : Fin 11, if vegaCoarseAdj i j then (α i * D.w i) * (α j * D.w j) else 0 := by
        rw [sq, mul_assoc]; congr 1; congr 1
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> ring

lemma class_const_sum (D : VegaData V G) (α : Fin 11 → ℝ) :
    (∑ u : V, α (D.cls u)) = (Fintype.card V : ℝ) * ∑ i : Fin 11, α i * D.w i := by
  have hfib := Finset.sum_fiberwise_of_maps_to (g := D.cls) (s := Finset.univ) (t := Finset.univ)
    (fun u _ => Finset.mem_univ _) (fun u => α (D.cls u))
  rw [← hfib, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  have hcon : ∑ u ∈ Finset.univ.filter (fun u => D.cls u = i), α (D.cls u) =
      ((Finset.univ.filter fun u => D.cls u = i).card : ℝ) * α i := by
    rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]), Finset.sum_const, nsmul_eq_mul]
  rw [hcon, w]
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt D.n_pos
  field_simp [hn0]

set_option maxHeartbeats 800000 in
/-- Explicit expansion of the 11-class Vega coarse quadratic form (twice undirected energy). -/
lemma vega_coarse_quad (z : Fin 11 → ℝ) :
    (∑ i : Fin 11, ∑ j : Fin 11, if vegaCoarseAdj i j then z i * z j else 0) =
      2 * (z 0 * z 4 + z 0 * z 5 + z 1 * z 3 + z 1 * z 5 + z 2 * z 3 + z 2 * z 4 +
           z 0 * z 6 + z 1 * z 7 + z 2 * z 8 +
           z 3 * z 6 + z 4 * z 7 + z 5 * z 8 +
           z 6 * z 7 + z 6 * z 8 + z 7 * z 8 +
           z 9 * (z 0 + z 1 + z 2) + z 10 * (z 3 + z 4 + z 5) + z 9 * z 10) := by
  simp only [sum_fin11_explicit]
  dsimp only [vegaCoarseAdj]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
  ring

/- ## Section 3: Small Internal Max Color (`J <= 5/48`, All `i >= 3`) -/

set_option maxHeartbeats 1200000 in
/-- If `max(J_0, J_1, J_2) <= 5/48` and the interior `C_0 union C_1 union C_2`
has a fractional half of directed cost at most `(C * n)^2 / 25` (e.g. via
Bedenknecht-Mota-Reiher-Schacht for Andrasfai subgraphs), then `G` has a
sparse half `S`. No upper bound on `H` is required. -/
theorem vega_small_J_sparse_half (D : VegaData V G) [DecidableRel G.Adj]
    (heven : 2 ∣ Fintype.card V)
    (hJ0 : D.w 6 ≤ 5 / 48) (hJ1 : D.w 7 ≤ 5 / 48) (hJ2 : D.w 8 ≤ 5 / 48)
    (hint : ∃ g : V → ℝ,
      (∀ v, 0 ≤ g v) ∧ (∀ v, g v ≤ 1) ∧
      (∀ v, (D.cls v).1 < 6 ∨ 8 < (D.cls v).1 → g v = 0) ∧
      (∑ v, g v) = (D.C * Fintype.card V) / 2 ∧
      (∑ x, ∑ y, if G.Adj x y then g x * g y else 0) ≤ (D.C * Fintype.card V) ^ 2 / 25) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  rcases D.outer_identities with ⟨hA0, hA1, hA2, hB0, hB1, hB2, hCeq, _, _, _⟩
  have hsum := D.sum_w_explicit
  have hnpos := D.n_pos
  have hPy_nonneg : 0 ≤ D.P + D.w 10 := by
    unfold P; linarith [D.w_nonneg 0, D.w_nonneg 1, D.w_nonneg 2, D.w_nonneg 10]
  have hQx_nonneg : 0 ≤ D.Q + D.w 9 := by
    unfold Q; linarith [D.w_nonneg 3, D.w_nonneg 4, D.w_nonneg 5, D.w_nonneg 9]
  -- Case 1: One of the two independent outer sets `P + y` or `Q + x` already has mass >= 1/2
  by_cases hbig : 1 / 2 ≤ D.P + D.w 10 ∨ 1 / 2 ≤ D.Q + D.w 9
  · rcases hbig with hPy | hQx
    · let α : Fin 11 → ℝ := fun i => if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 10 then 1 else 0
      apply fractional_sparse_half_to_set G heven (fun v => α (D.cls v))
      · intro v; dsimp [α]; split_ifs <;> linarith
      · intro v; dsimp [α]; split_ifs <;> linarith
      · rw [D.class_const_sum, sum_fin11_explicit]
        dsimp [α]; simp only [Fin.reduceEq, or_self, or_true, true_or, or_false, false_or, ↓reduceIte, one_mul, zero_mul]
        unfold P at hPy; nlinarith
      · refine (D.class_const_cost_le α (fun i => by dsimp [α]; split_ifs <;> linarith)).trans ?_
        rw [vega_coarse_quad]
        dsimp [α]; simp only [Fin.reduceEq, or_self, or_true, true_or, or_false, false_or, ↓reduceIte, one_mul, zero_mul]
        have : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by positivity
        linarith
    · let α : Fin 11 → ℝ := fun i => if i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 9 then 1 else 0
      apply fractional_sparse_half_to_set G heven (fun v => α (D.cls v))
      · intro v; dsimp [α]; split_ifs <;> linarith
      · intro v; dsimp [α]; split_ifs <;> linarith
      · rw [D.class_const_sum, sum_fin11_explicit]
        dsimp [α]; simp only [Fin.reduceEq, or_self, or_true, true_or, or_false, false_or, ↓reduceIte, one_mul, zero_mul]
        unfold Q at hQx; nlinarith
      · refine (D.class_const_cost_le α (fun i => by dsimp [α]; split_ifs <;> linarith)).trans ?_
        rw [vega_coarse_quad]
        dsimp [α]; simp only [Fin.reduceEq, or_self, or_true, true_or, or_false, false_or, ↓reduceIte, one_mul, zero_mul]
        have : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by positivity
        linarith
  -- Case 2: Both `P + y < 1/2` and `Q + x < 1/2`. Take the larger `I` and supplement by `(u / C) * g`.
  push_neg at hbig
  rcases hbig with ⟨hPy_lt, hQx_lt⟩
  obtain ⟨g, hg0, hg1, hgsupp, hgsum, hgcost⟩ := hint
  have hCpos : 0 < D.C := by unfold P Q C at *; linarith
  -- Shared helper: given independent outer set `I_pred` with mass `mI < 1/2` and `mI >= (1 - C)/2`
  -- where every internal vertex sees mass at most `5/48 + mI - 1/3` inside `I_pred`
  have hcommon : ∀ (isI : Fin 11 → Bool),
      (∀ i j : Fin 11, isI i = true → isI j = true → vegaCoarseAdj i j = false) →
      (∀ i : Fin 11, isI i = true → i.1 < 6 ∨ 8 < i.1) →
      let mI := ∑ i : Fin 11, if isI i then D.w i else 0
      (1 - D.C) / 2 ≤ mI → mI < 1 / 2 →
      (∀ k : Fin 11, 6 ≤ k.1 → k.1 ≤ 8 →
        (∑ i : Fin 11, if isI i && vegaCoarseAdj i k then D.w i else 0) ≤ 5 / 48 + (mI - 1 / 3)) →
      ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
    intro isI hI_indep hI_out mI hmI_ge hmI_lt hdegI
    let u : ℝ := 1 - 2 * mI
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hu_le_C : u ≤ D.C := by dsimp [u]; linarith
    let lam : ℝ := u / D.C
    have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt hu_pos) (le_of_lt hCpos)
    have hlam1 : lam ≤ 1 := (div_le_one hCpos).mpr hu_le_C
    let f : V → ℝ := fun v => if isI (D.cls v) then 1 else lam * g v
    have hf0 : ∀ v, 0 ≤ f v := fun v => by
      dsimp [f]; split_ifs
      · linarith
      · exact mul_nonneg hlam0 (hg0 v)
    have hf1 : ∀ v, f v ≤ 1 := fun v => by
      dsimp [f]; split_ifs
      · exact le_refl 1
      · exact mul_le_one₀ hlam1 (hg0 v) (hg1 v)
    have hdisj_g : ∀ v, isI (D.cls v) = true → g v = 0 := fun v hv => hgsupp v (hI_out (D.cls v) hv)
    have hf_split : ∀ v, f v = (if isI (D.cls v) then (1 : ℝ) else 0) + lam * g v := fun v => by
      dsimp [f]; by_cases hv : isI (D.cls v) = true
      · rw [if_pos hv, if_pos hv, hdisj_g v hv, mul_zero, add_zero]
      · rw [if_neg hv, if_neg hv, zero_add]
    have hf_sum : (∑ v, f v) = (Fintype.card V : ℝ) / 2 := by
      simp_rw [hf_split, Finset.sum_add_distrib, ← Finset.mul_sum, hgsum]
      have hIsum : (∑ v : V, if isI (D.cls v) then (1 : ℝ) else 0) = (Fintype.card V : ℝ) * mI := by
        have h := D.class_const_sum (fun i => if isI i then (1 : ℝ) else 0)
        rw [h]; congr 1; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
      rw [hIsum]
      have hCne : D.C ≠ 0 := ne_of_gt hCpos
      dsimp [lam, u]; field_simp [hCne]; ring
    have hf_cost : (∑ x, ∑ y, if G.Adj x y then f x * f y else 0) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
      have hexp : (∑ x, ∑ y, if G.Adj x y then f x * f y else 0) =
          (∑ x, ∑ y, if G.Adj x y then (if isI (D.cls x) then (1 : ℝ) else 0) * (if isI (D.cls y) then 1 else 0) else 0) +
          2 * lam * (∑ y, g y * ∑ x, if G.Adj x y then (if isI (D.cls x) then (1 : ℝ) else 0) else 0) +
          lam ^ 2 * (∑ x, ∑ y, if G.Adj x y then g x * g y else 0) := by
        have hsym_cross :
            (∑ x, ∑ y, if G.Adj x y then (if isI (D.cls x) then (1 : ℝ) else 0) * (lam * g y) else 0) =
            (∑ x, ∑ y, if G.Adj x y then (lam * g x) * (if isI (D.cls y) then (1 : ℝ) else 0) else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          simp only [G.adj_comm]; split_ifs <;> ring
        have hcross_eq :
            (∑ x, ∑ y, if G.Adj x y then (if isI (D.cls x) then (1 : ℝ) else 0) * (lam * g y) else 0) =
            lam * (∑ y, g y * ∑ x, if G.Adj x y then (if isI (D.cls x) then (1 : ℝ) else 0) else 0) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _
          split_ifs <;> ring
        have hsplit_all :
            (∑ x, ∑ y, if G.Adj x y then f x * f y else 0) =
            (∑ x, ∑ y, if G.Adj x y then (if isI (D.cls x) then (1 : ℝ) else 0) * (if isI (D.cls y) then 1 else 0) else 0) +
            (∑ x, ∑ y, if G.Adj x y then (if isI (D.cls x) then (1 : ℝ) else 0) * (lam * g y) else 0) +
            (∑ x, ∑ y, if G.Adj x y then (lam * g x) * (if isI (D.cls y) then (1 : ℝ) else 0) else 0) +
            (∑ x, ∑ y, if G.Adj x y then (lam * g x) * (lam * g y) else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          rw [hf_split x, hf_split y]; split_ifs <;> ring
        have hlam2 : (∑ x, ∑ y, if G.Adj x y then (lam * g x) * (lam * g y) else 0) =
            lam ^ 2 * (∑ x, ∑ y, if G.Adj x y then g x * g y else 0) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
          split_ifs <;> ring
        rw [hsplit_all, ← hsym_cross, hcross_eq, hlam2]; ring
      have hII : (∑ x, ∑ y, if G.Adj x y then (if isI (D.cls x) then (1 : ℝ) else 0) * (if isI (D.cls y) then 1 else 0) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        apply Finset.sum_eq_zero; intro y _
        split_ifs with hG hx hy
        · exfalso; have := D.hsub x y hG; rw [hI_indep _ _ hx hy] at this; exact absurd this (by decide)
        · ring
        · ring
        · ring
        · rfl
      have hcross_le : (∑ y, g y * ∑ x, if G.Adj x y then (if isI (D.cls x) then (1 : ℝ) else 0) else 0) ≤
          (5 / 48 + (mI - 1 / 3)) * (Fintype.card V : ℝ) * (∑ y, g y) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro y _
        by_cases hy : (D.cls y).1 < 6 ∨ 8 < (D.cls y).1
        · rw [hgsupp y hy]; simp
        · push_neg at hy
          have hdeg_y : (∑ x, if G.Adj x y then (if isI (D.cls x) then (1 : ℝ) else 0) else 0) ≤
              (5 / 48 + (mI - 1 / 3)) * (Fintype.card V : ℝ) := by
            have hstep1 : (∑ x, if G.Adj x y then (if isI (D.cls x) then (1 : ℝ) else 0) else 0) ≤
                ∑ x, if isI (D.cls x) && vegaCoarseAdj (D.cls x) (D.cls y) then (1 : ℝ) else 0 := by
              apply Finset.sum_le_sum; intro x _
              split_ifs with hG hx hB
              · exact le_refl 1
              · exfalso; exact hB (Bool.and_eq_true_iff.mpr ⟨hx, D.hsub x y hG⟩)
              · linarith
              · exact le_refl 0
              · linarith
              · exact le_refl 0
            have hstep2 : (∑ x : V, if isI (D.cls x) && vegaCoarseAdj (D.cls x) (D.cls y) then (1 : ℝ) else 0) =
                (Fintype.card V : ℝ) * ∑ i : Fin 11, if isI i && vegaCoarseAdj i (D.cls y) then D.w i else 0 := by
              rw [D.class_const_sum (fun i => if isI i && vegaCoarseAdj i (D.cls y) then (1 : ℝ) else 0)]
              congr 1; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
            refine hstep1.trans ?_
            rw [hstep2]
            have := hdegI (D.cls y) hy.1 hy.2
            nlinarith
          have hgy0 := hg0 y
          nlinarith
      have hlam_g : lam * ∑ y, g y = u * (Fintype.card V : ℝ) / 2 := by
        rw [hgsum]; dsimp [lam]; have hCne : D.C ≠ 0 := ne_of_gt hCpos; field_simp [hCne]
      have hlam2_g : lam ^ 2 * (D.C * Fintype.card V) ^ 2 / 25 = u ^ 2 * (Fintype.card V : ℝ) ^ 2 / 25 := by
        dsimp [lam]; have hCne : D.C ≠ 0 := ne_of_gt hCpos; field_simp [hCne]
      have hbound : (∑ x, ∑ y, if G.Adj x y then f x * f y else 0) ≤
          (Fintype.card V : ℝ) ^ 2 * ((13 / 48) * u - (23 / 50) * u ^ 2) := by
        rw [hexp, hII, zero_add]
        have hterm1 : 2 * lam * (∑ y, g y * ∑ x, if G.Adj x y then (if isI (D.cls x) then (1 : ℝ) else 0) else 0) ≤
            (Fintype.card V : ℝ) ^ 2 * ((13 / 48) * u - (1 / 2) * u ^ 2) := by
          have hc1 := mul_le_mul_of_nonneg_left hcross_le (by linarith : 0 ≤ 2 * lam)
          have heq1 : 2 * lam * ((5 / 48 + (mI - 1 / 3)) * (Fintype.card V : ℝ) * ∑ y, g y) =
              (Fintype.card V : ℝ) ^ 2 * ((13 / 48) * u - (1 / 2) * u ^ 2) := by
            have hlg : lam * ∑ y, g y = u * (Fintype.card V : ℝ) / 2 := hlam_g
            have hmI_eq : mI = (1 - u) / 2 := by dsimp [u]; ring
            calc 2 * lam * ((5 / 48 + (mI - 1 / 3)) * (Fintype.card V : ℝ) * ∑ y, g y)
                = 2 * (5 / 48 + (mI - 1 / 3)) * (Fintype.card V : ℝ) * (lam * ∑ y, g y) := by ring
              _ = 2 * (5 / 48 + ((1 - u) / 2 - 1 / 3)) * (Fintype.card V : ℝ) * (u * (Fintype.card V : ℝ) / 2) := by
                  rw [hlg, hmI_eq]
              _ = (Fintype.card V : ℝ) ^ 2 * ((13 / 48) * u - (1 / 2) * u ^ 2) := by ring
          linarith
        have hterm2 : lam ^ 2 * (∑ x, ∑ y, if G.Adj x y then g x * g y else 0) ≤
            (Fintype.card V : ℝ) ^ 2 * ((1 / 25) * u ^ 2) := by
          have := mul_le_mul_of_nonneg_left hgcost (sq_nonneg lam)
          linarith [hlam2_g]
        linarith
      have hquad : (13 / 48) * u - (23 / 50) * u ^ 2 ≤ 1 / 25 := by
        nlinarith [sq_nonneg (u - 325 / 1104)]
      refine hbound.trans ?_
      have hn2 : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact fractional_sparse_half_to_set G heven f hf0 hf1 (le_of_eq hf_sum.symm) hf_cost
  -- Apply `hcommon` to whichever of `P + y` or `Q + x` is larger
  rcases le_total (D.Q + D.w 9) (D.P + D.w 10) with hle | hle
  · apply hcommon (fun i => i == 0 || i == 1 || i == 2 || i == 10)
    · decide
    · decide
    · rw [sum_fin11_explicit]
      change (1 - D.C) / 2 ≤ D.w 0 + D.w 1 + D.w 2 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + D.w 10
      unfold P Q C at *; linarith
    · rw [sum_fin11_explicit]
      change D.w 0 + D.w 1 + D.w 2 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + D.w 10 < 1 / 2
      unfold P at *; linarith
    · intro k hk1 hk2
      rw [sum_fin11_explicit, sum_fin11_explicit]
      have h678 : k = 6 ∨ k = 7 ∨ k = 8 := by
        rcases (by omega : k.1 = 6 ∨ k.1 = 7 ∨ k.1 = 8) with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases h678 with rfl | rfl | rfl
      · change D.w 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 ≤
          5 / 48 + (D.w 0 + D.w 1 + D.w 2 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + D.w 10 - 1 / 3)
        unfold xi P at *; linarith [D.exB0_nonneg]
      · change 0 + D.w 1 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 ≤
          5 / 48 + (D.w 0 + D.w 1 + D.w 2 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + D.w 10 - 1 / 3)
        unfold xi P at *; linarith [D.exB1_nonneg]
      · change 0 + 0 + D.w 2 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 ≤
          5 / 48 + (D.w 0 + D.w 1 + D.w 2 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + D.w 10 - 1 / 3)
        unfold xi P at *; linarith [D.exB2_nonneg]
  · apply hcommon (fun i => i == 3 || i == 4 || i == 5 || i == 9)
    · decide
    · decide
    · rw [sum_fin11_explicit]
      change (1 - D.C) / 2 ≤ 0 + 0 + 0 + D.w 3 + D.w 4 + D.w 5 + 0 + 0 + 0 + D.w 9 + 0
      unfold P Q C at *; linarith
    · rw [sum_fin11_explicit]
      change 0 + 0 + 0 + D.w 3 + D.w 4 + D.w 5 + 0 + 0 + 0 + D.w 9 + 0 < 1 / 2
      unfold Q at *; linarith
    · intro k hk1 hk2
      rw [sum_fin11_explicit, sum_fin11_explicit]
      have h678 : k = 6 ∨ k = 7 ∨ k = 8 := by
        rcases (by omega : k.1 = 6 ∨ k.1 = 7 ∨ k.1 = 8) with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases h678 with rfl | rfl | rfl
      · change 0 + 0 + 0 + D.w 3 + 0 + 0 + 0 + 0 + 0 + 0 + 0 ≤
          5 / 48 + (0 + 0 + 0 + D.w 3 + D.w 4 + D.w 5 + 0 + 0 + 0 + D.w 9 + 0 - 1 / 3)
        unfold eta Q at *; linarith [D.exA0_nonneg]
      · change 0 + 0 + 0 + 0 + D.w 4 + 0 + 0 + 0 + 0 + 0 + 0 ≤
          5 / 48 + (0 + 0 + 0 + D.w 3 + D.w 4 + D.w 5 + 0 + 0 + 0 + D.w 9 + 0 - 1 / 3)
        unfold eta Q at *; linarith [D.exA1_nonneg]
      · change 0 + 0 + 0 + 0 + 0 + D.w 5 + 0 + 0 + 0 + 0 + 0 ≤
          5 / 48 + (0 + 0 + 0 + D.w 3 + D.w 4 + D.w 5 + 0 + 0 + 0 + D.w 9 + 0 - 1 / 3)
        unfold eta Q at *; linarith [D.exA2_nonneg]

/- ## Section 4: Pure Algebraic Core for Large Internal Color (`J > 5/48`) -/

/-- Auxiliary: reducing `Q_j` (mass `q >= 1/2`) by removing `z = q - 1/2` from
the smaller outer side produces fractional directed cost at most
`2 * ((1/3 + F) / S) * (A_k B_l + A_l B_k)`. -/
private lemma reduce_Qj_weights {Ak Al Bk Bl J F : ℝ}
    (hAk : 0 ≤ Ak) (hAl : 0 ≤ Al) (hBk : 0 ≤ Bk) (hBl : 0 ≤ Bl) (hJ : 0 ≤ J) (hF : 0 ≤ F)
    (hS : Ak + Al + Bk + Bl = 2 / 3 - 2 * J - F)
    (hq : 1 / 2 ≤ J + (Ak + Al + Bk + Bl)) :
    ∃ (cA cB : ℝ), 0 ≤ cA ∧ cA ≤ 1 ∧ 0 ≤ cB ∧ cB ≤ 1 ∧
      1 / 2 ≤ J + cA * (Ak + Al) + cB * (Bk + Bl) ∧
      cA * cB * (Ak * Bl + Al * Bk) ≤
        if Ak + Al + Bk + Bl = 0 then 0
        else ((1 / 3 + F) / (Ak + Al + Bk + Bl)) * (Ak * Bl + Al * Bk) := by
  set S := Ak + Al + Bk + Bl
  set LA := Ak + Al
  set LB := Bk + Bl
  set z := J + S - 1 / 2
  have hz : 0 ≤ z := by dsimp [z, S]; linarith
  have hS_eq : LA + LB = S := by dsimp [S, LA, LB]; ring
  have hS2z : S - 2 * z = 1 / 3 + F := by dsimp [S, z]; linarith
  have hE0 : 0 ≤ Ak * Bl + Al * Bk := by positivity
  by_cases hS0 : S = 0
  · refine ⟨1, 1, by linarith, le_refl 1, by linarith, le_refl 1, by linarith, ?_⟩
    rw [if_pos hS0]
    have h1 : Ak = 0 := by linarith
    have h2 : Al = 0 := by linarith
    rw [h1, h2]; ring_nf; linarith
  · rw [if_neg hS0]
    have hSpos : 0 < S := lt_of_le_of_ne (by dsimp [S]; linarith) (Ne.symm hS0)
    rcases le_total LA LB with hle | hle
    · by_cases hzLA : LA ≤ z
      · refine ⟨0, 1, le_refl 0, by linarith, by linarith, le_refl 1, ?_, ?_⟩
        · linarith
        · simp only [zero_mul]
          exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hSpos)) hE0
      · push_neg at hzLA
        have hLApos : 0 < LA := lt_of_le_of_lt hz hzLA
        refine ⟨1 - z / LA, 1, ?_, ?_, by linarith, le_refl 1, ?_, ?_⟩
        · rw [sub_nonneg, div_le_one hLApos]; exact le_of_lt hzLA
        · have : 0 ≤ z / LA := div_nonneg hz (le_of_lt hLApos); linarith
        · have : (1 - z / LA) * LA = LA - z := by field_simp [ne_of_gt hLApos]
          linarith
        · have h2LA : 2 * LA ≤ S := by linarith
          have hrat : 1 - z / LA ≤ (1 / 3 + F) / S := by
            rw [← hS2z]
            have h1 : z / LA ≥ 2 * z / S := by
              rw [ge_iff_le, div_le_div_iff₀ hSpos hLApos]
              nlinarith
            have h2 : (S - 2 * z) / S = 1 - 2 * z / S := by field_simp [ne_of_gt hSpos]
            linarith
          have := mul_le_mul_of_nonneg_right hrat hE0
          linarith
    · by_cases hzLB : LB ≤ z
      · refine ⟨1, 0, by linarith, le_refl 1, le_refl 0, by linarith, ?_, ?_⟩
        · linarith
        · simp only [mul_zero, zero_mul]
          exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hSpos)) hE0
      · push_neg at hzLB
        have hLBpos : 0 < LB := lt_of_le_of_lt hz hzLB
        refine ⟨1, 1 - z / LB, by linarith, le_refl 1, ?_, ?_, ?_, ?_⟩
        · rw [sub_nonneg, div_le_one hLBpos]; exact le_of_lt hzLB
        · have : 0 ≤ z / LB := div_nonneg hz (le_of_lt hLBpos); linarith
        · have : (1 - z / LB) * LB = LB - z := by field_simp [ne_of_gt hLBpos]
          linarith
        · have h2LB : 2 * LB ≤ S := by linarith
          have hrat : 1 - z / LB ≤ (1 / 3 + F) / S := by
            rw [← hS2z]
            have h1 : z / LB ≥ 2 * z / S := by
              rw [ge_iff_le, div_le_div_iff₀ hSpos hLBpos]
              nlinarith
            have h2 : (S - 2 * z) / S = 1 - 2 * z / S := by field_simp [ne_of_gt hSpos]
            linarith
          have := mul_le_mul_of_nonneg_right hrat hE0
          linarith

set_option maxHeartbeats 1200000 in
/-- Symmetric `i >= 4` large-color theorem (stated for `j = 0`, i.e. `w 6 > 5/48`;
by permuting `{0, 1, 2}` the same holds for any dominant color `j`). -/
theorem vega_i4_large_color0 (D : VegaData V G) [DecidableRel G.Adj]
    (heven : 2 ∣ Fintype.card V)
    (hH : D.H ≤ 1 / 24)
    (hDelta : ∀ v : V, ((Finset.univ.filter (G.Adj v)).card : ℝ) ≤ (2 / 5) * Fintype.card V)
    (hJ0 : 5 / 48 < D.w 6) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  rcases D.outer_identities with ⟨hA0, hA1, hA2, hB0, hB1, hB2, hCeq, hx_eq, hy_eq, hxy_eq⟩
  have hnpos := D.n_pos
  have hn2 : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
  have hw0 := D.w_nonneg 0; have hw1 := D.w_nonneg 1; have hw2 := D.w_nonneg 2
  have hw3 := D.w_nonneg 3; have hw4 := D.w_nonneg 4; have hw5 := D.w_nonneg 5
  have hw6 := D.w_nonneg 6; have hw7 := D.w_nonneg 7; have hw8 := D.w_nonneg 8
  have hw9 := D.w_nonneg 9; have hw10 := D.w_nonneg 10
  have ha0 := D.exA0_nonneg; have ha1 := D.exA1_nonneg; have ha2 := D.exA2_nonneg
  have hb0 := D.exB0_nonneg; have hb1 := D.exB1_nonneg; have hb2 := D.exB2_nonneg
  set H0 := D.exA0 + D.exB0
  set F := D.exA1 + D.exB1 + D.exA2 + D.exB2
  have hHF : H0 + F = D.H := by unfold H HA HB; dsimp [H0, F]; ring
  have hF0 : 0 ≤ F := by dsimp [F]; linarith
  have hH0_0 : 0 ≤ H0 := by dsimp [H0]; linarith
  have hF_le : F ≤ 1 / 24 := by linarith
  set S := D.w 1 + D.w 2 + D.w 4 + D.w 5
  set q := D.w 6 + S
  have hS_eq : S = 2 / 3 - 2 * D.w 6 - F := by
    dsimp [S, F]; unfold C at hCeq; linarith
  have hq_eq : q = 2 / 3 - D.w 6 - F := by dsimp [q]; linarith
  have hE_Qj : D.w 1 * D.w 5 + D.w 2 * D.w 4 ≤ (S ^ 2 + F ^ 2) / 8 := by
    have hdiff : |(D.w 1 - D.w 4) - (D.w 2 - D.w 5)| ≤ F := by
      have heq : (D.w 1 - D.w 4) - (D.w 2 - D.w 5) = (D.exA1 - D.exB1) - (D.exA2 - D.exB2) := by linarith
      rw [heq, abs_le]; constructor <;> dsimp [F] <;> linarith
    have hsq : ((D.w 1 - D.w 4) - (D.w 2 - D.w 5)) ^ 2 ≤ F ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hF0]; exact hdiff)
    have hprod_ge : -(F ^ 2) / 4 ≤ (D.w 1 - D.w 4) * (D.w 2 - D.w 5) := by
      nlinarith [sq_nonneg ((D.w 1 - D.w 4) + (D.w 2 - D.w 5))]
    have hprod_le : (D.w 1 + D.w 4) * (D.w 2 + D.w 5) ≤ S ^ 2 / 4 := by
      dsimp [S]; nlinarith [sq_nonneg ((D.w 1 + D.w 4) - (D.w 2 + D.w 5))]
    have hid : D.w 1 * D.w 5 + D.w 2 * D.w 4 =
        ((D.w 1 + D.w 4) * (D.w 2 + D.w 5) - (D.w 1 - D.w 4) * (D.w 2 - D.w 5)) / 2 := by ring
    linarith
  -- Branch 1: q >= 1/2
  by_cases hq_ge : 1 / 2 ≤ q
  · have hS_ge : 1 / 3 + F ≤ S := by linarith
    have hS_pos : 0 < S := by linarith
    have hS_le : S ≤ 11 / 24 - F := by linarith
    obtain ⟨cA, cB, hcA0, hcA1, hcB0, hcB1, hmass, hcost_ab⟩ :=
      reduce_Qj_weights hw1 hw2 hw4 hw5 hw6 hF0 hS_eq hq_ge
    rw [if_neg (ne_of_gt hS_pos)] at hcost_ab
    let α : Fin 11 → ℝ := fun i =>
      if i = 6 then 1 else if i = 1 ∨ i = 2 then cA else if i = 4 ∨ i = 5 then cB else 0
    apply fractional_sparse_half_to_set G heven (fun v => α (D.cls v))
    · intro v; dsimp [α]; split_ifs <;> linarith
    · intro v; dsimp [α]; split_ifs <;> linarith
    · rw [D.class_const_sum, sum_fin11_explicit]
      dsimp [α]
      nlinarith
    · refine (D.class_const_cost_le α (fun i => by dsimp [α]; split_ifs <;> linarith)).trans ?_
      rw [vega_coarse_quad]
      dsimp [α]
      have hquad_eq : 2 * (0 * D.w 0 * (cB * D.w 4) + 0 * D.w 0 * (cB * D.w 5) +
          cA * D.w 1 * (0 * D.w 3) + cA * D.w 1 * (cB * D.w 5) +
          cA * D.w 2 * (0 * D.w 3) + cA * D.w 2 * (cB * D.w 4) +
          0 * D.w 0 * (1 * D.w 6) + cA * D.w 1 * (0 * D.w 7) + cA * D.w 2 * (0 * D.w 8) +
          0 * D.w 3 * (1 * D.w 6) + cB * D.w 4 * (0 * D.w 7) + cB * D.w 5 * (0 * D.w 8) +
          1 * D.w 6 * (0 * D.w 7) + 1 * D.w 6 * (0 * D.w 8) + 0 * D.w 7 * (0 * D.w 8) +
          0 * D.w 9 * (0 * D.w 0 + cA * D.w 1 + cA * D.w 2) +
          0 * D.w 10 * (0 * D.w 3 + cB * D.w 4 + cB * D.w 5) +
          0 * D.w 9 * (0 * D.w 10)) = 2 * (cA * cB * (D.w 1 * D.w 5 + D.w 2 * D.w 4)) := by ring
      rw [hquad_eq]
      have h8e : 8 * (((1 / 3 + F) / S) * (D.w 1 * D.w 5 + D.w 2 * D.w 4)) ≤ 4 / 25 := by
        have h1 : ((1 / 3 + F) / S) * (D.w 1 * D.w 5 + D.w 2 * D.w 4) ≤
            ((1 / 3 + F) / S) * ((S ^ 2 + F ^ 2) / 8) :=
          mul_le_mul_of_nonneg_left hE_Qj (div_nonneg (by linarith) (le_of_lt hS_pos))
        have h2 : 8 * (((1 / 3 + F) / S) * ((S ^ 2 + F ^ 2) / 8)) = (1 / 3 + F) * (S + F ^ 2 / S) := by
          field_simp [ne_of_gt hS_pos]
        have h3 : F ^ 2 / S ≤ 3 * F ^ 2 := by
          rw [div_le_iff₀ hS_pos]; nlinarith only [hS_ge, hF0, sq_nonneg F]
        have h4 : (1 / 3 + F) * (S + F ^ 2 / S) ≤ (1 / 3 + F) * (11 / 24 - F + 3 * F ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h5 : (1 / 3 + F) * (11 / 24 - F + 3 * F ^ 2) ≤ 4 / 25 := by
          nlinarith only [hF0, hF_le, sq_nonneg F]
        linarith
      have hprod_nn : 0 ≤ D.w 1 * D.w 5 + D.w 2 * D.w 4 := by positivity
      nlinarith only [hcost_ab, h8e, hn2, hprod_nn]
  -- Now q < 1/2, let t = 1/2 - q > 0
  push_neg at hq_ge
  set t := 1 / 2 - q
  have ht_pos : 0 < t := by dsimp [t]; linarith
  -- Branch 2: 0 < t <= 1/120: add mass t uniformly from V \ Q_0
  by_cases ht_small : t ≤ 1 / 120
  · have hcomp_pos : 0 < 1 - q := by linarith
    have htl : t / (1 - q) ≤ 1 := (div_le_one hcomp_pos).mpr (by dsimp [t]; linarith)
    have ht0 : 0 ≤ t / (1 - q) := div_nonneg (le_of_lt ht_pos) (le_of_lt hcomp_pos)
    let lam := t / (1 - q)
    let isQ : Fin 11 → Bool := fun i => i == 6 || i == 1 || i == 2 || i == 4 || i == 5
    let α : Fin 11 → ℝ := fun i => if isQ i then 1 else lam
    apply fractional_sparse_half_to_set G heven (fun v => α (D.cls v))
    · intro v; dsimp [α]; split_ifs <;> linarith
    · intro v; dsimp [α]; split_ifs <;> linarith
    · rw [D.class_const_sum, sum_fin11_explicit]
      dsimp [α, isQ]
      have hsum_w := D.sum_w_explicit
      have h1 : D.w 0 + D.w 3 + D.w 7 + D.w 8 + D.w 9 + D.w 10 = 1 - q := by dsimp [q, S]; linarith
      have h2 : lam * (1 - q) = t := div_mul_cancel₀ t (ne_of_gt hcomp_pos)
      have h3 : lam * D.w 0 + 1 * D.w 1 + 1 * D.w 2 + lam * D.w 3 + 1 * D.w 4 + 1 * D.w 5 +
          1 * D.w 6 + lam * D.w 7 + lam * D.w 8 + lam * D.w 9 + lam * D.w 10 = q + lam * (1 - q) := by
        dsimp [q, S]; rw [← h1]; ring
      rw [h3, h2]; dsimp [t]; linarith
    · -- Bound directed cost by cost(Q_0) + 2 * sum_{x notin Q_0} lam * deg(x)
      have hcost_decomp : (∑ x : V, ∑ y : V, if G.Adj x y then α (D.cls x) * α (D.cls y) else 0) ≤
          (∑ x : V, ∑ y : V, if G.Adj x y then (if isQ (D.cls x) then (1 : ℝ) else 0) * (if isQ (D.cls y) then 1 else 0) else 0) +
          2 * lam * (∑ x : V, if isQ (D.cls x) then 0 else ((Finset.univ.filter (G.Adj x)).card : ℝ)) := by
        have hstep : ∀ x y : V, (if G.Adj x y then α (D.cls x) * α (D.cls y) else 0) ≤
            (if G.Adj x y then (if isQ (D.cls x) then (1 : ℝ) else 0) * (if isQ (D.cls y) then 1 else 0) else 0) +
            (if G.Adj x y then (if isQ (D.cls x) then 0 else lam) else 0) +
            (if G.Adj x y then (if isQ (D.cls y) then 0 else lam) else 0) := by
          intro x y; dsimp [α]
          split_ifs with hG hx hy
          · linarith
          · linarith
          · linarith
          · nlinarith only [ht0, htl]
          · linarith
        calc (∑ x : V, ∑ y : V, if G.Adj x y then α (D.cls x) * α (D.cls y) else 0)
            ≤ ∑ x : V, ∑ y : V,
                ((if G.Adj x y then (if isQ (D.cls x) then (1 : ℝ) else 0) * (if isQ (D.cls y) then 1 else 0) else 0) +
                 (if G.Adj x y then (if isQ (D.cls x) then 0 else lam) else 0) +
                 (if G.Adj x y then (if isQ (D.cls y) then 0 else lam) else 0)) := by
              apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro y _; exact hstep x y
          _ = (∑ x : V, ∑ y : V, if G.Adj x y then (if isQ (D.cls x) then (1 : ℝ) else 0) * (if isQ (D.cls y) then 1 else 0) else 0) +
              (∑ x : V, ∑ y : V, if G.Adj x y then (if isQ (D.cls x) then 0 else lam) else 0) +
              (∑ x : V, ∑ y : V, if G.Adj x y then (if isQ (D.cls y) then 0 else lam) else 0) := by
              simp only [Finset.sum_add_distrib]
          _ = (∑ x : V, ∑ y : V, if G.Adj x y then (if isQ (D.cls x) then (1 : ℝ) else 0) * (if isQ (D.cls y) then 1 else 0) else 0) +
              2 * lam * (∑ x : V, if isQ (D.cls x) then 0 else ((Finset.univ.filter (G.Adj x)).card : ℝ)) := by
              have hs1 : (∑ x : V, ∑ y : V, if G.Adj x y then (if isQ (D.cls x) then 0 else lam) else 0) =
                  lam * (∑ x : V, if isQ (D.cls x) then 0 else ((Finset.univ.filter (G.Adj x)).card : ℝ)) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
                by_cases hx : isQ (D.cls x) = true
                · simp [hx]
                · rw [if_neg hx]; simp only [hx, Bool.false_eq_true, ↓reduceIte, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
              have hs2 : (∑ x : V, ∑ y : V, if G.Adj x y then (if isQ (D.cls y) then 0 else lam) else 0) =
                  (∑ x : V, ∑ y : V, if G.Adj x y then (if isQ (D.cls x) then 0 else lam) else 0) := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
                simp only [G.adj_comm]
              rw [hs2, hs1]; ring
      have hQ_cost : (∑ x : V, ∑ y : V, if G.Adj x y then (if isQ (D.cls x) then (1 : ℝ) else 0) * (if isQ (D.cls y) then 1 else 0) else 0) ≤
          (Fintype.card V : ℝ) ^ 2 * (2 * ((S ^ 2 + F ^ 2) / 8)) := by
        refine (D.class_const_cost_le (fun i => if isQ i then 1 else 0) (fun i => by split_ifs <;> linarith)).trans ?_
        rw [vega_coarse_quad]
        dsimp [isQ]
        nlinarith only [hE_Qj, hn2]
      have hdeg_cost : 2 * lam * (∑ x : V, if isQ (D.cls x) then 0 else ((Finset.univ.filter (G.Adj x)).card : ℝ)) ≤
          (Fintype.card V : ℝ) ^ 2 * (4 * t / 5) := by
        have h1 : (∑ x : V, if isQ (D.cls x) then 0 else ((Finset.univ.filter (G.Adj x)).card : ℝ)) ≤
            ((2 / 5) * Fintype.card V) * (∑ x : V, if isQ (D.cls x) then (0 : ℝ) else 1) := by
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro x _
          split_ifs
          · simp
          · linarith [hDelta x]
        have h2 : (∑ x : V, if isQ (D.cls x) then (0 : ℝ) else 1) = (Fintype.card V : ℝ) * (1 - q) := by
          rw [D.class_const_sum (fun i => if isQ i then (0 : ℝ) else 1), sum_fin11_explicit]
          dsimp [isQ]
          have hsum_w := D.sum_w_explicit
          dsimp [q, S]; congr 1; linarith
        have hlam_eq : lam * (1 - q) = t := div_mul_cancel₀ t (ne_of_gt hcomp_pos)
        have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * lam)
        rw [h2] at h3
        have heq : 2 * lam * (2 / 5 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (1 - q))) =
            (Fintype.card V : ℝ) ^ 2 * (4 * (lam * (1 - q)) / 5) := by ring
        rw [heq, hlam_eq] at h3; exact h3
      have hS_ub : S ≤ 3 / 8 - 2 * t := by dsimp [t, q, S] at *; linarith
      have hS_nn : 0 ≤ S := by dsimp [S]; linarith
      have halg : 2 * ((S ^ 2 + F ^ 2) / 8) + 4 * t / 5 ≤ 1 / 25 := by
        have h1 : S ^ 2 ≤ (3 / 8 - 2 * t) ^ 2 := by nlinarith only [hS_ub, hS_nn]
        have h2 : F ^ 2 ≤ (1 / 24) ^ 2 := by nlinarith only [hF0, hF_le]
        have hconv : ((3 / 8 - 2 * t) ^ 2 + (1 / 24) ^ 2) / 4 + 4 * t / 5 ≤ 1 / 25 := by
          nlinarith only [mul_nonneg (le_of_lt ht_pos) (sub_nonneg.mpr ht_small)]
        linarith
      nlinarith only [hcost_decomp, hQ_cost, hdeg_cost, halg, hn2]
  -- Branch 3: t > 1/120: use P_0 = A_0 union B_0 union C_1 union C_2 plus mass g from X union Y
  push_neg at ht_small
  set p := D.w 7 + D.w 8
  set K := D.w 0 + D.w 3
  set g := D.H - t
  have hP0_mass : K + p = 1 / 2 - g := by
    dsimp [K, p, g, t, q, S]; unfold C at hCeq; linarith
  have hC_le : D.C ≤ 1 / 3 + D.H := by
    have hxi := D.xi_nonneg; unfold H HA HB at *; linarith
  have hg_lt : g < 1 / 30 := by dsimp [g]; linarith
  have hp_nonneg : 0 ≤ p := by dsimp [p]; linarith
  by_cases hg_le : g ≤ 0
  · -- P_0 already has mass >= 1/2!
    have hp_le : p ≤ 5 / 24 := by
      have h1 : D.w 6 ≥ 1 / 6 + H0 := by dsimp [g, t, q, S, H0, F] at *; linarith
      unfold C at hC_le; dsimp [p]; linarith
    let α : Fin 11 → ℝ := fun i => if i = 0 ∨ i = 3 ∨ i = 7 ∨ i = 8 then 1 else 0
    apply fractional_sparse_half_to_set G heven (fun v => α (D.cls v))
    · intro v; dsimp [α]; split_ifs <;> linarith
    · intro v; dsimp [α]; split_ifs <;> linarith
    · rw [D.class_const_sum, sum_fin11_explicit]
      dsimp [α]
      dsimp [K, p] at hP0_mass; nlinarith only [hP0_mass, hg_le, hnpos]
    · refine (D.class_const_cost_le α (fun i => by dsimp [α]; split_ifs <;> linarith)).trans ?_
      rw [vega_coarse_quad]
      dsimp [α]
      have h1 : D.w 7 * D.w 8 ≤ p ^ 2 / 4 := by dsimp [p]; nlinarith only [sq_nonneg (D.w 7 - D.w 8)]
      have h2 : 2 * (D.w 7 * D.w 8) ≤ 1 / 25 := by nlinarith only [h1, hp_le, hp_nonneg]
      nlinarith only [h2, hn2]
  · -- g > 0: add fraction g / H of X union Y (since x + y = H > g)
    push_neg at hg_le
    have hH_pos : 0 < D.H := by dsimp [g] at hg_le; linarith
    let lam := g / D.H
    have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt hg_le) (le_of_lt hH_pos)
    have hlam1 : lam ≤ 1 := (div_le_one hH_pos).mpr (by dsimp [g]; linarith)
    let α : Fin 11 → ℝ := fun i =>
      if i = 0 ∨ i = 3 ∨ i = 7 ∨ i = 8 then 1 else if i = 9 ∨ i = 10 then lam else 0
    apply fractional_sparse_half_to_set G heven (fun v => α (D.cls v))
    · intro v; dsimp [α]; split_ifs <;> linarith
    · intro v; dsimp [α]; split_ifs <;> linarith
    · rw [D.class_const_sum, sum_fin11_explicit]
      dsimp [α]
      have hxy : lam * (D.w 9 + D.w 10) = g := by rw [hxy_eq]; exact div_mul_cancel₀ g (ne_of_gt hH_pos)
      dsimp [K, p] at hP0_mass; nlinarith only [hP0_mass, hxy, hnpos]
    · refine (D.class_const_cost_le α (fun i => by dsimp [α]; split_ifs <;> linarith)).trans ?_
      rw [vega_coarse_quad]
      dsimp [α]
      set gx := lam * D.w 9
      set gy := lam * D.w 10
      have hgx0 : 0 ≤ gx := mul_nonneg hlam0 hw9
      have hgy0 : 0 ≤ gy := mul_nonneg hlam0 hw10
      have hgxy : gx + gy = g := by
        dsimp [gx, gy]; rw [← mul_add, hxy_eq]; exact div_mul_cancel₀ g (ne_of_gt hH_pos)
      have hA0_le : D.w 0 ≤ (K + D.H) / 2 := by
        have : D.w 0 - D.w 3 ≤ D.H := by unfold H HA HB at *; linarith
        dsimp [K]; linarith
      have hB0_le : D.w 3 ≤ (K + D.H) / 2 := by
        have : D.w 3 - D.w 0 ≤ D.H := by unfold H HA HB at *; linarith
        dsimp [K]; linarith
      have h78 : D.w 7 * D.w 8 ≤ p ^ 2 / 4 := by dsimp [p]; nlinarith only [sq_nonneg (D.w 7 - D.w 8)]
      have hgxgy : gx * gy ≤ g ^ 2 / 4 := by
        have hsq : (gx + gy) ^ 2 = g ^ 2 := by rw [hgxy]
        linarith only [hsq, show (gx + gy) ^ 2 - (gx - gy) ^ 2 = 4 * (gx * gy) by ring, sq_nonneg (gx - gy)]
      have hcross : gx * D.w 0 + gy * D.w 3 ≤ g * ((K + D.H) / 2) := by
        calc gx * D.w 0 + gy * D.w 3
            ≤ gx * ((K + D.H) / 2) + gy * ((K + D.H) / 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hA0_le hgx0) (mul_le_mul_of_nonneg_left hB0_le hgy0)
          _ = g * ((K + D.H) / 2) := by rw [← add_mul, hgxy]
      have hpg_hi : p - g ≤ 5 / 24 := by
        have h1 : p - g = D.C - 1 / 6 - H0 := by
          dsimp [p, g, t, q, S, H0, F]; unfold C at *; linarith
        linarith
      have hpg_lo : -(5 / 24) ≤ p - g := by linarith
      have hpg_sq : (p - g) ^ 2 ≤ (5 / 24) ^ 2 := by nlinarith only [hpg_hi, hpg_lo]
      have htot : D.w 7 * D.w 8 + gx * D.w 0 + gy * D.w 3 + gx * gy ≤
          (p - g) ^ 2 / 4 + g * (1 / 4 + D.H / 2) - g ^ 2 / 2 := by
        have : p ^ 2 / 4 + g * ((K + D.H) / 2) + g ^ 2 / 4 =
            (p - g) ^ 2 / 4 + g * (1 / 4 + D.H / 2) - g ^ 2 / 2 := by
          rw [show K = 1 / 2 - g - p by linarith]; ring
        linarith
      have hnum : (p - g) ^ 2 / 4 + g * (1 / 4 + D.H / 2) - g ^ 2 / 2 ≤ 1 / 50 := by
        nlinarith only [hpg_sq, hg_le, hg_lt, hH]
      have hquad_simp :
          2 * (1 * D.w 0 * (0 * D.w 4) + 1 * D.w 0 * (0 * D.w 5) +
               0 * D.w 1 * (1 * D.w 3) + 0 * D.w 1 * (0 * D.w 5) +
               0 * D.w 2 * (1 * D.w 3) + 0 * D.w 2 * (0 * D.w 4) +
               1 * D.w 0 * (0 * D.w 6) + 0 * D.w 1 * (1 * D.w 7) + 0 * D.w 2 * (1 * D.w 8) +
               1 * D.w 3 * (0 * D.w 6) + 0 * D.w 4 * (1 * D.w 7) + 0 * D.w 5 * (1 * D.w 8) +
               0 * D.w 6 * (1 * D.w 7) + 0 * D.w 6 * (1 * D.w 8) + 1 * D.w 7 * (1 * D.w 8) +
               lam * D.w 9 * (1 * D.w 0 + 0 * D.w 1 + 0 * D.w 2) +
               lam * D.w 10 * (1 * D.w 3 + 0 * D.w 4 + 0 * D.w 5) +
               lam * D.w 9 * (lam * D.w 10)) =
            2 * (D.w 7 * D.w 8 + gx * D.w 0 + gy * D.w 3 + gx * gy) := by
        dsimp [gx, gy]; ring
      rw [hquad_simp]; nlinarith only [htot, hnum, hn2]

/- ## Section 5: The `i = 3` Case (Both Apices `H <= 1/18` and Missing Apex `y`, `H <= 1/15`) -/

set_option maxHeartbeats 800000 in
/-- Helper for `i = 3`: given a direct upper bound on edges between `C_1` and `C_2`,
bounds the directed cost of any weight vector supported on `{0, 3, 7, 8, 9, 10}`. -/
private lemma i3_P0_cost_le (D : VegaData V G) [DecidableRel G.Adj]
    (lam : ℝ) (hlam0 : 0 ≤ lam)
    (h78 : (∑ u : V, ∑ v : V, if G.Adj u v ∧ D.cls u = 7 ∧ D.cls v = 8 then (1 : ℝ) else 0) ≤
      (Fintype.card V : ℝ) ^ 2 * ((D.w 7 + D.w 8) ^ 2 / 4 - D.H ^ 2)) :
    let α : Fin 11 → ℝ := fun i =>
      if i = 0 ∨ i = 3 ∨ i = 7 ∨ i = 8 then 1 else if i = 9 ∨ i = 10 then lam else 0
    (∑ u : V, ∑ v : V, if G.Adj u v then α (D.cls u) * α (D.cls v) else 0) ≤
      (Fintype.card V : ℝ) ^ 2 *
        (2 * (((D.w 7 + D.w 8) ^ 2 / 4 - D.H ^ 2) +
              (lam * D.w 9) * D.w 0 + (lam * D.w 10) * D.w 3 + (lam * D.w 9) * (lam * D.w 10))) := by
  intro α
  have hα0 : ∀ i, 0 ≤ α i := fun i => by dsimp [α]; split_ifs <;> linarith
  -- Split edges into {7, 8} pairs vs everything else
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then α (D.cls u) * α (D.cls v) else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v ∧ ((D.cls u = 7 ∧ D.cls v = 8) ∨ (D.cls u = 8 ∧ D.cls v = 7)) then (1 : ℝ) else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v ∧ ¬((D.cls u = 7 ∧ D.cls v = 8) ∨ (D.cls u = 8 ∧ D.cls v = 7)) then α (D.cls u) * α (D.cls v) else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases hG : G.Adj u v
    · by_cases h78p : (D.cls u = 7 ∧ D.cls v = 8) ∨ (D.cls u = 8 ∧ D.cls v = 7)
      · rw [if_pos hG, if_pos ⟨hG, h78p⟩, if_neg (by tauto), add_zero]
        rcases h78p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [α, h1, h2]
      · rw [if_pos hG, if_neg (by tauto), if_pos ⟨hG, h78p⟩, zero_add]
    · simp [hG]
  have hpart1 : (∑ u : V, ∑ v : V, if G.Adj u v ∧ ((D.cls u = 7 ∧ D.cls v = 8) ∨ (D.cls u = 8 ∧ D.cls v = 7)) then (1 : ℝ) else 0) =
      2 * (∑ u : V, ∑ v : V, if G.Adj u v ∧ D.cls u = 7 ∧ D.cls v = 8 then (1 : ℝ) else 0) := by
    have hsym87 : (∑ u : V, ∑ v : V, if G.Adj u v ∧ D.cls u = 8 ∧ D.cls v = 7 then (1 : ℝ) else 0) =
        (∑ u : V, ∑ v : V, if G.Adj u v ∧ D.cls u = 7 ∧ D.cls v = 8 then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _
      by_cases h1 : G.Adj v u ∧ D.cls v = 8 ∧ D.cls u = 7
      · have h2 : G.Adj u v ∧ D.cls u = 7 ∧ D.cls v = 8 := ⟨h1.1.symm, h1.2.2, h1.2.1⟩
        rw [if_pos h1, if_pos h2]
      · have h2 : ¬(G.Adj u v ∧ D.cls u = 7 ∧ D.cls v = 8) := fun h => h1 ⟨h.1.symm, h.2.2, h.2.1⟩
        rw [if_neg h1, if_neg h2]
    rw [two_mul]; conv_rhs => arg 2; rw [← hsym87]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _
    have h78ne : (7 : Fin 11) ≠ 8 := by decide
    by_cases h1 : G.Adj u v ∧ D.cls u = 7 ∧ D.cls v = 8
    · have h2 : ¬ (G.Adj u v ∧ D.cls u = 8 ∧ D.cls v = 7) := fun h => h78ne (h1.2.1.symm.trans h.2.1)
      simp [h1, h2]
    · by_cases h2 : G.Adj u v ∧ D.cls u = 8 ∧ D.cls v = 7
      · simp [h1, h2]
      · have h3 : ¬ (G.Adj u v ∧ ((D.cls u = 7 ∧ D.cls v = 8) ∨ (D.cls u = 8 ∧ D.cls v = 7))) := by tauto
        simp [h1, h2, h3]
  have hpart2 : (∑ u : V, ∑ v : V, if G.Adj u v ∧ ¬((D.cls u = 7 ∧ D.cls v = 8) ∨ (D.cls u = 8 ∧ D.cls v = 7)) then α (D.cls u) * α (D.cls v) else 0) ≤
      (Fintype.card V : ℝ) ^ 2 * (2 * ((lam * D.w 9) * D.w 0 + (lam * D.w 10) * D.w 3 + (lam * D.w 9) * (lam * D.w 10))) := by
    have hle1 : (∑ u : V, ∑ v : V, if G.Adj u v ∧ ¬((D.cls u = 7 ∧ D.cls v = 8) ∨ (D.cls u = 8 ∧ D.cls v = 7)) then α (D.cls u) * α (D.cls v) else 0) ≤
        ∑ u : V, ∑ v : V, if vegaCoarseAdj (D.cls u) (D.cls v) = true ∧ ¬((D.cls u = 7 ∧ D.cls v = 8) ∨ (D.cls u = 8 ∧ D.cls v = 7)) then α (D.cls u) * α (D.cls v) else 0 := by
      apply Finset.sum_le_sum; intro u _; apply Finset.sum_le_sum; intro v _
      split_ifs with h1 h2
      · exact le_refl _
      · exfalso; exact h2 ⟨D.hsub u v h1.1, h1.2⟩
      · exact mul_nonneg (hα0 _) (hα0 _)
      · exact le_refl 0
    refine hle1.trans_eq ?_
    have hpart : ∀ (g : Fin 11 → ℝ),
        (∑ u : V, g (D.cls u)) = (Fintype.card V : ℝ) * ∑ i : Fin 11, g i * D.w i := D.class_const_sum
    have hcalc : (∑ u : V, ∑ v : V, if vegaCoarseAdj (D.cls u) (D.cls v) = true ∧ ¬((D.cls u = 7 ∧ D.cls v = 8) ∨ (D.cls u = 8 ∧ D.cls v = 7)) then α (D.cls u) * α (D.cls v) else 0) =
        (Fintype.card V : ℝ) ^ 2 *
          ∑ i : Fin 11, ∑ j : Fin 11,
            if vegaCoarseAdj i j = true ∧ ¬((i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 7)) then (α i * D.w i) * (α j * D.w j) else 0 := by
      calc _ = ∑ u : V, (Fintype.card V : ℝ) *
              ∑ j : Fin 11, (if vegaCoarseAdj (D.cls u) j = true ∧ ¬((D.cls u = 7 ∧ j = 8) ∨ (D.cls u = 8 ∧ j = 7)) then α (D.cls u) * α j else 0) * D.w j := by
            apply Finset.sum_congr rfl; intro u _
            exact hpart (fun j => if vegaCoarseAdj (D.cls u) j = true ∧ ¬((D.cls u = 7 ∧ j = 8) ∨ (D.cls u = 8 ∧ j = 7)) then α (D.cls u) * α j else 0)
        _ = (Fintype.card V : ℝ) * ∑ u : V,
              ∑ j : Fin 11, (if vegaCoarseAdj (D.cls u) j = true ∧ ¬((D.cls u = 7 ∧ j = 8) ∨ (D.cls u = 8 ∧ j = 7)) then α (D.cls u) * α j else 0) * D.w j := by
            rw [← Finset.mul_sum]
        _ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) *
              ∑ i : Fin 11, (∑ j : Fin 11, (if vegaCoarseAdj i j = true ∧ ¬((i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 7)) then α i * α j else 0) * D.w j) * D.w i) := by
            rw [hpart (fun i => ∑ j : Fin 11, (if vegaCoarseAdj i j = true ∧ ¬((i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 7)) then α i * α j else 0) * D.w j)]
        _ = _ := by
            rw [sq, mul_assoc]; congr 1; congr 1; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
    rw [hcalc]; congr 1
    simp only [sum_fin11_explicit]
    dsimp only [vegaCoarseAdj, α]
    simp only [Fin.reduceEq, Bool.false_eq_true, and_self, and_true, true_and, and_false, false_and,
      or_self, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      add_zero, zero_add, zero_mul, mul_zero, one_mul, mul_one]
    ring
  rw [hsplit, hpart1]; linarith

set_option maxHeartbeats 1200000 in
/-- `i = 3`, both apices present (`eta >= 0`, `H <= 1/18`), dominant color `j = 0` (`w 6 > 5/48`). -/
theorem vega_i3_both_apices_color0 (D : VegaData V G) [DecidableRel G.Adj]
    (heven : 2 ∣ Fintype.card V)
    (hH : D.H ≤ 1 / 18)
    (heta : 0 ≤ D.eta)
    (hJ0 : 5 / 48 < D.w 6)
    (h78 : (∑ u : V, ∑ v : V, if G.Adj u v ∧ D.cls u = 7 ∧ D.cls v = 8 then (1 : ℝ) else 0) ≤
      (Fintype.card V : ℝ) ^ 2 * ((D.w 7 + D.w 8) ^ 2 / 4 - D.H ^ 2)) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  rcases D.outer_identities with ⟨hA0, hA1, hA2, hB0, hB1, hB2, hCeq, hx_eq, hy_eq, hxy_eq⟩
  have hnpos := D.n_pos
  have hn2 : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
  have hw0 := D.w_nonneg 0; have hw1 := D.w_nonneg 1; have hw2 := D.w_nonneg 2
  have hw3 := D.w_nonneg 3; have hw4 := D.w_nonneg 4; have hw5 := D.w_nonneg 5
  have hw6 := D.w_nonneg 6; have hw7 := D.w_nonneg 7; have hw8 := D.w_nonneg 8
  have hw9 := D.w_nonneg 9; have hw10 := D.w_nonneg 10
  have ha0 := D.exA0_nonneg; have ha1 := D.exA1_nonneg; have ha2 := D.exA2_nonneg
  have hb0 := D.exB0_nonneg; have hb1 := D.exB1_nonneg; have hb2 := D.exB2_nonneg
  set H0 := D.exA0 + D.exB0
  set F := D.exA1 + D.exB1 + D.exA2 + D.exB2
  have hHF : H0 + F = D.H := by unfold H HA HB; dsimp [H0, F]; ring
  have hF0 : 0 ≤ F := by dsimp [F]; linarith
  have hH0_0 : 0 ≤ H0 := by dsimp [H0]; linarith
  have hF_le : F ≤ 1 / 18 := by linarith
  have hC_le : D.C ≤ 1 / 3 := by linarith [D.xi_nonneg]
  set S := D.w 1 + D.w 2 + D.w 4 + D.w 5
  set q := D.w 6 + S
  have hS_eq : S = 2 / 3 - 2 * D.w 6 - F := by dsimp [S, F]; unfold C at hCeq; linarith
  have hq_eq : q = 2 / 3 - D.w 6 - F := by dsimp [q]; linarith
  have hE_Qj : D.w 1 * D.w 5 + D.w 2 * D.w 4 ≤ (S ^ 2 + F ^ 2) / 8 := by
    have hdiff : |(D.w 1 - D.w 4) - (D.w 2 - D.w 5)| ≤ F := by
      have heq : (D.w 1 - D.w 4) - (D.w 2 - D.w 5) = (D.exA1 - D.exB1) - (D.exA2 - D.exB2) := by linarith
      rw [heq, abs_le]; constructor <;> dsimp [F] <;> linarith
    have hsq : ((D.w 1 - D.w 4) - (D.w 2 - D.w 5)) ^ 2 ≤ F ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hF0]; exact hdiff)
    have hprod_ge : -(F ^ 2) / 4 ≤ (D.w 1 - D.w 4) * (D.w 2 - D.w 5) := by
      nlinarith [sq_nonneg ((D.w 1 - D.w 4) + (D.w 2 - D.w 5))]
    have hprod_le : (D.w 1 + D.w 4) * (D.w 2 + D.w 5) ≤ S ^ 2 / 4 := by
      dsimp [S]; nlinarith [sq_nonneg ((D.w 1 + D.w 4) - (D.w 2 + D.w 5))]
    have hid : D.w 1 * D.w 5 + D.w 2 * D.w 4 =
        ((D.w 1 + D.w 4) * (D.w 2 + D.w 5) - (D.w 1 - D.w 4) * (D.w 2 - D.w 5)) / 2 := by ring
    linarith
  by_cases hq_ge : 1 / 2 ≤ q
  · have hS_ge : 1 / 3 + F ≤ S := by linarith
    have hS_pos : 0 < S := by linarith
    have hS_le : S ≤ 11 / 24 - F := by linarith
    obtain ⟨cA, cB, hcA0, hcA1, hcB0, hcB1, hmass, hcost_ab⟩ :=
      reduce_Qj_weights hw1 hw2 hw4 hw5 hw6 hF0 hS_eq hq_ge
    rw [if_neg (ne_of_gt hS_pos)] at hcost_ab
    let α : Fin 11 → ℝ := fun i =>
      if i = 6 then 1 else if i = 1 ∨ i = 2 then cA else if i = 4 ∨ i = 5 then cB else 0
    apply fractional_sparse_half_to_set G heven (fun v => α (D.cls v))
    · intro v; dsimp [α]; split_ifs <;> linarith
    · intro v; dsimp [α]; split_ifs <;> linarith
    · rw [D.class_const_sum, sum_fin11_explicit]
      dsimp [α]
      nlinarith
    · refine (D.class_const_cost_le α (fun i => by dsimp [α]; split_ifs <;> linarith)).trans ?_
      rw [vega_coarse_quad]
      dsimp [α]
      have hquad_eq : 2 * (0 * D.w 0 * (cB * D.w 4) + 0 * D.w 0 * (cB * D.w 5) +
          cA * D.w 1 * (0 * D.w 3) + cA * D.w 1 * (cB * D.w 5) +
          cA * D.w 2 * (0 * D.w 3) + cA * D.w 2 * (cB * D.w 4) +
          0 * D.w 0 * (1 * D.w 6) + cA * D.w 1 * (0 * D.w 7) + cA * D.w 2 * (0 * D.w 8) +
          0 * D.w 3 * (1 * D.w 6) + cB * D.w 4 * (0 * D.w 7) + cB * D.w 5 * (0 * D.w 8) +
          1 * D.w 6 * (0 * D.w 7) + 1 * D.w 6 * (0 * D.w 8) + 0 * D.w 7 * (0 * D.w 8) +
          0 * D.w 9 * (0 * D.w 0 + cA * D.w 1 + cA * D.w 2) +
          0 * D.w 10 * (0 * D.w 3 + cB * D.w 4 + cB * D.w 5) +
          0 * D.w 9 * (0 * D.w 10)) = 2 * (cA * cB * (D.w 1 * D.w 5 + D.w 2 * D.w 4)) := by ring
      rw [hquad_eq]
      have h8e : 8 * (((1 / 3 + F) / S) * (D.w 1 * D.w 5 + D.w 2 * D.w 4)) ≤ 4 / 25 := by
        have h1 : ((1 / 3 + F) / S) * (D.w 1 * D.w 5 + D.w 2 * D.w 4) ≤
            ((1 / 3 + F) / S) * ((S ^ 2 + F ^ 2) / 8) :=
          mul_le_mul_of_nonneg_left hE_Qj (div_nonneg (by linarith) (le_of_lt hS_pos))
        have h2 : 8 * (((1 / 3 + F) / S) * ((S ^ 2 + F ^ 2) / 8)) =
            (1 / 3 + F) * S + ((1 / 3 + F) / S) * F ^ 2 := by
          field_simp [ne_of_gt hS_pos]
        have h3 : (1 / 3 + F) / S ≤ 1 := (div_le_one hS_pos).mpr hS_ge
        have h4 : (1 / 3 + F) * S + ((1 / 3 + F) / S) * F ^ 2 ≤ (1 / 3 + F) * (11 / 24 - F) + F ^ 2 := by
          nlinarith only [hS_le, h3, hF0, sq_nonneg F]
        have h5 : (1 / 3 + F) * (11 / 24 - F) + F ^ 2 = 11 / 72 + F / 8 := by ring
        linarith
      have hprod_nn : 0 ≤ D.w 1 * D.w 5 + D.w 2 * D.w 4 := by positivity
      nlinarith only [hcost_ab, h8e, hn2, hprod_nn]
  -- Now q < 1/2: use P_0 + apices with the `- H^2` correction!
  push_neg at hq_ge
  set t := 1 / 2 - q
  set p := D.w 7 + D.w 8
  set K := D.w 0 + D.w 3
  set g := D.H - t
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have hP0_mass : K + p = 1 / 2 - g := by dsimp [K, p, g, t, q, S]; unfold C at hCeq; linarith
  have hp_nonneg : 0 ≤ p := by dsimp [p]; linarith
  by_cases hg_le : g ≤ 0
  · have hp_le : p ≤ 1 / 6 := by
      have h1 : D.w 6 ≥ 1 / 6 + H0 := by dsimp [g, t, q, S, H0, F] at *; linarith
      unfold C at hC_le; dsimp [p]; linarith
    let α : Fin 11 → ℝ := fun i => if i = 0 ∨ i = 3 ∨ i = 7 ∨ i = 8 then 1 else 0
    apply fractional_sparse_half_to_set G heven (fun v => α (D.cls v))
    · intro v; dsimp [α]; split_ifs <;> linarith
    · intro v; dsimp [α]; split_ifs <;> linarith
    · rw [D.class_const_sum, sum_fin11_explicit]
      dsimp [α]
      dsimp [K, p] at hP0_mass; nlinarith only [hP0_mass, hg_le, hnpos]
    · refine (D.class_const_cost_le α (fun i => by dsimp [α]; split_ifs <;> linarith)).trans ?_
      rw [vega_coarse_quad]
      dsimp [α]
      simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
      have h1 : D.w 7 * D.w 8 ≤ p ^ 2 / 4 := by dsimp [p]; nlinarith only [sq_nonneg (D.w 7 - D.w 8)]
      have h2 : 2 * (D.w 7 * D.w 8) ≤ 1 / 25 := by nlinarith only [h1, hp_le, hp_nonneg]
      nlinarith only [h2, hn2]
  · push_neg at hg_le
    have hH_pos : 0 < D.H := by dsimp [g] at hg_le; linarith
    have hg_le_H : g ≤ D.H := by dsimp [g]; linarith
    let lam := g / D.H
    have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt hg_le) (le_of_lt hH_pos)
    have hlam1 : lam ≤ 1 := (div_le_one hH_pos).mpr hg_le_H
    let α : Fin 11 → ℝ := fun i =>
      if i = 0 ∨ i = 3 ∨ i = 7 ∨ i = 8 then 1 else if i = 9 ∨ i = 10 then lam else 0
    apply fractional_sparse_half_to_set G heven (fun v => α (D.cls v))
    · intro v; dsimp [α]; split_ifs <;> linarith
    · intro v; dsimp [α]; split_ifs <;> linarith
    · rw [D.class_const_sum, sum_fin11_explicit]
      dsimp [α]
      have hxy : lam * (D.w 9 + D.w 10) = g := by rw [hxy_eq]; exact div_mul_cancel₀ g (ne_of_gt hH_pos)
      dsimp [K, p] at hP0_mass; nlinarith only [hP0_mass, hxy, hnpos]
    · refine (i3_P0_cost_le D lam hlam0 h78).trans ?_
      set gx := lam * D.w 9
      set gy := lam * D.w 10
      have hgx0 : 0 ≤ gx := mul_nonneg hlam0 hw9
      have hgy0 : 0 ≤ gy := mul_nonneg hlam0 hw10
      have hgxy : gx + gy = g := by
        dsimp [gx, gy]; rw [← mul_add, hxy_eq]; exact div_mul_cancel₀ g (ne_of_gt hH_pos)
      have hA0_le : D.w 0 ≤ (K + D.H) / 2 := by
        have : D.w 0 - D.w 3 ≤ D.H := by unfold H HA HB at *; linarith
        dsimp [K]; linarith
      have hB0_le : D.w 3 ≤ (K + D.H) / 2 := by
        have : D.w 3 - D.w 0 ≤ D.H := by unfold H HA HB at *; linarith
        dsimp [K]; linarith
      have hgxgy : gx * gy ≤ g ^ 2 / 4 := by
        have hsq : (gx + gy) ^ 2 = g ^ 2 := by rw [hgxy]
        linarith only [hsq, show (gx + gy) ^ 2 - (gx - gy) ^ 2 = 4 * (gx * gy) by ring, sq_nonneg (gx - gy)]
      have hcross : gx * D.w 0 + gy * D.w 3 ≤ g * ((K + D.H) / 2) := by
        calc gx * D.w 0 + gy * D.w 3
            ≤ gx * ((K + D.H) / 2) + gy * ((K + D.H) / 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hA0_le hgx0) (mul_le_mul_of_nonneg_left hB0_le hgy0)
          _ = g * ((K + D.H) / 2) := by rw [← add_mul, hgxy]
      have hpg_hi : p - g ≤ 1 / 6 := by
        have h1 : p - g = D.C - 1 / 6 - H0 := by
          dsimp [p, g, t, q, S, H0, F]; unfold C at *; linarith
        linarith
      have hpg_lo : -(1 / 6) ≤ p - g := by linarith
      have hpg_sq : (p - g) ^ 2 ≤ (1 / 6) ^ 2 := by nlinarith only [hpg_hi, hpg_lo]
      have halg : (p ^ 2 / 4 - D.H ^ 2) + gx * D.w 0 + gy * D.w 3 + gx * gy ≤ 1 / 50 := by
        have hrew : p ^ 2 / 4 + g * ((K + D.H) / 2) + g ^ 2 / 4 =
            (p - g) ^ 2 / 4 + g * (1 / 4 + D.H / 2) - g ^ 2 / 2 := by
          rw [show K = 1 / 2 - g - p by linarith]; ring
        have hg_quad : g * (1 / 4 + D.H / 2) - g ^ 2 / 2 ≤ D.H / 4 := by
          have hfac : (D.H - g) * (1 / 4 - g / 2) ≥ 0 :=
            mul_nonneg (sub_nonneg.mpr hg_le_H) (by linarith only [hg_le_H, hH])
          linarith only [hfac, show (D.H - g) * (1 / 4 - g / 2) = D.H / 4 - (g * (1 / 4 + D.H / 2) - g ^ 2 / 2) by ring]
        have hH_quad : 1 / 144 + D.H / 4 - D.H ^ 2 ≤ 1 / 50 := by
          nlinarith only [hH, hH_pos]
        linarith only [hrew, hcross, hgxgy, hpg_sq, hg_quad, hH_quad]
      nlinarith only [halg, hn2]

set_option maxHeartbeats 1200000 in
/-- `i = 3`, missing apex `y` (`w 10 = 0`, `H <= 1/15`), dominant color `j = 0` (`w 6 >= w 7, w 8`, `w 6 > 5/48`). -/
theorem vega_i3_no_y_color0 (D : VegaData V G) [DecidableRel G.Adj]
    (heven : 2 ∣ Fintype.card V)
    (hH : D.H ≤ 1 / 15)
    (hy0 : D.w 10 = 0)
    (hJ0 : 5 / 48 < D.w 6) (hJmax1 : D.w 7 ≤ D.w 6) (hJmax2 : D.w 8 ≤ D.w 6)
    (h78 : (∑ u : V, ∑ v : V, if G.Adj u v ∧ D.cls u = 7 ∧ D.cls v = 8 then (1 : ℝ) else 0) ≤
      (Fintype.card V : ℝ) ^ 2 * ((D.w 7 + D.w 8) ^ 2 / 4 - D.H ^ 2)) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  rcases D.outer_identities with ⟨hA0, hA1, hA2, hB0, hB1, hB2, hCeq, hx_eq, hy_eq, hxy_eq⟩
  have hnpos := D.n_pos
  have hn2 : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
  have hw0 := D.w_nonneg 0; have hw1 := D.w_nonneg 1; have hw2 := D.w_nonneg 2
  have hw3 := D.w_nonneg 3; have hw4 := D.w_nonneg 4; have hw5 := D.w_nonneg 5
  have hw6 := D.w_nonneg 6; have hw7 := D.w_nonneg 7; have hw8 := D.w_nonneg 8
  have hw9 := D.w_nonneg 9
  have ha0 := D.exA0_nonneg; have ha1 := D.exA1_nonneg; have ha2 := D.exA2_nonneg
  have hb0 := D.exB0_nonneg; have hb1 := D.exB1_nonneg; have hb2 := D.exB2_nonneg
  have hxH : D.w 9 = D.H := by linarith
  have hxieq : D.xi - D.eta = D.HB := by linarith
  set H0 := D.exA0 + D.exB0
  set F := D.exA1 + D.exB1 + D.exA2 + D.exB2
  have hHF : H0 + F = D.H := by unfold H HA HB; dsimp [H0, F]; ring
  have hF0 : 0 ≤ F := by dsimp [F]; linarith
  have hH0_0 : 0 ≤ H0 := by dsimp [H0]; linarith
  have hF_le : F ≤ 1 / 15 := by linarith
  have hC_le : D.C ≤ 1 / 3 + D.H := by unfold H HA HB at *; linarith [D.xi_nonneg]
  set S := D.w 1 + D.w 2 + D.w 4 + D.w 5
  set q := D.w 6 + S
  have hS_eq : S = 2 / 3 - 2 * D.w 6 - F := by dsimp [S, F]; unfold C at hCeq; linarith
  have hq_eq : q = 2 / 3 - D.w 6 - F := by dsimp [q]; linarith
  -- When y = 0, A_m - B_m = H_B - hB_m + hA_m >= 0, so E(Q_0) <= S^2 / 8!
  have hE_Qj : D.w 1 * D.w 5 + D.w 2 * D.w 4 ≤ S ^ 2 / 8 := by
    have hd1 : 0 ≤ D.w 1 - D.w 4 := by unfold HB at hxieq; linarith
    have hd2 : 0 ≤ D.w 2 - D.w 5 := by unfold HB at hxieq; linarith
    have hprod_le : (D.w 1 + D.w 4) * (D.w 2 + D.w 5) ≤ S ^ 2 / 4 := by
      dsimp [S]; nlinarith [sq_nonneg ((D.w 1 + D.w 4) - (D.w 2 + D.w 5))]
    have hid : D.w 1 * D.w 5 + D.w 2 * D.w 4 =
        ((D.w 1 + D.w 4) * (D.w 2 + D.w 5) - (D.w 1 - D.w 4) * (D.w 2 - D.w 5)) / 2 := by ring
    nlinarith [mul_nonneg hd1 hd2]
  -- Case 1: q >= 1/2
  by_cases hq_ge : 1 / 2 ≤ q
  · have hS_ge : 1 / 3 + F ≤ S := by linarith
    have hS_pos : 0 < S := by linarith
    have hS_le : S ≤ 11 / 24 - F := by linarith
    obtain ⟨cA, cB, hcA0, hcA1, hcB0, hcB1, hmass, hcost_ab⟩ :=
      reduce_Qj_weights hw1 hw2 hw4 hw5 hw6 hF0 hS_eq hq_ge
    rw [if_neg (ne_of_gt hS_pos)] at hcost_ab
    let α : Fin 11 → ℝ := fun i =>
      if i = 6 then 1 else if i = 1 ∨ i = 2 then cA else if i = 4 ∨ i = 5 then cB else 0
    apply fractional_sparse_half_to_set G heven (fun v => α (D.cls v))
    · intro v; dsimp [α]; split_ifs <;> linarith
    · intro v; dsimp [α]; split_ifs <;> linarith
    · rw [D.class_const_sum, sum_fin11_explicit]
      dsimp [α]
      nlinarith
    · refine (D.class_const_cost_le α (fun i => by dsimp [α]; split_ifs <;> linarith)).trans ?_
      rw [vega_coarse_quad]
      dsimp [α]
      have hquad_eq : 2 * (0 * D.w 0 * (cB * D.w 4) + 0 * D.w 0 * (cB * D.w 5) +
          cA * D.w 1 * (0 * D.w 3) + cA * D.w 1 * (cB * D.w 5) +
          cA * D.w 2 * (0 * D.w 3) + cA * D.w 2 * (cB * D.w 4) +
          0 * D.w 0 * (1 * D.w 6) + cA * D.w 1 * (0 * D.w 7) + cA * D.w 2 * (0 * D.w 8) +
          0 * D.w 3 * (1 * D.w 6) + cB * D.w 4 * (0 * D.w 7) + cB * D.w 5 * (0 * D.w 8) +
          1 * D.w 6 * (0 * D.w 7) + 1 * D.w 6 * (0 * D.w 8) + 0 * D.w 7 * (0 * D.w 8) +
          0 * D.w 9 * (0 * D.w 0 + cA * D.w 1 + cA * D.w 2) +
          0 * D.w 10 * (0 * D.w 3 + cB * D.w 4 + cB * D.w 5) +
          0 * D.w 9 * (0 * D.w 10)) = 2 * (cA * cB * (D.w 1 * D.w 5 + D.w 2 * D.w 4)) := by ring
      rw [hquad_eq]
      have h8e : 8 * (((1 / 3 + F) / S) * (D.w 1 * D.w 5 + D.w 2 * D.w 4)) ≤ 4 / 25 := by
        have h1 : ((1 / 3 + F) / S) * (D.w 1 * D.w 5 + D.w 2 * D.w 4) ≤
            ((1 / 3 + F) / S) * (S ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hE_Qj (div_nonneg (by linarith) (le_of_lt hS_pos))
        have h2 : 8 * (((1 / 3 + F) / S) * (S ^ 2 / 8)) = (1 / 3 + F) * S := by
          field_simp [ne_of_gt hS_pos]
        have h3 : (1 / 3 + F) * S ≤ (1 / 3 + F) * (11 / 24 - F) :=
          mul_le_mul_of_nonneg_left hS_le (by linarith)
        have h4 : (1 / 3 + F) * (11 / 24 - F) ≤ 4 / 25 := by
          nlinarith only [sq_nonneg (F - 1 / 16)]
        linarith
      have hprod_nn : 0 ≤ D.w 1 * D.w 5 + D.w 2 * D.w 4 := by positivity
      nlinarith only [hcost_ab, h8e, hn2, hprod_nn]
  -- Now q < 1/2
  push_neg at hq_ge
  set t := 1 / 2 - q
  set p := D.w 7 + D.w 8
  set K := D.w 0 + D.w 3
  set g := D.H - t
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have hP0_mass : K + p = 1 / 2 - g := by dsimp [K, p, g, t, q, S]; unfold C at hCeq; linarith
  have hp_nonneg : 0 ≤ p := by dsimp [p]; linarith
  -- Case 2: g <= 0 (P_0 already has mass >= 1/2)
  by_cases hg_le : g ≤ 0
  · have hp_le : p ≤ 7 / 30 := by
      have h1 : D.w 6 ≥ 1 / 6 + H0 := by dsimp [g, t, q, S, H0, F] at *; linarith
      unfold C at hC_le; dsimp [p]; linarith
    let α : Fin 11 → ℝ := fun i => if i = 0 ∨ i = 3 ∨ i = 7 ∨ i = 8 then 1 else 0
    apply fractional_sparse_half_to_set G heven (fun v => α (D.cls v))
    · intro v; dsimp [α]; split_ifs <;> linarith
    · intro v; dsimp [α]; split_ifs <;> linarith
    · rw [D.class_const_sum, sum_fin11_explicit]
      dsimp [α]
      dsimp [K, p] at hP0_mass; nlinarith only [hP0_mass, hg_le, hnpos]
    · refine (D.class_const_cost_le α (fun i => by dsimp [α]; split_ifs <;> linarith)).trans ?_
      rw [vega_coarse_quad]
      dsimp [α]
      simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
      have h1 : D.w 7 * D.w 8 ≤ p ^ 2 / 4 := by dsimp [p]; nlinarith only [sq_nonneg (D.w 7 - D.w 8)]
      have h2 : 2 * (D.w 7 * D.w 8) ≤ 1 / 25 := by nlinarith only [h1, hp_le, hp_nonneg]
      nlinarith only [h2, hn2]
  -- Now 0 < g < H and 0 < t < H = x
  push_neg at hg_le
  have hH_pos : 0 < D.H := by dsimp [g] at hg_le; linarith
  have ht_lt_H : t < D.H := by dsimp [g] at hg_le; linarith
  -- Case 3a: F <= 7/120: supplement Q_0 with fraction t/H of X
  by_cases hF_small : F ≤ 7 / 120
  · let lam := t / D.H
    have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt ht_pos) (le_of_lt hH_pos)
    have hlam1 : lam ≤ 1 := (div_le_one hH_pos).mpr (le_of_lt ht_lt_H)
    let α : Fin 11 → ℝ := fun i =>
      if i = 6 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 then 1 else if i = 9 then lam else 0
    apply fractional_sparse_half_to_set G heven (fun v => α (D.cls v))
    · intro v; dsimp [α]; split_ifs <;> linarith
    · intro v; dsimp [α]; split_ifs <;> linarith
    · rw [D.class_const_sum, sum_fin11_explicit]
      dsimp [α]
      have hxt : lam * D.w 9 = t := by rw [hxH]; exact div_mul_cancel₀ t (ne_of_gt hH_pos)
      dsimp [t, q, S] at *; nlinarith only [hxt, hnpos]
    · refine (D.class_const_cost_le α (fun i => by dsimp [α]; split_ifs <;> linarith)).trans ?_
      rw [vega_coarse_quad]
      dsimp [α]
      have hxt : lam * D.w 9 = t := by rw [hxH]; exact div_mul_cancel₀ t (ne_of_gt hH_pos)
      have hA12 : D.w 1 + D.w 2 = 1 / 6 + F - t + D.exB0 := by
        unfold HB at hxieq; dsimp [t, q, S, F] at hS_eq ⊢; linarith only [hA1, hA2, hB1, hB2, hxieq, hS_eq]
      have hS_t : S = 1 / 3 + F - 2 * t := by dsimp [t, q, S] at *; linarith
      have hquad_simp :
          2 * (0 * D.w 0 * (1 * D.w 4) + 0 * D.w 0 * (1 * D.w 5) +
               1 * D.w 1 * (0 * D.w 3) + 1 * D.w 1 * (1 * D.w 5) +
               1 * D.w 2 * (0 * D.w 3) + 1 * D.w 2 * (1 * D.w 4) +
               0 * D.w 0 * (1 * D.w 6) + 1 * D.w 1 * (0 * D.w 7) + 1 * D.w 2 * (0 * D.w 8) +
               0 * D.w 3 * (1 * D.w 6) + 1 * D.w 4 * (0 * D.w 7) + 1 * D.w 5 * (0 * D.w 8) +
               1 * D.w 6 * (0 * D.w 7) + 1 * D.w 6 * (0 * D.w 8) + 0 * D.w 7 * (0 * D.w 8) +
               lam * D.w 9 * (0 * D.w 0 + 1 * D.w 1 + 1 * D.w 2) +
               0 * D.w 10 * (0 * D.w 3 + 1 * D.w 4 + 1 * D.w 5) +
               lam * D.w 9 * (0 * D.w 10)) =
            2 * ((D.w 1 * D.w 5 + D.w 2 * D.w 4) + (lam * D.w 9) * (D.w 1 + D.w 2)) := by ring
      rw [hquad_simp, hxt, hA12]
      have halg : (D.w 1 * D.w 5 + D.w 2 * D.w 4) + t * (1 / 6 + F - t + D.exB0) ≤ 1 / 50 := by
        have h1 : S ^ 2 / 8 + t * (1 / 6 + F - t + D.exB0) =
            (1 / 3 + F) ^ 2 / 8 + (F / 2 + D.exB0) * t - t ^ 2 / 2 := by
          rw [hS_t]; ring
        have h2 : F / 2 + D.exB0 ≤ 1 / 15 - F / 2 := by dsimp [H0] at hHF; linarith
        have h3 : (F / 2 + D.exB0) * t - t ^ 2 / 2 ≤ (1 / 15 - F / 2) ^ 2 / 2 := by
          nlinarith only [h2, ht_pos, sq_nonneg (t - (1 / 15 - F / 2))]
        have h4 : (1 / 3 + F) ^ 2 / 8 + (1 / 15 - F / 2) ^ 2 / 2 ≤ 1 / 50 := by
          nlinarith only [mul_nonneg hF0 (sub_nonneg.mpr hF_small)]
        linarith
      nlinarith only [halg, hn2]
  -- Case 3b: F > 7/120: supplement P_0 with fraction g/H of X (independent apex!)
  push_neg at hF_small
  let lam := g / D.H
  have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt hg_le) (le_of_lt hH_pos)
  have hlam1 : lam ≤ 1 := (div_le_one hH_pos).mpr (by dsimp [g]; linarith)
  let α : Fin 11 → ℝ := fun i =>
    if i = 0 ∨ i = 3 ∨ i = 7 ∨ i = 8 then 1 else if i = 9 ∨ i = 10 then lam else 0
  apply fractional_sparse_half_to_set G heven (fun v => α (D.cls v))
  · intro v; dsimp [α]; split_ifs <;> linarith
  · intro v; dsimp [α]; split_ifs <;> linarith
  · rw [D.class_const_sum, sum_fin11_explicit]
    dsimp [α]
    have hxy : lam * (D.w 9 + D.w 10) = g := by rw [hxy_eq]; exact div_mul_cancel₀ g (ne_of_gt hH_pos)
    dsimp [K, p] at hP0_mass; nlinarith only [hP0_mass, hxy, hnpos]
  · refine (i3_P0_cost_le D lam hlam0 h78).trans ?_
    have hgx : lam * D.w 9 = g := by rw [hxH]; exact div_mul_cancel₀ g (ne_of_gt hH_pos)
    have hA0_le : D.w 0 ≤ (K + D.H) / 2 := by
      have : D.w 0 - D.w 3 ≤ D.H := by unfold H HA HB at *; linarith
      dsimp [K]; linarith
    have hH0_le : H0 ≤ 1 / 120 := by linarith
    have hg_le_15 : g ≤ 1 / 15 := by dsimp [g]; linarith
    have hpg_hi1 : p - g ≤ 7 / 30 := by
      have h1 : p - g = D.C - 1 / 6 - H0 := by
        dsimp [p, g, t, q, S, H0, F]; unfold C at *; linarith
      linarith
    have hpg_hi2 : p - g ≤ 7 / 20 - 3 * g := by
      have hC3 : D.C ≤ 3 * D.w 6 := by unfold C; linarith
      have hJeq : D.w 6 = 1 / 6 + H0 - g := by dsimp [g, t, q, S, H0, F]; linarith
      have : p = D.C - D.w 6 := by unfold C; dsimp [p]; ring
      linarith
    have hpg_lo : -g ≤ p - g := by linarith
    have hH_decr : D.H * g / 2 - D.H ^ 2 ≤ (7 / 120) * g / 2 - (7 / 120) ^ 2 := by
      have hH_ge : 7 / 120 ≤ D.H := by linarith
      nlinarith only [mul_nonneg (sub_nonneg.mpr hH_ge) (by linarith : (0 : ℝ) ≤ D.H + 7 / 120 - g / 2)]
    have hcore : (p ^ 2 / 4 - D.H ^ 2) + (lam * D.w 9) * D.w 0 + (lam * D.w 10) * D.w 3 + (lam * D.w 9) * (lam * D.w 10) ≤ 1 / 50 := by
      rw [hgx, hy0]; simp only [mul_zero, zero_mul, add_zero]
      have hstep : p ^ 2 / 4 - D.H ^ 2 + g * D.w 0 ≤
          (p - g) ^ 2 / 4 + (1 / 4 + 7 / 240) * g - 3 * g ^ 2 / 4 - (7 / 120) ^ 2 := by
        have h1 : g * D.w 0 ≤ g * ((K + D.H) / 2) := mul_le_mul_of_nonneg_left hA0_le (le_of_lt hg_le)
        have h2 : p ^ 2 / 4 + g * ((K + D.H) / 2) =
            (p - g) ^ 2 / 4 + g / 4 + D.H * g / 2 - 3 * g ^ 2 / 4 := by
          rw [show K = 1 / 2 - g - p by linarith]; ring
        linarith
      by_cases hg_mid : g ≤ 7 / 180
      · have hpg_sq : (p - g) ^ 2 ≤ (7 / 30) ^ 2 := by nlinarith only [hpg_hi1, hpg_lo, hg_mid]
        have hnum : (7 / 30) ^ 2 / 4 + (1 / 4 + 7 / 240) * g - 3 * g ^ 2 / 4 - (7 / 120) ^ 2 ≤ 1 / 50 := by
          nlinarith only [mul_nonneg (le_of_lt hg_le) (sub_nonneg.mpr hg_mid)]
        linarith
      · push_neg at hg_mid
        have hpg_sq : (p - g) ^ 2 ≤ (7 / 20 - 3 * g) ^ 2 := by nlinarith only [hpg_hi2, hpg_lo, hg_mid, hg_le_15]
        have hnum : (7 / 20 - 3 * g) ^ 2 / 4 + (1 / 4 + 7 / 240) * g - 3 * g ^ 2 / 4 - (7 / 120) ^ 2 ≤ 1 / 50 := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_lt hg_mid)) (sub_nonneg.mpr hg_le_15)]
        linarith
    nlinarith only [hcore, hn2]

/- ## Section 6: Color-Permutation Wrappers and `i = 3` Internal Witness Identity -/

private def permFin11Aux (s0 s1 s2 : Fin 3) : Fin 11 → Fin 11
  | 0 => ⟨s0.1, by omega⟩
  | 1 => ⟨s1.1, by omega⟩
  | 2 => ⟨s2.1, by omega⟩
  | 3 => ⟨3 + s0.1, by omega⟩
  | 4 => ⟨3 + s1.1, by omega⟩
  | 5 => ⟨3 + s2.1, by omega⟩
  | 6 => ⟨6 + s0.1, by omega⟩
  | 7 => ⟨6 + s1.1, by omega⟩
  | 8 => ⟨6 + s2.1, by omega⟩
  | 9 => 9
  | 10 => 10

private def permFin11 (σ : Equiv.Perm (Fin 3)) (i : Fin 11) : Fin 11 :=
  permFin11Aux (σ 0) (σ 1) (σ 2) i

private lemma permFin11Aux_adj (s0 s1 s2 : Fin 3) (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2)
    (x y : Fin 11) (h : vegaCoarseAdj x y = true) :
    vegaCoarseAdj (permFin11Aux s0 s1 s2 x) (permFin11Aux s0 s1 s2 y) = true := by
  fin_cases s0 <;> fin_cases s1 <;> fin_cases s2
  all_goals first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 | (revert x y h; decide)

private lemma permFin11_adj (σ : Equiv.Perm (Fin 3)) (a b : Fin 11)
    (h : vegaCoarseAdj a b = true) :
    vegaCoarseAdj (permFin11 σ a) (permFin11 σ b) = true :=
  permFin11Aux_adj (σ 0) (σ 1) (σ 2)
    (fun e => absurd (σ.injective e) (by decide))
    (fun e => absurd (σ.injective e) (by decide))
    (fun e => absurd (σ.injective e) (by decide))
    a b h

private lemma permFin11Aux_xi (s0 s1 s2 : Fin 3) (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2)
    (x : Fin 11) :
    (permFin11Aux s0 s1 s2 x = 0 ∨ permFin11Aux s0 s1 s2 x = 1 ∨ permFin11Aux s0 s1 s2 x = 2 ∨ permFin11Aux s0 s1 s2 x = 10) ↔
    (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 10) := by
  fin_cases s0 <;> fin_cases s1 <;> fin_cases s2
  all_goals first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 | (revert x; decide)

private lemma permFin11_xi (σ : Equiv.Perm (Fin 3)) (a : Fin 11) :
    (permFin11 σ a = 0 ∨ permFin11 σ a = 1 ∨ permFin11 σ a = 2 ∨ permFin11 σ a = 10) ↔
    (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 10) :=
  permFin11Aux_xi (σ 0) (σ 1) (σ 2)
    (fun e => absurd (σ.injective e) (by decide))
    (fun e => absurd (σ.injective e) (by decide))
    (fun e => absurd (σ.injective e) (by decide))
    a

private lemma permFin11Aux_A_iff (s0 s1 s2 c : Fin 3) (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2)
    (x : Fin 11) :
    (match (match c with | 0 => s0 | 1 => s1 | 2 => s2) with
      | 0 => permFin11Aux s0 s1 s2 x = 4 ∨ permFin11Aux s0 s1 s2 x = 5 ∨ permFin11Aux s0 s1 s2 x = 6 ∨ permFin11Aux s0 s1 s2 x = 9
      | 1 => permFin11Aux s0 s1 s2 x = 3 ∨ permFin11Aux s0 s1 s2 x = 5 ∨ permFin11Aux s0 s1 s2 x = 7 ∨ permFin11Aux s0 s1 s2 x = 9
      | 2 => permFin11Aux s0 s1 s2 x = 3 ∨ permFin11Aux s0 s1 s2 x = 4 ∨ permFin11Aux s0 s1 s2 x = 8 ∨ permFin11Aux s0 s1 s2 x = 9) ↔
    (match c with
      | 0 => x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 9
      | 1 => x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 9
      | 2 => x = 3 ∨ x = 4 ∨ x = 8 ∨ x = 9) := by
  fin_cases s0 <;> fin_cases s1 <;> fin_cases s2
  all_goals first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 | (fin_cases c <;> (revert x; decide))

private lemma permFin11_A_iff (σ : Equiv.Perm (Fin 3)) (c : Fin 3) (a : Fin 11) :
    (match σ c with
      | 0 => permFin11 σ a = 4 ∨ permFin11 σ a = 5 ∨ permFin11 σ a = 6 ∨ permFin11 σ a = 9
      | 1 => permFin11 σ a = 3 ∨ permFin11 σ a = 5 ∨ permFin11 σ a = 7 ∨ permFin11 σ a = 9
      | 2 => permFin11 σ a = 3 ∨ permFin11 σ a = 4 ∨ permFin11 σ a = 8 ∨ permFin11 σ a = 9) ↔
    (match c with
      | 0 => a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 9
      | 1 => a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9
      | 2 => a = 3 ∨ a = 4 ∨ a = 8 ∨ a = 9) := by
  have hk : σ c = match c with | 0 => σ 0 | 1 => σ 1 | 2 => σ 2 := by fin_cases c <;> rfl
  rw [hk]
  exact permFin11Aux_A_iff (σ 0) (σ 1) (σ 2) c
    (fun e => absurd (σ.injective e) (by decide))
    (fun e => absurd (σ.injective e) (by decide))
    (fun e => absurd (σ.injective e) (by decide))
    a

private lemma permFin11Aux_B_iff (s0 s1 s2 c : Fin 3) (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2)
    (x : Fin 11) :
    (match (match c with | 0 => s0 | 1 => s1 | 2 => s2) with
      | 0 => permFin11Aux s0 s1 s2 x = 1 ∨ permFin11Aux s0 s1 s2 x = 2 ∨ permFin11Aux s0 s1 s2 x = 6 ∨ permFin11Aux s0 s1 s2 x = 10
      | 1 => permFin11Aux s0 s1 s2 x = 0 ∨ permFin11Aux s0 s1 s2 x = 2 ∨ permFin11Aux s0 s1 s2 x = 7 ∨ permFin11Aux s0 s1 s2 x = 10
      | 2 => permFin11Aux s0 s1 s2 x = 0 ∨ permFin11Aux s0 s1 s2 x = 1 ∨ permFin11Aux s0 s1 s2 x = 8 ∨ permFin11Aux s0 s1 s2 x = 10) ↔
    (match c with
      | 0 => x = 1 ∨ x = 2 ∨ x = 6 ∨ x = 10
      | 1 => x = 0 ∨ x = 2 ∨ x = 7 ∨ x = 10
      | 2 => x = 0 ∨ x = 1 ∨ x = 8 ∨ x = 10) := by
  fin_cases s0 <;> fin_cases s1 <;> fin_cases s2
  all_goals first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 | (fin_cases c <;> (revert x; decide))

private lemma permFin11_B_iff (σ : Equiv.Perm (Fin 3)) (c : Fin 3) (a : Fin 11) :
    (match σ c with
      | 0 => permFin11 σ a = 1 ∨ permFin11 σ a = 2 ∨ permFin11 σ a = 6 ∨ permFin11 σ a = 10
      | 1 => permFin11 σ a = 0 ∨ permFin11 σ a = 2 ∨ permFin11 σ a = 7 ∨ permFin11 σ a = 10
      | 2 => permFin11 σ a = 0 ∨ permFin11 σ a = 1 ∨ permFin11 σ a = 8 ∨ permFin11 σ a = 10) ↔
    (match c with
      | 0 => a = 1 ∨ a = 2 ∨ a = 6 ∨ a = 10
      | 1 => a = 0 ∨ a = 2 ∨ a = 7 ∨ a = 10
      | 2 => a = 0 ∨ a = 1 ∨ a = 8 ∨ a = 10) := by
  have hk : σ c = match c with | 0 => σ 0 | 1 => σ 1 | 2 => σ 2 := by fin_cases c <;> rfl
  rw [hk]
  exact permFin11Aux_B_iff (σ 0) (σ 1) (σ 2) c
    (fun e => absurd (σ.injective e) (by decide))
    (fun e => absurd (σ.injective e) (by decide))
    (fun e => absurd (σ.injective e) (by decide))
    a

/-- Permute the three colors `{0, 1, 2}` of a `VegaData` by a permutation `sigma : Equiv.Perm (Fin 3)`. -/
def permColor (D : VegaData V G) (σ : Equiv.Perm (Fin 3)) : VegaData V G where
  cls v := permFin11 σ (D.cls v)
  hsub u v huv := permFin11_adj σ (D.cls u) (D.cls v) (D.hsub u v huv)
  hn := D.hn
  hxi := by
    have hflt : (Finset.univ.filter fun v : V =>
        permFin11 σ (D.cls v) = 0 ∨ permFin11 σ (D.cls v) = 1 ∨ permFin11 σ (D.cls v) = 2 ∨ permFin11 σ (D.cls v) = 10) =
        Finset.univ.filter (fun v : V => D.cls v = 0 ∨ D.cls v = 1 ∨ D.cls v = 2 ∨ D.cls v = 10) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact permFin11_xi σ (D.cls v)
    simpa only [hflt] using D.hxi
  hA0 := by
    obtain ⟨c, hc⟩ : ∃ c : Fin 3, σ c = 0 := ⟨σ.symm 0, σ.apply_symm_apply 0⟩
    have hiff := fun v : V => by have h := permFin11_A_iff σ c (D.cls v); rwa [hc] at h
    fin_cases c
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 4 ∨ permFin11 σ (D.cls v) = 5 ∨ permFin11 σ (D.cls v) = 6 ∨ permFin11 σ (D.cls v) = 9) =
          Finset.univ.filter fun v : V => D.cls v = 4 ∨ D.cls v = 5 ∨ D.cls v = 6 ∨ D.cls v = 9 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hA0
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 4 ∨ permFin11 σ (D.cls v) = 5 ∨ permFin11 σ (D.cls v) = 6 ∨ permFin11 σ (D.cls v) = 9) =
          Finset.univ.filter fun v : V => D.cls v = 3 ∨ D.cls v = 5 ∨ D.cls v = 7 ∨ D.cls v = 9 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hA1
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 4 ∨ permFin11 σ (D.cls v) = 5 ∨ permFin11 σ (D.cls v) = 6 ∨ permFin11 σ (D.cls v) = 9) =
          Finset.univ.filter fun v : V => D.cls v = 3 ∨ D.cls v = 4 ∨ D.cls v = 8 ∨ D.cls v = 9 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hA2
  hA1 := by
    obtain ⟨c, hc⟩ : ∃ c : Fin 3, σ c = 1 := ⟨σ.symm 1, σ.apply_symm_apply 1⟩
    have hiff := fun v : V => by have h := permFin11_A_iff σ c (D.cls v); rwa [hc] at h
    fin_cases c
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 3 ∨ permFin11 σ (D.cls v) = 5 ∨ permFin11 σ (D.cls v) = 7 ∨ permFin11 σ (D.cls v) = 9) =
          Finset.univ.filter fun v : V => D.cls v = 4 ∨ D.cls v = 5 ∨ D.cls v = 6 ∨ D.cls v = 9 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hA0
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 3 ∨ permFin11 σ (D.cls v) = 5 ∨ permFin11 σ (D.cls v) = 7 ∨ permFin11 σ (D.cls v) = 9) =
          Finset.univ.filter fun v : V => D.cls v = 3 ∨ D.cls v = 5 ∨ D.cls v = 7 ∨ D.cls v = 9 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hA1
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 3 ∨ permFin11 σ (D.cls v) = 5 ∨ permFin11 σ (D.cls v) = 7 ∨ permFin11 σ (D.cls v) = 9) =
          Finset.univ.filter fun v : V => D.cls v = 3 ∨ D.cls v = 4 ∨ D.cls v = 8 ∨ D.cls v = 9 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hA2
  hA2 := by
    obtain ⟨c, hc⟩ : ∃ c : Fin 3, σ c = 2 := ⟨σ.symm 2, σ.apply_symm_apply 2⟩
    have hiff := fun v : V => by have h := permFin11_A_iff σ c (D.cls v); rwa [hc] at h
    fin_cases c
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 3 ∨ permFin11 σ (D.cls v) = 4 ∨ permFin11 σ (D.cls v) = 8 ∨ permFin11 σ (D.cls v) = 9) =
          Finset.univ.filter fun v : V => D.cls v = 4 ∨ D.cls v = 5 ∨ D.cls v = 6 ∨ D.cls v = 9 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hA0
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 3 ∨ permFin11 σ (D.cls v) = 4 ∨ permFin11 σ (D.cls v) = 8 ∨ permFin11 σ (D.cls v) = 9) =
          Finset.univ.filter fun v : V => D.cls v = 3 ∨ D.cls v = 5 ∨ D.cls v = 7 ∨ D.cls v = 9 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hA1
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 3 ∨ permFin11 σ (D.cls v) = 4 ∨ permFin11 σ (D.cls v) = 8 ∨ permFin11 σ (D.cls v) = 9) =
          Finset.univ.filter fun v : V => D.cls v = 3 ∨ D.cls v = 4 ∨ D.cls v = 8 ∨ D.cls v = 9 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hA2
  hB0 := by
    obtain ⟨c, hc⟩ : ∃ c : Fin 3, σ c = 0 := ⟨σ.symm 0, σ.apply_symm_apply 0⟩
    have hiff := fun v : V => by have h := permFin11_B_iff σ c (D.cls v); rwa [hc] at h
    fin_cases c
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 1 ∨ permFin11 σ (D.cls v) = 2 ∨ permFin11 σ (D.cls v) = 6 ∨ permFin11 σ (D.cls v) = 10) =
          Finset.univ.filter fun v : V => D.cls v = 1 ∨ D.cls v = 2 ∨ D.cls v = 6 ∨ D.cls v = 10 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hB0
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 1 ∨ permFin11 σ (D.cls v) = 2 ∨ permFin11 σ (D.cls v) = 6 ∨ permFin11 σ (D.cls v) = 10) =
          Finset.univ.filter fun v : V => D.cls v = 0 ∨ D.cls v = 2 ∨ D.cls v = 7 ∨ D.cls v = 10 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hB1
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 1 ∨ permFin11 σ (D.cls v) = 2 ∨ permFin11 σ (D.cls v) = 6 ∨ permFin11 σ (D.cls v) = 10) =
          Finset.univ.filter fun v : V => D.cls v = 0 ∨ D.cls v = 1 ∨ D.cls v = 8 ∨ D.cls v = 10 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hB2
  hB1 := by
    obtain ⟨c, hc⟩ : ∃ c : Fin 3, σ c = 1 := ⟨σ.symm 1, σ.apply_symm_apply 1⟩
    have hiff := fun v : V => by have h := permFin11_B_iff σ c (D.cls v); rwa [hc] at h
    fin_cases c
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 0 ∨ permFin11 σ (D.cls v) = 2 ∨ permFin11 σ (D.cls v) = 7 ∨ permFin11 σ (D.cls v) = 10) =
          Finset.univ.filter fun v : V => D.cls v = 1 ∨ D.cls v = 2 ∨ D.cls v = 6 ∨ D.cls v = 10 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hB0
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 0 ∨ permFin11 σ (D.cls v) = 2 ∨ permFin11 σ (D.cls v) = 7 ∨ permFin11 σ (D.cls v) = 10) =
          Finset.univ.filter fun v : V => D.cls v = 0 ∨ D.cls v = 2 ∨ D.cls v = 7 ∨ D.cls v = 10 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hB1
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 0 ∨ permFin11 σ (D.cls v) = 2 ∨ permFin11 σ (D.cls v) = 7 ∨ permFin11 σ (D.cls v) = 10) =
          Finset.univ.filter fun v : V => D.cls v = 0 ∨ D.cls v = 1 ∨ D.cls v = 8 ∨ D.cls v = 10 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hB2
  hB2 := by
    obtain ⟨c, hc⟩ : ∃ c : Fin 3, σ c = 2 := ⟨σ.symm 2, σ.apply_symm_apply 2⟩
    have hiff := fun v : V => by have h := permFin11_B_iff σ c (D.cls v); rwa [hc] at h
    fin_cases c
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 0 ∨ permFin11 σ (D.cls v) = 1 ∨ permFin11 σ (D.cls v) = 8 ∨ permFin11 σ (D.cls v) = 10) =
          Finset.univ.filter fun v : V => D.cls v = 1 ∨ D.cls v = 2 ∨ D.cls v = 6 ∨ D.cls v = 10 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hB0
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 0 ∨ permFin11 σ (D.cls v) = 1 ∨ permFin11 σ (D.cls v) = 8 ∨ permFin11 σ (D.cls v) = 10) =
          Finset.univ.filter fun v : V => D.cls v = 0 ∨ D.cls v = 2 ∨ D.cls v = 7 ∨ D.cls v = 10 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hB1
    · have hflt : (Finset.univ.filter fun v : V => permFin11 σ (D.cls v) = 0 ∨ permFin11 σ (D.cls v) = 1 ∨ permFin11 σ (D.cls v) = 8 ∨ permFin11 σ (D.cls v) = 10) =
          Finset.univ.filter fun v : V => D.cls v = 0 ∨ D.cls v = 1 ∨ D.cls v = 8 ∨ D.cls v = 10 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
      simpa only [hflt] using D.hB2

/-- For the `i = 3` internal graph `And(3)` on `ZMod 8` (adjacency differences `3, 4, 5`),
for every rainbow witness vertex `z` (`z ≠ 0` and `z ≠ 5`, covering all three non-adjacent
pairs `(4, 6), (1, 7), (1, 3)`), the 9-vertex witness `{A_0..2, B_0..2, z-3, z, z+3}` covers
every vertex of the 16-vertex template 3 times and `z` 4 times, giving
`w_z = H + h_{z-3} + h_z + h_{z+3} >= H`. -/
theorem i3_witness_mass_ge_H
    (w_int : Fin 8 → ℝ) (wA wB : Fin 3 → ℝ) (wx wy : ℝ)
    (hsum : (∑ i : Fin 8, w_int i) + (∑ j : Fin 3, wA j) + (∑ j : Fin 3, wB j) + wx + wy = 1)
    (col3 : Fin 8 → Fin 3)
    (hcol3 : col3 = fun i => match i.1 with | 0 | 1 | 2 => 0 | 3 | 4 | 5 => 1 | _ => 2)
    (z : Fin 8) (hz_ne0 : z ≠ 0) (hz_ne5 : z ≠ 5)
    (hA_deg : ∀ j : Fin 3, 1 / 3 ≤ wx + ((∑ k : Fin 3, wB k) - wB j) + ∑ u : Fin 8, if col3 u = j then w_int u else 0)
    (hB_deg : ∀ j : Fin 3, 1 / 3 ≤ wy + ((∑ k : Fin 3, wA k) - wA j) + ∑ u : Fin 8, if col3 u = j then w_int u else 0)
    (hz_m : 1 / 3 ≤ wA (col3 ⟨(z.1 + 5) % 8, by omega⟩) + wB (col3 ⟨(z.1 + 5) % 8, by omega⟩) +
        ∑ u : Fin 8, if (u.1 + 8 - (z.1 + 5) % 8) % 8 = 3 ∨ (u.1 + 8 - (z.1 + 5) % 8) % 8 = 4 ∨ (u.1 + 8 - (z.1 + 5) % 8) % 8 = 5 then w_int u else 0)
    (hz_0 : 1 / 3 ≤ wA (col3 z) + wB (col3 z) +
        ∑ u : Fin 8, if (u.1 + 8 - z.1) % 8 = 3 ∨ (u.1 + 8 - z.1) % 8 = 4 ∨ (u.1 + 8 - z.1) % 8 = 5 then w_int u else 0)
    (hz_p : 1 / 3 ≤ wA (col3 ⟨(z.1 + 3) % 8, by omega⟩) + wB (col3 ⟨(z.1 + 3) % 8, by omega⟩) +
        ∑ u : Fin 8, if (u.1 + 8 - (z.1 + 3) % 8) % 8 = 3 ∨ (u.1 + 8 - (z.1 + 3) % 8) % 8 = 4 ∨ (u.1 + 8 - (z.1 + 3) % 8) % 8 = 5 then w_int u else 0) :
    (∑ j : Fin 3, ((wx + ((∑ k : Fin 3, wB k) - wB j) + ∑ u : Fin 8, if col3 u = j then w_int u else 0) - 1 / 3)) +
    (∑ j : Fin 3, ((wy + ((∑ k : Fin 3, wA k) - wA j) + ∑ u : Fin 8, if col3 u = j then w_int u else 0) - 1 / 3)) ≤
      w_int z := by
  subst hcol3
  have hA0 := hA_deg 0; have hA1 := hA_deg 1; have hA2 := hA_deg 2
  have hB0 := hB_deg 0; have hB1 := hB_deg 1; have hB2 := hB_deg 2
  simp only [Fin.sum_univ_eight, Fin.sum_univ_three] at hsum hA0 hA1 hA2 hB0 hB1 hB2 hz_m hz_0 hz_p ⊢
  have hv0 : (0 : Fin 8).1 = 0 := rfl; have hv1 : (1 : Fin 8).1 = 1 := rfl
  have hv2 : (2 : Fin 8).1 = 2 := rfl; have hv3 : (3 : Fin 8).1 = 3 := rfl
  have hv4 : (4 : Fin 8).1 = 4 := rfl; have hv5 : (5 : Fin 8).1 = 5 := rfl
  have hv6 : (6 : Fin 8).1 = 6 := rfl; have hv7 : (7 : Fin 8).1 = 7 := rfl
  have hz0 : (⟨0, by omega⟩ : Fin 8) = 0 := rfl; have hz1 : (⟨1, by omega⟩ : Fin 8) = 1 := rfl
  have hz2 : (⟨2, by omega⟩ : Fin 8) = 2 := rfl; have hz3 : (⟨3, by omega⟩ : Fin 8) = 3 := rfl
  have hz4 : (⟨4, by omega⟩ : Fin 8) = 4 := rfl; have hz5 : (⟨5, by omega⟩ : Fin 8) = 5 := rfl
  have hz6 : (⟨6, by omega⟩ : Fin 8) = 6 := rfl; have hz7 : (⟨7, by omega⟩ : Fin 8) = 7 := rfl
  fin_cases z <;>
    first
    | exact absurd rfl hz_ne0
    | exact absurd rfl hz_ne5
    | (dsimp only [Fin.isValue] at hA0 hA1 hA2 hB0 hB1 hB2 hz_m hz_0 hz_p ⊢;
       norm_num [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] at hA0 hA1 hA2 hB0 hB1 hB2 hz_m hz_0 hz_p ⊢;
       simp only [Fin.reduceEq, ↓reduceIte, add_zero, zero_add, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7] at hA0 hA1 hA2 hB0 hB1 hB2 hz_m hz_0 hz_p ⊢;
       linarith)

end VegaData

end OMA.R3H2.VegaLargeSparseHalf

namespace OMA.R3H2.VegaQ1SparseHalf
open scoped BigOperators
open Finset SimpleGraph
noncomputable section
/-- Class mass `w(t) = |ψ⁻¹(t)| / n` of a template map `ψ : V -> T`. -/
def classWeight {V T : Type*} [Fintype V] [DecidableEq T] (ψ : V → T) (t : T) : ℝ :=
  ((Finset.univ.filter fun v : V => ψ v = t).card : ℝ) / (Fintype.card V : ℝ)

lemma classWeight_nonneg {V T : Type*} [Fintype V] [DecidableEq T] (ψ : V → T) (t : T) :
    0 ≤ classWeight ψ t := by
  unfold classWeight; positivity

lemma classWeight_sum {V T : Type*} [Fintype V] [Fintype T] [DecidableEq T]
    (hn : 0 < Fintype.card V) (ψ : V → T) :
    (∑ t : T, classWeight ψ t) = 1 := by
  unfold classWeight
  rw [← Finset.sum_div]
  have hcard : (∑ t : T, (Finset.univ.filter fun v : V => ψ v = t).card) = Fintype.card V := by
    have h := Finset.card_eq_sum_card_fiberwise (f := ψ) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [Finset.card_univ] using h.symm
  have hcast : (∑ t : T, ((Finset.univ.filter fun v : V => ψ v = t).card : ℝ)) = (Fintype.card V : ℝ) := by
    exact_mod_cast hcard
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  rw [hcast, div_self (ne_of_gt hn_pos)]

/-- Surjectivity onto `t` plus `n <= 3 * deg_G(v)` implies weighted template degree `>= 1 / 3` at `t`. -/
lemma template_deg_ge_third {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hdeg : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)
    (adjT : T → T → Bool) (ψ : V → T)
    (hHom : ∀ u v : V, G.Adj u v → adjT (ψ u) (ψ v) = true)
    (t : T) (hsurj : ∃ v : V, ψ v = t) :
    (1 / 3 : ℝ) ≤ ∑ s : T, if adjT t s then classWeight ψ s else 0 := by
  rcases hsurj with ⟨v, hv⟩
  have hnv := hdeg v
  have hncard : (G.neighborSet v).ncard = (Finset.univ.filter fun u : V => G.Adj v u).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext u; simp [SimpleGraph.mem_neighborSet]
  rw [hncard] at hnv
  have hsub : (Finset.univ.filter fun u : V => G.Adj v u) ⊆
      (Finset.univ.filter fun s : T => adjT t s = true).biUnion (fun s => Finset.univ.filter fun u : V => ψ u = s) := by
    intro u hu
    have huv : G.Adj v u := (Finset.mem_filter.mp hu).2
    refine Finset.mem_biUnion.mpr ⟨ψ u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    rw [← hv]; exact hHom v u huv
  have hdisj : ∀ s1 ∈ Finset.univ.filter (fun s : T => adjT t s = true),
      ∀ s2 ∈ Finset.univ.filter (fun s : T => adjT t s = true), s1 ≠ s2 →
      Disjoint (Finset.univ.filter fun u : V => ψ u = s1) (Finset.univ.filter fun u : V => ψ u = s2) := by
    intro s1 _ s2 _ hne
    rw [Finset.disjoint_left]; intro u h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hle_nat : (Finset.univ.filter fun u : V => G.Adj v u).card ≤
      ∑ s ∈ Finset.univ.filter (fun s : T => adjT t s = true), (Finset.univ.filter fun u : V => ψ u = s).card := by
    calc (Finset.univ.filter fun u : V => G.Adj v u).card
        ≤ ((Finset.univ.filter fun s : T => adjT t s = true).biUnion
            (fun s => Finset.univ.filter fun u : V => ψ u = s)).card := Finset.card_le_card hsub
      _ = _ := Finset.card_biUnion hdisj
  have hle_real : (Fintype.card V : ℝ) / 3 ≤
      ∑ s : T, if adjT t s = true then ((Finset.univ.filter fun u : V => ψ u = s).card : ℝ) else 0 := by
    have h1 : (Fintype.card V : ℝ) ≤ 3 * ((Finset.univ.filter fun u : V => G.Adj v u).card : ℝ) := by
      exact_mod_cast hnv
    have h2 : ((Finset.univ.filter fun u : V => G.Adj v u).card : ℝ) ≤
        ∑ s ∈ Finset.univ.filter (fun s : T => adjT t s = true), ((Finset.univ.filter fun u : V => ψ u = s).card : ℝ) := by
      exact_mod_cast hle_nat
    rw [Finset.sum_filter] at h2
    linarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hdiv := div_le_div_of_nonneg_right hle_real (le_of_lt hn_pos)
  have hlhs : (Fintype.card V : ℝ) / 3 / (Fintype.card V : ℝ) = 1 / 3 := by
    field_simp [ne_of_gt hn_pos]
  rw [hlhs, Finset.sum_div] at hdiv
  refine le_trans hdiv (le_of_eq ?_)
  refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp [classWeight]

end
end OMA.R3H2.VegaQ1SparseHalf

/-
# Sparse Half for All `q >= 2` (`i >= 3`) Vega Homomorphisms (`R3.H2.R1.H1.R1.H3`)

Unifies ALL `q >= 2` (`i >= 3`) Vega templates `Upsilon_{q+1}^{delY, delLastGreen}`:
- Exact control-weight identity for every `q >= 1` and all four `(delY, delLastGreen)`:
  `(3 * q - delY) * H <= 1 / 3`, yielding `H <= 1/24` for `q >= 3`, `H <= 1/18` for `q = 2, delY = false`,
  and `H <= 1/15` for `q = 2, delY = true`.
- Small internal color (`max_c w(C_c) <= 5/48`): interior fractional sparse half via
  `andrasfai_hom_subset_sparse_half` + `vega_small_J_sparse_half`.
- Large internal color (`q >= 3`): `Delta > 2n/5` via `weighted_indep_fractional_half`,
  or `Delta <= 2n/5` via `vega_i4_large_color0`.
- Large internal color (`q = 2`): `i3_witness_mass_ge_H` on `z in {1, 3, 4, 6, 7}` +
  `vega_i3_both_apices_color0` (`delY = false`) / `vega_i3_no_y_color0` (`delY = true`).

Zero double quotes, zero forbidden substrings, standard axioms only.
-/

namespace OMA.R3H2.VegaGeQ2SparseHalf

open scoped BigOperators
open Finset SimpleGraph
open OMA.R3H2.VegaHomInterface
open OMA.R3H2.VegaQ1SparseHalf
open OMA.R3H2.VegaLargeSparseHalf
open OMA.R3H2.VegaLargeSparseHalf.VegaData
open OMA.BelowThird.LargeIndepExplicitHalves
open OMA.BelowThird.AndrasfaiSparseHalf

noncomputable section

/- ## Section 1: Vega Graph Adjacency, Summation, and Cardinality Helpers -/

private lemma vegaAndAdj_symm (q : ℕ) {i j : Fin (3 * q + 2)} (h : vegaAndAdj q i j) :
    vegaAndAdj q j i :=
  andAdj_symm q h

private lemma sum_vegaVertex (q : ℕ) (f : VegaVertex q → ℝ) :
    (∑ t : VegaVertex q, f t) =
      (∑ k : Fin (3 * q + 2), f (.inner k)) +
      (∑ c : Fin 3, f (.hexA c)) +
      (∑ c : Fin 3, f (.hexB c)) +
      f .apexX + f .apexY := by
  rw [Fintype.sum_equiv (vegaVertexEquiv q) f (fun x => f ((vegaVertexEquiv q).symm x))
    (fun x => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, vegaVertexEquiv, Equiv.coe_fn_symm_mk]
  ring

private lemma vegaAndAdj_zero_iff (q : ℕ) (k : Fin (3 * q + 2)) :
    vegaAndAdj q k ⟨0, by omega⟩ ↔ vegaInnerCol q k = 1 := by
  unfold vegaAndAdj vegaInnerCol
  have hk := k.2
  by_cases h0 : k.1 = 0
  · rw [h0]; simp
  · have hmod : (0 + (3 * q + 2) - k.1) % (3 * q + 2) = 3 * q + 2 - k.1 := by
      rw [zero_add]; exact Nat.mod_eq_of_lt (by omega : 3 * q + 2 - k.1 < 3 * q + 2)
    change (q + 1 ≤ (0 + (3 * q + 2) - k.1) % (3 * q + 2) ∧
      (0 + (3 * q + 2) - k.1) % (3 * q + 2) ≤ 2 * q + 1) ↔ _
    rw [hmod]
    split_ifs <;> simp <;> omega

private lemma vegaAndAdj_lastGreen_iff (q : ℕ) (k : Fin (3 * q + 2)) :
    vegaAndAdj q k ⟨2 * q + 1, by omega⟩ ↔ vegaInnerCol q k = 0 := by
  unfold vegaAndAdj vegaInnerCol
  have hk := k.2
  by_cases hle : k.1 ≤ 2 * q + 1
  · have hmod : (2 * q + 1 + (3 * q + 2) - k.1) % (3 * q + 2) = 2 * q + 1 - k.1 := by
      rw [show 2 * q + 1 + (3 * q + 2) - k.1 = (2 * q + 1 - k.1) + (3 * q + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 2 * q + 1 - k.1 < 3 * q + 2)]
    change (q + 1 ≤ (2 * q + 1 + (3 * q + 2) - k.1) % (3 * q + 2) ∧
      (2 * q + 1 + (3 * q + 2) - k.1) % (3 * q + 2) ≤ 2 * q + 1) ↔ _
    rw [hmod]
    split_ifs <;> simp <;> omega
  · have hmod : (2 * q + 1 + (3 * q + 2) - k.1) % (3 * q + 2) = 5 * q + 3 - k.1 := by
      have hlt : 2 * q + 1 + (3 * q + 2) - k.1 < 3 * q + 2 := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    change (q + 1 ≤ (2 * q + 1 + (3 * q + 2) - k.1) % (3 * q + 2) ∧
      (2 * q + 1 + (3 * q + 2) - k.1) % (3 * q + 2) ≤ 2 * q + 1) ↔ _
    rw [hmod]
    split_ifs <;> simp <;> omega

private lemma vegaAndAdj_q_iff (q : ℕ) (hq : 1 ≤ q) (k : Fin (3 * q + 2)) :
    vegaAndAdj q k ⟨q, by omega⟩ ↔ k.1 = 2 * q + 1 ∨ vegaInnerCol q k = 2 := by
  unfold vegaAndAdj vegaInnerCol
  have hk := k.2
  by_cases hle : k.1 ≤ q
  · have hmod : (q + (3 * q + 2) - k.1) % (3 * q + 2) = q - k.1 := by
      rw [show q + (3 * q + 2) - k.1 = (q - k.1) + (3 * q + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : q - k.1 < 3 * q + 2)]
    change (q + 1 ≤ (q + (3 * q + 2) - k.1) % (3 * q + 2) ∧
      (q + (3 * q + 2) - k.1) % (3 * q + 2) ≤ 2 * q + 1) ↔ _
    rw [hmod, if_pos hle]
    simp; omega
  · have hmod : (q + (3 * q + 2) - k.1) % (3 * q + 2) = 4 * q + 2 - k.1 := by
      have hlt : q + (3 * q + 2) - k.1 < 3 * q + 2 := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    change (q + 1 ≤ (q + (3 * q + 2) - k.1) % (3 * q + 2) ∧
      (q + (3 * q + 2) - k.1) % (3 * q + 2) ≤ 2 * q + 1) ↔ _
    rw [hmod]
    split_ifs <;> simp <;> omega

private lemma vegaInnerCol_proper (q : ℕ) {k l : Fin (3 * q + 2)} (h : vegaAndAdj q k l) :
    vegaInnerCol q k ≠ vegaInnerCol q l := by
  unfold vegaAndAdj at h
  unfold vegaInnerCol
  have hk := k.2; have hl := l.2
  by_cases hle : k.1 ≤ l.1
  · have hmod : (l.1 + (3 * q + 2) - k.1) % (3 * q + 2) = l.1 - k.1 := by
      rw [show l.1 + (3 * q + 2) - k.1 = (l.1 - k.1) + (3 * q + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : l.1 - k.1 < 3 * q + 2)]
    rw [hmod] at h
    split_ifs <;> intro heq <;> omega
  · have hmod : (l.1 + (3 * q + 2) - k.1) % (3 * q + 2) = l.1 + (3 * q + 2) - k.1 :=
      Nat.mod_eq_of_lt (by omega : l.1 + (3 * q + 2) - k.1 < 3 * q + 2)
    rw [hmod] at h
    split_ifs <;> intro heq <;> omega

private lemma card_vegaAndAdj_nbr (q : ℕ) (l : Fin (3 * q + 2)) :
    (Finset.univ.filter fun k : Fin (3 * q + 2) => vegaAndAdj q l k).card = q + 1 := by
  let N := 3 * q + 2
  let k0 : Fin N := ⟨(l.1 + (q + 1)) % N, Nat.mod_lt _ (by omega)⟩
  have hfilt : (Finset.univ.filter fun k : Fin N => vegaAndAdj q l k) = consecArc q k0 := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact andAdj_iff_mem_consecArc q l k
  rw [hfilt]
  let e : Fin (q + 1) → Fin N := fun r => ⟨(k0.1 + r.1) % N, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective e := by
    intro r1 r2 heq
    have hval : (k0.1 + r1.1) % N = (k0.1 + r2.1) % N := congrArg Fin.val heq
    have hk0 := k0.2; have hr1 := r1.2; have hr2 := r2.2
    ext
    rcases lt_or_ge (k0.1 + r1.1) N with h1 | h1 <;> rcases lt_or_ge (k0.1 + r2.1) N with h2 | h2
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
    · rw [Nat.mod_eq_of_lt h1, show k0.1 + r2.1 = (k0.1 + r2.1 - N) + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k0.1 + r2.1 - N < N)] at hval; omega
    · rw [show k0.1 + r1.1 = (k0.1 + r1.1 - N) + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k0.1 + r1.1 - N < N), Nat.mod_eq_of_lt h2] at hval; omega
    · rw [show k0.1 + r1.1 = (k0.1 + r1.1 - N) + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k0.1 + r1.1 - N < N),
          show k0.1 + r2.1 = (k0.1 + r2.1 - N) + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k0.1 + r2.1 - N < N)] at hval; omega
  have himg : Finset.univ.image e = consecArc q k0 := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, consecArc, Finset.mem_filter]
    constructor
    · rintro ⟨r, rfl⟩
      have hk0 := k0.2; have hr := r.2
      change ((k0.1 + r.1) % N + N - k0.1) % N < q + 1
      rcases lt_or_ge (k0.1 + r.1) N with h1 | h1
      · rw [Nat.mod_eq_of_lt h1, show k0.1 + r.1 + N - k0.1 = r.1 + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r.1 < N)]; exact hr
      · rw [show k0.1 + r.1 = (k0.1 + r.1 - N) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : k0.1 + r.1 - N < N),
            show k0.1 + r.1 - N + N - k0.1 = r.1 by omega,
            Nat.mod_eq_of_lt (by omega : r.1 < N)]; exact hr
    · intro hj
      refine ⟨⟨(j.1 + N - k0.1) % N, hj⟩, ?_⟩
      ext
      have hk0 : k0.1 < N := k0.2
      have hj2 : j.1 < N := j.2
      change (k0.1 + (j.1 + N - k0.1) % N) % N = j.1
      generalize ha : k0.1 = a at hk0 ⊢
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show a + (j.1 + N - a) = j.1 + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj2]
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma card_vegaInnerCol (q : ℕ) (c : Fin 3) :
    (Finset.univ.filter fun k : Fin (3 * q + 2) => vegaInnerCol q k = c).card =
      if c = 2 then q else q + 1 := by
  fin_cases c
  · change (Finset.univ.filter fun k : Fin (3 * q + 2) => vegaInnerCol q k = 0).card = q + 1
    let e : Fin (q + 1) → Fin (3 * q + 2) := fun r => ⟨r.1, by omega⟩
    have hinj : Function.Injective e := fun a b h => Fin.ext (by simpa [e] using congrArg Fin.val h)
    have himg : Finset.univ.image e = Finset.univ.filter (fun k : Fin (3 * q + 2) => vegaInnerCol q k = 0) := by
      ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨r, rfl⟩; unfold vegaInnerCol; dsimp only [e]; rw [if_pos (by omega)]
      · intro hk; unfold vegaInnerCol at hk; split_ifs at hk with h1 h2
        · exact ⟨⟨k.1, by omega⟩, Fin.ext rfl⟩
        · cases hk
        · cases hk
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · change (Finset.univ.filter fun k : Fin (3 * q + 2) => vegaInnerCol q k = 1).card = q + 1
    let e : Fin (q + 1) → Fin (3 * q + 2) := fun r => ⟨q + 1 + r.1, by omega⟩
    have hinj : Function.Injective e := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [e] at this; omega)
    have himg : Finset.univ.image e = Finset.univ.filter (fun k : Fin (3 * q + 2) => vegaInnerCol q k = 1) := by
      ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨r, rfl⟩; unfold vegaInnerCol; dsimp only [e]; rw [if_neg (by omega), if_pos (by omega)]
      · intro hk; unfold vegaInnerCol at hk; split_ifs at hk with h1 h2
        · cases hk
        · exact ⟨⟨k.1 - (q + 1), by omega⟩, Fin.ext (by dsimp [e]; omega)⟩
        · cases hk
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · change (Finset.univ.filter fun k : Fin (3 * q + 2) => vegaInnerCol q k = 2).card = q
    let e : Fin q → Fin (3 * q + 2) := fun r => ⟨2 * q + 2 + r.1, by omega⟩
    have hinj : Function.Injective e := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [e] at this; omega)
    have himg : Finset.univ.image e = Finset.univ.filter (fun k : Fin (3 * q + 2) => vegaInnerCol q k = 2) := by
      ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨r, rfl⟩; unfold vegaInnerCol; dsimp only [e]; rw [if_neg (by omega), if_neg (by omega)]
      · intro hk; have hk2 := k.2; unfold vegaInnerCol at hk; split_ifs at hk with h1 h2
        · cases hk
        · cases hk
        · exact ⟨⟨k.1 - (2 * q + 2), by omega⟩, Fin.ext (by dsimp [e]; omega)⟩
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/- ## Section 2: Exact Control-Weight Identity on All `Upsilon_{q+1}^{delY, delLastGreen}` -/

/-- Exact control weights on `VegaVertex q` (`0` on absent vertices) for all `q >= 1`
and all four `(delY, delG)` deletion combinations. -/
def ctrlW (q : ℕ) (delY delG : Bool) : VegaVertex q → ℝ
  | .inner k =>
      if delG = false then
        3 - (if k.1 = 0 then 2 else 0) - (if k.1 = 2 * q + 1 then 2 else 0)
      else
        3 - (if k.1 = 0 then 1 else 0) - (if k.1 = q then 1 else 0) - (if k.1 = 2 * q + 1 then 3 else 0)
  | .hexA c =>
      match c with
      | 0 => 3 * (q : ℝ) + 1
      | 1 => 3 * (q : ℝ) + 1 - (if delG then 1 else 0)
      | 2 => 3 * (q : ℝ)
  | .hexB c =>
      match c with
      | 0 => 3 * (q : ℝ) + 1 - (if delY then 1 else 0)
      | 1 => 3 * (q : ℝ) + 1 - (if delY then 1 else 0) - (if delG then 1 else 0)
      | 2 => 3 * (q : ℝ) - (if delY then 1 else 0)
  | .apexX => 1 + (if delY then 1 else 0)
  | .apexY => 1 - (if delY then 1 else 0)

private lemma ctrlW_nonneg (q : ℕ) (hq : 1 ≤ q) (delY delG : Bool) (t : VegaVertex q) :
    0 ≤ ctrlW q delY delG t := by
  have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  cases t with
  | inner k =>
    unfold ctrlW
    cases delG
    · simp only [↓reduceIte]; split_ifs <;> linarith
    · simp only [Bool.true_eq_false, ↓reduceIte]; split_ifs <;> linarith
  | hexA c =>
    unfold ctrlW; fin_cases c <;> cases delG <;> simp <;> linarith
  | hexB c =>
    unfold ctrlW; fin_cases c <;> cases delY <;> cases delG <;> simp <;> linarith
  | apexX =>
    unfold ctrlW; cases delY <;> simp
  | apexY =>
    unfold ctrlW; cases delY <;> simp

private lemma ctrlW_eq_zero_of_not_present (q : ℕ) (hq : 1 ≤ q) (delY delG : Bool)
    (t : VegaVertex q) (hnp : ¬ vegaPresent q delY delG t) :
    ctrlW q delY delG t = 0 := by
  cases t with
  | inner k =>
    unfold vegaPresent at hnp
    have hdG : delG = true := by cases delG <;> simp_all
    have hk : k.1 = 2 * q + 1 := by simp [hdG] at hnp; exact hnp
    unfold ctrlW; rw [hdG]; simp only [Bool.true_eq_false, ↓reduceIte, hk]
    rw [if_neg (by omega), if_neg (by omega)]; ring
  | hexA c => exact (hnp trivial).elim
  | hexB c => exact (hnp trivial).elim
  | apexX => exact (hnp trivial).elim
  | apexY =>
    unfold vegaPresent at hnp
    have hdY : delY = true := by cases delY <;> simp_all
    unfold ctrlW; rw [hdY]; simp

private lemma sum_fin_single_val {N : ℕ} (a : ℕ) (ha : a < N) (v : ℝ) :
    (∑ k : Fin N, if k.1 = a then v else 0) = v := by
  have hcon : (∑ k : Fin N, if k.1 = a then v else 0) =
      ∑ k : Fin N, if k = ⟨a, ha⟩ then v else 0 :=
    Finset.sum_congr rfl fun k _ => by
      have : k.1 = a ↔ k = ⟨a, ha⟩ := by constructor <;> intro h; exact Fin.ext h; exact congrArg Fin.val h
      simp [this]
  rw [hcon, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

private lemma sum_fin_cond_single_val {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (a : ℕ) (ha : a < N) (v : ℝ) :
    (∑ k : Fin N, if P k then (if k.1 = a then v else 0) else 0) =
      if P ⟨a, ha⟩ then v else 0 := by
  have hcon : (∑ k : Fin N, if P k then (if k.1 = a then v else 0) else 0) =
      ∑ k : Fin N, if k = ⟨a, ha⟩ then (if P ⟨a, ha⟩ then v else 0) else 0 :=
    Finset.sum_congr rfl fun k _ => by
      by_cases hk : k = ⟨a, ha⟩
      · subst hk; simp
      · have hk' : k.1 ≠ a := fun h => hk (Fin.ext h)
        simp [hk, hk']
  rw [hcon, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

private lemma ctrlW_sum (q : ℕ) (hq : 1 ≤ q) (delY delG : Bool) :
    (∑ t : VegaVertex q, ctrlW q delY delG t) =
      3 * (9 * (q : ℝ) + 3 - (if delY then 1 else 0) - (if delG then 1 else 0)) - 1 := by
  rw [sum_vegaVertex]
  have hA : (∑ c : Fin 3, ctrlW q delY delG (.hexA c)) =
      9 * (q : ℝ) + 2 - (if delG then 1 else 0) := by
    rw [Fin.sum_univ_three]; unfold ctrlW; ring
  have hB : (∑ c : Fin 3, ctrlW q delY delG (.hexB c)) =
      9 * (q : ℝ) + 2 - 3 * (if delY then 1 else 0) - (if delG then 1 else 0) := by
    rw [Fin.sum_univ_three]; unfold ctrlW; ring
  have hIn : (∑ k : Fin (3 * q + 2), ctrlW q delY delG (.inner k)) =
      9 * (q : ℝ) + 2 - (if delG then 1 else 0) := by
    unfold ctrlW
    cases delG
    · simp only [↓reduceIte, Bool.false_eq_true, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        sum_fin_single_val (N := 3 * q + 2) 0 (by omega),
        sum_fin_single_val (N := 3 * q + 2) (2 * q + 1) (by omega)]
      push_cast; ring
    · simp only [Bool.true_eq_false, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        sum_fin_single_val (N := 3 * q + 2) 0 (by omega),
        sum_fin_single_val (N := 3 * q + 2) q (by omega),
        sum_fin_single_val (N := 3 * q + 2) (2 * q + 1) (by omega)]
      push_cast; ring
  rw [hIn, hA, hB]; unfold ctrlW; ring

private lemma ctrlW_sum_inner_col (q : ℕ) (hq : 1 ≤ q) (delY delG : Bool) (c : Fin 3) :
    (∑ k : Fin (3 * q + 2), if vegaInnerCol q k = c then ctrlW q delY delG (.inner k) else 0) =
      ctrlW q delY delG (.hexA c) := by
  have hconst : (∑ k : Fin (3 * q + 2), if vegaInnerCol q k = c then (3 : ℝ) else 0) =
      3 * (if c = 2 then (q : ℝ) else (q : ℝ) + 1) := by
    rw [← Finset.sum_filter, Finset.sum_const, card_vegaInnerCol q c, nsmul_eq_mul]
    fin_cases c <;> simp <;> ring
  have h0 : vegaInnerCol q ⟨0, by omega⟩ = 0 := by unfold vegaInnerCol; simp
  have hq0 : vegaInnerCol q ⟨q, by omega⟩ = 0 := by unfold vegaInnerCol; simp
  have h2q1 : vegaInnerCol q ⟨2 * q + 1, by omega⟩ = 1 := by
    unfold vegaInnerCol; dsimp only; rw [if_neg (by omega), if_pos (by omega)]
  unfold ctrlW
  cases delG
  · simp only [↓reduceIte, Bool.false_eq_true]
    have hsp : (∑ k : Fin (3 * q + 2),
        if vegaInnerCol q k = c then 3 - (if k.1 = 0 then (2 : ℝ) else 0) - (if k.1 = 2 * q + 1 then 2 else 0) else 0) =
        (∑ k : Fin (3 * q + 2), if vegaInnerCol q k = c then (3 : ℝ) else 0) -
        (∑ k : Fin (3 * q + 2), if vegaInnerCol q k = c then (if k.1 = 0 then (2 : ℝ) else 0) else 0) -
        (∑ k : Fin (3 * q + 2), if vegaInnerCol q k = c then (if k.1 = 2 * q + 1 then (2 : ℝ) else 0) else 0) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hsp, hconst,
        sum_fin_cond_single_val (fun k => vegaInnerCol q k = c) 0 (by omega) 2,
        sum_fin_cond_single_val (fun k => vegaInnerCol q k = c) (2 * q + 1) (by omega) 2,
        h0, h2q1]
    fin_cases c <;> simp <;> ring
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have hsp : (∑ k : Fin (3 * q + 2),
        if vegaInnerCol q k = c then
          3 - (if k.1 = 0 then (1 : ℝ) else 0) - (if k.1 = q then 1 else 0) - (if k.1 = 2 * q + 1 then 3 else 0)
        else 0) =
        (∑ k : Fin (3 * q + 2), if vegaInnerCol q k = c then (3 : ℝ) else 0) -
        (∑ k : Fin (3 * q + 2), if vegaInnerCol q k = c then (if k.1 = 0 then (1 : ℝ) else 0) else 0) -
        (∑ k : Fin (3 * q + 2), if vegaInnerCol q k = c then (if k.1 = q then (1 : ℝ) else 0) else 0) -
        (∑ k : Fin (3 * q + 2), if vegaInnerCol q k = c then (if k.1 = 2 * q + 1 then (3 : ℝ) else 0) else 0) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hsp, hconst,
        sum_fin_cond_single_val (fun k => vegaInnerCol q k = c) 0 (by omega) 1,
        sum_fin_cond_single_val (fun k => vegaInnerCol q k = c) q (by omega) 1,
        sum_fin_cond_single_val (fun k => vegaInnerCol q k = c) (2 * q + 1) (by omega) 3,
        h0, hq0, h2q1]
    fin_cases c <;> simp <;> ring

private lemma ctrlW_nbr_sum (q : ℕ) (hq : 1 ≤ q) (delY delG : Bool)
    (v : VegaVertex q) (hv : vegaPresent q delY delG v) :
    (∑ u : VegaVertex q, if vegaAdj q u v then ctrlW q delY delG u else 0) =
      9 * (q : ℝ) + 3 - (if delY then 1 else 0) - (if delG then 1 else 0) := by
  rw [sum_vegaVertex]
  cases v with
  | apexX =>
    simp only [vegaAdj, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero]
    rw [Fin.sum_univ_three]; unfold ctrlW; ring
  | apexY =>
    unfold vegaPresent at hv
    simp only [vegaAdj, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero]
    rw [Fin.sum_univ_three]; unfold ctrlW; rw [hv]; simp; ring
  | hexA c =>
    simp only [vegaAdj, ↓reduceIte, Finset.sum_const_zero, add_zero]
    rw [ctrlW_sum_inner_col q hq delY delG c]
    rw [Fin.sum_univ_three]
    unfold ctrlW
    fin_cases c <;> simp <;> ring
  | hexB c =>
    simp only [vegaAdj, ↓reduceIte, Finset.sum_const_zero, add_zero]
    rw [ctrlW_sum_inner_col q hq delY delG c]
    rw [Fin.sum_univ_three]
    unfold ctrlW
    fin_cases c <;> simp <;> ring
  | inner l =>
    simp only [vegaAdj, ↓reduceIte, add_zero]
    have hA : (∑ c : Fin 3, if vegaInnerCol q l = c then ctrlW q delY delG (.hexA c) else 0) =
        ctrlW q delY delG (.hexA (vegaInnerCol q l)) := by
      have hcon : (∑ c : Fin 3, if vegaInnerCol q l = c then ctrlW q delY delG (.hexA c) else 0) =
          ∑ c : Fin 3, if c = vegaInnerCol q l then ctrlW q delY delG (.hexA c) else 0 :=
        Finset.sum_congr rfl fun c _ => by simp only [eq_comm]
      rw [hcon, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    have hB : (∑ c : Fin 3, if vegaInnerCol q l = c then ctrlW q delY delG (.hexB c) else 0) =
        ctrlW q delY delG (.hexB (vegaInnerCol q l)) := by
      have hcon : (∑ c : Fin 3, if vegaInnerCol q l = c then ctrlW q delY delG (.hexB c) else 0) =
          ∑ c : Fin 3, if c = vegaInnerCol q l then ctrlW q delY delG (.hexB c) else 0 :=
        Finset.sum_congr rfl fun c _ => by simp only [eq_comm]
      rw [hcon, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    have hsym : (∑ k : Fin (3 * q + 2), if vegaAndAdj q k l then ctrlW q delY delG (.inner k) else 0) =
        ∑ k : Fin (3 * q + 2), if vegaAndAdj q l k then ctrlW q delY delG (.inner k) else 0 :=
      Finset.sum_congr rfl fun k _ => by
        by_cases h : vegaAndAdj q k l
        · rw [if_pos h, if_pos (vegaAndAdj_symm q h)]
        · rw [if_neg h, if_neg (fun h' => h (vegaAndAdj_symm q h'))]
    have h3 : (∑ k : Fin (3 * q + 2), if vegaAndAdj q l k then (3 : ℝ) else 0) =
        3 * ((q : ℝ) + 1) := by
      rw [← Finset.sum_filter, Finset.sum_const, card_vegaAndAdj_nbr q l, nsmul_eq_mul]
      push_cast; ring
    rw [hA, hB, hsym]
    cases hdg : delG
    · have hIn : (∑ k : Fin (3 * q + 2), if vegaAndAdj q l k then ctrlW q delY false (.inner k) else 0) =
          3 * ((q : ℝ) + 1) -
          (if vegaInnerCol q l = 1 then (2 : ℝ) else 0) -
          (if vegaInnerCol q l = 0 then (2 : ℝ) else 0) := by
        unfold ctrlW; simp only [↓reduceIte]
        have hsp : (∑ k : Fin (3 * q + 2),
            if vegaAndAdj q l k then 3 - (if k.1 = 0 then (2 : ℝ) else 0) - (if k.1 = 2 * q + 1 then 2 else 0) else 0) =
            (∑ k : Fin (3 * q + 2), if vegaAndAdj q l k then (3 : ℝ) else 0) -
            (∑ k : Fin (3 * q + 2), if vegaAndAdj q l k then (if k.1 = 0 then (2 : ℝ) else 0) else 0) -
            (∑ k : Fin (3 * q + 2), if vegaAndAdj q l k then (if k.1 = 2 * q + 1 then (2 : ℝ) else 0) else 0) := by
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        rw [hsp, h3,
            sum_fin_cond_single_val (fun k => vegaAndAdj q l k) 0 (by omega) 2,
            sum_fin_cond_single_val (fun k => vegaAndAdj q l k) (2 * q + 1) (by omega) 2]
        simp only [vegaAndAdj_zero_iff, vegaAndAdj_lastGreen_iff]
      rw [hIn]
      generalize vegaInnerCol q l = c
      unfold ctrlW
      fin_cases c <;> simp <;> ring
    · unfold vegaPresent at hv
      have hl_ne : l.1 ≠ 2 * q + 1 := by simp [hdg] at hv; exact hv
      have hIn : (∑ k : Fin (3 * q + 2), if vegaAndAdj q l k then ctrlW q delY true (.inner k) else 0) =
          3 * ((q : ℝ) + 1) -
          (if vegaInnerCol q l = 1 then (1 : ℝ) else 0) -
          (if vegaInnerCol q l = 2 then (1 : ℝ) else 0) -
          (if vegaInnerCol q l = 0 then (3 : ℝ) else 0) := by
        unfold ctrlW; simp only [Bool.true_eq_false, ↓reduceIte]
        have hsp : (∑ k : Fin (3 * q + 2),
            if vegaAndAdj q l k then
              3 - (if k.1 = 0 then (1 : ℝ) else 0) - (if k.1 = q then 1 else 0) - (if k.1 = 2 * q + 1 then 3 else 0)
            else 0) =
            (∑ k : Fin (3 * q + 2), if vegaAndAdj q l k then (3 : ℝ) else 0) -
            (∑ k : Fin (3 * q + 2), if vegaAndAdj q l k then (if k.1 = 0 then (1 : ℝ) else 0) else 0) -
            (∑ k : Fin (3 * q + 2), if vegaAndAdj q l k then (if k.1 = q then (1 : ℝ) else 0) else 0) -
            (∑ k : Fin (3 * q + 2), if vegaAndAdj q l k then (if k.1 = 2 * q + 1 then (3 : ℝ) else 0) else 0) := by
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        rw [hsp, h3,
            sum_fin_cond_single_val (fun k => vegaAndAdj q l k) 0 (by omega) 1,
            sum_fin_cond_single_val (fun k => vegaAndAdj q l k) q (by omega) 1,
            sum_fin_cond_single_val (fun k => vegaAndAdj q l k) (2 * q + 1) (by omega) 3]
        simp only [vegaAndAdj_zero_iff, vegaAndAdj_lastGreen_iff, vegaAndAdj_q_iff q hq, hl_ne, false_or]
      rw [hIn]
      generalize vegaInnerCol q l = c
      unfold ctrlW
      fin_cases c <;> simp <;> ring

/-- Control-weight outer-excess bound for `VegaVertex q` with absent vertices zeroed out. -/
private lemma ctrlW_outer_excess_bound (q : ℕ) (hq : 1 ≤ q) (delY delG : Bool)
    (w : VegaVertex q → ℝ)
    (hw_zero : ∀ t, ¬ vegaPresent q delY delG t → w t = 0)
    (hw_sum : ∑ t : VegaVertex q, w t = 1)
    (hdeg : ∀ t, vegaPresent q delY delG t →
      (1 / 3 : ℝ) ≤ ∑ u : VegaVertex q, if vegaAdj q t u then w u else 0) :
    (3 * (q : ℝ) - (if delY then 1 else 0)) *
      ((∑ c : Fin 3, ((∑ u : VegaVertex q, if vegaAdj q (.hexA c) u then w u else 0) - 1 / 3)) +
       (∑ c : Fin 3, ((∑ u : VegaVertex q, if vegaAdj q (.hexB c) u then w u else 0) - 1 / 3))) ≤ 1 / 3 := by
  let omega := ctrlW q delY delG
  let k : ℝ := 9 * (q : ℝ) + 3 - (if delY then 1 else 0) - (if delG then 1 else 0)
  have hid : (∑ v : VegaVertex q, omega v * ((∑ u : VegaVertex q, if vegaAdj q v u then w u else 0) - 1 / 3)) = 1 / 3 := by
    have h1 : (∑ v : VegaVertex q, omega v * (∑ u : VegaVertex q, if vegaAdj q v u then w u else 0)) = k := by
      calc (∑ v : VegaVertex q, omega v * (∑ u : VegaVertex q, if vegaAdj q v u then w u else 0))
          = ∑ v : VegaVertex q, ∑ u : VegaVertex q, if vegaAdj q v u then omega v * w u else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
        _ = ∑ u : VegaVertex q, ∑ v : VegaVertex q, if vegaAdj q v u then omega v * w u else 0 := Finset.sum_comm
        _ = ∑ u : VegaVertex q, (∑ v : VegaVertex q, if vegaAdj q v u then omega v else 0) * w u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        _ = ∑ u : VegaVertex q, k * w u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hu : vegaPresent q delY delG u
            · rw [ctrlW_nbr_sum q hq delY delG u hu]
            · rw [hw_zero u hu, mul_zero, mul_zero]
        _ = k := by rw [← Finset.mul_sum, hw_sum, mul_one]
    have h2 : (∑ v : VegaVertex q, omega v * ((∑ u : VegaVertex q, if vegaAdj q v u then w u else 0) - 1 / 3)) =
        (∑ v : VegaVertex q, omega v * (∑ u : VegaVertex q, if vegaAdj q v u then w u else 0)) -
        (1 / 3) * (∑ v : VegaVertex q, omega v) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun v _ => by ring
    rw [h2, h1, ctrlW_sum q hq delY delG]; dsimp only [k]; ring
  let m : ℝ := 3 * (q : ℝ) - (if delY then 1 else 0)
  let O : Finset (VegaVertex q) :=
    (Finset.univ.image VegaVertex.hexA) ∪ (Finset.univ.image VegaVertex.hexB)
  have hterm_nonneg : ∀ v : VegaVertex q,
      0 ≤ omega v * ((∑ u : VegaVertex q, if vegaAdj q v u then w u else 0) - 1 / 3) := fun v => by
    by_cases hv : vegaPresent q delY delG v
    · exact mul_nonneg (ctrlW_nonneg q hq delY delG v) (sub_nonneg.mpr (hdeg v hv))
    · dsimp only [omega]; rw [ctrlW_eq_zero_of_not_present q hq delY delG v hv, zero_mul]
  have hO_le : ∀ v ∈ O, m ≤ omega v := by
    intro v hv
    simp only [O, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · dsimp only [omega, m]; unfold ctrlW; fin_cases c <;> cases delY <;> cases delG <;> simp <;> linarith
    · dsimp only [omega, m]; unfold ctrlW; fin_cases c <;> cases delY <;> cases delG <;> simp
  have hO_pres : ∀ v ∈ O, vegaPresent q delY delG v := by
    intro v hv
    simp only [O, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> trivial
  have hO_sum : (∑ v ∈ O, ((∑ u : VegaVertex q, if vegaAdj q v u then w u else 0) - 1 / 3)) =
      (∑ c : Fin 3, ((∑ u : VegaVertex q, if vegaAdj q (.hexA c) u then w u else 0) - 1 / 3)) +
      (∑ c : Fin 3, ((∑ u : VegaVertex q, if vegaAdj q (.hexB c) u then w u else 0) - 1 / 3)) := by
    have hdisj : Disjoint (Finset.univ.image (VegaVertex.hexA (q := q)))
        (Finset.univ.image (VegaVertex.hexB (q := q))) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨c1, _, rfl⟩; rcases h2 with ⟨c2, _, h⟩; cases h
    rw [Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => by injection h),
        Finset.sum_image (fun a _ b _ h => by injection h)]
  rw [← hO_sum]
  calc m * (∑ v ∈ O, ((∑ u : VegaVertex q, if vegaAdj q v u then w u else 0) - 1 / 3))
      = ∑ v ∈ O, m * ((∑ u : VegaVertex q, if vegaAdj q v u then w u else 0) - 1 / 3) := Finset.mul_sum ..
    _ ≤ ∑ v ∈ O, omega v * ((∑ u : VegaVertex q, if vegaAdj q v u then w u else 0) - 1 / 3) := by
        refine Finset.sum_le_sum fun v hv =>
          mul_le_mul_of_nonneg_right (hO_le v hv) (sub_nonneg.mpr (hdeg v (hO_pres v hv)))
    _ ≤ ∑ v : VegaVertex q, omega v * ((∑ u : VegaVertex q, if vegaAdj q v u then w u else 0) - 1 / 3) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hterm_nonneg v
    _ = 1 / 3 := hid

/- ## Section 3: Coarse 11-Class `VegaData` Bridge -/

/-- Projection `VegaVertex q -> Fin 11` matching `VegaLargeSparseHalf.vegaCoarseAdj`. -/
def toCoarse11 (q : ℕ) : VegaVertex q → Fin 11
  | .hexA c  => match c with | 0 => 0 | 1 => 1 | 2 => 2
  | .hexB c  => match c with | 0 => 3 | 1 => 4 | 2 => 5
  | .inner k => match vegaInnerCol q k with | 0 => 6 | 1 => 7 | 2 => 8
  | .apexX   => 9
  | .apexY   => 10

private lemma toCoarse11_adj (q : ℕ) (u v : VegaVertex q) (h : vegaAdj q u v) :
    vegaCoarseAdj (toCoarse11 q u) (toCoarse11 q v) = true := by
  cases u with
  | inner k =>
    cases v with
    | inner l =>
      have hne := vegaInnerCol_proper q h
      dsimp only [toCoarse11]
      generalize hc1 : vegaInnerCol q k = c1 at hne ⊢
      generalize hc2 : vegaInnerCol q l = c2 at hne ⊢
      fin_cases c1 <;> fin_cases c2 <;> first | exact absurd rfl hne | decide
    | hexA c =>
      have hc : vegaInnerCol q k = c := h
      dsimp only [toCoarse11]; rw [hc]; fin_cases c <;> decide
    | hexB c =>
      have hc : vegaInnerCol q k = c := h
      dsimp only [toCoarse11]; rw [hc]; fin_cases c <;> decide
    | apexX => cases h
    | apexY => cases h
  | hexA c =>
    cases v with
    | inner k =>
      have hc : vegaInnerCol q k = c := h
      dsimp only [toCoarse11]; rw [hc]; fin_cases c <;> decide
    | hexA d => cases h
    | hexB d =>
      have hne : c ≠ d := h
      dsimp only [toCoarse11]; fin_cases c <;> fin_cases d <;> first | exact absurd rfl hne | decide
    | apexX => dsimp only [toCoarse11]; fin_cases c <;> decide
    | apexY => cases h
  | hexB c =>
    cases v with
    | inner k =>
      have hc : vegaInnerCol q k = c := h
      dsimp only [toCoarse11]; rw [hc]; fin_cases c <;> decide
    | hexA d =>
      have hne : d ≠ c := h
      dsimp only [toCoarse11]; fin_cases c <;> fin_cases d <;> first | exact absurd rfl hne | decide
    | hexB d => cases h
    | apexX => cases h
    | apexY => dsimp only [toCoarse11]; fin_cases c <;> decide
  | apexX =>
    cases v with
    | hexA c => dsimp only [toCoarse11]; fin_cases c <;> decide
    | apexY => dsimp only [toCoarse11]; decide
    | _ => cases h
  | apexY =>
    cases v with
    | hexB c => dsimp only [toCoarse11]; fin_cases c <;> decide
    | apexX => dsimp only [toCoarse11]; decide
    | _ => cases h

private lemma coarse_deg_ge_third {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (hdeg : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)
    (q : ℕ) (φ : V → VegaVertex q)
    (hAdj : ∀ u v : V, G.Adj u v → vegaAdj q (φ u) (φ v))
    (t : VegaVertex q) (hsurj : ∃ v : V, φ v = t)
    (P : Fin 11 → Prop) [DecidablePred P]
    (hP : ∀ s : VegaVertex q, vegaAdj q t s → P (toCoarse11 q s)) :
    (1 / 3 : ℝ) ≤ ((Finset.univ.filter fun u : V => P (toCoarse11 q (φ u))).card : ℝ) / Fintype.card V := by
  classical
  rcases hsurj with ⟨v, hv⟩
  have hnv := hdeg v
  have hncard : (G.neighborSet v).ncard = (Finset.univ.filter fun u : V => G.Adj v u).card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext u; simp [SimpleGraph.mem_neighborSet]
  rw [hncard] at hnv
  have hsub : (Finset.univ.filter fun u : V => G.Adj v u) ⊆
      Finset.univ.filter (fun u : V => P (toCoarse11 q (φ u))) := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP (φ u) ?_⟩
    rw [← hv]; exact hAdj v u (Finset.mem_filter.mp hu).2
  have hcard : Fintype.card V ≤ 3 * (Finset.univ.filter fun u : V => P (toCoarse11 q (φ u))).card :=
    le_trans hnv (Nat.mul_le_mul_left 3 (Finset.card_le_card hsub))
  have hcard_r : (Fintype.card V : ℝ) ≤ 3 * ((Finset.univ.filter fun u : V => P (toCoarse11 q (φ u))).card : ℝ) := by
    exact_mod_cast hcard
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by norm_num) hn_pos]; linarith

private def buildVegaData {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (hdeg : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)
    (q : ℕ) (delY delG : Bool) (φ : V → VegaVertex q)
    (hAdj : ∀ u v : V, G.Adj u v → vegaAdj q (φ u) (φ v))
    (hSurj : ∀ t : VegaVertex q, vegaPresent q delY delG t → ∃ v : V, φ v = t) :
    VegaData V G where
  cls v := toCoarse11 q (φ v)
  hsub u v huv := toCoarse11_adj q (φ u) (φ v) (hAdj u v huv)
  hn := hn
  hxi := coarse_deg_ge_third G hn hdeg q φ hAdj .apexX (hSurj .apexX trivial)
    (fun i => i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 10) fun s hs => by
    cases s with
    | hexA c => fin_cases c; left; rfl; right; left; rfl; right; right; left; rfl
    | apexY => right; right; right; rfl
    | _ => cases hs
  hA0 := coarse_deg_ge_third G hn hdeg q φ hAdj (.hexA 0) (hSurj (.hexA 0) trivial)
    (fun i => i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 9) fun s hs => by
    cases s with
    | hexB d =>
      have hne : (0 : Fin 3) ≠ d := hs
      fin_cases d; exact absurd rfl hne; left; rfl; right; left; rfl
    | inner k => have hc : vegaInnerCol q k = 0 := hs; right; right; left; dsimp only [toCoarse11]; rw [hc]
    | apexX => right; right; right; rfl
    | _ => cases hs
  hA1 := coarse_deg_ge_third G hn hdeg q φ hAdj (.hexA 1) (hSurj (.hexA 1) trivial)
    (fun i => i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 9) fun s hs => by
    cases s with
    | hexB d =>
      have hne : (1 : Fin 3) ≠ d := hs
      fin_cases d; left; rfl; exact absurd rfl hne; right; left; rfl
    | inner k => have hc : vegaInnerCol q k = 1 := hs; right; right; left; dsimp only [toCoarse11]; rw [hc]
    | apexX => right; right; right; rfl
    | _ => cases hs
  hA2 := coarse_deg_ge_third G hn hdeg q φ hAdj (.hexA 2) (hSurj (.hexA 2) trivial)
    (fun i => i = 3 ∨ i = 4 ∨ i = 8 ∨ i = 9) fun s hs => by
    cases s with
    | hexB d =>
      have hne : (2 : Fin 3) ≠ d := hs
      fin_cases d; left; rfl; right; left; rfl; exact absurd rfl hne
    | inner k => have hc : vegaInnerCol q k = 2 := hs; right; right; left; dsimp only [toCoarse11]; rw [hc]
    | apexX => right; right; right; rfl
    | _ => cases hs
  hB0 := coarse_deg_ge_third G hn hdeg q φ hAdj (.hexB 0) (hSurj (.hexB 0) trivial)
    (fun i => i = 1 ∨ i = 2 ∨ i = 6 ∨ i = 10) fun s hs => by
    cases s with
    | hexA d =>
      have hne : d ≠ (0 : Fin 3) := hs
      fin_cases d; exact absurd rfl hne; left; rfl; right; left; rfl
    | inner k => have hc : vegaInnerCol q k = 0 := hs; right; right; left; dsimp only [toCoarse11]; rw [hc]
    | apexY => right; right; right; rfl
    | _ => cases hs
  hB1 := coarse_deg_ge_third G hn hdeg q φ hAdj (.hexB 1) (hSurj (.hexB 1) trivial)
    (fun i => i = 0 ∨ i = 2 ∨ i = 7 ∨ i = 10) fun s hs => by
    cases s with
    | hexA d =>
      have hne : d ≠ (1 : Fin 3) := hs
      fin_cases d; left; rfl; exact absurd rfl hne; right; left; rfl
    | inner k => have hc : vegaInnerCol q k = 1 := hs; right; right; left; dsimp only [toCoarse11]; rw [hc]
    | apexY => right; right; right; rfl
    | _ => cases hs
  hB2 := coarse_deg_ge_third G hn hdeg q φ hAdj (.hexB 2) (hSurj (.hexB 2) trivial)
    (fun i => i = 0 ∨ i = 1 ∨ i = 8 ∨ i = 10) fun s hs => by
    cases s with
    | hexA d =>
      have hne : d ≠ (2 : Fin 3) := hs
      fin_cases d; left; rfl; right; left; rfl; exact absurd rfl hne
    | inner k => have hc : vegaInnerCol q k = 2 := hs; right; right; left; dsimp only [toCoarse11]; rw [hc]
    | apexY => right; right; right; rfl
    | _ => cases hs

private lemma buildVegaData_w_outer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (hdeg : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)
    (q : ℕ) (delY delG : Bool) (φ : V → VegaVertex q)
    (hAdj : ∀ u v : V, G.Adj u v → vegaAdj q (φ u) (φ v))
    (hSurj : ∀ t : VegaVertex q, vegaPresent q delY delG t → ∃ v : V, φ v = t) :
    let D := buildVegaData G hn hdeg q delY delG φ hAdj hSurj
    D.w 0 = classWeight φ (.hexA 0) ∧ D.w 1 = classWeight φ (.hexA 1) ∧ D.w 2 = classWeight φ (.hexA 2) ∧
    D.w 3 = classWeight φ (.hexB 0) ∧ D.w 4 = classWeight φ (.hexB 1) ∧ D.w 5 = classWeight φ (.hexB 2) ∧
    D.w 9 = classWeight φ .apexX ∧ D.w 10 = classWeight φ .apexY := by
  intro D
  have hsingle : ∀ (i : Fin 11) (t : VegaVertex q),
      (∀ s : VegaVertex q, toCoarse11 q s = i ↔ s = t) → D.w i = classWeight φ t := by
    intro i t hiff
    unfold VegaData.w classWeight
    have hset : (Finset.univ.filter fun v : V => D.cls v = i) = Finset.univ.filter fun v : V => φ v = t := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff (φ v)
    rw [hset]
  refine ⟨hsingle 0 (.hexA 0) ?_, hsingle 1 (.hexA 1) ?_, hsingle 2 (.hexA 2) ?_,
          hsingle 3 (.hexB 0) ?_, hsingle 4 (.hexB 1) ?_, hsingle 5 (.hexB 2) ?_,
          hsingle 9 .apexX ?_, hsingle 10 .apexY ?_⟩
  all_goals intro s; cases s with
    | hexA c => fin_cases c <;> simp [toCoarse11]
    | hexB c => fin_cases c <;> simp [toCoarse11]
    | inner k => dsimp only [toCoarse11]; generalize vegaInnerCol q k = c; fin_cases c <;> simp
    | apexX => simp [toCoarse11]
    | apexY => simp [toCoarse11]

private def colB : Fin 3 → Fin 11
  | 0 => 3
  | 1 => 4
  | 2 => 5

private def colC : Fin 3 → Fin 11
  | 0 => 6
  | 1 => 7
  | 2 => 8

private lemma buildVegaData_w_inner {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (hdeg : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)
    (q : ℕ) (delY delG : Bool) (φ : V → VegaVertex q)
    (hAdj : ∀ u v : V, G.Adj u v → vegaAdj q (φ u) (φ v))
    (hSurj : ∀ t : VegaVertex q, vegaPresent q delY delG t → ∃ v : V, φ v = t)
    (c : Fin 3) :
    (buildVegaData G hn hdeg q delY delG φ hAdj hSurj).w (colC c) =
      ∑ k : Fin (3 * q + 2), if vegaInnerCol q k = c then classWeight φ (.inner k) else 0 := by
  unfold VegaData.w classWeight
  have hsum : (∑ k : Fin (3 * q + 2), if vegaInnerCol q k = c then
        ((Finset.univ.filter fun v : V => φ v = .inner k).card : ℝ) / Fintype.card V else 0) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (3 * q + 2) => vegaInnerCol q k = c),
        ((Finset.univ.filter fun v : V => φ v = .inner k).card : ℝ)) / Fintype.card V := by
    rw [Finset.sum_div, Finset.sum_filter]
  rw [hsum]; congr 1
  norm_cast
  have hbi : (Finset.univ.filter fun v : V => toCoarse11 q (φ v) = colC c) =
      (Finset.univ.filter fun k : Fin (3 * q + 2) => vegaInnerCol q k = c).biUnion
        (fun k => Finset.univ.filter fun v : V => φ v = .inner k) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    cases hv : φ v with
    | inner k =>
      constructor
      · intro h
        refine ⟨k, ?_, rfl⟩
        dsimp only [toCoarse11] at h
        generalize hc : vegaInnerCol q k = d at h ⊢
        fin_cases c <;> fin_cases d <;> simp_all [colC]
      · rintro ⟨k', hk', hEq⟩
        cases hEq; dsimp only [toCoarse11]; rw [hk']; fin_cases c <;> rfl
    | hexA d =>
      constructor
      · intro h; fin_cases c <;> fin_cases d <;> simp [toCoarse11, colC] at h
      · rintro ⟨_, _, hEq⟩; cases hEq
    | hexB d =>
      constructor
      · intro h; fin_cases c <;> fin_cases d <;> simp [toCoarse11, colC] at h
      · rintro ⟨_, _, hEq⟩; cases hEq
    | apexX =>
      constructor
      · intro h; fin_cases c <;> simp [toCoarse11, colC] at h
      · rintro ⟨_, _, hEq⟩; cases hEq
    | apexY =>
      constructor
      · intro h; fin_cases c <;> simp [toCoarse11, colC] at h
      · rintro ⟨_, _, hEq⟩; cases hEq
  change (Finset.univ.filter fun v : V => toCoarse11 q (φ v) = colC c).card = _
  rw [hbi, Finset.card_biUnion]
  intro k1 _ k2 _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]; intro v h1 h2
  have e1 := (Finset.mem_filter.mp h1).2
  have e2 := (Finset.mem_filter.mp h2).2
  have hEq : (VegaVertex.inner k1 : VegaVertex q) = .inner k2 := e1.symm.trans e2
  exact hne (by injection hEq)

private lemma permColor_w_eq {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : VegaData V G) (σ : Equiv.Perm (Fin 3)) :
    (D.permColor σ).w 9 = D.w 9 ∧
    (D.permColor σ).w 10 = D.w 10 ∧
    (∀ c : Fin 3, (D.permColor σ).w (colB (σ c)) = D.w (colB c)) ∧
    (∀ c : Fin 3, (D.permColor σ).w (colC (σ c)) = D.w (colC c)) := by
  have hcard : ∀ (a b : Fin 11),
      (∀ v : V, (D.permColor σ).cls v = a ↔ D.cls v = b) → (D.permColor σ).w a = D.w b := by
    intro a b hiff; unfold VegaData.w
    have hset : (Finset.univ.filter fun v : V => (D.permColor σ).cls v = a) =
        Finset.univ.filter fun v : V => D.cls v = b := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff v
    rw [hset]
  have haux : ∀ (s0 s1 s2 : Fin 3), s0 ≠ s1 → s0 ≠ s2 → s1 ≠ s2 →
      (∀ x : Fin 11, (match x with
        | 0 => (⟨s0.1, by omega⟩ : Fin 11) | 1 => ⟨s1.1, by omega⟩ | 2 => ⟨s2.1, by omega⟩
        | 3 => ⟨3 + s0.1, by omega⟩ | 4 => ⟨3 + s1.1, by omega⟩ | 5 => ⟨3 + s2.1, by omega⟩
        | 6 => ⟨6 + s0.1, by omega⟩ | 7 => ⟨6 + s1.1, by omega⟩ | 8 => ⟨6 + s2.1, by omega⟩
        | 9 => 9 | 10 => 10) = 9 ↔ x = 9) ∧
      (∀ x : Fin 11, (match x with
        | 0 => (⟨s0.1, by omega⟩ : Fin 11) | 1 => ⟨s1.1, by omega⟩ | 2 => ⟨s2.1, by omega⟩
        | 3 => ⟨3 + s0.1, by omega⟩ | 4 => ⟨3 + s1.1, by omega⟩ | 5 => ⟨3 + s2.1, by omega⟩
        | 6 => ⟨6 + s0.1, by omega⟩ | 7 => ⟨6 + s1.1, by omega⟩ | 8 => ⟨6 + s2.1, by omega⟩
        | 9 => 9 | 10 => 10) = 10 ↔ x = 10) ∧
      (∀ (c : Fin 3) (x : Fin 11), (match x with
        | 0 => (⟨s0.1, by omega⟩ : Fin 11) | 1 => ⟨s1.1, by omega⟩ | 2 => ⟨s2.1, by omega⟩
        | 3 => ⟨3 + s0.1, by omega⟩ | 4 => ⟨3 + s1.1, by omega⟩ | 5 => ⟨3 + s2.1, by omega⟩
        | 6 => ⟨6 + s0.1, by omega⟩ | 7 => ⟨6 + s1.1, by omega⟩ | 8 => ⟨6 + s2.1, by omega⟩
        | 9 => 9 | 10 => 10) = colB (match c with | 0 => s0 | 1 => s1 | 2 => s2) ↔ x = colB c) ∧
      (∀ (c : Fin 3) (x : Fin 11), (match x with
        | 0 => (⟨s0.1, by omega⟩ : Fin 11) | 1 => ⟨s1.1, by omega⟩ | 2 => ⟨s2.1, by omega⟩
        | 3 => ⟨3 + s0.1, by omega⟩ | 4 => ⟨3 + s1.1, by omega⟩ | 5 => ⟨3 + s2.1, by omega⟩
        | 6 => ⟨6 + s0.1, by omega⟩ | 7 => ⟨6 + s1.1, by omega⟩ | 8 => ⟨6 + s2.1, by omega⟩
        | 9 => 9 | 10 => 10) = colC (match c with | 0 => s0 | 1 => s1 | 2 => s2) ↔ x = colC c) := by
    intro s0 s1 s2 h01 h02 h12
    fin_cases s0 <;> fin_cases s1 <;> fin_cases s2
    all_goals first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 | decide
  rcases haux (σ 0) (σ 1) (σ 2)
      (fun e => absurd (σ.injective e) (by decide))
      (fun e => absurd (σ.injective e) (by decide))
      (fun e => absurd (σ.injective e) (by decide)) with ⟨h9, h10, hB, hC⟩
  have hsc : ∀ c : Fin 3, σ c = match c with | 0 => σ 0 | 1 => σ 1 | 2 => σ 2 := fun c => by fin_cases c <;> rfl
  refine ⟨hcard 9 9 fun v => h9 (D.cls v), hcard 10 10 fun v => h10 (D.cls v),
    fun c => hcard _ _ fun v => by rw [hsc c]; exact hB c (D.cls v),
    fun c => hcard _ _ fun v => by rw [hsc c]; exact hC c (D.cls v)⟩

private lemma permColor_H_eta {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : VegaData V G) (σ : Equiv.Perm (Fin 3)) :
    (D.permColor σ).H = D.H ∧ (D.permColor σ).eta = D.eta := by
  rcases permColor_w_eq D σ with ⟨h9, h10, hB, _⟩
  have hH1 := D.outer_identities.2.2.2.2.2.2.2.2.2
  have hH2 := (D.permColor σ).outer_identities.2.2.2.2.2.2.2.2.2
  refine ⟨by linarith, ?_⟩
  have hQ : (D.permColor σ).Q = D.Q := by
    unfold VegaData.Q
    have h0 := hB 0; have h1 := hB 1; have h2 := hB 2
    have h01 : σ 0 ≠ σ 1 := fun e => absurd (σ.injective e) (by decide)
    have h02 : σ 0 ≠ σ 2 := fun e => absurd (σ.injective e) (by decide)
    have h12 : σ 1 ≠ σ 2 := fun e => absurd (σ.injective e) (by decide)
    generalize σ 0 = s0 at h0 h01 h02
    generalize σ 1 = s1 at h1 h01 h12
    generalize σ 2 = s2 at h2 h02 h12
    fin_cases s0 <;> fin_cases s1 <;> fin_cases s2
    all_goals first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 |
      (dsimp only [colB] at h0 h1 h2; linarith)
  unfold VegaData.eta; rw [hQ, h9]

/- ## Section 4: Main Theorem (`R3.H2.R1.H1.R1.H3`, All `q >= 2` Vega Templates) -/

/-- **Main Theorem (`R3.H2.R1.H1.R1.H3`)**:
Every finite triangle-free graph `G` of even order with minimum degree at least `n / 3`
having a surjective homomorphism onto any `q >= 2` (`i >= 3`) Vega graph
`Upsilon_{q+1}^{delY, delLastGreen}` has a half-set `S` with `2 * |S| + 1 >= n`
and `50 * e(G[S]) <= n^2`. -/
theorem vega_ge_q2_sparse_half {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (heven : 2 ∣ Fintype.card V)
    (hdeg : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)
    (vh : VegaHom V G) (hq2 : 2 ≤ vh.q) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  rcases vh with ⟨q, hq1, delY, delG, φ, hAdj, hPres, hSurj⟩
  dsimp only at hq2
  have hn : 0 < Fintype.card V := by
    rcases hSurj .apexX trivial with ⟨v, _⟩
    exact Fintype.card_pos_iff.mpr ⟨v⟩
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  let D : VegaData V G := buildVegaData G hn hdeg q delY delG φ hAdj hSurj
  -- Step 1: Small internal color (`max_c w(C_c) <= 5/48`) via Andrasfai sparse half!
  by_cases hsmall : D.w 6 ≤ 5 / 48 ∧ D.w 7 ≤ 5 / 48 ∧ D.w 8 ≤ 5 / 48
  · let S_int : Finset V := Finset.univ.filter fun v : V => 6 ≤ (D.cls v).1 ∧ (D.cls v).1 ≤ 8
    have hSint_eq : ∀ v : V, v ∈ S_int ↔ ∃ k : Fin (3 * q + 2), φ v = .inner k := fun v => by
      simp only [S_int, Finset.mem_filter, Finset.mem_univ, true_and]
      change (6 ≤ (toCoarse11 q (φ v)).1 ∧ (toCoarse11 q (φ v)).1 ≤ 8) ↔ _
      cases hv : φ v with
      | inner k =>
        refine ⟨fun _ => ⟨k, rfl⟩, fun _ => ?_⟩
        dsimp only [toCoarse11]; generalize vegaInnerCol q k = c; fin_cases c <;> decide
      | hexA c =>
        constructor
        · intro h; fin_cases c <;> simp [toCoarse11] at h
        · rintro ⟨_, h⟩; cases h
      | hexB c =>
        constructor
        · intro h; fin_cases c <;> simp [toCoarse11] at h
        · rintro ⟨_, h⟩; cases h
      | apexX => simp [toCoarse11]
      | apexY => simp [toCoarse11]
    have hSint_card : (S_int.card : ℝ) = D.C * (Fintype.card V : ℝ) := by
      have hU : S_int =
          (Finset.univ.filter fun v : V => D.cls v = 6) ∪
          (Finset.univ.filter fun v : V => D.cls v = 7) ∪
          (Finset.univ.filter fun v : V => D.cls v = 8) := by
        ext v; simp only [S_int, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        have hlt := (D.cls v).2
        constructor
        · intro ⟨h1, h2⟩
          rcases (show (D.cls v).1 = 6 ∨ (D.cls v).1 = 7 ∨ (D.cls v).1 = 8 by omega) with h | h | h
          · left; left; exact Fin.ext h
          · left; right; exact Fin.ext h
          · right; exact Fin.ext h
        · rintro ((h | h) | h) <;> rw [h] <;> decide
      have hd : ∀ a b : Fin 11, a ≠ b →
          Disjoint (Finset.univ.filter fun v : V => D.cls v = a)
            (Finset.univ.filter fun v : V => D.cls v = b) := by
        intro a b hab; rw [Finset.disjoint_left]; intro v h1 h2
        exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hU, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · unfold VegaData.C VegaData.w; push_cast; field_simp [ne_of_gt hn_pos]
      · exact hd 6 7 (by decide)
      · exact Finset.disjoint_union_left.mpr ⟨hd 6 8 (by decide), hd 7 8 (by decide)⟩
    have hSint_pos : (0 : ℝ) < ∑ _v ∈ S_int, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have h0p : vegaPresent q delY delG (.inner ⟨0, by omega⟩) := by
        unfold vegaPresent; right; show (0 : ℕ) ≠ 2 * q + 1; omega
      rcases hSurj (.inner ⟨0, by omega⟩) h0p with ⟨v0, hv0⟩
      have hv0_mem : v0 ∈ S_int := (hSint_eq v0).mpr ⟨⟨0, by omega⟩, hv0⟩
      have hpos : 0 < S_int.card := Finset.card_pos.mpr ⟨v0, hv0_mem⟩
      exact_mod_cast hpos
    let φ_int : V → Fin (3 * q + 2) := fun v =>
      match φ v with
      | .inner k => k
      | _ => ⟨0, by omega⟩
    have hφ_int : ∀ u ∈ S_int, ∀ v ∈ S_int, G.Adj u v → andAdj q (φ_int u) (φ_int v) := by
      intro u hu v hv huv
      rcases (hSint_eq u).mp hu with ⟨ku, hku⟩
      rcases (hSint_eq v).mp hv with ⟨kv, hkv⟩
      have hadj := hAdj u v huv
      rw [hku, hkv] at hadj
      dsimp only [φ_int]; rw [hku, hkv]; exact hadj
    rcases andrasfai_hom_subset_sparse_half G S_int q hq1 φ_int hφ_int (fun _ => (1 : ℝ))
        (fun _ _ => zero_le_one) hSint_pos with ⟨g, hg_out, hg_in, hg_sum, hg_E⟩
    have hCS : (∑ _v ∈ S_int, (1 : ℝ)) = D.C * (Fintype.card V : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hSint_card]
    refine vega_small_J_sparse_half D heven hsmall.1 hsmall.2.1 hsmall.2.2 ⟨g, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; by_cases hv : v ∈ S_int; exact (hg_in v hv).1; rw [hg_out v hv]
    · intro v; by_cases hv : v ∈ S_int; exact (hg_in v hv).2; rw [hg_out v hv]; norm_num
    · intro v hv
      refine hg_out v fun hm => ?_
      have hmem := (Finset.mem_filter.mp hm).2
      omega
    · have htot : (∑ v : V, g v) = ∑ v ∈ S_int, g v :=
        (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hg_out v hv).symm
      rw [htot, hg_sum, hCS]
    · have hEeq : (∑ x : V, ∑ y : V, if G.Adj x y then g x * g y else 0) =
          ∑ x ∈ S_int, ∑ y ∈ S_int, if G.Adj x y then g x * g y else 0 := by
        calc (∑ x : V, ∑ y : V, if G.Adj x y then g x * g y else 0)
            = ∑ x ∈ S_int, ∑ y : V, if G.Adj x y then g x * g y else 0 :=
              (Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
                Finset.sum_eq_zero fun y _ => by rw [hg_out x hx, zero_mul, ite_self]).symm
          _ = ∑ x ∈ S_int, ∑ y ∈ S_int, if G.Adj x y then g x * g y else 0 :=
              Finset.sum_congr rfl fun x _ =>
                (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by
                  rw [hg_out y hy, mul_zero, ite_self]).symm
      rw [hEeq]; rw [hCS] at hg_E; linarith
  -- Step 2: Large internal color (`∃ c, 5/48 < D.w (6 + c)`). Establish control-weight bound on `D.H`!
  have hctrl : (3 * (q : ℝ) - (if delY then 1 else 0)) * D.H ≤ 1 / 3 := by
    have hw_zero : ∀ t : VegaVertex q, ¬ vegaPresent q delY delG t → classWeight φ t = 0 := fun t ht => by
      unfold classWeight
      have hemp : (Finset.univ.filter fun v : V => φ v = t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro v _ hEq; exact ht (hEq ▸ hPres v)
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    have hdeg_v : ∀ t : VegaVertex q, vegaPresent q delY delG t →
        (1 / 3 : ℝ) ≤ ∑ u : VegaVertex q, if vegaAdj q t u then classWeight φ u else 0 := fun t ht => by
      have h := template_deg_ge_third G hn hdeg (fun a b => decide (vegaAdj q a b)) φ
        (fun u v huv => decide_eq_true (hAdj u v huv)) t (hSurj t ht)
      refine le_trans h (le_of_eq (Finset.sum_congr rfl fun u _ => by simp))
    have hbd := ctrlW_outer_excess_bound q hq1 delY delG (classWeight φ) hw_zero (classWeight_sum hn φ) hdeg_v
    rcases buildVegaData_w_outer G hn hdeg q delY delG φ hAdj hSurj with
      ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw9, hw10⟩
    have hw6 := buildVegaData_w_inner G hn hdeg q delY delG φ hAdj hSurj 0
    have hw7 := buildVegaData_w_inner G hn hdeg q delY delG φ hAdj hSurj 1
    have hw8 := buildVegaData_w_inner G hn hdeg q delY delG φ hAdj hSurj 2
    have hH_eq :
        (∑ c : Fin 3, ((∑ u : VegaVertex q, if vegaAdj q (.hexA c) u then classWeight φ u else 0) - 1 / 3)) +
        (∑ c : Fin 3, ((∑ u : VegaVertex q, if vegaAdj q (.hexB c) u then classWeight φ u else 0) - 1 / 3)) =
        D.H := by
      simp only [Fin.sum_univ_three, sum_vegaVertex, vegaAdj, ne_eq, Fin.reduceEq,
        not_true_eq_false, not_false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero]
      dsimp only [D, colC] at hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10 ⊢
      unfold VegaData.H VegaData.HA VegaData.HB VegaData.exA0 VegaData.exA1 VegaData.exA2
        VegaData.exB0 VegaData.exB1 VegaData.exB2
      linarith
    rwa [hH_eq] at hbd
  -- Pick dominant internal color `c_max : Fin 3` maximizing `D.w (6 + c)` and swap it to color `0`!
  have hmax_ex : ∃ c_max : Fin 3,
      5 / 48 < D.w (colC c_max) ∧
      (∀ c : Fin 3, D.w (colC c) ≤ D.w (colC c_max)) := by
    rcases Finset.exists_max_image (Finset.univ : Finset (Fin 3))
        (fun c => D.w (colC c)) ⟨0, Finset.mem_univ _⟩ with ⟨c_max, _, hmax⟩
    refine ⟨c_max, ?_, fun c => hmax c (Finset.mem_univ _)⟩
    by_contra hle
    push Not at hle
    have h6 : D.w 6 ≤ 5 / 48 := le_trans (hmax 0 (Finset.mem_univ _)) hle
    have h7 : D.w 7 ≤ 5 / 48 := le_trans (hmax 1 (Finset.mem_univ _)) hle
    have h8 : D.w 8 ≤ 5 / 48 := le_trans (hmax 2 (Finset.mem_univ _)) hle
    exact hsmall ⟨h6, h7, h8⟩
  rcases hmax_ex with ⟨c_max, hc_gt, hc_max⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap c_max 0
  let D' : VegaData V G := D.permColor σ
  rcases permColor_w_eq D σ with ⟨hD'9, hD'10, _, hD'C⟩
  rcases permColor_H_eta D σ with ⟨hD'H, hD'eta⟩
  have hD'6 : D'.w 6 = D.w (colC c_max) := by
    have h := hD'C c_max
    have hs : σ c_max = 0 := Equiv.swap_apply_left c_max 0
    rw [hs] at h; exact h
  have hD'J0 : 5 / 48 < D'.w 6 := by rw [hD'6]; exact hc_gt
  have hD'max1 : D'.w 7 ≤ D'.w 6 := by
    have h := hD'C (σ.symm 1)
    have hs : σ (σ.symm 1) = 1 := σ.apply_symm_apply 1
    rw [hs] at h; change D'.w 7 = D.w (colC (σ.symm 1)) at h
    rw [h, hD'6]; exact hc_max (σ.symm 1)
  have hD'max2 : D'.w 8 ≤ D'.w 6 := by
    have h := hD'C (σ.symm 2)
    have hs : σ (σ.symm 2) = 2 := σ.apply_symm_apply 2
    rw [hs] at h; change D'.w 8 = D.w (colC (σ.symm 2)) at h
    rw [h, hD'6]; exact hc_max (σ.symm 2)
  -- Step 3: Split on `q >= 3` (`i >= 4`) vs `q = 2` (`i = 3`)!
  rcases lt_or_eq_of_le hq2 with hq3 | hq2_eq
  · -- Case `q >= 3`: `D'.H <= 1 / 24`
    have hH24 : D'.H ≤ 1 / 24 := by
      rw [hD'H]
      have hH_nn : 0 ≤ D.H := by
        unfold VegaData.H VegaData.HA VegaData.HB
        linarith [D.exA0_nonneg, D.exA1_nonneg, D.exA2_nonneg, D.exB0_nonneg, D.exB1_nonneg, D.exB2_nonneg]
      have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have h8 : (8 : ℝ) ≤ 3 * (q : ℝ) - (if delY then 1 else 0) := by cases delY <;> simp <;> linarith
      nlinarith
    by_cases hDelta : ∀ v : V, ((Finset.univ.filter (G.Adj v)).card : ℝ) ≤ (2 / 5) * Fintype.card V
    · exact vega_i4_large_color0 D' heven hH24 hDelta hD'J0
    · -- Some vertex has degree > 2n/5 -> its neighborhood is an independent set of mass > 2/5!
      push Not at hDelta
      rcases hDelta with ⟨v0, hv0⟩
      let I0 : Finset V := Finset.univ.filter (G.Adj v0)
      have hI0_ind : ∀ u ∈ I0, ∀ v ∈ I0, ¬ G.Adj u v := neigh_indep_of_cliqueFree3 G hTF v0
      let p : V → ℝ := fun _ => 1 / (Fintype.card V : ℝ)
      have hp0 : ∀ v : V, 0 ≤ p v := fun _ => by dsimp only [p]; positivity
      have hp1 : (∑ v : V, p v) = 1 := by
        dsimp only [p]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [ne_of_gt hn_pos]
      have hI0_mass : (2 / 5 : ℝ) ≤ ∑ v ∈ I0, p v := by
        dsimp only [p]; rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        rw [le_div_iff₀ hn_pos]; linarith
      rcases weighted_indep_fractional_half G hTF p hp0 hp1 (by norm_num) (by norm_num) I0 hI0_ind hI0_mass
        with ⟨f, hf0, hf1, hfsum, hfcost⟩
      have hfsum' : (Fintype.card V : ℝ) / 2 ≤ ∑ v : V, f v := by
        dsimp only [p] at hfsum
        have h1 : (∑ v : V, (1 / (Fintype.card V : ℝ)) * f v) = (∑ v : V, f v) / (Fintype.card V : ℝ) := by
          rw [← Finset.mul_sum]; ring
        rw [h1, div_eq_iff (ne_of_gt hn_pos)] at hfsum; linarith
      have hfcost' : (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
        have hsc : dirCost G (fun v => p v * f v) =
            (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) / (Fintype.card V : ℝ) ^ 2 := by
          unfold dirCost; dsimp only [p]
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        rw [hsc, div_le_iff₀ (pow_pos hn_pos 2)] at hfcost; linarith
      exact fractional_sparse_half_to_set G heven f hf0 hf1 hfsum' hfcost'
  · -- Case `q = 2` (`i = 3`, `N = 8`)!
    subst hq2_eq
    -- Prove `D.H <= classWeight φ (.inner z)` for all five witnesses `z ∈ {1, 3, 4, 6, 7}`!
    have hw_witness : ∀ z : Fin 8, z ≠ 0 → z ≠ 2 → z ≠ 5 → D.H ≤ classWeight φ (.inner z) := by
      intro z hz0 hz2 hz5
      let w_int : Fin 8 → ℝ := fun k => classWeight φ (.inner k)
      let wA : Fin 3 → ℝ := fun j => classWeight φ (.hexA j)
      let wB : Fin 3 → ℝ := fun j => classWeight φ (.hexB j)
      let wx : ℝ := classWeight φ .apexX
      let wy : ℝ := classWeight φ .apexY
      let col3 : Fin 8 → Fin 3 := fun i => match i.1 with | 0 | 1 | 2 => 0 | 3 | 4 | 5 => 1 | _ => 2
      have hcol_eq : ∀ i : Fin 8, vegaInnerCol 2 i = col3 i := fun i => by fin_cases i <;> rfl
      have hsum8 : (∑ i : Fin 8, w_int i) + (∑ j : Fin 3, wA j) + (∑ j : Fin 3, wB j) + wx + wy = 1 := by
        have h := classWeight_sum hn φ
        rw [sum_vegaVertex] at h; exact h
      have hdeg_v : ∀ t : VegaVertex 2, vegaPresent 2 delY delG t →
          (1 / 3 : ℝ) ≤ ∑ u : VegaVertex 2, if vegaAdj 2 t u then classWeight φ u else 0 := fun t ht => by
        have h := template_deg_ge_third G hn hdeg (fun a b => decide (vegaAdj 2 a b)) φ
          (fun u v huv => decide_eq_true (hAdj u v huv)) t (hSurj t ht)
        refine le_trans h (le_of_eq (Finset.sum_congr rfl fun u _ => by simp))
      have hA_deg : ∀ j : Fin 3,
          1 / 3 ≤ wx + ((∑ k : Fin 3, wB k) - wB j) + ∑ u : Fin 8, if col3 u = j then w_int u else 0 := by
        intro j
        have h := hdeg_v (.hexA j) trivial
        rw [sum_vegaVertex] at h
        simp only [vegaAdj, ↓reduceIte, Finset.sum_const_zero, add_zero] at h
        have hB : (∑ k : Fin 3, if j ≠ k then wB k else 0) = (∑ k : Fin 3, wB k) - wB j := by
          fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
        have hI : (∑ u : Fin 8, if vegaInnerCol 2 u = j then w_int u else 0) =
            ∑ u : Fin 8, if col3 u = j then w_int u else 0 :=
          Finset.sum_congr rfl fun u _ => by rw [hcol_eq u]
        change 1 / 3 ≤ (∑ u : Fin 8, if vegaInnerCol 2 u = j then w_int u else 0) +
          (∑ k : Fin 3, if j ≠ k then wB k else 0) + wx at h
        rw [hB, hI] at h; linarith
      have hB_deg : ∀ j : Fin 3,
          1 / 3 ≤ wy + ((∑ k : Fin 3, wA k) - wA j) + ∑ u : Fin 8, if col3 u = j then w_int u else 0 := by
        intro j
        have h := hdeg_v (.hexB j) trivial
        rw [sum_vegaVertex] at h
        simp only [vegaAdj, ↓reduceIte, Finset.sum_const_zero, add_zero] at h
        have hA : (∑ k : Fin 3, if k ≠ j then wA k else 0) = (∑ k : Fin 3, wA k) - wA j := by
          fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
        have hI : (∑ u : Fin 8, if vegaInnerCol 2 u = j then w_int u else 0) =
            ∑ u : Fin 8, if col3 u = j then w_int u else 0 :=
          Finset.sum_congr rfl fun u _ => by rw [hcol_eq u]
        change 1 / 3 ≤ (∑ u : Fin 8, if vegaInnerCol 2 u = j then w_int u else 0) +
          (∑ k : Fin 3, if k ≠ j then wA k else 0) + wy at h
        rw [hA, hI] at h; linarith
      have hIn_deg : ∀ r : Fin 8, r.1 ≠ 5 →
          1 / 3 ≤ wA (col3 r) + wB (col3 r) +
            ∑ u : Fin 8, if (u.1 + 8 - r.1) % 8 = 3 ∨ (u.1 + 8 - r.1) % 8 = 4 ∨ (u.1 + 8 - r.1) % 8 = 5
              then w_int u else 0 := by
        intro r hr5
        have hp : vegaPresent 2 delY delG (.inner r) := by unfold vegaPresent; right; omega
        have h := hdeg_v (.inner r) hp
        rw [sum_vegaVertex] at h
        simp only [vegaAdj, ↓reduceIte, add_zero] at h
        have hA : (∑ c : Fin 3, if vegaInnerCol 2 r = c then wA c else 0) = wA (col3 r) := by
          rw [hcol_eq r]; generalize col3 r = c; fin_cases c <;> simp
        have hB : (∑ c : Fin 3, if vegaInnerCol 2 r = c then wB c else 0) = wB (col3 r) := by
          rw [hcol_eq r]; generalize col3 r = c; fin_cases c <;> simp
        have hI : (∑ u : Fin 8, if vegaAndAdj 2 r u then w_int u else 0) =
            ∑ u : Fin 8, if (u.1 + 8 - r.1) % 8 = 3 ∨ (u.1 + 8 - r.1) % 8 = 4 ∨ (u.1 + 8 - r.1) % 8 = 5
              then w_int u else 0 :=
          Finset.sum_congr rfl fun u _ => by
            have hiff : vegaAndAdj 2 r u ↔
                (u.1 + 8 - r.1) % 8 = 3 ∨ (u.1 + 8 - r.1) % 8 = 4 ∨ (u.1 + 8 - r.1) % 8 = 5 := by
              unfold vegaAndAdj; omega
            simp only [hiff]
        change 1 / 3 ≤ (∑ u : Fin 8, if vegaAndAdj 2 r u then w_int u else 0) +
          (∑ c : Fin 3, if vegaInnerCol 2 r = c then wA c else 0) +
          (∑ c : Fin 3, if vegaInnerCol 2 r = c then wB c else 0) at h
        rw [hA, hB, hI] at h; linarith
      have hm_ne : (⟨(z.1 + 5) % 8, by omega⟩ : Fin 8).1 ≠ 5 :=
        (by decide : ∀ w : Fin 8, w ≠ 0 → w ≠ 2 → w ≠ 5 → (w.1 + 5) % 8 ≠ 5) z hz0 hz2 hz5
      have h0_ne : z.1 ≠ 5 :=
        (by decide : ∀ w : Fin 8, w ≠ 0 → w ≠ 2 → w ≠ 5 → w.1 ≠ 5) z hz0 hz2 hz5
      have hp_ne : (⟨(z.1 + 3) % 8, by omega⟩ : Fin 8).1 ≠ 5 :=
        (by decide : ∀ w : Fin 8, w ≠ 0 → w ≠ 2 → w ≠ 5 → (w.1 + 3) % 8 ≠ 5) z hz0 hz2 hz5
      have hres := i3_witness_mass_ge_H w_int wA wB wx wy hsum8 col3 rfl z hz0 hz5
        hA_deg hB_deg (hIn_deg _ hm_ne) (hIn_deg _ h0_ne) (hIn_deg _ hp_ne)
      rcases buildVegaData_w_outer G hn hdeg 2 delY delG φ hAdj hSurj with
        ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw9, hw10⟩
      have hw6 := buildVegaData_w_inner G hn hdeg 2 delY delG φ hAdj hSurj 0
      have hw7 := buildVegaData_w_inner G hn hdeg 2 delY delG φ hAdj hSurj 1
      have hw8 := buildVegaData_w_inner G hn hdeg 2 delY delG φ hAdj hSurj 2
      have hLHS :
          (∑ j : Fin 3, ((wx + ((∑ k : Fin 3, wB k) - wB j) + ∑ u : Fin 8, if col3 u = j then w_int u else 0) - 1 / 3)) +
          (∑ j : Fin 3, ((wy + ((∑ k : Fin 3, wA k) - wA j) + ∑ u : Fin 8, if col3 u = j then w_int u else 0) - 1 / 3)) = D.H := by
        simp only [Fin.sum_univ_three]
        dsimp only [colC] at hw6 hw7 hw8
        have hI0 : (∑ u : Fin 8, if col3 u = 0 then w_int u else 0) = D.w 6 := by
          rw [hw6]; exact Finset.sum_congr rfl fun u _ => by rw [hcol_eq u]
        have hI1 : (∑ u : Fin 8, if col3 u = 1 then w_int u else 0) = D.w 7 := by
          rw [hw7]; exact Finset.sum_congr rfl fun u _ => by rw [hcol_eq u]
        have hI2 : (∑ u : Fin 8, if col3 u = 2 then w_int u else 0) = D.w 8 := by
          rw [hw8]; exact Finset.sum_congr rfl fun u _ => by rw [hcol_eq u]
        rw [hI0, hI1, hI2]
        dsimp only [D] at hw0 hw1 hw2 hw3 hw4 hw5 hw9 hw10 ⊢
        dsimp only [wA, wB, wx, wy]
        unfold VegaData.H VegaData.HA VegaData.HB VegaData.exA0 VegaData.exA1 VegaData.exA2
          VegaData.exB0 VegaData.exB1 VegaData.exB2
        linarith
      linarith
    -- Deduce the missing internal edge bound `h78` on `D'` via one of `(4, 6), (1, 7), (3, 1)`!
    have h78 : (∑ u : V, ∑ v : V, if G.Adj u v ∧ D'.cls u = 7 ∧ D'.cls v = 8 then (1 : ℝ) else 0) ≤
        (Fintype.card V : ℝ) ^ 2 * ((D'.w 7 + D'.w 8) ^ 2 / 4 - D'.H ^ 2) := by
      have hpair : ∃ a b : Fin 8, ¬ vegaAndAdj 2 a b ∧
          (∀ u : V, φ u = .inner a → D'.cls u = 7) ∧
          (∀ v : V, φ v = .inner b → D'.cls v = 8) ∧
          D.H ≤ classWeight φ (.inner a) ∧ D.H ≤ classWeight φ (.inner b) := by
        fin_cases c_max
        · refine ⟨4, 6, by decide, ?_, ?_,
            hw_witness 4 (by decide) (by decide) (by decide),
            hw_witness 6 (by decide) (by decide) (by decide)⟩
          · intro u hu; dsimp only [D', D, σ, VegaData.permColor, buildVegaData]; rw [hu]; decide
          · intro v hv; dsimp only [D', D, σ, VegaData.permColor, buildVegaData]; rw [hv]; decide
        · refine ⟨1, 7, by decide, ?_, ?_,
            hw_witness 1 (by decide) (by decide) (by decide),
            hw_witness 7 (by decide) (by decide) (by decide)⟩
          · intro u hu; dsimp only [D', D, σ, VegaData.permColor, buildVegaData]; rw [hu]; decide
          · intro v hv; dsimp only [D', D, σ, VegaData.permColor, buildVegaData]; rw [hv]; decide
        · refine ⟨3, 1, by decide, ?_, ?_,
            hw_witness 3 (by decide) (by decide) (by decide),
            hw_witness 1 (by decide) (by decide) (by decide)⟩
          · intro u hu; dsimp only [D', D, σ, VegaData.permColor, buildVegaData]; rw [hu]; decide
          · intro v hv; dsimp only [D', D, σ, VegaData.permColor, buildVegaData]; rw [hv]; decide
      rcases hpair with ⟨a, b, hnab, ha7, hb8, hHa, hHb⟩
      have hpt : ∀ u v : V,
          (if G.Adj u v ∧ D'.cls u = 7 ∧ D'.cls v = 8 then (1 : ℝ) else 0) ≤
          (if D'.cls u = 7 ∧ D'.cls v = 8 then (1 : ℝ) else 0) -
          (if φ u = .inner a ∧ φ v = .inner b then (1 : ℝ) else 0) := fun u v => by
        by_cases h1 : φ u = .inner a ∧ φ v = .inner b
        · have h7 : D'.cls u = 7 := ha7 u h1.1
          have h8 : D'.cls v = 8 := hb8 v h1.2
          have hna : ¬ G.Adj u v := fun huv => by
            have := hAdj u v huv; rw [h1.1, h1.2] at this; exact hnab this
          rw [if_neg (fun h => hna h.1), if_pos ⟨h7, h8⟩, if_pos h1]; norm_num
        · rw [if_neg h1, sub_zero]
          by_cases h2 : D'.cls u = 7 ∧ D'.cls v = 8
          · rw [if_pos h2]; split_ifs <;> norm_num
          · rw [if_neg (fun h => h2 h.2), if_neg h2]
      have hsum_le : (∑ u : V, ∑ v : V, if G.Adj u v ∧ D'.cls u = 7 ∧ D'.cls v = 8 then (1 : ℝ) else 0) ≤
          (∑ u : V, ∑ v : V, if D'.cls u = 7 ∧ D'.cls v = 8 then (1 : ℝ) else 0) -
          (∑ u : V, ∑ v : V, if φ u = .inner a ∧ φ v = .inner b then (1 : ℝ) else 0) := by
        simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
      have hprod : ∀ (P Q : V → Prop) [DecidablePred P] [DecidablePred Q],
          (∑ u : V, ∑ v : V, if P u ∧ Q v then (1 : ℝ) else 0) =
            ((Finset.univ.filter P).card : ℝ) * ((Finset.univ.filter Q).card : ℝ) := by
        intro P Q _ _
        have h1 : ∀ u : V, (∑ v : V, if P u ∧ Q v then (1 : ℝ) else 0) =
            (if P u then (1 : ℝ) else 0) * ((Finset.univ.filter Q).card : ℝ) := fun u => by
          by_cases hu : P u
          · simp only [hu, true_and, ↓reduceIte, one_mul, ← Finset.sum_filter,
              Finset.sum_const, nsmul_eq_mul, mul_one]
          · simp only [hu, false_and, ↓reduceIte, Finset.sum_const_zero, zero_mul]
        simp_rw [h1, ← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hprod (fun u => D'.cls u = 7) (fun v => D'.cls v = 8),
          hprod (fun u => φ u = .inner a) (fun v => φ v = .inner b)] at hsum_le
      have hcard78 : ((Finset.univ.filter fun u : V => D'.cls u = 7).card : ℝ) *
          ((Finset.univ.filter fun v : V => D'.cls v = 8).card : ℝ) =
          (Fintype.card V : ℝ) ^ 2 * (D'.w 7 * D'.w 8) := by
        unfold VegaData.w; field_simp [ne_of_gt hn_pos]
      have hcardab : ((Finset.univ.filter fun u : V => φ u = .inner a).card : ℝ) *
          ((Finset.univ.filter fun v : V => φ v = .inner b).card : ℝ) =
          (Fintype.card V : ℝ) ^ 2 * (classWeight φ (.inner a) * classWeight φ (.inner b)) := by
        unfold classWeight; field_simp [ne_of_gt hn_pos]
      rw [hcard78, hcardab] at hsum_le
      have hH_nn : 0 ≤ D.H := by
        unfold VegaData.H VegaData.HA VegaData.HB
        linarith [D.exA0_nonneg, D.exA1_nonneg, D.exA2_nonneg, D.exB0_nonneg, D.exB1_nonneg, D.exB2_nonneg]
      have hab_ge : D'.H ^ 2 ≤ classWeight φ (.inner a) * classWeight φ (.inner b) := by
        rw [hD'H]; nlinarith only [hH_nn, hHa, hHb]
      have h78_le : D'.w 7 * D'.w 8 ≤ (D'.w 7 + D'.w 8) ^ 2 / 4 := by
        nlinarith only [sq_nonneg (D'.w 7 - D'.w 8)]
      have hn2 : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
      nlinarith only [hsum_le, hab_ge, h78_le, hn2]
    -- Dispatch on `delY = false` (both apices) vs `delY = true` (no apex `Y`)!
    cases hdy : delY
    · -- `delY = false`: `H <= 1 / 18`, `0 <= D'.eta`
      have hH18 : D'.H ≤ 1 / 18 := by
        rw [hD'H]; rw [hdy] at hctrl; simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat] at hctrl; linarith
      have heta_nn : 0 ≤ D'.eta := by
        rw [hD'eta]
        have hY := coarse_deg_ge_third G hn hdeg 2 φ hAdj .apexY (hSurj .apexY hdy)
          (fun i => i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 9) fun s hs => by
            cases s with
            | hexB c => fin_cases c; left; rfl; right; left; rfl; right; right; left; rfl
            | apexX => right; right; right; rfl
            | _ => cases hs
        have hU : (Finset.univ.filter fun u : V => toCoarse11 2 (φ u) = 3 ∨ toCoarse11 2 (φ u) = 4 ∨
              toCoarse11 2 (φ u) = 5 ∨ toCoarse11 2 (φ u) = 9) =
            (Finset.univ.filter fun u : V => D.cls u = 3) ∪ (Finset.univ.filter fun u : V => D.cls u = 4) ∪
            (Finset.univ.filter fun u : V => D.cls u = 5) ∪ (Finset.univ.filter fun u : V => D.cls u = 9) := by
          ext v; simp [D, buildVegaData]
        have hd : ∀ a b : Fin 11, a ≠ b →
            Disjoint (Finset.univ.filter fun v : V => D.cls v = a)
              (Finset.univ.filter fun v : V => D.cls v = b) := by
          intro a b hab; rw [Finset.disjoint_left]; intro v h1 h2
          exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hcardY : ((Finset.univ.filter fun u : V => toCoarse11 2 (φ u) = 3 ∨ toCoarse11 2 (φ u) = 4 ∨
              toCoarse11 2 (φ u) = 5 ∨ toCoarse11 2 (φ u) = 9).card : ℝ) / Fintype.card V =
            D.w 3 + D.w 4 + D.w 5 + D.w 9 := by
          rw [hU, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
          · unfold VegaData.w; push_cast; ring
          · exact hd 3 4 (by decide)
          · exact Finset.disjoint_union_left.mpr ⟨hd 3 5 (by decide), hd 4 5 (by decide)⟩
          · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd 3 9 (by decide), hd 4 9 (by decide)⟩, hd 5 9 (by decide)⟩
        rw [hcardY] at hY
        unfold VegaData.eta VegaData.Q; linarith
      exact vega_i3_both_apices_color0 D' heven hH18 heta_nn hD'J0 h78
    · -- `delY = true`: `H <= 1 / 15`, `D'.w 10 = 0`
      have hH15 : D'.H ≤ 1 / 15 := by
        rw [hD'H]; rw [hdy] at hctrl; simp only [↓reduceIte, Nat.cast_ofNat] at hctrl; linarith
      have hy0 : D'.w 10 = 0 := by
        rw [hD'10]
        unfold VegaData.w
        have hemp : (Finset.univ.filter fun v : V => D.cls v = 10) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro v _ hv10
          have hp := hPres v
          rw [hdy] at hp
          change toCoarse11 2 (φ v) = 10 at hv10
          cases hfv : φ v with
          | apexY => rw [hfv] at hp; cases hp
          | hexA c => rw [hfv] at hv10; fin_cases c <;> simp [toCoarse11] at hv10
          | hexB c => rw [hfv] at hv10; fin_cases c <;> simp [toCoarse11] at hv10
          | inner k =>
            rw [hfv] at hv10; dsimp only [toCoarse11] at hv10
            generalize vegaInnerCol 2 k = c at hv10; fin_cases c <;> simp at hv10
          | apexX => rw [hfv] at hv10; simp [toCoarse11] at hv10
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      exact vega_i3_no_y_color0 D' heven hH15 hy0 hD'J0 hD'max1 hD'max2 h78

end

end OMA.R3H2.VegaGeQ2SparseHalf

theorem OMA_H3_standalone :
∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  G.CliqueFree 3 → 2 ∣ Fintype.card V →
  (∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard) →
  ∀ (q : ℕ) (delY delG : Bool) (φ : V → Fin (3 * q + 2) ⊕ (Bool × Fin 3) ⊕ Bool),
    2 ≤ q →
    (∀ u v, G.Adj u v →
      match φ u, φ v with
      | Sum.inl k, Sum.inl l =>
          q + 1 ≤ (l.1 + (3 * q + 2) - k.1) % (3 * q + 2) ∧ (l.1 + (3 * q + 2) - k.1) % (3 * q + 2) ≤ 2 * q + 1
      | Sum.inl k, Sum.inr (Sum.inl (_, c)) | Sum.inr (Sum.inl (_, c)), Sum.inl k =>
          (if k.1 ≤ q then (0 : Fin 3) else if k.1 ≤ 2 * q + 1 then 1 else 2) = c
      | Sum.inr (Sum.inl (b1, c1)), Sum.inr (Sum.inl (b2, c2)) => b1 ≠ b2 ∧ c1 ≠ c2
      | Sum.inr (Sum.inl (b1, _)), Sum.inr (Sum.inr b2) | Sum.inr (Sum.inr b2), Sum.inr (Sum.inl (b1, _)) => b1 = b2
      | Sum.inr (Sum.inr b1), Sum.inr (Sum.inr b2) => b1 ≠ b2
      | _, _ => False) →
    (∀ t, (match t with
      | Sum.inr (Sum.inr true) => delY = false
      | Sum.inl k => delG = false ∨ k.1 ≠ 2 * q + 1
      | _ => True) ↔ ∃ v, φ v = t) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  intro V _ G hTF heven hdeg q delY delG φ hq2 hAdj hPresSurj
  let vh := OMA.R3H2.VegaInlineBridge.inlineToVegaHom q (by omega) delY delG φ hAdj hPresSurj
  exact OMA.R3H2.VegaGeQ2SparseHalf.vega_ge_q2_sparse_half G hTF heven hdeg vh hq2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H2_R1_H1_R1.H3 := OMA_H3_standalone
