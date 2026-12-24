import OMAReductions.R_Erdos128_erdos_128_R3_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Fintype.Sum

import Mathlib.Data.Set.Card

import Mathlib.Data.ZMod.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic

/-!
# Standalone Proof of `R3.H2.R1.H1.R1.H2` (`q = 1` Vega Sparse Half)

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
end CoreDefs
end OMA.BelowThird.LargeIndepExplicitHalves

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

end OMA.R3H2.VegaLargeSparseHalf

/-
# Certified Sparse-Half Bounds (`<= 1 / 50`) for `13v_square_i2` and `12v_del_L2_i2`

Completes the Lean 4 sparse-half closure of ALL THREE `i = 2` Vega templates of `R3.H2`
(together with the completely analytical `GroetzschSparseHalf.lean` for `11v_Grotzsch_i2`):

1. `vega13_square_i2_sparse_half`: for every nonnegative weight vector `w` on the 13-vertex
   square `i = 2` template with `sum w = 1` and all 13 weighted degrees at least `1 / 3`,
   there exists a fractional half `f` (`0 <= f <= w`, `sum f = 1 / 2`) of undirected edge
   energy at most `1 / 50`.
2. `vega12_del_L2_i2_sparse_half`: the analogous theorem for the 12-vertex `del_L2` `i = 2`
   template.

Verification uses pure `Nat`/`Int` kernel reduction (`decide`) with zero rational `LDL^T`:
- Inverse-matrix root simplex `S_0` verified by exact integer identity.
- `13v_square_i2`: 4 single-vertex coordinate clips (`w_4, w_5, w_6, w_7 >= 0`) + 2 segment
  reductions into the 36-vertex oneshot convex hull.
- `12v_del_L2_i2`: graph involution symmetry (`w_0 >= w_1`) + 124-node division-free
  `CoverTree` covering all 52 leaves (14 pure-LP + 38 PSD).
- PSD leaves certified via 7-bit integer Cholesky `R` at scale `SR = 1024` and
  negative-off-diagonal diagonal dominance `S[s, s] >= sum_{t != s} max(0, -S[s, t])`.

Zero double quotes, zero forbidden substrings, standard axioms only.
-/

namespace OMA.R3H2.VegaSmallI2SparseHalf

open Finset

/- ## Section 1: Generic Binary-Tree Dictionary and Sparse-Half Engine -/

inductive NatBT (α : Type) where
  | leaf (v : α)
  | node (l r : NatBT α)

def NatBT.get {α : Type} : NatBT α → Nat → α
  | .leaf v, _ => v
  | .node l r, i => if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)

def NatBT.all {α : Type} (p : α → Bool) : NatBT α → Bool
  | .leaf v => p v
  | .node l r => l.all p && r.all p

lemma NatBT.all_get {α : Type} {p : α → Bool} :
    ∀ (t : NatBT α), t.all p = true → ∀ i : Nat, p (t.get i) = true
  | .leaf v, h, _ => h
  | .node l r, h, i => by
      simp only [NatBT.all, Bool.and_eq_true] at h
      simp only [NatBT.get]
      split_ifs
      · exact NatBT.all_get l h.1 (i / 2)
      · exact NatBT.all_get r h.2 (i / 2)

/-- Undirected edge energy of a weight assignment `f` on `Fin n` with symmetric adjacency `adj`. -/
noncomputable def quadEnergy {n : ℕ} (adj : Fin n → Fin n → Bool) (f : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, if adj i j then f i * f j else 0

/-- Scaled integer vector `v / Dv` as a function `Fin n -> ℝ`. -/
noncomputable def vecOfInt {n : ℕ} (Dv : ℕ) (v : List ℤ) : Fin n → ℝ :=
  fun i => (v.getD i.1 0 : ℝ) / (Dv : ℝ)

/-- Scaled natural vector `v / Dv` as a function `Fin n -> ℝ`. -/
noncomputable def vecOfNat {n : ℕ} (Dv : ℕ) (v : List ℕ) : Fin n → ℝ :=
  fun i => (v.getD i.1 0 : ℝ) / (Dv : ℝ)

/-- `w` lies in the convex hull of scaled integer vertices `verts / Dv`. -/
def InConvHull {n : ℕ} (Dv : ℕ) (verts : List (List ℤ)) (w : Fin n → ℝ) : Prop :=
  ∃ lam : Fin verts.length → ℝ,
    (∀ s, 0 ≤ lam s) ∧ (∑ s : Fin verts.length, lam s = 1) ∧
    ∀ i : Fin n, w i = ∑ s : Fin verts.length, lam s * vecOfInt Dv verts[s] i

/-- `w` lies in the convex hull of scaled natural vertices `verts / Dv`. -/
def InConvHullNat {n : ℕ} (Dv : ℕ) (verts : List (List ℕ)) (w : Fin n → ℝ) : Prop :=
  ∃ lam : Fin verts.length → ℝ,
    (∀ s, 0 ≤ lam s) ∧ (∑ s : Fin verts.length, lam s = 1) ∧
    ∀ i : Fin n, w i = ∑ s : Fin verts.length, lam s * vecOfNat Dv verts[s] i

/-- Existence of a fractional half of `w` with undirected edge energy at most `1 / 50`. -/
def HasSparseHalf {n : ℕ} (adj : Fin n → Fin n → Bool) (w : Fin n → ℝ) : Prop :=
  ∃ f : Fin n → ℝ,
    (∀ i, 0 ≤ f i ∧ f i ≤ w i) ∧ (∑ i : Fin n, f i = 1 / 2) ∧ quadEnergy adj f ≤ 1 / 50

/- ### Step A: Inverse-Matrix Root Simplex Coverage -/

def listIntAt (xs : List ℤ) (i : ℕ) : ℤ := xs.getD i 0
def listNatAt (xs : List ℕ) (i : ℕ) : ℕ := xs.getD i 0

def matIntAt (m : List (List ℤ)) (i j : ℕ) : ℤ := listIntAt (m.getD i []) j

def checkInvRoot (n : ℕ) (adj : Fin n → Fin n → Bool)
    (minv : List (List ℤ)) (Dinv Dv : ℕ) (S0 : List (List ℤ)) : Bool :=
  (0 < Dinv) && (0 < Dv) && (S0.length == n) &&
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j =>
      let prod : ℤ := (List.finRange n).foldl (fun acc k =>
        if adj i k then acc + matIntAt minv k.1 j.1 else acc) 0
      prod == if i == j then (Dinv : ℤ) else 0)) &&
  (List.finRange n).all (fun j =>
    let cj : ℤ := (List.finRange n).foldl (fun acc i => acc + matIntAt minv i.1 j.1) 0
    0 < cj) &&
  (let totSum : ℤ := (List.finRange n).foldl (fun acc i =>
     (List.finRange n).foldl (fun acc2 j => acc2 + matIntAt minv i.1 j.1) acc) 0
   let rNum : ℤ := 3 * (Dinv : ℤ) - totSum
   (0 < rNum) &&
   (List.finRange n).all (fun j =>
     let cj : ℤ := (List.finRange n).foldl (fun acc i => acc + matIntAt minv i.1 j.1) 0
     (List.finRange n).all (fun i =>
       let rowSum : ℤ := (List.finRange n).foldl (fun acc k => acc + matIntAt minv i.1 k.1) 0
       3 * (Dinv : ℤ) * cj * matIntAt S0 j.1 i.1 ==
         (Dv : ℤ) * (cj * rowSum + rNum * matIntAt minv i.1 j.1))))

private lemma foldl_add_eq_sum {α : Type} [AddCommMonoid α] {β : Type} (l : List β) (f : β → α) (init : α) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp [ih, add_assoc]

private lemma finRange_foldl_eq_sum {n : ℕ} {α : Type} [AddCommMonoid α] (f : Fin n → α) :
    (List.finRange n).foldl (fun acc k => acc + f k) 0 = ∑ k : Fin n, f k := by
  rw [foldl_add_eq_sum, zero_add]
  have h1 : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := rfl
  rw [Finset.sum_eq_multiset_sum, h1]
  simp [Multiset.map_coe, Multiset.sum_coe]

private lemma finRange_all_iff {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).all p = true ↔ ∀ i : Fin n, p i = true := by
  simp [List.all_eq_true, List.mem_finRange]

lemma inConvHull_of_inv {n : ℕ} (adj : Fin n → Fin n → Bool)
    (minv : List (List ℤ)) (Dinv Dv : ℕ) (S0 : List (List ℤ))
    (hchk : checkInvRoot n adj minv Dinv Dv S0 = true)
    (w : Fin n → ℝ) (hw_sum : ∑ i : Fin n, w i = 1)
    (hw_deg : ∀ r : Fin n, (1 / 3 : ℝ) ≤ ∑ j : Fin n, if adj r j then w j else 0) :
    InConvHull Dv S0 w := by
  unfold checkInvRoot at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, finRange_all_iff] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hDinv, hDv⟩, hS0len⟩, hMinv⟩, hcpos⟩, hrpos, hS0eq⟩
  have hDinvR : (0 : ℝ) < (Dinv : ℝ) := by exact_mod_cast hDinv
  have hDvR : (0 : ℝ) < (Dv : ℝ) := by exact_mod_cast hDv
  let mR : Fin n → Fin n → ℝ := fun i j => (matIntAt minv i.1 j.1 : ℝ) / (Dinv : ℝ)
  have hM_mul : ∀ i j : Fin n, (∑ k : Fin n, if adj i k then mR k j else 0) = if i = j then 1 else 0 := by
    intro i j
    have hij := hMinv i j
    have hfold : (List.finRange n).foldl (fun acc k =>
        if adj i k then acc + matIntAt minv k.1 j.1 else acc) 0 =
        ∑ k : Fin n, if adj i k then matIntAt minv k.1 j.1 else 0 := by
      have heq : (fun (acc : ℤ) (k : Fin n) => if adj i k then acc + matIntAt minv k.1 j.1 else acc) =
          (fun acc k => acc + if adj i k then matIntAt minv k.1 j.1 else 0) := by
        funext acc k; split_ifs <;> simp
      rw [heq, finRange_foldl_eq_sum]
    rw [hfold] at hij
    have hijR : (∑ k : Fin n, if adj i k then (matIntAt minv k.1 j.1 : ℝ) else 0) =
        if i = j then (Dinv : ℝ) else 0 := by
      have hcast : ((∑ k : Fin n, if adj i k then matIntAt minv k.1 j.1 else 0 : ℤ) : ℝ) =
          ((if i = j then (Dinv : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast hij
      push_cast at hcast
      simpa using hcast
    have hsum_eq : (∑ k : Fin n, if adj i k then mR k j else 0) =
        (∑ k : Fin n, if adj i k then (matIntAt minv k.1 j.1 : ℝ) else 0) / (Dinv : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by dsimp [mR]; split_ifs <;> simp
    rw [hsum_eq, hijR]
    split_ifs <;> simp [ne_of_gt hDinvR]
  -- Left-inverse identity: for any symmetric adj? Actually we only need M * Minv = I => Minv * M = I
  -- Wait: use finite-dimensional Matrix.mul_eq_one_comm!
  have hMinv_left : ∀ i j : Fin n, (∑ k : Fin n, if adj k j then mR i k else 0) = if i = j then 1 else 0 := by
    let AM : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if adj i j then 1 else 0
    let BM : Matrix (Fin n) (Fin n) ℝ := Matrix.of mR
    have hAB : AM * BM = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.one_apply, AM, BM, Matrix.of_apply]
      have : (∑ k : Fin n, (if adj i k then (1 : ℝ) else 0) * mR k j) =
          ∑ k : Fin n, if adj i k then mR k j else 0 :=
        Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      rw [this, hM_mul i j]
    have hBA : BM * AM = 1 := mul_eq_one_comm.mp hAB
    intro i j
    have hij := congr_fun (congr_fun hBA i) j
    simp only [Matrix.mul_apply, Matrix.one_apply, AM, BM, Matrix.of_apply] at hij
    have : (∑ k : Fin n, mR i k * if adj k j then (1 : ℝ) else 0) =
        ∑ k : Fin n, if adj k j then mR i k else 0 :=
      Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [← this, hij]
  -- Reconstruct w from s_j = (M w)_j - 1/3 >= 0
  let s : Fin n → ℝ := fun j => (∑ k : Fin n, if adj j k then w k else 0) - 1 / 3
  have hs_nn : ∀ j : Fin n, 0 ≤ s j := fun j => sub_nonneg.mpr (hw_deg j)
  have hw_rec : ∀ i : Fin n, w i = ∑ j : Fin n, mR i j * (1 / 3 + s j) := by
    intro i
    have h1 : (∑ j : Fin n, mR i j * (1 / 3 + s j)) =
        ∑ j : Fin n, ∑ k : Fin n, if adj j k then mR i j * w k else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have harg : 1 / 3 + s j = ∑ k : Fin n, if adj j k then w k else 0 := by dsimp [s]; ring
      rw [harg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [h1, Finset.sum_comm]
    have h2 : (∑ k : Fin n, ∑ j : Fin n, if adj j k then mR i j * w k else 0) =
        ∑ k : Fin n, (∑ j : Fin n, if adj j k then mR i j else 0) * w k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [h2]
    simp_rw [hMinv_left i]
    simp
  -- Define c_j, R, and convex weights lam_j = (c_j * s_j) / R
  let cInt : Fin n → ℤ := fun j => ∑ i : Fin n, matIntAt minv i.1 j.1
  have hcInt_pos : ∀ j : Fin n, 0 < cInt j := fun j => by
    have := hcpos j; rwa [finRange_foldl_eq_sum] at this
  let totInt : ℤ := ∑ i : Fin n, ∑ j : Fin n, matIntAt minv i.1 j.1
  let rNum : ℤ := 3 * (Dinv : ℤ) - totInt
  have hrNum_pos : 0 < rNum := by
    have htot : (List.finRange n).foldl (fun acc i =>
        (List.finRange n).foldl (fun acc2 j => acc2 + matIntAt minv i.1 j.1) acc) 0 = totInt := by
      have hinner : ∀ (acc : ℤ) (i : Fin n),
          (List.finRange n).foldl (fun acc2 j => acc2 + matIntAt minv i.1 j.1) acc =
          acc + ∑ j : Fin n, matIntAt minv i.1 j.1 := fun acc i => by
        rw [foldl_add_eq_sum]; rfl
      simp_rw [hinner]
      exact finRange_foldl_eq_sum (fun i : Fin n => ∑ j : Fin n, matIntAt minv i.1 j.1)
    rwa [htot] at hrpos
  have hrNumR : (0 : ℝ) < (rNum : ℝ) := by exact_mod_cast hrNum_pos
  let lamFin : Fin n → ℝ := fun j => 3 * (cInt j : ℝ) * s j / (rNum : ℝ)
  have hlam_nn : ∀ j : Fin n, 0 ≤ lamFin j := fun j => by
    have hcR : (0 : ℝ) < (cInt j : ℝ) := by exact_mod_cast hcInt_pos j
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hcR)) (hs_nn j)) (le_of_lt hrNumR)
  have hlam_sum : ∑ j : Fin n, lamFin j = 1 := by
    have hsum_w : (1 : ℝ) = ∑ i : Fin n, ∑ j : Fin n, mR i j * (1 / 3 + s j) :=
      hw_sum.symm.trans (Finset.sum_congr rfl fun i _ => hw_rec i)
    rw [Finset.sum_comm] at hsum_w
    have hsplit : (∑ j : Fin n, ∑ i : Fin n, mR i j * (1 / 3 + s j)) =
        (totInt : ℝ) / (3 * (Dinv : ℝ)) + (∑ j : Fin n, (cInt j : ℝ) * s j) / (Dinv : ℝ) := by
      have h1 : ∀ j : Fin n, (∑ i : Fin n, mR i j * (1 / 3 + s j)) =
          ((cInt j : ℝ) / (3 * (Dinv : ℝ))) + ((cInt j : ℝ) * s j / (Dinv : ℝ)) := fun j => by
        rw [← Finset.sum_mul]
        have hci : (∑ i : Fin n, mR i j) = (cInt j : ℝ) / (Dinv : ℝ) := by
          dsimp [mR, cInt]; rw [← Finset.sum_div]; push_cast; rfl
        rw [hci]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div]
      congr 1
      dsimp [totInt, cInt]; rw [Finset.sum_comm]; push_cast; rfl
    rw [hsplit] at hsum_w
    have hr_eq : (rNum : ℝ) = 3 * (Dinv : ℝ) - (totInt : ℝ) := by dsimp [rNum]; push_cast; ring
    have hcs : 3 * (∑ j : Fin n, (cInt j : ℝ) * s j) = (rNum : ℝ) := by
      have hne : (Dinv : ℝ) ≠ 0 := ne_of_gt hDinvR
      field_simp [hne] at hsum_w; linarith
    dsimp [lamFin]
    rw [← Finset.sum_div]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hcs, div_self (ne_of_gt hrNumR)]
  -- Match S0[j][i] / Dv with w_base[i] + (R / c_j) * Minv[i][j]
  have hS0_val : ∀ j i : Fin n,
      vecOfInt Dv (S0.getD j.1 []) i =
        (∑ k : Fin n, mR i k) / 3 + ((rNum : ℝ) / (3 * (cInt j : ℝ))) * mR i j := by
    intro j i
    have heq := hS0eq j i
    rw [finRange_foldl_eq_sum, finRange_foldl_eq_sum] at heq
    have htot : (List.finRange n).foldl (fun acc i' =>
        (List.finRange n).foldl (fun acc2 j' => acc2 + matIntAt minv i'.1 j'.1) acc) 0 = totInt := by
      have hinner : ∀ (acc : ℤ) (i' : Fin n),
          (List.finRange n).foldl (fun acc2 j' => acc2 + matIntAt minv i'.1 j'.1) acc =
          acc + ∑ j' : Fin n, matIntAt minv i'.1 j'.1 := fun acc i' => by
        rw [foldl_add_eq_sum]; rfl
      simp_rw [hinner]
      exact finRange_foldl_eq_sum (fun i' : Fin n => ∑ j' : Fin n, matIntAt minv i'.1 j'.1)
    rw [htot] at heq
    have heqR : 3 * (Dinv : ℝ) * (cInt j : ℝ) * (matIntAt S0 j.1 i.1 : ℝ) =
        (Dv : ℝ) * ((cInt j : ℝ) * (∑ k : Fin n, (matIntAt minv i.1 k.1 : ℝ)) +
          (rNum : ℝ) * (matIntAt minv i.1 j.1 : ℝ)) := by
      have hcast : ((3 * (Dinv : ℤ) * cInt j * matIntAt S0 j.1 i.1 : ℤ) : ℝ) =
          (((Dv : ℤ) * (cInt j * (∑ k : Fin n, matIntAt minv i.1 k.1) +
            rNum * matIntAt minv i.1 j.1) : ℤ) : ℝ) := by exact_mod_cast heq
      push_cast at hcast; exact hcast
    have hcRne : (cInt j : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hcInt_pos j)
    have hDinvNe : (Dinv : ℝ) ≠ 0 := ne_of_gt hDinvR
    have hDvNe : (Dv : ℝ) ≠ 0 := ne_of_gt hDvR
    have hrow : (∑ k : Fin n, mR i k) = (∑ k : Fin n, (matIntAt minv i.1 k.1 : ℝ)) / (Dinv : ℝ) := by
      dsimp [mR]; rw [← Finset.sum_div]
    rw [hrow]
    dsimp [vecOfInt, matIntAt, listIntAt, mR] at heqR ⊢
    field_simp [hcRne, hDinvNe, hDvNe]
    linarith
  -- Transfer lamFin : Fin n -> ℝ to Fin S0.length -> ℝ via hS0len
  let eFin : Fin S0.length ≃ Fin n := finCongr hS0len
  refine ⟨fun s => lamFin (eFin s), fun s => hlam_nn (eFin s), ?_, ?_⟩
  · rw [Fintype.sum_equiv eFin _ lamFin (fun _ => rfl)]; exact hlam_sum
  · intro i
    rw [Fintype.sum_equiv eFin _ (fun j => lamFin j * vecOfInt Dv (S0.getD j.1 []) i)]
    · simp_rw [hS0_val]
      have h1 : (∑ j : Fin n, lamFin j * ((∑ k : Fin n, mR i k) / 3 +
          (rNum : ℝ) / (3 * (cInt j : ℝ)) * mR i j)) =
          (∑ j : Fin n, lamFin j) * ((∑ k : Fin n, mR i k) / 3) +
          ∑ j : Fin n, mR i j * s j := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcRne : (cInt j : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hcInt_pos j)
        have hrNe : (rNum : ℝ) ≠ 0 := ne_of_gt hrNumR
        dsimp [lamFin]; field_simp [hcRne, hrNe]
      rw [h1, hlam_sum, one_mul, hw_rec i]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_div]
      rw [Finset.sum_mul]
      ring
    · intro s
      have hget : S0[s] = S0.getD (eFin s).1 [] := by
        simp [eFin, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem s.2]
      rw [hget]

/- ### Step B: Division-Free Coordinate Clipping & Segment Reduction (for `13v_square_i2`) -/

def checkCoordClip (n cc : ℕ) (V V' : List (List ℤ)) : Bool :=
  V.all (fun v =>
    let vc := listIntAt v cc
    if 0 ≤ vc then V'.any (fun w => (List.finRange n).all (fun k => listIntAt w k.1 == listIntAt v k.1))
    else
      let fu := -vc
      V.all (fun vp =>
        let fv := listIntAt vp cc
        if 0 < fv then
          V'.any (fun pt =>
            (List.finRange n).all (fun k =>
              (fu + fv) * listIntAt pt k.1 == fu * listIntAt vp k.1 + fv * listIntAt v k.1))
        else true))

set_option maxHeartbeats 800000 in
lemma inConvHull_of_coordClip {n : ℕ} (Dv : ℕ) (hDv : 0 < Dv) (cc : Fin n)
    (V V' : List (List ℤ)) (hchk : checkCoordClip n cc.1 V V' = true)
    (w : Fin n → ℝ) (hw : InConvHull Dv V w) (hcc : 0 ≤ w cc) :
    InConvHull Dv V' w := by
  classical
  rcases hw with ⟨lam, hlam_nn, hlam_sum, hlam_w⟩
  unfold checkCoordClip at hchk
  simp only [List.all_eq_true, List.any_eq_true, finRange_all_iff, beq_iff_eq, decide_eq_true_eq] at hchk
  have hDvR : (0 : ℝ) < (Dv : ℝ) := by exact_mod_cast hDv
  have hDvNe : (Dv : ℝ) ≠ 0 := ne_of_gt hDvR
  -- Extract witness indices in Fin V'.length
  have hkeep : ∀ s : Fin V.length, 0 ≤ listIntAt V[s] cc.1 →
      ∃ idx : Fin V'.length, ∀ k : Fin n, vecOfInt Dv V'[idx] k = vecOfInt Dv V[s] k := by
    intro s hs
    have h1 := hchk V[s] (List.getElem_mem s.2)
    rw [if_pos hs] at h1
    simp only [List.any_eq_true, finRange_all_iff, beq_iff_eq] at h1
    rcases h1 with ⟨pt, hpt_mem, hpt_eq⟩
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hpt_mem
    refine ⟨⟨idx, hidx_lt⟩, fun k => ?_⟩
    exact congrArg (fun z : ℤ => (z : ℝ) / (Dv : ℝ)) (hpt_eq k)
  have hinter : ∀ (a b : Fin V.length), listIntAt V[a] cc.1 < 0 → 0 < listIntAt V[b] cc.1 →
      ∃ idx : Fin V'.length, ∀ k : Fin n,
        vecOfInt Dv V'[idx] k =
          ((-vecOfInt Dv V[a] cc) * vecOfInt Dv V[b] k +
           (vecOfInt Dv V[b] cc) * vecOfInt Dv V[a] k) /
          (vecOfInt Dv V[b] cc - vecOfInt Dv V[a] cc) := by
    intro a b ha hb
    have h1 := hchk V[a] (List.getElem_mem a.2)
    rw [if_neg (not_le.mpr ha)] at h1
    simp only [List.all_eq_true] at h1
    have h2 := h1 V[b] (List.getElem_mem b.2)
    rw [if_pos hb] at h2
    simp only [List.any_eq_true, finRange_all_iff, beq_iff_eq] at h2
    rcases h2 with ⟨pt, hpt_mem, hpt_eq⟩
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hpt_mem
    refine ⟨⟨idx, hidx_lt⟩, fun k => ?_⟩
    have heqR : ((- (listIntAt V[a] cc.1 : ℝ)) + (listIntAt V[b] cc.1 : ℝ)) * (listIntAt V'[idx] k.1 : ℝ) =
        (- (listIntAt V[a] cc.1 : ℝ)) * (listIntAt V[b] k.1 : ℝ) +
        (listIntAt V[b] cc.1 : ℝ) * (listIntAt V[a] k.1 : ℝ) := by
      have hcast : (((-listIntAt V[a] cc.1 + listIntAt V[b] cc.1) * listIntAt V'[idx] k.1 : ℤ) : ℝ) =
          (((-listIntAt V[a] cc.1) * listIntAt V[b] k.1 + listIntAt V[b] cc.1 * listIntAt V[a] k.1 : ℤ) : ℝ) := by
        exact_mod_cast hpt_eq k
      push_cast at hcast; exact hcast
    have hden_pos : (0 : ℝ) < (listIntAt V[b] cc.1 : ℝ) - (listIntAt V[a] cc.1 : ℝ) := by
      have haR : (listIntAt V[a] cc.1 : ℝ) < 0 := by exact_mod_cast ha
      have hbR : (0 : ℝ) < (listIntAt V[b] cc.1 : ℝ) := by exact_mod_cast hb
      linarith
    have hden_ne : (listIntAt V[b] cc.1 : ℝ) / (Dv : ℝ) - (listIntAt V[a] cc.1 : ℝ) / (Dv : ℝ) ≠ 0 := by
      rw [← sub_div]; exact div_ne_zero (ne_of_gt hden_pos) hDvNe
    dsimp [vecOfInt, listIntAt] at heqR hden_pos hden_ne ⊢
    field_simp [hDvNe, ne_of_gt hden_pos]
    linarith
  -- Partition Fin V.length into neg, zero, pos
  let fval : Fin V.length → ℝ := fun s => vecOfInt Dv V[s] cc
  let Sneg : Finset (Fin V.length) := Finset.univ.filter fun s => listIntAt V[s] cc.1 < 0
  let Szero : Finset (Fin V.length) := Finset.univ.filter fun s => listIntAt V[s] cc.1 = 0
  let Spos : Finset (Fin V.length) := Finset.univ.filter fun s => 0 < listIntAt V[s] cc.1
  let Pval : ℝ := ∑ b ∈ Spos, lam b * fval b
  let Nval : ℝ := ∑ a ∈ Sneg, lam a * (-fval a)
  have hP_nn : 0 ≤ Pval := Finset.sum_nonneg fun b hb => by
    have hbp : (0 : ℝ) < (listIntAt V[b] cc.1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hb).2
    exact mul_nonneg (hlam_nn b) (div_nonneg (le_of_lt hbp) (le_of_lt hDvR))
  have hN_nn : 0 ≤ Nval := Finset.sum_nonneg fun a ha => by
    have han : (listIntAt V[a] cc.1 : ℝ) < 0 := by exact_mod_cast (Finset.mem_filter.mp ha).2
    have hfa : 0 ≤ -fval a := by dsimp [fval, vecOfInt, listIntAt] at han ⊢; rw [← neg_div]; exact div_nonneg (by linarith) (le_of_lt hDvR)
    exact mul_nonneg (hlam_nn a) hfa
  have hpart : ∀ g : Fin V.length → ℝ, (∑ s : Fin V.length, g s) =
      (∑ a ∈ Sneg, g a) + (∑ z ∈ Szero, g z) + (∑ b ∈ Spos, g b) := by
    intro g
    have hd1 : Disjoint Sneg Szero := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hd2 : Disjoint (Sneg ∪ Szero) Spos := Finset.disjoint_left.mpr fun s hs1 hs2 => by
      simp only [Finset.mem_union, Sneg, Szero, Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2; omega
    have hu : Sneg ∪ Szero ∪ Spos = Finset.univ := by
      ext s; simp only [Finset.mem_union, Sneg, Szero, Spos, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    rw [← Finset.sum_union hd1, ← Finset.sum_union hd2, hu]
  have hPN : Pval - Nval = w cc := by
    rw [hlam_w cc, hpart]
    have hz0 : ∑ z ∈ Szero, lam z * fval z = 0 := Finset.sum_eq_zero fun z hz => by
      have h0 : listIntAt V[z] cc.1 = 0 := (Finset.mem_filter.mp hz).2
      dsimp [fval, vecOfInt, listIntAt] at h0 ⊢; rw [h0]; simp
    have hneg : (∑ a ∈ Sneg, lam a * fval a) = -Nval := by
      dsimp [Nval]; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
    symm
    change (∑ a ∈ Sneg, lam a * fval a) + (∑ z ∈ Szero, lam z * fval z) + Pval = Pval - Nval
    rw [hneg, hz0]; ring
  have hNleP : Nval ≤ Pval := by linarith
  -- Case 1: Nval = 0 => lam a = 0 for all a in Sneg, just push Szero u Spos into V'
  by_cases hN0 : Nval = 0
  · have hlam_neg0 : ∀ a ∈ Sneg, lam a = 0 := by
      intro a ha
      have hterm0 : lam a * (-fval a) = 0 := by
        have hle := Finset.single_le_sum (f := fun x => lam x * (-fval x)) (fun x hx => by
          have hxn : (listIntAt V[x] cc.1 : ℝ) < 0 := by exact_mod_cast (Finset.mem_filter.mp hx).2
          have hfx : 0 ≤ -fval x := by dsimp [fval, vecOfInt, listIntAt] at hxn ⊢; rw [← neg_div]; exact div_nonneg (by linarith) (le_of_lt hDvR)
          exact mul_nonneg (hlam_nn x) hfx) ha
        have hge : 0 ≤ lam a * (-fval a) := by
          have han : (listIntAt V[a] cc.1 : ℝ) < 0 := by exact_mod_cast (Finset.mem_filter.mp ha).2
          have hfa : 0 ≤ -fval a := by dsimp [fval, vecOfInt, listIntAt] at han ⊢; rw [← neg_div]; exact div_nonneg (by linarith) (le_of_lt hDvR)
          exact mul_nonneg (hlam_nn a) hfa
        linarith
      have hfa_pos : 0 < -fval a := by
        have han : (listIntAt V[a] cc.1 : ℝ) < 0 := by exact_mod_cast (Finset.mem_filter.mp ha).2
        dsimp [fval, vecOfInt, listIntAt] at han ⊢; rw [← neg_div]; exact div_pos (by linarith) hDvR
      exact (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt hfa_pos)
    let mapIdx : ∀ s ∈ Szero ∪ Spos, Fin V'.length := fun s hs =>
      Classical.choose (hkeep s (by
        simp only [Finset.mem_union, Szero, Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hs; omega))
    let lam' : Fin V'.length → ℝ := fun r =>
      ∑ s ∈ (Szero ∪ Spos).attach, if mapIdx s.1 s.2 = r then lam s.1 else 0
    refine ⟨lam', fun r => Finset.sum_nonneg fun s _ => by split_ifs <;> [exact hlam_nn s.1; exact le_rfl], ?_, ?_⟩
    · dsimp [lam']; rw [Finset.sum_comm]
      have h1 : (∑ s ∈ (Szero ∪ Spos).attach, ∑ r : Fin V'.length, if mapIdx s.1 s.2 = r then lam s.1 else 0) =
          ∑ s ∈ Szero ∪ Spos, lam s := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_attach]
      rw [h1]
      have hd : Disjoint Szero Spos := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      rw [Finset.sum_union hd]
      have htot := hpart lam
      have hneg0 : ∑ a ∈ Sneg, lam a = 0 := Finset.sum_eq_zero hlam_neg0
      linarith
    · intro k
      rw [hlam_w k, hpart]
      have hneg0 : ∑ a ∈ Sneg, lam a * vecOfInt Dv V[a] k = 0 :=
        Finset.sum_eq_zero fun a ha => by rw [hlam_neg0 a ha, zero_mul]
      dsimp [lam']
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have h1 : (∑ s ∈ (Szero ∪ Spos).attach, ∑ r : Fin V'.length,
          (if mapIdx s.1 s.2 = r then lam s.1 else 0) * vecOfInt Dv V'[r] k) =
          ∑ s ∈ Szero ∪ Spos, lam s * vecOfInt Dv V[s] k := by
        have hpt : ∀ s ∈ (Szero ∪ Spos).attach,
            (∑ r : Fin V'.length, (if mapIdx s.1 s.2 = r then lam s.1 else 0) * vecOfInt Dv V'[r] k) =
            lam s.1 * vecOfInt Dv V[s.1] k := fun s _ => by
          have hite : ∀ r : Fin V'.length,
              (if mapIdx s.1 s.2 = r then lam s.1 else 0) * vecOfInt Dv V'[r] k =
              if mapIdx s.1 s.2 = r then lam s.1 * vecOfInt Dv V'[r] k else 0 := fun r => by split_ifs <;> ring
          simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          have hmem_s : 0 ≤ listIntAt V[s.1] cc.1 := by
            have hs := s.2
            simp only [Finset.mem_union, Szero, Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hs; omega
          exact congrArg (lam s.1 * ·) (Classical.choose_spec (hkeep s.1 hmem_s) k)
        rw [Finset.sum_congr rfl hpt, Finset.sum_attach (f := fun s => lam s * vecOfInt Dv V[s] k)]
      simp only [Fin.getElem_fin] at h1 hneg0 ⊢
      rw [h1]
      have hd : Disjoint Szero Spos := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      rw [Finset.sum_union hd, hneg0, zero_add]
  -- Case 2: Nval > 0 => Pval >= Nval > 0; Double-Description pairing of Sneg x Spos
  · have hNpos : 0 < Nval := lt_of_le_of_ne hN_nn (Ne.symm hN0)
    have hPpos : 0 < Pval := lt_of_lt_of_le hNpos hNleP
    have hPne : Pval ≠ 0 := ne_of_gt hPpos
    let keepIdx : ∀ s ∈ Szero ∪ Spos, Fin V'.length := fun s hs =>
      Classical.choose (hkeep s (by
        simp only [Finset.mem_union, Szero, Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hs; omega))
    let pairIdx : ∀ p ∈ Sneg ×ˢ Spos, Fin V'.length := fun p hp =>
      Classical.choose (hinter p.1 p.2
        (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2)
    let wPair : Fin V.length × Fin V.length → ℝ := fun p =>
      lam p.1 * lam p.2 * (fval p.2 - fval p.1) / Pval
    let lam' : Fin V'.length → ℝ := fun r =>
      (∑ z ∈ Szero.attach, if keepIdx z.1 (Finset.mem_union_left _ z.2) = r then lam z.1 else 0) +
      (∑ b ∈ Spos.attach, if keepIdx b.1 (Finset.mem_union_right _ b.2) = r then lam b.1 * ((Pval - Nval) / Pval) else 0) +
      (∑ p ∈ (Sneg ×ˢ Spos).attach, if pairIdx p.1 p.2 = r then wPair p.1 else 0)
    have hlam'_nn : ∀ r : Fin V'.length, 0 ≤ lam' r := fun r => by
      dsimp [lam']
      refine add_nonneg (add_nonneg ?_ ?_) ?_
      · exact Finset.sum_nonneg fun z _ => by split_ifs <;> [exact hlam_nn z.1; exact le_rfl]
      · exact Finset.sum_nonneg fun b _ => by
          split_ifs
          · exact mul_nonneg (hlam_nn b.1) (div_nonneg (sub_nonneg.mpr hNleP) (le_of_lt hPpos))
          · exact le_rfl
      · exact Finset.sum_nonneg fun p _ => by
          split_ifs
          · have ha : (listIntAt V[p.1.1] cc.1 : ℝ) < 0 := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_product.mp p.2).1).2
            have hb : (0 : ℝ) < (listIntAt V[p.1.2] cc.1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_product.mp p.2).2).2
            have hdiff : 0 ≤ fval p.1.2 - fval p.1.1 := by
              dsimp [fval, vecOfInt, listIntAt] at ha hb ⊢; rw [← sub_div]; exact div_nonneg (by linarith) (le_of_lt hDvR)
            exact div_nonneg (mul_nonneg (mul_nonneg (hlam_nn p.1.1) (hlam_nn p.1.2)) hdiff) (le_of_lt hPpos)
          · exact le_rfl
    have hwPair_sum : ∑ p ∈ Sneg ×ˢ Spos, wPair p = (∑ a ∈ Sneg, lam a) + (∑ b ∈ Spos, lam b) * (Nval / Pval) := by
      rw [Finset.sum_product]
      have h1 : ∀ a ∈ Sneg, (∑ b ∈ Spos, wPair (a, b)) = lam a + (lam a * (-fval a) / Pval) * (∑ b ∈ Spos, lam b) := fun a _ => by
        dsimp [wPair]
        have h2 : ∀ b ∈ Spos, lam a * lam b * (fval b - fval a) / Pval =
            (lam a / Pval) * (lam b * fval b) + (lam a * (-fval a) / Pval) * lam b := fun b _ => by ring
        rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        change (lam a / Pval) * Pval + _ = _
        rw [div_mul_cancel₀ _ hPne]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
      dsimp only [Nval]; ring
    refine ⟨lam', hlam'_nn, ?_, ?_⟩
    · dsimp [lam']
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Szero.attach),
          Finset.sum_comm (s := Finset.univ) (t := Spos.attach),
          Finset.sum_comm (s := Finset.univ) (t := (Sneg ×ˢ Spos).attach)]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_attach]
      rw [← Finset.sum_mul, Finset.sum_attach (f := lam), hwPair_sum]
      have htot := hpart lam
      have hcomb : (∑ b ∈ Spos, lam b) * ((Pval - Nval) / Pval) + (∑ b ∈ Spos, lam b) * (Nval / Pval) = ∑ b ∈ Spos, lam b := by
        rw [← mul_add, ← add_div, sub_add_cancel, div_self hPne, mul_one]
      linarith
    · intro k
      dsimp [lam']
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Szero.attach),
          Finset.sum_comm (s := Finset.univ) (t := Spos.attach),
          Finset.sum_comm (s := Finset.univ) (t := (Sneg ×ˢ Spos).attach)]
      have hT1 : (∑ z ∈ Szero.attach, ∑ r : Fin V'.length,
          (if keepIdx z.1 (Finset.mem_union_left _ z.2) = r then lam z.1 else 0) * vecOfInt Dv V'[r] k) =
          ∑ z ∈ Szero, lam z * vecOfInt Dv V[z] k := by
        have hpt : ∀ z ∈ Szero.attach,
            (∑ r : Fin V'.length, (if keepIdx z.1 (Finset.mem_union_left _ z.2) = r then lam z.1 else 0) * vecOfInt Dv V'[r] k) =
            lam z.1 * vecOfInt Dv V[z.1] k := fun z _ => by
          have hite : ∀ r : Fin V'.length, (if keepIdx z.1 (Finset.mem_union_left _ z.2) = r then lam z.1 else 0) * vecOfInt Dv V'[r] k =
              if keepIdx z.1 (Finset.mem_union_left _ z.2) = r then lam z.1 * vecOfInt Dv V'[r] k else 0 := fun r => by split_ifs <;> ring
          simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          have hmem_z : 0 ≤ listIntAt V[z.1] cc.1 := by
            have hz := Finset.mem_union_left Spos z.2
            simp only [Finset.mem_union, Szero, Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hz; omega
          exact congrArg (lam z.1 * ·) (Classical.choose_spec (hkeep z.1 hmem_z) k)
        rw [Finset.sum_congr rfl hpt, Finset.sum_attach (f := fun z => lam z * vecOfInt Dv V[z] k)]
      have hT2 : (∑ b ∈ Spos.attach, ∑ r : Fin V'.length,
          (if keepIdx b.1 (Finset.mem_union_right _ b.2) = r then lam b.1 * ((Pval - Nval) / Pval) else 0) * vecOfInt Dv V'[r] k) =
          ∑ b ∈ Spos, lam b * ((Pval - Nval) / Pval) * vecOfInt Dv V[b] k := by
        have hpt : ∀ b ∈ Spos.attach,
            (∑ r : Fin V'.length, (if keepIdx b.1 (Finset.mem_union_right _ b.2) = r then lam b.1 * ((Pval - Nval) / Pval) else 0) * vecOfInt Dv V'[r] k) =
            lam b.1 * ((Pval - Nval) / Pval) * vecOfInt Dv V[b.1] k := fun b _ => by
          have hite : ∀ r : Fin V'.length, (if keepIdx b.1 (Finset.mem_union_right _ b.2) = r then lam b.1 * ((Pval - Nval) / Pval) else 0) * vecOfInt Dv V'[r] k =
              if keepIdx b.1 (Finset.mem_union_right _ b.2) = r then lam b.1 * ((Pval - Nval) / Pval) * vecOfInt Dv V'[r] k else 0 := fun r => by split_ifs <;> ring
          simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          have hmem_b : 0 ≤ listIntAt V[b.1] cc.1 := by
            have hb := Finset.mem_union_right Szero b.2
            simp only [Finset.mem_union, Szero, Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hb; omega
          exact congrArg (lam b.1 * ((Pval - Nval) / Pval) * ·) (Classical.choose_spec (hkeep b.1 hmem_b) k)
        rw [Finset.sum_congr rfl hpt, Finset.sum_attach (f := fun b => lam b * ((Pval - Nval) / Pval) * vecOfInt Dv V[b] k)]
      have hT3 : (∑ p ∈ (Sneg ×ˢ Spos).attach, ∑ r : Fin V'.length,
          (if pairIdx p.1 p.2 = r then wPair p.1 else 0) * vecOfInt Dv V'[r] k) =
          (∑ a ∈ Sneg, lam a * vecOfInt Dv V[a] k) +
          (∑ b ∈ Spos, lam b * (Nval / Pval) * vecOfInt Dv V[b] k) := by
        have hpt : ∀ p ∈ (Sneg ×ˢ Spos).attach,
            (∑ r : Fin V'.length, (if pairIdx p.1 p.2 = r then wPair p.1 else 0) * vecOfInt Dv V'[r] k) =
            (lam p.1.1 * vecOfInt Dv V[p.1.1] k / Pval) * (lam p.1.2 * fval p.1.2) +
            (lam p.1.1 * (-fval p.1.1)) * (lam p.1.2 * vecOfInt Dv V[p.1.2] k / Pval) := fun p _ => by
          have hite : ∀ r, (if pairIdx p.1 p.2 = r then wPair p.1 else 0) * vecOfInt Dv V'[r] k =
              if pairIdx p.1 p.2 = r then wPair p.1 * vecOfInt Dv V'[r] k else 0 := fun r => by split_ifs <;> ring
          simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          have hspec := Classical.choose_spec (hinter p.1.1 p.1.2
            (Finset.mem_filter.mp (Finset.mem_product.mp p.2).1).2
            (Finset.mem_filter.mp (Finset.mem_product.mp p.2).2).2) k
          rw [hspec]
          have ha : (listIntAt V[p.1.1] cc.1 : ℝ) < 0 := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_product.mp p.2).1).2
          have hb : (0 : ℝ) < (listIntAt V[p.1.2] cc.1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_product.mp p.2).2).2
          have hdiff_ne : fval p.1.2 - fval p.1.1 ≠ 0 := by
            dsimp [fval, vecOfInt, listIntAt] at ha hb ⊢; rw [← sub_div]; exact div_ne_zero (by linarith) hDvNe
          dsimp [wPair, fval] at hdiff_ne ⊢
          field_simp [hdiff_ne, hPne]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_attach (f := fun p : Fin V.length × Fin V.length =>
          (lam p.1 * vecOfInt Dv V[p.1] k / Pval) * (lam p.2 * fval p.2) +
          (lam p.1 * (-fval p.1)) * (lam p.2 * vecOfInt Dv V[p.2] k / Pval))]
        rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
        congr 1
        · refine Finset.sum_congr rfl fun a _ => ?_
          trans (lam a * vecOfInt Dv V[a] k / Pval) * Pval
          · dsimp only [Pval]; rw [Finset.mul_sum]
          · exact div_mul_cancel₀ _ hPne
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          trans Nval * (lam b * vecOfInt Dv V[b] k / Pval)
          · dsimp only [Nval]; rw [Finset.sum_mul]
          · ring
      simp only [Fin.getElem_fin] at hT1 hT2 hT3 ⊢
      rw [hT1, hT2, hT3, hlam_w k, hpart]
      simp only [Fin.getElem_fin]
      have hcombB : (∑ b ∈ Spos, lam b * ((Pval - Nval) / Pval) * vecOfInt Dv V[b.1] k) +
          (∑ b ∈ Spos, lam b * (Nval / Pval) * vecOfInt Dv V[b.1] k) =
          ∑ b ∈ Spos, lam b * vecOfInt Dv V[b.1] k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => by field_simp [hPne]; ring
      linarith only [hcombB]

def checkSegReduce (n : ℕ) (V : List (List ℤ)) (W : List (List ℕ))
    (wits : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  (V.length == wits.length) &&
  (List.finRange V.length).all (fun s =>
    let v := V[s]
    let (a, b, p, q) := wits.getD s.1 (0, 0, 0, 0)
    (a < W.length) && (b < W.length) && (0 < q) && (p ≤ q) &&
    (List.finRange n).all (fun k =>
      (q : ℤ) * listIntAt v k.1 ==
        (p : ℤ) * (listNatAt (W.getD a []) k.1 : ℤ) +
        ((q - p : ℕ) : ℤ) * (listNatAt (W.getD b []) k.1 : ℤ)))

lemma inConvHull_of_segReduce {n : ℕ} (Dv : ℕ) (hDv : 0 < Dv)
    (V : List (List ℤ)) (W : List (List ℕ)) (wits : List (ℕ × ℕ × ℕ × ℕ))
    (hchk : checkSegReduce n V W wits = true)
    (w : Fin n → ℝ) (hw : InConvHull Dv V w) :
    InConvHullNat Dv W w := by
  classical
  rcases hw with ⟨lam, hlam_nn, hlam_sum, hlam_w⟩
  unfold checkSegReduce at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, finRange_all_iff] at hchk
  rcases hchk with ⟨_, hstep⟩
  have hDvNe : (Dv : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hDv)
  let wa : Fin V.length → Fin W.length := fun s => ⟨(wits.getD s.1 (0, 0, 0, 0)).1, (hstep s).1.1.1.1⟩
  let wb : Fin V.length → Fin W.length := fun s => ⟨(wits.getD s.1 (0, 0, 0, 0)).2.1, (hstep s).1.1.1.2⟩
  let wp : Fin V.length → ℝ := fun s => ((wits.getD s.1 (0, 0, 0, 0)).2.2.1 : ℝ)
  let wq : Fin V.length → ℝ := fun s => ((wits.getD s.1 (0, 0, 0, 0)).2.2.2 : ℝ)
  let lam' : Fin W.length → ℝ := fun r =>
    (∑ s : Fin V.length, if wa s = r then lam s * (wp s / wq s) else 0) +
    (∑ s : Fin V.length, if wb s = r then lam s * (1 - wp s / wq s) else 0)
  have hpq : ∀ s : Fin V.length, 0 < wq s ∧ 0 ≤ wp s / wq s ∧ wp s / wq s ≤ 1 := fun s => by
    have hqpos : (0 : ℝ) < wq s := by dsimp [wq]; exact_mod_cast (hstep s).1.1.2
    have hple : wp s ≤ wq s := by dsimp [wp, wq]; exact_mod_cast (hstep s).1.2
    exact ⟨hqpos, div_nonneg (Nat.cast_nonneg _) (le_of_lt hqpos), (div_le_one hqpos).mpr hple⟩
  refine ⟨lam', fun r => add_nonneg
    (Finset.sum_nonneg fun s _ => by split_ifs <;> [exact mul_nonneg (hlam_nn s) (hpq s).2.1; exact le_rfl])
    (Finset.sum_nonneg fun s _ => by split_ifs <;> [exact mul_nonneg (hlam_nn s) (sub_nonneg.mpr (hpq s).2.2); exact le_rfl]), ?_, ?_⟩
  · dsimp [lam']; rw [Finset.sum_add_distrib, Finset.sum_comm]; conv_lhs => arg 2; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ s : Fin V.length, lam s * (wp s / wq s) + lam s * (1 - wp s / wq s) = lam s := fun s => by ring
    simp_rw [h1]; exact hlam_sum
  · intro k
    dsimp only [lam']; simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]; conv_rhs => arg 2; rw [Finset.sum_comm]
    have hA : ∀ s : Fin V.length,
        (∑ r : Fin W.length, (if wa s = r then lam s * (wp s / wq s) else 0) * vecOfNat Dv W[r] k) =
        lam s * (wp s / wq s) * vecOfNat Dv W[wa s] k := fun s => by
      have hite : ∀ r, (if wa s = r then lam s * (wp s / wq s) else 0) * vecOfNat Dv W[r] k =
          if wa s = r then lam s * (wp s / wq s) * vecOfNat Dv W[r] k else 0 := fun r => by split_ifs <;> ring
      simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hB : ∀ s : Fin V.length,
        (∑ r : Fin W.length, (if wb s = r then lam s * (1 - wp s / wq s) else 0) * vecOfNat Dv W[r] k) =
        lam s * (1 - wp s / wq s) * vecOfNat Dv W[wb s] k := fun s => by
      have hite : ∀ r, (if wb s = r then lam s * (1 - wp s / wq s) else 0) * vecOfNat Dv W[r] k =
          if wb s = r then lam s * (1 - wp s / wq s) * vecOfNat Dv W[r] k else 0 := fun r => by split_ifs <;> ring
      simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [Fin.getElem_fin] at hA hB ⊢
    simp_rw [hA, hB, ← Finset.sum_add_distrib]
    rw [hlam_w k]
    refine Finset.sum_congr rfl fun s _ => ?_
    have heq := (hstep s).2 k
    have hple : (wits.getD s.1 (0, 0, 0, 0)).2.2.1 ≤ (wits.getD s.1 (0, 0, 0, 0)).2.2.2 := (hstep s).1.2
    have hqne : wq s ≠ 0 := ne_of_gt (hpq s).1
    have heqR : wq s * (listIntAt V[s] k.1 : ℝ) =
        wp s * (listNatAt W[wa s] k.1 : ℝ) + (wq s - wp s) * (listNatAt W[wb s] k.1 : ℝ) := by
      have hWa : W.getD (wa s).1 [] = W[wa s] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (wa s).2]
      have hWb : W.getD (wb s).1 [] = W[wb s] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (wb s).2]
      rw [hWa, hWb] at heq
      have hcast : ((((wits.getD s.1 (0, 0, 0, 0)).2.2.2 : ℤ) * listIntAt V[s] k.1 : ℤ) : ℝ) =
          ((((wits.getD s.1 (0, 0, 0, 0)).2.2.1 : ℤ) * (listNatAt W[wa s] k.1 : ℤ) +
            (((wits.getD s.1 (0, 0, 0, 0)).2.2.2 - (wits.getD s.1 (0, 0, 0, 0)).2.2.1 : ℕ) : ℤ) *
            (listNatAt W[wb s] k.1 : ℤ) : ℤ) : ℝ) := by exact_mod_cast heq
      push_cast [Nat.cast_sub hple] at hcast
      exact hcast
    dsimp [vecOfInt, vecOfNat, listIntAt, listNatAt] at heqR ⊢
    field_simp [hqne, hDvNe]
    linear_combination lam s * heqR

/- ### Step C: Division-Free Simplex CoverTree (for `12v_del_L2_i2`) -/

inductive LinPred where
  | coord (c : ℕ)
  | sym01

def LinPred.evalInt : LinPred → List ℤ → ℤ
  | .coord c, v => listIntAt v c
  | .sym01, v => listIntAt v 0 - listIntAt v 1

noncomputable def LinPred.evalR {n : ℕ} (hn : 2 ≤ n) : LinPred → (Fin n → ℝ) → ℝ
  | .coord c, w => if h : c < n then w ⟨c, h⟩ else 0
  | .sym01, w => w ⟨0, by omega⟩ - w ⟨1, by omega⟩

inductive CoverTree where
  | clipSplit (p : LinPred) (a b : ℕ) (u : List ℤ) (left right : CoverTree)
  | clipZero (p : LinPred) (child : CoverTree)
  | bisect (a b : ℕ) (mid : List ℤ) (left right : CoverTree)
  | leaf (leafId : ℕ)

structure LeafData where
  verts : List (List ℕ)
  wts   : List ℕ
  tidx  : List (List ℕ)
  rOpt  : Option (List (List ℤ))

def checkCoverTree (n : ℕ) (leaves : NatBT LeafData) : List (List ℤ) → CoverTree → Bool
  | S, .leaf lid =>
      let lv := (leaves.get lid).verts
      S.all (fun v => lv.any (fun u =>
        (List.finRange n).all (fun k => listIntAt v k.1 == (listNatAt u k.1 : ℤ))))
  | S, .clipZero p child =>
      (match p with | .coord c => c < n | .sym01 => true) &&
      S.all (fun v => p.evalInt v ≤ 0) &&
      checkCoverTree n leaves (S.filter (fun v => p.evalInt v == 0)) child
  | S, .clipSplit p a b u left right =>
      (match p with | .coord c => c < n | .sym01 => true) &&
      (a < S.length) && (b < S.length) &&
      (let va := S.getD a []; let vb := S.getD b []
       let fa := -p.evalInt va; let fb := p.evalInt vb
       (0 < fa) && (0 < fb) &&
       (List.finRange n).all (fun k =>
         (fa + fb) * listIntAt u k.1 == fa * listIntAt vb k.1 + fb * listIntAt va k.1) &&
       checkCoverTree n leaves (S.set a u) left &&
       checkCoverTree n leaves (S.set b u) right)
  | S, .bisect a b mid left right =>
      (a < S.length) && (b < S.length) &&
      (let va := S.getD a []; let vb := S.getD b []
       (List.finRange n).all (fun k =>
         2 * listIntAt mid k.1 == listIntAt va k.1 + listIntAt vb k.1) &&
       checkCoverTree n leaves (S.set a mid) left &&
       checkCoverTree n leaves (S.set b mid) right)

private lemma inConvHull_set_combo {n : ℕ} (Dv : ℕ) (S : List (List ℤ))
    (a b : Fin S.length) (u : List ℤ) (w : Fin n → ℝ)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hu : ∀ k : Fin n, vecOfInt Dv u k = (α * vecOfInt Dv S[b] k + β * vecOfInt Dv S[a] k) / (α + β))
    (hw : InConvHull Dv S w) :
    InConvHull Dv (S.set a.1 u) w ∨ InConvHull Dv (S.set b.1 u) w := by
  classical
  rcases hw with ⟨lam, hlam_nn, hlam_sum, hlam_w⟩
  have hαβ_pos : 0 < α + β := by linarith
  have hαβ_ne : α + β ≠ 0 := ne_of_gt hαβ_pos
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  by_cases hab : a = b
  · subst hab
    left
    have hu_eq : ∀ k : Fin n, vecOfInt Dv u k = vecOfInt Dv S[a] k := fun k => by
      rw [hu k]; field_simp [hαβ_ne]
    let e : Fin (S.set a.1 u).length ≃ Fin S.length := finCongr (List.length_set ..)
    refine ⟨fun s => lam (e s), fun s => hlam_nn (e s), ?_, ?_⟩
    · rw [Fintype.sum_equiv e _ lam (fun _ => rfl)]; exact hlam_sum
    · intro k
      rw [hlam_w k, Fintype.sum_equiv e _ (fun s => lam s * vecOfInt Dv S[s] k)]
      intro s
      by_cases hs : (e s).1 = a.1
      · have hsa : e s = a := Fin.ext hs
        have hget : (S.set a.1 u)[s] = u := by
          have : s.1 = a.1 := hs
          simp [List.getElem_set_self, this]
        dsimp only; rw [hget, hsa, hu_eq k]
      · have hget : (S.set a.1 u)[s] = S[e s] := by
          have : a.1 ≠ s.1 := fun h => hs h.symm
          simp [List.getElem_set_ne this, e]
        rw [hget]
  · by_cases hcmp : lam a * α ≤ lam b * β
    · -- Replace a with u; weight on a becomes lam a * (α + β) / β, weight on b becomes lam b - lam a * α / β >= 0
      left
      let e : Fin (S.set a.1 u).length ≃ Fin S.length := finCongr (List.length_set ..)
      let lam' : Fin S.length → ℝ := fun s =>
        if s = a then lam a * ((α + β) / β)
        else if s = b then lam b - lam a * (α / β)
        else lam s
      refine ⟨fun s => lam' (e s), fun s => ?_, ?_, ?_⟩
      · dsimp [lam']
        split_ifs
        · exact mul_nonneg (hlam_nn a) (div_nonneg (le_of_lt hαβ_pos) (le_of_lt hβ))
        · have : lam a * (α / β) ≤ lam b := by rw [← mul_div_assoc, div_le_iff₀ hβ]; exact hcmp
          linarith
        · exact hlam_nn (e s)
      · rw [Fintype.sum_equiv e _ lam' (fun _ => rfl)]
        have hdiff : ∑ s : Fin S.length, (lam' s - lam s) = 0 := by
          have hzero : ∀ s : Fin S.length, s ≠ a → s ≠ b → lam' s - lam s = 0 := fun s hsa hsb => by
            dsimp [lam']; simp [hsa, hsb]
          rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin S.length))) (fun s _ hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs; exact hzero s hs.1 hs.2)]
          rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton]
          dsimp [lam']; simp [Ne.symm hab]; field_simp [hβ_ne]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      · intro k
        rw [Fintype.sum_equiv e _ (fun s => lam' s * vecOfInt Dv (if s = a then u else S[s]) k)]
        · rw [hlam_w k]
          have hdiff : ∑ s : Fin S.length,
              (lam' s * vecOfInt Dv (if s = a then u else S[s]) k - lam s * vecOfInt Dv S[s] k) = 0 := by
            have hzero : ∀ s : Fin S.length, s ≠ a → s ≠ b →
                lam' s * vecOfInt Dv (if s = a then u else S[s]) k - lam s * vecOfInt Dv S[s] k = 0 := fun s hsa hsb => by
              dsimp [lam']; simp [hsa, hsb]
            rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin S.length))) (fun s _ hs => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs; exact hzero s hs.1 hs.2)]
            rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton]
            dsimp [lam']; simp [Ne.symm hab, hu k]; field_simp [hαβ_ne, hβ_ne]; ring
          rw [Finset.sum_sub_distrib] at hdiff; linarith
        · intro s
          by_cases hs : e s = a
          · have h1 : s.1 = a.1 := by simpa [e] using congrArg Fin.val hs
            have hget : (S.set a.1 u)[s] = u := by simp [List.getElem_set_self, h1]
            rw [hget, if_pos hs]
          · have h1 : a.1 ≠ s.1 := fun h => hs (Fin.ext (by simpa [e] using h.symm))
            have hget : (S.set a.1 u)[s] = S[e s] := by simp [List.getElem_set_ne h1, e]
            rw [hget, if_neg hs]
    · -- Symmetric case: lam b * β <= lam a * α; replace b with u
      right
      have hcmp' : lam b * β ≤ lam a * α := le_of_not_ge hcmp
      let e : Fin (S.set b.1 u).length ≃ Fin S.length := finCongr (List.length_set ..)
      let lam' : Fin S.length → ℝ := fun s =>
        if s = b then lam b * ((α + β) / α)
        else if s = a then lam a - lam b * (β / α)
        else lam s
      refine ⟨fun s => lam' (e s), fun s => ?_, ?_, ?_⟩
      · dsimp [lam']
        split_ifs
        · exact mul_nonneg (hlam_nn b) (div_nonneg (le_of_lt hαβ_pos) (le_of_lt hα))
        · have : lam b * (β / α) ≤ lam a := by rw [← mul_div_assoc, div_le_iff₀ hα]; exact hcmp'
          linarith
        · exact hlam_nn (e s)
      · rw [Fintype.sum_equiv e _ lam' (fun _ => rfl)]
        have hdiff : ∑ s : Fin S.length, (lam' s - lam s) = 0 := by
          have hzero : ∀ s : Fin S.length, s ≠ a → s ≠ b → lam' s - lam s = 0 := fun s hsa hsb => by
            dsimp [lam']; simp [hsa, hsb]
          rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin S.length))) (fun s _ hs => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs; exact hzero s hs.1 hs.2)]
          rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton]
          dsimp [lam']; simp [hab]; field_simp [hα_ne]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      · intro k
        rw [Fintype.sum_equiv e _ (fun s => lam' s * vecOfInt Dv (if s = b then u else S[s]) k)]
        · rw [hlam_w k]
          have hdiff : ∑ s : Fin S.length,
              (lam' s * vecOfInt Dv (if s = b then u else S[s]) k - lam s * vecOfInt Dv S[s] k) = 0 := by
            have hzero : ∀ s : Fin S.length, s ≠ a → s ≠ b →
                lam' s * vecOfInt Dv (if s = b then u else S[s]) k - lam s * vecOfInt Dv S[s] k = 0 := fun s hsa hsb => by
              dsimp [lam']; simp [hsa, hsb]
            rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin S.length))) (fun s _ hs => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs; exact hzero s hs.1 hs.2)]
            rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton]
            dsimp [lam']; simp [hab, hu k]; field_simp [hαβ_ne, hα_ne]; ring
          rw [Finset.sum_sub_distrib] at hdiff; linarith
        · intro s
          by_cases hs : e s = b
          · have h1 : s.1 = b.1 := by simpa [e] using congrArg Fin.val hs
            have hget : (S.set b.1 u)[s] = u := by simp [List.getElem_set_self, h1]
            rw [hget, if_pos hs]
          · have h1 : b.1 ≠ s.1 := fun h => hs (Fin.ext (by simpa [e] using h.symm))
            have hget : (S.set b.1 u)[s] = S[e s] := by simp [List.getElem_set_ne h1, e]
            rw [hget, if_neg hs]

lemma coverTree_sound {n : ℕ} (hn : 2 ≤ n) (adj : Fin n → Fin n → Bool)
    (Dv : ℕ) (hDv : 0 < Dv) (leaves : NatBT LeafData)
    (hleaves : ∀ lid : ℕ, ∀ w : Fin n → ℝ,
      InConvHullNat Dv (leaves.get lid).verts w → HasSparseHalf adj w) :
    ∀ (tree : CoverTree) (S : List (List ℤ)),
      checkCoverTree n leaves S tree = true →
      ∀ w : Fin n → ℝ, (∀ i : Fin n, 0 ≤ w i) → w ⟨1, by omega⟩ ≤ w ⟨0, by omega⟩ →
      InConvHull Dv S w → HasSparseHalf adj w
  | .leaf lid, S, hchk, w, _, _, hw => by
      classical
      unfold checkCoverTree at hchk
      simp only [List.all_eq_true, List.any_eq_true, finRange_all_iff, beq_iff_eq] at hchk
      rcases hw with ⟨lam, hlam_nn, hlam_sum, hlam_w⟩
      let lv := (leaves.get lid).verts
      have hmap : ∀ s : Fin S.length, ∃ r : Fin lv.length,
          ∀ k : Fin n, vecOfNat Dv lv[r] k = vecOfInt Dv S[s] k := by
        intro s
        obtain ⟨u, hu_mem, hu_eq⟩ := hchk S[s] (List.getElem_mem s.2)
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu_mem
        refine ⟨⟨idx, hidx⟩, fun k => ?_⟩
        dsimp [vecOfNat, vecOfInt]
        have h1 : S[s.1].getD k.1 0 = (lv[idx].getD k.1 0 : ℤ) := hu_eq k (List.mem_finRange k)
        rw [h1]; push_cast; rfl
      let idxOf : Fin S.length → Fin lv.length := fun s => Classical.choose (hmap s)
      let lam' : Fin lv.length → ℝ := fun r => ∑ s : Fin S.length, if idxOf s = r then lam s else 0
      apply hleaves lid w
      refine ⟨lam', fun r => Finset.sum_nonneg fun s _ => by split_ifs <;> [exact hlam_nn s; exact le_rfl], ?_, ?_⟩
      · dsimp [lam']; rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; exact hlam_sum
      · intro k
        dsimp only [lam']; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, hlam_w k]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hite : ∀ r : Fin lv.length, (if idxOf s = r then lam s else 0) * vecOfNat Dv lv[r] k =
            if idxOf s = r then lam s * vecOfNat Dv lv[r] k else 0 := fun r => by split_ifs <;> ring
        dsimp only [lv] at hite ⊢
        simp only [Fin.getElem_fin] at hite ⊢
        simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact congrArg (lam s * ·) (Classical.choose_spec (hmap s) k).symm
  | .clipZero p child, S, hchk, w, hwnn, hwsym, hw => by
      classical
      unfold checkCoverTree at hchk
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hp_ok, hle0⟩, hchild⟩
      have hDvR : (0 : ℝ) < (Dv : ℝ) := by exact_mod_cast hDv
      have hpw_nn : 0 ≤ p.evalR hn w := by
        cases p with
        | coord c =>
            simp only [LinPred.evalR]
            split_ifs with hc
            · exact hwnn ⟨c, hc⟩
            · exact le_rfl
        | sym01 =>
            simp only [LinPred.evalR]; linarith
      rcases hw with ⟨lam, hlam_nn, hlam_sum, hlam_w⟩
      -- p.evalR hn w = sum_s lam s * (p.evalInt S[s] / Dv) <= 0, hence lam s = 0 whenever p.evalInt S[s] < 0
      have hpw_eq : p.evalR hn w = ∑ s : Fin S.length, lam s * ((p.evalInt S[s] : ℝ) / (Dv : ℝ)) := by
        cases p with
        | coord c =>
            have hc : c < n := by simpa using hp_ok
            simp only [LinPred.evalR, hc, ↓reduceDIte, hlam_w ⟨c, hc⟩, vecOfInt, LinPred.evalInt, listIntAt]
        | sym01 =>
            simp only [LinPred.evalR, hlam_w ⟨0, by omega⟩, hlam_w ⟨1, by omega⟩, ← Finset.sum_sub_distrib,
              LinPred.evalInt, listIntAt, vecOfInt]
            refine Finset.sum_congr rfl fun s _ => by push_cast; ring
      have hlam_zero : ∀ s : Fin S.length, p.evalInt S[s] ≠ 0 → lam s = 0 := by
        intro s hsne
        have hlt : p.evalInt S[s] < 0 := lt_of_le_of_ne (hle0 S[s] (List.getElem_mem s.2)) hsne
        have hneg_all : ∀ t : Fin S.length, 0 ≤ lam t * (-(p.evalInt S[t] : ℝ) / (Dv : ℝ)) := fun t => by
          have ht : (p.evalInt S[t] : ℝ) ≤ 0 := by exact_mod_cast hle0 S[t] (List.getElem_mem t.2)
          exact mul_nonneg (hlam_nn t) (div_nonneg (by linarith) (le_of_lt hDvR))
        have hsum_le : ∑ t : Fin S.length, lam t * (-(p.evalInt S[t] : ℝ) / (Dv : ℝ)) ≤ 0 := by
          have : (∑ t : Fin S.length, lam t * (-(p.evalInt S[t] : ℝ) / (Dv : ℝ))) = -p.evalR hn w := by
            rw [hpw_eq, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
          linarith
        have hs0 : lam s * (-(p.evalInt S[s] : ℝ) / (Dv : ℝ)) = 0 := by
          have h1 := Finset.single_le_sum (fun t _ => hneg_all t) (Finset.mem_univ s)
          linarith [hneg_all s]
        have hpos : 0 < -(p.evalInt S[s] : ℝ) / (Dv : ℝ) := by
          have : (p.evalInt S[s] : ℝ) < 0 := by exact_mod_cast hlt
          exact div_pos (by linarith) hDvR
        exact (mul_eq_zero.mp hs0).resolve_right (ne_of_gt hpos)
      -- Push remaining weights into S' = S.filter (p.evalInt == 0)
      let S' := S.filter (fun v => p.evalInt v == 0)
      have hmem' : ∀ s : Fin S.length, p.evalInt S[s.1] = 0 → ∃ r : Fin S'.length, S'[r] = S[s.1] := fun s hs => by
        have hm : S[s.1] ∈ S' := List.mem_filter.mpr ⟨List.getElem_mem s.2, by simp [hs]⟩
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hm
        exact ⟨⟨idx, hidx⟩, heq⟩
      let lam' : Fin S'.length → ℝ := fun r =>
        ∑ s : Fin S.length, if h : p.evalInt S[s.1] = 0 then if Classical.choose (hmem' s h) = r then lam s else 0 else 0
      apply coverTree_sound hn adj Dv hDv leaves hleaves child S' hchild w hwnn hwsym
      refine ⟨lam', fun r => Finset.sum_nonneg fun s _ => by split_ifs <;> [exact hlam_nn s; exact le_rfl; exact le_rfl], ?_, ?_⟩
      · dsimp [lam']; rw [Finset.sum_comm]
        have h1 : ∀ s : Fin S.length,
            (∑ r : Fin S'.length, if h : p.evalInt S[s.1] = 0 then
              if Classical.choose (hmem' s h) = r then lam s else 0 else 0) = lam s := fun s => by
          by_cases h : p.evalInt S[s.1] = 0
          · simp only [h, ↓reduceDIte, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          · simp only [h, ↓reduceDIte, Finset.sum_const_zero]
            exact (hlam_zero s h).symm
        simp_rw [h1]; exact hlam_sum
      · intro k
        dsimp [lam']; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, hlam_w k]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h : p.evalInt S[s.1] = 0
        · have hite : ∀ r : Fin S'.length,
              (if h' : p.evalInt S[s.1] = 0 then if Classical.choose (hmem' s h') = r then lam s else 0 else 0) * vecOfInt Dv S'[r] k =
              if Classical.choose (hmem' s h) = r then lam s * vecOfInt Dv S'[r] k else 0 := fun r => by
            simp only [h, ↓reduceDIte]; split_ifs <;> ring
          simp only [Fin.getElem_fin] at hite ⊢
          simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          exact congrArg (fun v => lam s * vecOfInt Dv v k) (Classical.choose_spec (hmem' s h)).symm
        · simp only [h, ↓reduceDIte, zero_mul, Finset.sum_const_zero, hlam_zero s h]
  | .clipSplit p a b u left right, S, hchk, w, hwnn, hwsym, hw => by
      unfold checkCoverTree at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, finRange_all_iff, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨_, ha⟩, hb⟩, ⟨⟨⟨⟨hfa, hfb⟩, hu_eq⟩, hleft⟩, hright⟩⟩
      have hDvNe : (Dv : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hDv)
      let faI : ℤ := -p.evalInt (S.getD a [])
      let fbI : ℤ := p.evalInt (S.getD b [])
      have hfaR : (0 : ℝ) < (faI : ℝ) := by exact_mod_cast hfa
      have hfbR : (0 : ℝ) < (fbI : ℝ) := by exact_mod_cast hfb
      let aF : Fin S.length := ⟨a, ha⟩
      let bF : Fin S.length := ⟨b, hb⟩
      have huR : ∀ k : Fin n, vecOfInt Dv u k =
          ((faI : ℝ) * vecOfInt Dv S[bF] k + (fbI : ℝ) * vecOfInt Dv S[aF] k) / ((faI : ℝ) + (fbI : ℝ)) := by
        intro k
        have hSa : S.getD a [] = S[aF] := by simp [aF, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
        have hSb : S.getD b [] = S[bF] := by simp [bF, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
        have hk := hu_eq k
        rw [hSa, hSb] at hk
        have hcast : (((faI + fbI) * listIntAt u k.1 : ℤ) : ℝ) =
            ((faI * listIntAt S[bF] k.1 + fbI * listIntAt S[aF] k.1 : ℤ) : ℝ) := by
          dsimp only [faI, fbI]; rw [hSa, hSb]; exact_mod_cast hk
        push_cast at hcast
        dsimp [vecOfInt, listIntAt] at hcast ⊢
        field_simp [hDvNe, ne_of_gt (add_pos hfaR hfbR)]; linarith
      rcases inConvHull_set_combo Dv S aF bF u w (faI : ℝ) (fbI : ℝ) hfaR hfbR huR hw with hwL | hwR
      · exact coverTree_sound hn adj Dv hDv leaves hleaves left (S.set a u) hleft w hwnn hwsym hwL
      · exact coverTree_sound hn adj Dv hDv leaves hleaves right (S.set b u) hright w hwnn hwsym hwR
  | .bisect a b mid left right, S, hchk, w, hwnn, hwsym, hw => by
      unfold checkCoverTree at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, finRange_all_iff, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨ha, hb⟩, ⟨⟨hmid_eq, hleft⟩, hright⟩⟩
      have hDvNe : (Dv : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hDv)
      let aF : Fin S.length := ⟨a, ha⟩
      let bF : Fin S.length := ⟨b, hb⟩
      have hmidR : ∀ k : Fin n, vecOfInt Dv mid k =
          ((1 : ℝ) * vecOfInt Dv S[bF] k + (1 : ℝ) * vecOfInt Dv S[aF] k) / ((1 : ℝ) + (1 : ℝ)) := by
        intro k
        have hSa : S.getD a [] = S[aF] := by simp [aF, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
        have hSb : S.getD b [] = S[bF] := by simp [bF, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
        have hk := hmid_eq k
        rw [hSa, hSb] at hk
        have hcast : ((2 * listIntAt mid k.1 : ℤ) : ℝ) =
            ((listIntAt S[aF] k.1 + listIntAt S[bF] k.1 : ℤ) : ℝ) := by exact_mod_cast hk
        push_cast at hcast
        dsimp [vecOfInt, listIntAt] at hcast ⊢
        field_simp [hDvNe]; linarith
      rcases inConvHull_set_combo Dv S ⟨a, ha⟩ ⟨b, hb⟩ mid w 1 1 zero_lt_one zero_lt_one hmidR hw with hwL | hwR
      · exact coverTree_sound hn adj Dv hDv leaves hleaves left (S.set a mid) hleft w hwnn hwsym hwL
      · exact coverTree_sound hn adj Dv hDv leaves hleaves right (S.set b mid) hright w hwnn hwsym hwR

/- ### Step D: Pure-Integer Leaf Certification (`PURE_LP` and Zero-`N` `PSD_NONNEG`) -/

def dotListNat : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => (if a == 0 then 0 else a * b) + dotListNat as bs
  | _, _ => 0

private lemma dotListNat_eq_sum :
    ∀ (n : ℕ) (xs ys : List ℕ), xs.length = n → ys.length = n →
      dotListNat xs ys = ∑ i : Fin n, xs.getD i.1 0 * ys.getD i.1 0
  | 0, [], [], _, _ => rfl
  | n + 1, a :: as, b :: bs, hx, hy => by
      simp only [List.length_cons, Nat.succ.injEq] at hx hy
      rw [dotListNat, dotListNat_eq_sum n as bs hx hy, Fin.sum_univ_succ]
      have ha : (if a == 0 then 0 else a * b) = a * b := by
        by_cases h : a = 0 <;> simp [h]
      rw [ha]; rfl

def checkRowPair (n : ℕ) (adj : Fin n → Fin n → Bool) (pair : List ℕ × List ℕ) : Bool :=
  (pair.1.length == n) && (pair.2.length == n) &&
  (List.finRange n).all (fun u =>
    listNatAt pair.2 u.1 ==
      (List.finRange n).foldl (fun acc v =>
        if adj u v then acc + listNatAt pair.1 v.1 else acc) 0)

def checkRowBT (n : ℕ) (adj : Fin n → Fin n → Bool) (rowBT : NatBT (List ℕ × List ℕ)) : Bool :=
  rowBT.all (checkRowPair n adj)

def listNatSum : List ℕ → ℕ
  | [] => 0
  | a :: t => a + listNatSum t

private lemma listNatSum_eq_sum :
    ∀ (n : ℕ) (xs : List ℕ), xs.length = n → listNatSum xs = ∑ i : Fin n, xs.getD i.1 0
  | 0, [], _ => rfl
  | n + 1, a :: t, hx => by
      simp only [List.length_cons, Nat.succ.injEq] at hx
      rw [listNatSum, listNatSum_eq_sum n t hx, Fin.sum_univ_succ]; rfl

def rrDot (R : List (List ℤ)) (s t : ℕ) : ℤ :=
  let rs := R.getD s []
  let rt := R.getD t []
  let m := Nat.min s t + 1
  (List.finRange m).foldl (fun acc k => acc + listIntAt rs k.1 * listIntAt rt k.1) 0

def mqEntry (Dv : ℕ) (rowBT : NatBT (List ℕ × List ℕ)) (W : ℕ) (wts : List ℕ)
    (tidx : List (List ℕ)) (s t : ℕ) : ℤ :=
  let eSum : ℕ := (wts.zip tidx).foldl (fun acc p =>
    let r1 := (rowBT.get (p.2.getD s 0)).1
    let m2 := (rowBT.get (p.2.getD t 0)).2
    acc + p.1 * dotListNat r1 m2) 0
  (2 * W * Dv * Dv : ℤ) - (50 * eSum : ℤ)

def checkLeaf (n Dv SR : ℕ) (rowBT : NatBT (List ℕ × List ℕ)) (leaf : LeafData) : Bool :=
  let K := leaf.verts.length
  let W := listNatSum leaf.wts
  (0 < K) && (0 < W) && (leaf.wts.length == leaf.tidx.length) &&
  (leaf.wts.all (fun w => 0 < w)) &&
  -- Check row bounds and half-mass
  (leaf.tidx.all (fun tc =>
    (tc.length == K) &&
    (List.finRange K).all (fun s =>
      let row := (rowBT.get (tc.getD s.1 0)).1
      let vs := leaf.verts.getD s.1 []
      (listNatSum row == Dv / 2) &&
      (List.finRange n).all (fun i => listNatAt row i.1 ≤ listNatAt vs i.1)))) &&
  -- Precompute upper-triangular MQ entries once
  (let mqUpper : List (List ℤ) :=
     (List.finRange K).map (fun s =>
       (List.finRange (K - s.1)).map (fun dt =>
         mqEntry Dv rowBT W leaf.wts leaf.tidx s.1 (s.1 + dt.1)))
   let mqAt (s t : ℕ) : ℤ :=
     if s ≤ t then (mqUpper.getD s []).getD (t - s) 0
     else (mqUpper.getD t []).getD (s - t) 0
   match leaf.rOpt with
   | none =>
       (List.finRange K).all (fun s =>
         (List.finRange (K - s.1)).all (fun dt => 0 ≤ mqAt s.1 (s.1 + dt.1)))
   | some R =>
       let sr2 : ℤ := (SR : ℤ) * (SR : ℤ)
       let scR : ℤ := (100 * W * Dv * Dv : ℤ)
       (R.length == K) &&
       (List.finRange K).all (fun s =>
         let sDiag : ℤ := sr2 * mqAt s.1 s.1 - scR * rrDot R s.1 s.1
         let negSum : ℤ := (List.finRange K).foldl (fun acc t =>
           if t.1 == s.1 then acc
           else
             let sv : ℤ := sr2 * mqAt s.1 t.1 - scR * rrDot R s.1 t.1
             if sv < 0 then acc + (-sv) else acc) 0
         negSum ≤ sDiag))

private lemma foldl_zip_eq_sum {α β : Type} (l1 : List α) (l2 : List β) (hlen : l1.length = l2.length)
    (f : α → β → ℕ) :
    (l1.zip l2).foldl (fun acc p => acc + f p.1 p.2) 0 =
      ∑ c : Fin l1.length, f l1[c] (l2[c.1]'(hlen ▸ c.2)) := by
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => simp
      | cons _ _ => simp at hlen
  | cons a t1 ih =>
      cases l2 with
      | nil => simp at hlen
      | cons b t2 =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.zip_cons_cons, List.foldl_cons, zero_add]
          rw [foldl_add_eq_sum]
          have ih' := ih t2 hlen
          rw [foldl_add_eq_sum, zero_add] at ih'
          rw [ih']; symm; exact Fin.sum_univ_succ _

/-- Elementary quadratic-form nonnegativity from negative-off-diagonal diagonal dominance:
if `S` is symmetric and `S s s >= sum_{t != s} max(0, -S s t)` for every `s`, then
`sum_s sum_t x s * x t * S s t >= 0` for every `x >= 0`. -/
private lemma quad_nonneg_of_neg_diag_dom {K : ℕ} (S : Fin K → Fin K → ℝ)
    (hSym : ∀ s t, S s t = S t s)
    (hDom : ∀ s : Fin K, (∑ t : Fin K, if t = s then 0 else max 0 (-S s t)) ≤ S s s)
    (x : Fin K → ℝ) (hx : ∀ s, 0 ≤ x s) :
    0 ≤ ∑ s : Fin K, ∑ t : Fin K, x s * x t * S s t := by
  let a : Fin K → Fin K → ℝ := fun s t => if t = s then 0 else max 0 (-S s t)
  let b : Fin K → Fin K → ℝ := fun s t => if t = s then 0 else max 0 (S s t)
  have ha_nn : ∀ s t, 0 ≤ a s t := fun s t => by dsimp [a]; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
  have hb_nn : ∀ s t, 0 ≤ b s t := fun s t => by dsimp [b]; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
  have ha_sym : ∀ s t, a s t = a t s := fun s t => by
    dsimp [a]; by_cases h : t = s
    · subst h; simp
    · simp [h, Ne.symm h, hSym s t]
  have hdecomp : ∀ s t : Fin K, t ≠ s → S s t = b s t - a s t := fun s t hts => by
    dsimp [a, b]; simp only [hts, ↓reduceIte]
    by_cases h : 0 ≤ S s t
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · push Not at h; rw [max_eq_left (le_of_lt h), max_eq_right (by linarith)]; ring
  -- Identity: sum_{s,t} x_s x_t S_{st} = sum_s (S_{ss} - sum_t a_{st}) x_s^2 + (1/2) sum_{s,t} a_{st} (x_s - x_t)^2 + sum_{s,t} b_{st} x_s x_t
  have hid : (∑ s : Fin K, ∑ t : Fin K, x s * x t * S s t) =
      (∑ s : Fin K, (S s s - ∑ t : Fin K, a s t) * (x s) ^ 2) +
      (1 / 2 : ℝ) * (∑ s : Fin K, ∑ t : Fin K, a s t * (x s - x t) ^ 2) +
      (∑ s : Fin K, ∑ t : Fin K, b s t * (x s * x t)) := by
    have hsq : (1 / 2 : ℝ) * (∑ s : Fin K, ∑ t : Fin K, a s t * (x s - x t) ^ 2) =
        (∑ s : Fin K, (∑ t : Fin K, a s t) * (x s) ^ 2) - ∑ s : Fin K, ∑ t : Fin K, a s t * (x s * x t) := by
      have hexp : (∑ s : Fin K, ∑ t : Fin K, a s t * (x s - x t) ^ 2) =
          (∑ s : Fin K, ∑ t : Fin K, a s t * (x s) ^ 2) +
          (∑ s : Fin K, ∑ t : Fin K, a s t * (x t) ^ 2) -
          2 * (∑ s : Fin K, ∑ t : Fin K, a s t * (x s * x t)) := by
        have hpt : ∀ s t : Fin K, a s t * (x s - x t) ^ 2 =
            a s t * (x s) ^ 2 + a s t * (x t) ^ 2 - 2 * (a s t * (x s * x t)) := fun s t => by ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hswap : (∑ s : Fin K, ∑ t : Fin K, a s t * (x t) ^ 2) =
          ∑ s : Fin K, ∑ t : Fin K, a s t * (x s) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [ha_sym]
      rw [hexp, hswap]
      have hfact : (∑ s : Fin K, ∑ t : Fin K, a s t * (x s) ^ 2) =
          ∑ s : Fin K, (∑ t : Fin K, a s t) * (x s) ^ 2 :=
        Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_mul]
      rw [hfact]; ring
    rw [hsq]
    have hdiag_split : (∑ s : Fin K, ∑ t : Fin K, x s * x t * S s t) =
        (∑ s : Fin K, S s s * (x s) ^ 2) +
        (∑ s : Fin K, ∑ t : Fin K, (b s t - a s t) * (x s * x t)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hinner : (∑ t : Fin K, x s * x t * S s t) =
          x s * x s * S s s + ∑ t : Fin K, if t = s then 0 else x s * x t * S s t := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_erase.mp ht).1]
      rw [hinner]
      have hmatch : (∑ t : Fin K, if t = s then 0 else x s * x t * S s t) =
          ∑ t : Fin K, (b s t - a s t) * (x s * x t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hts : t = s
        · subst hts; dsimp [a, b]; simp
        · simp only [hts, ↓reduceIte, hdecomp s t hts]; ring
      rw [hmatch]; ring
    rw [hdiag_split]
    have h1 : (∑ s : Fin K, (S s s - ∑ t : Fin K, a s t) * (x s) ^ 2) +
        (∑ s : Fin K, (∑ t : Fin K, a s t) * (x s) ^ 2) = ∑ s : Fin K, S s s * (x s) ^ 2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
    have h2 : (∑ s : Fin K, ∑ t : Fin K, (b s t - a s t) * (x s * x t)) =
        (∑ s : Fin K, ∑ t : Fin K, b s t * (x s * x t)) -
        (∑ s : Fin K, ∑ t : Fin K, a s t * (x s * x t)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  rw [hid]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun s _ => mul_nonneg (sub_nonneg.mpr (hDom s)) (sq_nonneg _)
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ =>
      mul_nonneg (ha_nn s t) (sq_nonneg _))
  · exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ =>
      mul_nonneg (hb_nn s t) (mul_nonneg (hx s) (hx t))

/-- Master leaf soundness theorem: if `checkRowBT` and `checkLeaf` pass by `decide`, then
every weight vector `w` in the convex hull of `leaf.verts / Dv` has a fractional half of
undirected edge energy at most `1 / 50`. -/
lemma leaf_cert_sound {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hadj_sym : ∀ i j : Fin n, adj i j = adj j i)
    (Dv SR : ℕ) (hDv : 0 < Dv) (hDv_even : Dv % 2 = 0) (hSR : 0 < SR)
    (rowBT : NatBT (List ℕ × List ℕ)) (hRowBT : checkRowBT n adj rowBT = true)
    (leaf : LeafData) (hLeaf : checkLeaf n Dv SR rowBT leaf = true)
    (w : Fin n → ℝ) (hw : InConvHullNat Dv leaf.verts w) :
    HasSparseHalf adj w := by
  classical
  rcases hw with ⟨lam, hlam_nn, hlam_sum, hlam_w⟩
  have hDvR : (0 : ℝ) < (Dv : ℝ) := by exact_mod_cast hDv
  have hDvNe : (Dv : ℝ) ≠ 0 := ne_of_gt hDvR
  have hSRpos : (0 : ℝ) < (SR : ℝ) := by exact_mod_cast hSR
  -- Unpack rowBT property
  have hrow_ok : ∀ idx : ℕ,
      (rowBT.get idx).1.length = n ∧ (rowBT.get idx).2.length = n ∧
      ∀ u : Fin n, listNatAt (rowBT.get idx).2 u.1 =
        ∑ v : Fin n, if adj u v then listNatAt (rowBT.get idx).1 v.1 else 0 := by
    intro idx
    have h := NatBT.all_get rowBT hRowBT idx
    unfold checkRowPair at h
    simp only [Bool.and_eq_true, beq_iff_eq, finRange_all_iff] at h
    refine ⟨h.1.1, h.1.2, fun u => ?_⟩
    have hu := h.2 u
    have hfold : (List.finRange n).foldl (fun acc v =>
        if adj u v then acc + listNatAt (rowBT.get idx).1 v.1 else acc) 0 =
        ∑ v : Fin n, if adj u v then listNatAt (rowBT.get idx).1 v.1 else 0 := by
      have heq : (fun (acc : ℕ) (v : Fin n) => if adj u v then acc + listNatAt (rowBT.get idx).1 v.1 else acc) =
          (fun acc v => acc + if adj u v then listNatAt (rowBT.get idx).1 v.1 else 0) := by
        funext acc v; split_ifs <;> simp
      rw [heq, finRange_foldl_eq_sum]
    rwa [hfold] at hu
  -- dotListNat r1 m2 = exact bilinear adjacency form (and symmetric!)
  have hdot_eq : ∀ i1 i2 : ℕ,
      (dotListNat (rowBT.get i1).1 (rowBT.get i2).2 : ℝ) =
        ∑ u : Fin n, ∑ v : Fin n, if adj u v then
          (listNatAt (rowBT.get i1).1 u.1 : ℝ) * (listNatAt (rowBT.get i2).1 v.1 : ℝ) else 0 := by
    intro i1 i2
    have h1 := hrow_ok i1; have h2 := hrow_ok i2
    rw [dotListNat_eq_sum n _ _ h1.1 h2.2.1]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    have hm2 : ((rowBT.get i2).2.getD u.1 0 : ℝ) =
        ∑ v : Fin n, if adj u v then (listNatAt (rowBT.get i2).1 v.1 : ℝ) else 0 := by
      have hnat := h2.2.2 u
      dsimp [listNatAt] at hnat
      rw [hnat]; push_cast
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp [listNatAt]
    rw [hm2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> [rfl; simp]
  have hdot_sym : ∀ i1 i2 : ℕ, dotListNat (rowBT.get i1).1 (rowBT.get i2).2 =
      dotListNat (rowBT.get i2).1 (rowBT.get i1).2 := by
    intro i1 i2
    have hR : (dotListNat (rowBT.get i1).1 (rowBT.get i2).2 : ℝ) =
        (dotListNat (rowBT.get i2).1 (rowBT.get i1).2 : ℝ) := by
      rw [hdot_eq, hdot_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        rw [hadj_sym v u]; split_ifs <;> ring
    exact_mod_cast hR
  -- Unpack checkLeaf
  let K := leaf.verts.length
  let W := listNatSum leaf.wts
  unfold checkLeaf at hLeaf
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hLeaf
  rcases hLeaf with ⟨⟨⟨⟨⟨hKpos, hWpos⟩, hlen_wt⟩, hwts_pos⟩, hbounds⟩, henergy⟩
  -- Wait: check grouping of && in checkLeaf (5 &&'s before match)
  -- Let's match exact associativity cleanly!
  have hWposR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWpos
  have hW_sum : (∑ c : Fin leaf.wts.length, (leaf.wts[c] : ℝ)) = (W : ℝ) := by
    have hnat := listNatSum_eq_sum leaf.wts.length leaf.wts rfl
    have hcast : ((listNatSum leaf.wts : ℕ) : ℝ) = ((∑ c : Fin leaf.wts.length, leaf.wts.getD c.1 0 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    dsimp only [W]; rw [hcast]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c.2]
  -- Define candidate fractional halves f_c for c : Fin leaf.wts.length
  let TidxAt : Fin leaf.wts.length → Fin K → ℕ := fun c s =>
    (leaf.tidx[c.1]'(hlen_wt ▸ c.2)).getD s.1 0
  let fCand : Fin leaf.wts.length → Fin n → ℝ := fun c i =>
    ∑ s : Fin K, lam s * vecOfNat Dv (rowBT.get (TidxAt c s)).1 i
  -- Check each fCand c is a valid fractional half of w
  have hf_valid : ∀ c : Fin leaf.wts.length,
      (∀ i : Fin n, 0 ≤ fCand c i ∧ fCand c i ≤ w i) ∧ (∑ i : Fin n, fCand c i = 1 / 2) := by
    intro c
    have htc := hbounds (leaf.tidx[c.1]'(hlen_wt ▸ c.2)) (List.getElem_mem _)
    refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
    · exact Finset.sum_nonneg fun s _ =>
        mul_nonneg (hlam_nn s) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hDvR))
    · rw [hlam_w i]
      refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hlam_nn s)
      have hle := (htc.2 s (List.mem_finRange s)).2 i (List.mem_finRange i)
      have hvs : leaf.verts.getD s.1 [] = leaf.verts[s] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem s.2]
      rw [hvs] at hle
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt hDvR)
    · dsimp only [fCand]; rw [Finset.sum_comm]
      have hinner : ∀ s : Fin K, (∑ i : Fin n, lam s * vecOfNat Dv (rowBT.get (TidxAt c s)).1 i) = lam s * (1 / 2) := by
        intro s
        rw [← Finset.mul_sum]
        congr 1
        dsimp [vecOfNat]
        rw [← Finset.sum_div]
        have hsum_nat := listNatSum_eq_sum n (rowBT.get (TidxAt c s)).1 (hrow_ok (TidxAt c s)).1
        have hhalf : listNatSum (rowBT.get (TidxAt c s)).1 = Dv / 2 := (htc.2 s (List.mem_finRange s)).1
        have hsumR : (∑ i : Fin n, ((rowBT.get (TidxAt c s)).1.getD i.1 0 : ℝ)) = (Dv : ℝ) / 2 := by
          have h2 : 2 * (Dv / 2) = Dv := by omega
          have h1 : (∑ i : Fin n, ((rowBT.get (TidxAt c s)).1.getD i.1 0 : ℝ)) = ((Dv / 2 : ℕ) : ℝ) := by
            have hc : ((∑ i : Fin n, (rowBT.get (TidxAt c s)).1.getD i.1 0 : ℕ) : ℝ) = ((Dv / 2 : ℕ) : ℝ) := by
              exact_mod_cast (hsum_nat.symm.trans hhalf)
            push_cast at hc; exact hc
          rw [h1]
          have h2R : (2 : ℝ) * ((Dv / 2 : ℕ) : ℝ) = (Dv : ℝ) := by exact_mod_cast h2
          linarith
        rw [hsumR]; field_simp [hDvNe]
      simp_rw [hinner]; rw [← Finset.sum_mul, hlam_sum, one_mul]
  -- Define real matrix MQ(s, t) = mqEntry Dv rowBT W leaf.wts leaf.tidx s t
  let MQ : Fin K → Fin K → ℝ := fun s t => (mqEntry Dv rowBT W leaf.wts leaf.tidx s.1 t.1 : ℝ)
  have hMQ_sym : ∀ s t : Fin K, MQ s t = MQ t s := by
    intro s t
    dsimp [MQ, mqEntry]
    congr 1; congr 1; congr 1; congr 1
    rw [foldl_zip_eq_sum leaf.wts leaf.tidx hlen_wt (fun w tc => w * dotListNat (rowBT.get (tc.getD s.1 0)).1 (rowBT.get (tc.getD t.1 0)).2),
        foldl_zip_eq_sum leaf.wts leaf.tidx hlen_wt (fun w tc => w * dotListNat (rowBT.get (tc.getD t.1 0)).1 (rowBT.get (tc.getD s.1 0)).2)]
    refine Finset.sum_congr rfl fun c _ => by rw [hdot_sym]
  -- Algebraic identity: sum_{s,t} lam s * lam t * MQ s t = 100 * W * Dv^2 * (1/50 - sum_c (wt_c / W) * quadEnergy adj (fCand c))
  have hquad_id : (∑ s : Fin K, ∑ t : Fin K, lam s * lam t * MQ s t) =
      (100 * (W : ℝ) * (Dv : ℝ) ^ 2) *
        (1 / 50 - (∑ c : Fin leaf.wts.length, (leaf.wts[c] : ℝ) * quadEnergy adj (fCand c)) / (W : ℝ)) := by
    have hMQ_exp : ∀ s t : Fin K, MQ s t =
        2 * (W : ℝ) * (Dv : ℝ) ^ 2 -
        50 * ∑ c : Fin leaf.wts.length, (leaf.wts[c] : ℝ) *
          (∑ u : Fin n, ∑ v : Fin n, if adj u v then
            (listNatAt (rowBT.get (TidxAt c s)).1 u.1 : ℝ) *
            (listNatAt (rowBT.get (TidxAt c t)).1 v.1 : ℝ) else 0) := by
      intro s t
      dsimp [MQ, mqEntry]
      rw [foldl_zip_eq_sum leaf.wts leaf.tidx hlen_wt (fun w tc => w * dotListNat (rowBT.get (tc.getD s.1 0)).1 (rowBT.get (tc.getD t.1 0)).2)]
      push_cast
      have h1 : (2 : ℝ) * (W : ℝ) * (Dv : ℝ) * (Dv : ℝ) = 2 * (W : ℝ) * (Dv : ℝ) ^ 2 := by ring
      rw [h1]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun c _ => by rw [hdot_eq]; rfl
    simp_rw [hMQ_exp, mul_sub, Finset.sum_sub_distrib]
    have hconst : (∑ s : Fin K, ∑ t : Fin K, lam s * lam t * (2 * (W : ℝ) * (Dv : ℝ) ^ 2)) =
        2 * (W : ℝ) * (Dv : ℝ) ^ 2 := by
      have h1 : ∀ s : Fin K, (∑ t : Fin K, lam s * lam t * (2 * (W : ℝ) * (Dv : ℝ) ^ 2)) =
          lam s * (2 * (W : ℝ) * (Dv : ℝ) ^ 2) := fun s => by
        have h2 : ∀ t : Fin K, lam s * lam t * (2 * (W : ℝ) * (Dv : ℝ) ^ 2) =
            lam t * (lam s * (2 * (W : ℝ) * (Dv : ℝ) ^ 2)) := fun t => by ring
        simp_rw [h2]; rw [← Finset.sum_mul, hlam_sum, one_mul]
      simp_rw [h1]; rw [← Finset.sum_mul, hlam_sum, one_mul]
    have hvar : (∑ s : Fin K, ∑ t : Fin K, lam s * lam t *
        (50 * ∑ c : Fin leaf.wts.length, (leaf.wts[c] : ℝ) *
          (∑ u : Fin n, ∑ v : Fin n, if adj u v then
            (listNatAt (rowBT.get (TidxAt c s)).1 u.1 : ℝ) *
            (listNatAt (rowBT.get (TidxAt c t)).1 v.1 : ℝ) else 0))) =
        100 * (Dv : ℝ) ^ 2 * ∑ c : Fin leaf.wts.length, (leaf.wts[c] : ℝ) * quadEnergy adj (fCand c) := by
      -- Swap (s, t) inside c, and expand quadEnergy adj (fCand c)
      have hswap : (∑ s : Fin K, ∑ t : Fin K, lam s * lam t *
          (50 * ∑ c : Fin leaf.wts.length, (leaf.wts[c] : ℝ) *
            (∑ u : Fin n, ∑ v : Fin n, if adj u v then
              (listNatAt (rowBT.get (TidxAt c s)).1 u.1 : ℝ) *
              (listNatAt (rowBT.get (TidxAt c t)).1 v.1 : ℝ) else 0))) =
          50 * ∑ c : Fin leaf.wts.length, (leaf.wts[c] : ℝ) *
            (∑ s : Fin K, ∑ t : Fin K, lam s * lam t *
              (∑ u : Fin n, ∑ v : Fin n, if adj u v then
                (listNatAt (rowBT.get (TidxAt c s)).1 u.1 : ℝ) *
                (listNatAt (rowBT.get (TidxAt c t)).1 v.1 : ℝ) else 0)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext t
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
      rw [hswap, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      -- Show sum_{s,t} lam s lam t (sum_{u,v} adj u v T_s[u] T_t[v]) = 2 * Dv^2 * quadEnergy adj (fCand c)
      have hqe : 2 * (Dv : ℝ) ^ 2 * quadEnergy adj (fCand c) =
          ∑ s : Fin K, ∑ t : Fin K, lam s * lam t *
            (∑ u : Fin n, ∑ v : Fin n, if adj u v then
              (listNatAt (rowBT.get (TidxAt c s)).1 u.1 : ℝ) *
              (listNatAt (rowBT.get (TidxAt c t)).1 v.1 : ℝ) else 0) := by
        unfold quadEnergy
        have hsimp : 2 * (Dv : ℝ) ^ 2 * ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
            if adj u v then fCand c u * fCand c v else 0) =
            ∑ u : Fin n, ∑ v : Fin n, if adj u v then ((Dv : ℝ) * fCand c u) * ((Dv : ℝ) * fCand c v) else 0 := by
          rw [← mul_assoc, show 2 * (Dv : ℝ) ^ 2 * (1 / 2 : ℝ) = (Dv : ℝ) ^ 2 by ring, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        rw [hsimp]
        have hDf : ∀ u : Fin n, (Dv : ℝ) * fCand c u =
            ∑ s : Fin K, lam s * (listNatAt (rowBT.get (TidxAt c s)).1 u.1 : ℝ) := fun u => by
          dsimp [fCand, vecOfNat, listNatAt]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by field_simp [hDvNe]
        simp_rw [hDf]
        -- Expand product of sums and commute sums
        have hprod : ∀ u v : Fin n,
            (if adj u v then (∑ s : Fin K, lam s * (listNatAt (rowBT.get (TidxAt c s)).1 u.1 : ℝ)) *
              (∑ t : Fin K, lam t * (listNatAt (rowBT.get (TidxAt c t)).1 v.1 : ℝ)) else 0) =
            ∑ s : Fin K, ∑ t : Fin K, lam s * lam t *
              (if adj u v then (listNatAt (rowBT.get (TidxAt c s)).1 u.1 : ℝ) *
                (listNatAt (rowBT.get (TidxAt c t)).1 v.1 : ℝ) else 0) := fun u v => by
          by_cases huv : adj u v = true
          · rw [if_pos huv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by rw [if_pos huv]; ring
          · simp [huv]
        simp_rw [hprod]
        -- Commute (u, v) and (s, t)
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext v
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext v
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp_rw [← Finset.mul_sum]
      rw [← hqe]; ring
    rw [hconst, hvar]
    have hWne : (W : ℝ) ≠ 0 := ne_of_gt hWposR
    field_simp [hWne]; ring
  -- Helper: mqAt matches mqEntry
  let mqUpper : List (List ℤ) :=
    (List.finRange K).map (fun s =>
      (List.finRange (K - s.1)).map (fun dt =>
        mqEntry Dv rowBT W leaf.wts leaf.tidx s.1 (s.1 + dt.1)))
  let mqAt : ℕ → ℕ → ℤ := fun s t =>
    if s ≤ t then (mqUpper.getD s []).getD (t - s) 0
    else (mqUpper.getD t []).getD (s - t) 0
  have hmqAt_eq : ∀ s t : Fin K, (mqAt s.1 t.1 : ℝ) = MQ s t := by
    have hupper : ∀ (a b : Fin K), a.1 ≤ b.1 →
        (mqUpper.getD a.1 []).getD (b.1 - a.1) 0 = mqEntry Dv rowBT W leaf.wts leaf.tidx a.1 b.1 := by
      intro a b hab
      have hlen1 : mqUpper.length = K := by simp [mqUpper]
      have ha_lt : a.1 < mqUpper.length := hlen1.symm ▸ a.2
      have h1 : mqUpper.getD a.1 [] = mqUpper[a.1]'ha_lt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt]
      rw [h1]
      have hrow : mqUpper[a.1]'ha_lt = (List.finRange (K - a.1)).map (fun dt =>
          mqEntry Dv rowBT W leaf.wts leaf.tidx a.1 (a.1 + dt.1)) := by
        dsimp only [mqUpper]
        rw [List.getElem_map]
        have hfr : (List.finRange K)[a.1]'(by simp [a.2]) = a := Fin.ext (by simp)
        rw [hfr]
      rw [hrow]
      have hdt : b.1 - a.1 < K - a.1 := by omega
      have hlen2 : ((List.finRange (K - a.1)).map (fun dt =>
          mqEntry Dv rowBT W leaf.wts leaf.tidx a.1 (a.1 + dt.1))).length = K - a.1 := by simp
      have hdt_lt : b.1 - a.1 < ((List.finRange (K - a.1)).map (fun dt =>
          mqEntry Dv rowBT W leaf.wts leaf.tidx a.1 (a.1 + dt.1))).length := hlen2.symm ▸ hdt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdt_lt]
      simp only [Option.getD_some, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      congr 1; omega
    intro s t
    dsimp [mqAt]
    split_ifs with hst
    · rw [hupper s t hst]
    · rw [hupper t s (by omega)]; exact hMQ_sym t s
  -- Prove 0 <= sum_{s,t} lam s * lam t * MQ s t from henergy
  have hMQ_quad_nn : 0 ≤ ∑ s : Fin K, ∑ t : Fin K, lam s * lam t * MQ s t := by
    cases hopt : leaf.rOpt with
    | none =>
        rw [hopt] at henergy
        simp only [finRange_all_iff, decide_eq_true_eq] at henergy
        refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ =>
          mul_nonneg (mul_nonneg (hlam_nn s) (hlam_nn t)) ?_
        by_cases hst : s.1 ≤ t.1
        · have hdt : t.1 - s.1 < K - s.1 := by omega
          have hge := henergy s ⟨t.1 - s.1, hdt⟩
          have hadd : s.1 + (t.1 - s.1) = t.1 := by omega
          rw [hadd] at hge
          rw [← hmqAt_eq s t]; exact_mod_cast hge
        · have hdt : s.1 - t.1 < K - t.1 := by omega
          have hge := henergy t ⟨s.1 - t.1, hdt⟩
          have hadd : t.1 + (s.1 - t.1) = s.1 := by omega
          rw [hadd] at hge
          rw [hMQ_sym s t, ← hmqAt_eq t s]; exact_mod_cast hge
    | some R =>
        rw [hopt] at henergy
        simp only [Bool.and_eq_true, beq_iff_eq, finRange_all_iff, decide_eq_true_eq] at henergy
        rcases henergy with ⟨_, hdom_int⟩
        -- Define real S(s, t) = SR^2 * MQ s t - 100 * W * Dv^2 * (sum_{k : Fin K} rVal s k * rVal t k)
        let rVal : Fin K → Fin K → ℝ := fun s k =>
          if k.1 ≤ s.1 then (listIntAt (R.getD s.1 []) k.1 : ℝ) else 0
        have hrr_eq : ∀ s t : Fin K, (rrDot R s.1 t.1 : ℝ) = ∑ k : Fin K, rVal s k * rVal t k := by
          intro s t
          dsimp [rrDot]
          rw [finRange_foldl_eq_sum]
          push_cast
          let m := Nat.min s.1 t.1 + 1
          have hmK : m ≤ K := by
            have hs := s.2; have ht := t.2
            have hmin_def : Nat.min s.1 t.1 = if s.1 ≤ t.1 then s.1 else t.1 := rfl
            dsimp only [m]; rw [hmin_def]; split_ifs <;> omega
          have hfilt : (∑ k : Fin K, rVal s k * rVal t k) =
              ∑ k ∈ (Finset.univ : Finset (Fin K)).filter (fun k => k.1 < m),
                (listIntAt (R.getD s.1 []) k.1 : ℝ) * (listIntAt (R.getD t.1 []) k.1 : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [rVal, m]
            have hmin_def : Nat.min s.1 t.1 = if s.1 ≤ t.1 then s.1 else t.1 := rfl
            by_cases h1 : k.1 ≤ s.1 <;> by_cases h2 : k.1 ≤ t.1
            · have hlt : k.1 < Nat.min s.1 t.1 + 1 := by rw [hmin_def]; split_ifs <;> omega
              simp [h1, h2, hlt]
            · have hlt : ¬ (k.1 < Nat.min s.1 t.1 + 1) := by rw [hmin_def]; split_ifs <;> omega
              simp [h1, h2, hlt]
            · have hlt : ¬ (k.1 < Nat.min s.1 t.1 + 1) := by rw [hmin_def]; split_ifs <;> omega
              simp [h1, h2, hlt]
            · have hlt : ¬ (k.1 < Nat.min s.1 t.1 + 1) := by rw [hmin_def]; split_ifs <;> omega
              simp [h1, h2, hlt]
          rw [hfilt]
          refine Finset.sum_bij (fun (k : Fin m) _ => ⟨k.1, lt_of_lt_of_le k.2 hmK⟩) ?_ ?_ ?_ ?_
          · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
          · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro b hb
            exact ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro k _; rfl
        let sr2R : ℝ := (SR : ℝ) * (SR : ℝ)
        let scR : ℝ := 100 * (W : ℝ) * (Dv : ℝ) ^ 2
        let S : Fin K → Fin K → ℝ := fun s t => sr2R * MQ s t - scR * ∑ k : Fin K, rVal s k * rVal t k
        have hS_sym : ∀ s t : Fin K, S s t = S t s := fun s t => by
          dsimp [S]; rw [hMQ_sym s t]
          congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        have hS_dom : ∀ s : Fin K, (∑ t : Fin K, if t = s then 0 else max 0 (-S s t)) ≤ S s s := by
          intro s
          have hdom := hdom_int s
          -- Match foldl with real sum of max 0 (-S s t)
          have hfold_eq : (List.finRange K).foldl (fun acc t =>
              if t.1 = s.1 then acc
              else
                let sv : ℤ := (SR : ℤ) * (SR : ℤ) * mqAt s.1 t.1 - (100 * (W : ℤ) * (Dv : ℤ) * (Dv : ℤ)) * rrDot R s.1 t.1
                if sv < 0 then acc + (-sv) else acc) 0 =
              ∑ t : Fin K, if t = s then (0 : ℤ) else
                max 0 (-((SR : ℤ) * (SR : ℤ) * mqAt s.1 t.1 - (100 * (W : ℤ) * (Dv : ℤ) * (Dv : ℤ)) * rrDot R s.1 t.1)) := by
            have heq : (fun (acc : ℤ) (t : Fin K) =>
                if t.1 = s.1 then acc
                else
                  let sv : ℤ := (SR : ℤ) * (SR : ℤ) * mqAt s.1 t.1 - (100 * (W : ℤ) * (Dv : ℤ) * (Dv : ℤ)) * rrDot R s.1 t.1
                  if sv < 0 then acc + (-sv) else acc) =
                (fun acc t => acc + if t = s then 0 else
                  max 0 (-((SR : ℤ) * (SR : ℤ) * mqAt s.1 t.1 - (100 * (W : ℤ) * (Dv : ℤ) * (Dv : ℤ)) * rrDot R s.1 t.1))) := by
              funext acc t
              by_cases hts : t = s
              · subst hts; simp
              · have hne : t.1 ≠ s.1 := fun h => hts (Fin.ext h)
                simp only [hne, ↓reduceIte, hts]
                set sv : ℤ := (SR : ℤ) * (SR : ℤ) * mqAt s.1 t.1 - (100 * (W : ℤ) * (Dv : ℤ) * (Dv : ℤ)) * rrDot R s.1 t.1
                by_cases hlt : sv < 0
                · simp only [hlt, ↓reduceIte, max_eq_right (by omega : (0 : ℤ) ≤ -sv)]
                · simp only [hlt, ↓reduceIte, max_eq_left (by omega : -sv ≤ 0), add_zero]
            rw [heq, finRange_foldl_eq_sum]
          have hdom' : (List.finRange K).foldl (fun acc t =>
              if t.1 = s.1 then acc
              else
                let sv : ℤ := (SR : ℤ) * (SR : ℤ) * mqAt s.1 t.1 - (100 * (W : ℤ) * (Dv : ℤ) * (Dv : ℤ)) * rrDot R s.1 t.1
                if sv < 0 then acc + (-sv) else acc) 0 ≤
              (SR : ℤ) * (SR : ℤ) * mqAt s.1 s.1 - (100 * (W : ℤ) * (Dv : ℤ) * (Dv : ℤ)) * rrDot R s.1 s.1 := hdom
          rw [hfold_eq] at hdom'
          have hdomR : ((∑ t : Fin K, if t = s then (0 : ℤ) else
              max 0 (-((SR : ℤ) * (SR : ℤ) * mqAt s.1 t.1 - (100 * (W : ℤ) * (Dv : ℤ) * (Dv : ℤ)) * rrDot R s.1 t.1)) : ℤ) : ℝ) ≤
              (((SR : ℤ) * (SR : ℤ) * mqAt s.1 s.1 - (100 * (W : ℤ) * (Dv : ℤ) * (Dv : ℤ)) * rrDot R s.1 s.1 : ℤ) : ℝ) := by
            exact_mod_cast hdom'
          have hS_cast : ∀ a b : Fin K,
              (((SR : ℤ) * (SR : ℤ) * mqAt a.1 b.1 - (100 * (W : ℤ) * (Dv : ℤ) * (Dv : ℤ)) * rrDot R a.1 b.1 : ℤ) : ℝ) = S a b := fun a b => by
            dsimp [S, sr2R, scR]; push_cast; rw [hmqAt_eq a b, hrr_eq a b]; ring
          rw [hS_cast s s] at hdomR
          push_cast at hdomR
          convert hdomR using 1
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hts : t = s
          · simp [hts]
          · simp only [hts, ↓reduceIte]
            rw [← hS_cast s t]; push_cast; rfl
        have hS_quad : 0 ≤ ∑ s : Fin K, ∑ t : Fin K, lam s * lam t * S s t :=
          quad_nonneg_of_neg_diag_dom S hS_sym hS_dom lam hlam_nn
        have hRR_quad : 0 ≤ ∑ s : Fin K, ∑ t : Fin K, lam s * lam t * (∑ k : Fin K, rVal s k * rVal t k) := by
          have heq : (∑ s : Fin K, ∑ t : Fin K, lam s * lam t * (∑ k : Fin K, rVal s k * rVal t k)) =
              ∑ k : Fin K, (∑ s : Fin K, lam s * rVal s k) ^ 2 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext t
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
          rw [heq]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
        have hsplit : (∑ s : Fin K, ∑ t : Fin K, lam s * lam t * S s t) =
            sr2R * (∑ s : Fin K, ∑ t : Fin K, lam s * lam t * MQ s t) -
            scR * (∑ s : Fin K, ∑ t : Fin K, lam s * lam t * (∑ k : Fin K, rVal s k * rVal t k)) := by
          dsimp [S]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        have hsr2_pos : 0 < sr2R := mul_pos hSRpos hSRpos
        have hscR_nn : 0 ≤ scR := by positivity
        nlinarith
  -- Weighted average energy <= 1/50 => some c has quadEnergy adj (fCand c) <= 1/50
  have havg_le : (∑ c : Fin leaf.wts.length, (leaf.wts[c] : ℝ) * quadEnergy adj (fCand c)) ≤ (W : ℝ) * (1 / 50 : ℝ) := by
    have hfac : 0 < 100 * (W : ℝ) * (Dv : ℝ) ^ 2 := by positivity
    have hge0 : 0 ≤ 1 / 50 - (∑ c : Fin leaf.wts.length, (leaf.wts[c] : ℝ) * quadEnergy adj (fCand c)) / (W : ℝ) := by
      rw [hquad_id] at hMQ_quad_nn
      exact nonneg_of_mul_nonneg_right hMQ_quad_nn hfac
    have hdiv : (∑ c : Fin leaf.wts.length, (leaf.wts[c] : ℝ) * quadEnergy adj (fCand c)) / (W : ℝ) ≤ 1 / 50 := by linarith
    rw [mul_comm]; exact (div_le_iff₀ hWposR).mp hdiv
  by_contra hnone
  have hall_gt : ∀ c : Fin leaf.wts.length, (1 / 50 : ℝ) < quadEnergy adj (fCand c) := by
    intro c; by_contra hle; push Not at hle
    exact hnone ⟨fCand c, (hf_valid c).1, (hf_valid c).2, hle⟩
  have hnonempty : (Finset.univ : Finset (Fin leaf.wts.length)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hW0 : (W : ℝ) = 0 := by rw [← hW_sum, hemp, Finset.sum_empty]
    linarith
  have hstrict : (W : ℝ) * (1 / 50 : ℝ) < ∑ c : Fin leaf.wts.length, (leaf.wts[c] : ℝ) * quadEnergy adj (fCand c) := by
    rw [← hW_sum, Finset.sum_mul]
    refine Finset.sum_lt_sum_of_nonempty hnonempty fun c _ => ?_
    have hwc_pos : (0 : ℝ) < (leaf.wts[c] : ℝ) := by
      exact_mod_cast hwts_pos leaf.wts[c] (List.getElem_mem c.2)
    exact mul_lt_mul_of_pos_left (hall_gt c) hwc_pos
  linarith


/- ## Section 2: `13v_square_i2` Data and Proof -/

def adj13 (i j : Fin 13) : Bool :=
  match i.1 with
  | 0 => j.1 == 2 || j.1 == 4 || j.1 == 7 || j.1 == 8 || j.1 == 11
  | 1 => j.1 == 3 || j.1 == 4 || j.1 == 5 || j.1 == 8 || j.1 == 9
  | 2 => j.1 == 0 || j.1 == 5 || j.1 == 6 || j.1 == 9 || j.1 == 10
  | 3 => j.1 == 1 || j.1 == 6 || j.1 == 7 || j.1 == 10 || j.1 == 11
  | 4 => j.1 == 0 || j.1 == 1 || j.1 == 6 || j.1 == 10
  | 5 => j.1 == 1 || j.1 == 2 || j.1 == 7 || j.1 == 11
  | 6 => j.1 == 2 || j.1 == 3 || j.1 == 4 || j.1 == 8
  | 7 => j.1 == 0 || j.1 == 3 || j.1 == 5 || j.1 == 9
  | 8 => j.1 == 0 || j.1 == 1 || j.1 == 6 || j.1 == 12
  | 9 => j.1 == 1 || j.1 == 2 || j.1 == 7 || j.1 == 12
  | 10 => j.1 == 2 || j.1 == 3 || j.1 == 4 || j.1 == 12
  | 11 => j.1 == 0 || j.1 == 3 || j.1 == 5 || j.1 == 12
  | 12 => j.1 == 8 || j.1 == 9 || j.1 == 10 || j.1 == 11
  | _ => false

private lemma adj13_sym : ∀ i j : Fin 13, adj13 i j = adj13 j i := by decide

private def minv13 : List (List ℤ) :=
  [[8,-4,-4,-4,8,-4,-4,8,0,0,0,0,0],
   [-4,8,-4,-4,8,8,-4,-4,0,0,0,0,0],
   [-4,-4,8,-4,-4,8,8,-4,0,0,0,0,0],
   [-4,-4,-4,8,-4,-4,8,8,0,0,0,0,0],
   [8,8,-4,-4,11,-1,-13,-1,-3,-3,9,-3,-3],
   [-4,8,8,-4,-1,11,-1,-13,-3,-3,-3,9,-3],
   [-4,-4,8,8,-13,-1,11,-1,9,-3,-3,-3,-3],
   [8,-4,-4,8,-1,-13,-1,11,-3,9,-3,-3,-3],
   [0,0,0,0,-3,-3,9,-3,3,3,-9,3,3],
   [0,0,0,0,-3,-3,-3,9,3,3,3,-9,3],
   [0,0,0,0,9,-3,-3,-3,-9,3,3,3,3],
   [0,0,0,0,-3,9,-3,-3,3,-9,3,3,3],
   [0,0,0,0,-3,-3,-3,-3,3,3,3,3,3]]

private def v13Stage0 : List (List ℤ) :=
  [[420,210,210,210,210,0,0,210,210,210,210,210,210],
   [210,420,210,210,210,210,0,0,210,210,210,210,210],
   [210,210,420,210,0,210,210,0,210,210,210,210,210],
   [210,210,210,420,0,0,210,210,210,210,210,210,210],
   [840,840,0,0,840,0,-840,0,0,0,840,0,0],
   [0,840,840,0,0,840,0,-840,0,0,0,840,0],
   [0,0,840,840,-840,0,840,0,840,0,0,0,0],
   [840,0,0,840,0,-840,0,840,0,840,0,0,0],
   [280,280,280,280,0,0,280,0,280,280,0,280,280],
   [280,280,280,280,0,0,0,280,280,280,280,0,280],
   [280,280,280,280,280,0,0,0,0,280,280,280,280],
   [280,280,280,280,0,280,0,0,280,0,280,280,280],
   [280,280,280,280,0,0,0,0,280,280,280,280,280]]

private def v13Stage1 : List (List ℤ) :=
  [[420,210,210,210,210,0,0,210,210,210,210,210,210],
   [210,420,210,210,210,210,0,0,210,210,210,210,210],
   [210,210,420,210,0,210,210,0,210,210,210,210,210],
   [210,210,210,420,0,0,210,210,210,210,210,210,210],
   [840,840,0,0,840,0,-840,0,0,0,840,0,0],
   [0,840,840,0,0,840,0,-840,0,0,0,840,0],
   [840,0,0,840,0,-840,0,840,0,840,0,0,0],
   [280,280,280,280,0,0,280,0,280,280,0,280,280],
   [280,280,280,280,0,0,0,280,280,280,280,0,280],
   [280,280,280,280,280,0,0,0,0,280,280,280,280],
   [280,280,280,280,0,280,0,0,280,0,280,280,280],
   [280,280,280,280,0,0,0,0,280,280,280,280,280],
   [336,168,336,336,0,0,168,168,336,168,168,168,168],
   [168,336,336,336,0,168,168,0,336,168,168,168,168],
   [420,420,420,420,0,0,0,0,420,0,420,0,0],
   [210,210,420,420,0,0,210,0,210,210,210,210,210]]

private def v13Stage2 : List (List ℤ) :=
  [[420,210,210,210,210,0,0,210,210,210,210,210,210],
   [210,420,210,210,210,210,0,0,210,210,210,210,210],
   [210,210,420,210,0,210,210,0,210,210,210,210,210],
   [210,210,210,420,0,0,210,210,210,210,210,210,210],
   [840,840,0,0,840,0,-840,0,0,0,840,0,0],
   [0,840,840,0,0,840,0,-840,0,0,0,840,0],
   [280,280,280,280,0,0,280,0,280,280,0,280,280],
   [280,280,280,280,0,0,0,280,280,280,280,0,280],
   [280,280,280,280,280,0,0,0,0,280,280,280,280],
   [280,280,280,280,0,280,0,0,280,0,280,280,280],
   [280,280,280,280,0,0,0,0,280,280,280,280,280],
   [336,168,336,336,0,0,168,168,336,168,168,168,168],
   [168,336,336,336,0,168,168,0,336,168,168,168,168],
   [420,420,420,420,0,0,0,0,420,0,420,0,0],
   [210,210,420,420,0,0,210,0,210,210,210,210,210],
   [336,336,168,336,168,0,0,168,168,336,168,168,168],
   [336,168,336,336,0,0,168,168,168,336,168,168,168],
   [420,420,420,420,0,0,0,0,0,420,0,420,0],
   [420,210,210,420,0,0,0,210,210,210,210,210,210],
   [280,280,280,420,0,0,140,140,280,280,140,140,140]]

private def v13Stage3 : List (List ℤ) :=
  [[420,210,210,210,210,0,0,210,210,210,210,210,210],
   [210,420,210,210,210,210,0,0,210,210,210,210,210],
   [210,210,420,210,0,210,210,0,210,210,210,210,210],
   [210,210,210,420,0,0,210,210,210,210,210,210,210],
   [0,840,840,0,0,840,0,-840,0,0,0,840,0],
   [280,280,280,280,0,0,280,0,280,280,0,280,280],
   [280,280,280,280,0,0,0,280,280,280,280,0,280],
   [280,280,280,280,280,0,0,0,0,280,280,280,280],
   [280,280,280,280,0,280,0,0,280,0,280,280,280],
   [280,280,280,280,0,0,0,0,280,280,280,280,280],
   [336,168,336,336,0,0,168,168,336,168,168,168,168],
   [168,336,336,336,0,168,168,0,336,168,168,168,168],
   [420,420,420,420,0,0,0,0,420,0,420,0,0],
   [210,210,420,420,0,0,210,0,210,210,210,210,210],
   [336,336,168,336,168,0,0,168,168,336,168,168,168],
   [336,168,336,336,0,0,168,168,168,336,168,168,168],
   [420,420,420,420,0,0,0,0,0,420,0,420,0],
   [420,210,210,420,0,0,0,210,210,210,210,210,210],
   [280,280,280,420,0,0,140,140,280,280,140,140,140],
   [336,336,336,168,168,168,0,0,168,168,336,168,168],
   [336,336,168,336,168,0,0,168,168,168,336,168,168],
   [420,420,210,210,210,0,0,0,210,210,210,210,210],
   [420,280,280,280,140,0,0,140,280,140,280,140,140],
   [280,420,280,280,140,140,0,0,280,140,280,140,140],
   [336,336,336,336,168,0,0,0,168,168,336,168,168],
   [420,280,280,280,140,0,0,140,140,280,280,140,140],
   [360,360,240,360,120,0,0,120,240,240,240,120,120]]

private def v13Stage4 : List (List ℤ) :=
  [[420,210,210,210,210,0,0,210,210,210,210,210,210],
   [210,420,210,210,210,210,0,0,210,210,210,210,210],
   [210,210,420,210,0,210,210,0,210,210,210,210,210],
   [210,210,210,420,0,0,210,210,210,210,210,210,210],
   [280,280,280,280,0,0,280,0,280,280,0,280,280],
   [280,280,280,280,0,0,0,280,280,280,280,0,280],
   [280,280,280,280,280,0,0,0,0,280,280,280,280],
   [280,280,280,280,0,280,0,0,280,0,280,280,280],
   [280,280,280,280,0,0,0,0,280,280,280,280,280],
   [336,168,336,336,0,0,168,168,336,168,168,168,168],
   [168,336,336,336,0,168,168,0,336,168,168,168,168],
   [420,420,420,420,0,0,0,0,420,0,420,0,0],
   [210,210,420,420,0,0,210,0,210,210,210,210,210],
   [336,336,168,336,168,0,0,168,168,336,168,168,168],
   [336,168,336,336,0,0,168,168,168,336,168,168,168],
   [420,420,420,420,0,0,0,0,0,420,0,420,0],
   [420,210,210,420,0,0,0,210,210,210,210,210,210],
   [280,280,280,420,0,0,140,140,280,280,140,140,140],
   [336,336,336,168,168,168,0,0,168,168,336,168,168],
   [336,336,168,336,168,0,0,168,168,168,336,168,168],
   [420,420,210,210,210,0,0,0,210,210,210,210,210],
   [420,280,280,280,140,0,0,140,280,140,280,140,140],
   [280,420,280,280,140,140,0,0,280,140,280,140,140],
   [336,336,336,336,168,0,0,0,168,168,336,168,168],
   [420,280,280,280,140,0,0,140,140,280,280,140,140],
   [360,360,240,360,120,0,0,120,240,240,240,120,120],
   [336,336,336,168,168,168,0,0,168,168,168,336,168],
   [168,336,336,336,0,168,168,0,168,168,168,336,168],
   [210,420,420,210,0,210,0,0,210,210,210,210,210],
   [280,280,420,280,0,140,140,0,280,140,140,280,140],
   [280,420,280,280,140,140,0,0,140,280,140,280,140],
   [280,280,420,280,0,140,140,0,140,280,140,280,140],
   [336,336,336,336,0,168,0,0,168,168,168,336,168],
   [240,360,360,360,0,120,120,0,240,240,120,240,120],
   [280,420,280,280,140,140,0,0,140,140,280,280,140],
   [360,360,360,240,120,120,0,0,240,120,240,240,120],
   [360,360,360,240,120,120,0,0,120,240,240,240,120],
   [315,420,315,315,105,105,0,0,210,210,210,210,105]]

private def wits13 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(34,34,1,1),(33,33,1,1),(17,17,1,1),(3,3,1,1),(6,6,1,1),(7,7,1,1),(19,19,1,1),(11,11,1,1),(10,10,1,1),(0,0,1,1),(18,18,1,1),(4,4,1,1),(8,8,1,1),(31,31,1,1),(2,2,1,1),(5,5,1,1),(9,9,1,1),(1,1,1,1),(29,29,1,1),(23,23,1,1),(24,24,1,1),(20,20,1,1),(30,30,1,1),(4,19,2,5),(22,22,1,1),(21,21,1,1),(35,35,1,1),(15,15,1,1),(16,16,1,1),(12,12,1,1),(32,32,1,1),(14,14,1,1),(5,11,2,5),(13,13,1,1),(28,28,1,1),(25,25,1,1),(27,27,1,1),(26,26,1,1)]

set_option maxRecDepth 16384 in
private def rowBT13 : NatBT (List ℕ × List ℕ) :=
  NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([336,168,0,0,0,0,168,168,0,84,168,0,168],[168,84,756,672,840,336,0,420,840,504,168,504,252]))) (NatBT.leaf (([280,280,140,0,0,0,280,0,0,0,0,0,280],[140,0,560,560,840,420,140,280,1120,700,420,560,0])))) (NatBT.node (NatBT.leaf (([0,0,280,280,140,0,0,140,140,140,0,0,140],[700,700,140,140,0,420,840,420,140,560,840,420,280]))) (NatBT.leaf (([210,0,420,210,0,210,0,0,0,0,0,0,210],[420,420,420,0,210,420,630,630,420,630,840,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([280,0,0,280,0,140,140,0,0,280,0,0,140],[0,700,840,140,420,0,280,980,560,140,420,840,280]))) (NatBT.leaf (([180,360,240,360,0,0,0,0,0,0,0,0,120],[240,360,180,360,540,600,600,540,660,720,720,660,0])))) (NatBT.node (NatBT.leaf (([0,0,280,280,280,0,0,0,0,140,0,280,0],[840,700,140,280,0,560,840,420,0,280,840,280,420]))) (NatBT.leaf (([336,168,252,0,0,0,168,168,0,0,0,0,168],[420,0,504,504,672,588,252,336,840,756,420,504,0])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,280,0,0,0,0,0,140,0,280,280,0,0],[140,280,840,700,840,420,0,560,560,420,0,280,560]))) (NatBT.leaf (([360,360,60,360,0,0,0,0,0,0,0,0,120],[60,360,360,360,720,420,420,720,840,540,540,840,0])))) (NatBT.node (NatBT.leaf (([420,0,0,210,0,0,0,0,210,210,210,0,0],[210,630,840,210,630,0,420,840,420,0,210,630,630]))) (NatBT.leaf (([210,210,0,210,0,210,210,0,0,0,0,0,210],[0,420,630,420,630,210,210,630,840,420,420,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,336,336,0,0,0,168,0,0,0,84,168,168],[504,0,252,756,588,840,336,0,672,840,504,168,252]))) (NatBT.leaf (([0,420,280,0,140,0,0,0,140,0,0,140,140],[700,280,0,560,420,840,560,0,560,840,560,140,280])))) (NatBT.leaf (([0,360,360,0,0,0,0,0,60,0,240,240,0],[660,60,240,840,600,960,420,0,360,720,360,0,540])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([420,280,0,0,0,0,0,140,0,0,280,0,140],[140,0,700,700,980,420,0,420,840,560,140,560,280]))) (NatBT.leaf (([280,420,280,140,0,0,0,0,0,0,0,0,140],[280,140,280,420,700,700,420,420,840,840,560,560,0])))) (NatBT.node (NatBT.leaf (([210,0,0,420,0,0,0,0,210,210,210,0,0],[210,840,630,210,420,0,630,840,210,0,420,630,630]))) (NatBT.leaf (([210,0,0,210,0,210,0,0,0,210,210,0,210],[0,630,840,210,420,0,210,840,420,210,420,840,420]))))) (NatBT.node (NatBT.node (NatBT.leaf (([280,0,0,280,140,140,0,0,0,280,0,0,140],[140,840,700,0,280,0,420,980,420,140,560,840,280]))) (NatBT.leaf (([336,336,0,0,0,0,0,0,0,252,168,168,0],[168,252,756,672,840,504,0,588,672,336,0,336,588])))) (NatBT.node (NatBT.leaf (([0,210,210,0,0,0,0,210,210,0,210,210,0],[840,210,210,840,420,840,420,0,210,630,210,0,630]))) (NatBT.leaf (([336,336,336,0,0,0,0,0,0,0,84,0,168],[336,0,420,420,756,672,336,336,840,840,504,504,84])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,420,0,0,0,0,0,0,0,140,280,140,0],[140,140,700,840,980,560,0,420,700,420,0,280,560]))) (NatBT.leaf (([280,280,0,0,0,140,140,0,0,0,140,140,140],[140,140,700,700,840,420,0,420,840,420,140,560,280])))) (NatBT.node (NatBT.leaf (([0,0,360,240,120,120,0,0,240,0,0,60,120],[780,720,120,60,0,420,960,360,120,480,840,480,300]))) (NatBT.leaf (([0,280,280,0,0,0,0,0,140,0,0,280,280],[700,140,0,560,280,840,420,0,560,840,560,280,420]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,210,420,0,0,0,210,210,0,0,0,210],[630,630,0,210,0,420,840,420,210,630,840,630,210]))) (NatBT.leaf (([0,280,280,140,0,0,0,280,0,0,0,0,280],[560,140,0,560,280,840,420,140,560,1120,700,420,0])))) (NatBT.leaf (([420,0,0,420,0,0,0,0,0,0,420,0,0],[0,420,840,420,840,0,420,840,420,0,420,840,420]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([420,210,0,0,0,0,0,210,0,0,210,0,210],[210,0,630,630,840,420,0,420,840,630,210,630,210]))) (NatBT.leaf (([168,336,336,84,0,0,168,0,0,0,0,0,168],[336,84,336,504,672,672,420,252,840,840,588,420,0])))) (NatBT.node (NatBT.leaf (([0,0,280,280,140,140,0,0,280,0,0,0,140],[700,840,140,0,0,280,980,420,140,420,840,560,280]))) (NatBT.leaf (([280,0,280,280,140,140,0,0,0,0,0,0,140],[420,560,420,0,280,280,700,700,420,420,840,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([336,0,0,336,168,0,0,0,84,168,0,0,168],[252,756,504,0,336,0,588,840,504,168,672,840,252]))) (NatBT.leaf (([240,360,0,0,0,0,120,0,0,180,120,240,0],[240,180,660,840,840,600,0,420,720,360,0,240,540])))) (NatBT.node (NatBT.leaf (([0,0,360,240,120,0,0,0,120,180,0,240,0],[840,660,180,240,0,600,840,420,0,360,720,240,540]))) (NatBT.leaf (([300,360,240,0,0,0,0,120,0,0,0,120,120],[480,0,300,600,660,840,240,300,780,840,360,420,120])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([168,336,0,0,0,84,168,0,0,168,168,168,0],[168,252,756,840,840,504,0,420,672,336,0,252,504]))) (NatBT.leaf (([0,168,336,0,0,0,0,168,252,0,168,168,0],[924,252,168,672,336,840,588,0,168,672,336,0,588])))) (NatBT.node (NatBT.leaf (([0,0,336,336,0,0,0,168,168,0,0,84,168],[756,504,0,252,0,588,840,336,168,672,840,504,252]))) (NatBT.leaf (([0,210,210,420,0,0,0,210,0,0,0,0,210],[420,420,0,420,210,630,630,420,420,840,840,630,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,420,280,0,140,0,0,0,0,0,0,280,140],[700,140,0,700,420,980,420,0,560,840,560,140,280]))) (NatBT.leaf (([0,0,420,280,0,0,0,0,280,140,0,140,0],[840,700,140,140,0,560,980,420,0,420,700,280,560])))) (NatBT.leaf (([0,420,420,0,0,0,0,0,420,0,0,0,0],[840,420,0,420,420,840,840,0,420,840,420,0,420])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([336,336,0,0,0,0,0,168,0,84,168,0,168],[168,84,588,672,840,504,0,420,840,672,168,504,252]))) (NatBT.leaf (([280,280,140,280,0,0,0,0,0,0,0,0,280],[140,280,280,280,560,420,420,560,840,700,700,840,0])))) (NatBT.node (NatBT.leaf (([168,0,0,336,0,168,84,0,168,168,168,0,0],[168,840,756,252,420,0,504,840,252,0,336,672,504]))) (NatBT.leaf (([280,280,0,420,0,0,140,0,0,0,0,0,140],[0,420,420,420,700,280,420,700,840,420,560,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,280,280,0,0,0,0,280,0,0,140,0,280],[560,0,140,700,420,840,280,0,560,1120,560,280,140]))) (NatBT.leaf (([336,0,0,336,168,0,0,0,0,336,0,0,84],[168,840,672,0,336,0,504,1008,420,84,588,756,336])))) (NatBT.leaf (([0,336,336,0,0,0,0,0,84,0,168,336,0],[756,84,168,840,504,1008,420,0,336,672,336,0,588]))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([420,0,0,420,0,0,0,0,420,0,0,0,0],[420,840,420,0,420,0,840,840,420,0,420,840,420]))) (NatBT.leaf (([140,280,280,420,0,0,0,0,0,0,0,0,140],[280,420,140,280,420,560,700,560,560,700,840,700,0])))) (NatBT.node (NatBT.leaf (([0,0,280,280,0,0,0,140,280,280,0,0,0],[700,840,280,140,0,420,840,560,0,420,560,280,560]))) (NatBT.leaf (([336,168,0,0,0,0,168,168,0,0,168,84,168],[252,0,672,756,840,420,0,336,840,504,168,504,252]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,360,360,0,120,0,0,240,60,0,0,120],[600,780,180,0,0,360,960,540,120,480,840,600,300]))) (NatBT.leaf (([84,336,336,168,168,0,0,0,0,0,0,0,168],[504,336,84,336,420,672,672,252,588,840,840,420,0])))) (NatBT.leaf (([315,0,0,315,0,105,0,0,105,210,210,0,0],[105,735,840,210,525,0,420,945,315,0,315,735,525])))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([420,420,0,0,0,0,0,0,0,420,0,0,0],[0,420,840,420,840,420,0,840,840,420,0,420,420]))) (NatBT.leaf (([280,280,420,140,0,0,0,0,0,0,0,0,140],[420,140,280,280,560,700,560,420,700,840,700,560,0])))) (NatBT.node (NatBT.leaf (([0,0,315,315,105,105,0,0,210,105,0,0,105],[630,840,210,0,0,315,945,525,105,420,840,525,315]))) (NatBT.leaf (([336,84,168,336,168,0,0,0,0,0,0,0,168],[336,504,336,84,420,252,672,672,588,420,840,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([280,0,0,280,140,0,0,0,0,280,0,0,280],[140,700,560,0,280,0,420,840,560,280,700,840,280]))) (NatBT.leaf (([252,336,336,168,0,0,0,0,0,0,0,0,168],[336,168,252,336,588,672,504,420,756,840,672,588,0])))) (NatBT.node (NatBT.leaf (([0,0,168,336,168,0,0,84,168,168,0,168,0],[756,840,168,252,0,420,840,504,0,252,672,336,504]))) (NatBT.leaf (([210,210,210,0,0,0,0,210,0,0,0,210,210],[630,0,210,630,420,840,210,210,630,840,420,420,210])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,280,0,0,0,0,140,0,0,140,140,280,0],[280,140,700,840,840,560,0,420,700,280,0,280,560]))) (NatBT.leaf (([315,420,105,315,0,0,0,0,0,0,0,0,105],[105,315,315,420,735,525,420,630,840,630,525,735,0])))) (NatBT.node (NatBT.leaf (([280,0,0,280,0,140,0,0,140,140,280,0,0],[140,700,840,280,560,0,420,840,280,0,280,700,560]))) (NatBT.leaf (([336,336,84,168,0,168,0,0,0,0,0,0,168],[84,336,504,336,672,420,252,672,840,588,420,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,336,168,0,168,0,0,168,0,0,84,168,168],[672,168,84,756,420,840,336,0,504,840,504,168,252]))) (NatBT.leaf (([0,0,336,336,0,0,0,0,168,336,0,84,0],[588,840,336,84,0,420,840,672,0,336,672,336,588])))) (NatBT.leaf (([0,420,280,0,0,0,0,0,140,0,280,140,0],[560,140,280,840,700,840,420,0,420,700,280,0,560])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([360,360,0,0,0,120,0,0,0,60,240,0,120],[0,180,780,600,960,360,0,540,840,480,120,600,300]))) (NatBT.leaf (([420,210,210,210,0,0,0,0,0,0,0,0,210],[210,210,420,210,630,420,420,630,840,630,630,840,0])))) (NatBT.node (NatBT.leaf (([280,0,0,280,0,280,0,0,140,0,280,0,0],[140,700,840,280,560,0,420,840,280,0,280,840,420]))) (NatBT.leaf (([0,360,360,0,0,0,0,0,240,0,60,240,0],[840,240,60,660,420,960,600,0,360,720,360,0,540]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,210,210,0,0,0,210,210,0,0,0,210,210],[630,0,210,840,420,840,210,0,630,840,420,210,210]))) (NatBT.leaf (([168,0,0,336,0,168,168,0,0,168,84,0,168],[0,672,756,252,420,0,336,840,504,168,504,840,252])))) (NatBT.leaf (([0,280,280,0,0,0,0,0,140,0,280,280,0],[700,140,280,840,560,840,420,0,280,560,280,0,700]))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([336,0,0,336,0,0,168,0,84,168,0,0,168],[84,588,672,168,504,0,420,840,672,168,504,840,252]))) (NatBT.leaf (([360,360,0,0,0,120,0,0,0,0,240,60,120],[60,120,720,660,960,420,0,480,840,480,120,600,300])))) (NatBT.node (NatBT.leaf (([0,0,280,420,0,0,0,0,280,140,0,140,0],[700,840,140,140,0,420,980,560,0,280,700,420,560]))) (NatBT.leaf (([0,336,336,0,168,0,0,0,84,0,0,168,168],[756,252,0,504,336,840,588,0,504,840,672,168,252]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,280,280,0,0,0,140,280,0,0,0,280],[700,560,0,140,0,420,840,280,280,700,840,560,280]))) (NatBT.leaf (([0,252,168,336,168,0,0,168,0,0,0,0,168],[504,504,0,420,252,588,672,336,420,756,840,504,0])))) (NatBT.leaf (([240,0,0,360,0,120,0,0,180,240,120,0,0],[180,900,720,120,360,0,540,960,240,0,360,720,540]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([240,360,0,0,0,120,120,0,0,180,120,0,120],[0,300,780,600,840,360,0,540,840,480,120,480,300]))) (NatBT.leaf (([420,420,210,0,0,0,0,0,0,0,0,0,210],[210,0,420,420,840,630,210,420,1050,840,420,630,0])))) (NatBT.node (NatBT.leaf (([0,0,336,168,168,168,0,0,168,0,0,84,168],[756,672,168,84,0,420,840,336,168,504,840,504,252]))) (NatBT.leaf (([336,0,0,168,0,168,0,0,168,168,168,0,84],[168,672,840,168,504,0,336,840,420,84,252,756,504]))))) (NatBT.node (NatBT.node (NatBT.leaf (([360,0,0,240,120,120,0,0,60,240,0,0,120],[180,780,720,0,360,0,420,960,480,120,480,840,300]))) (NatBT.leaf (([420,420,0,0,0,0,0,0,0,0,210,210,0],[210,0,630,840,1050,630,0,420,840,420,0,420,420])))) (NatBT.node (NatBT.leaf (([0,0,336,168,168,0,0,0,168,84,0,336,0],[1008,588,84,336,0,672,840,252,0,336,672,168,588]))) (NatBT.leaf (([210,420,315,0,0,0,0,0,0,0,0,210,105],[525,0,210,630,630,945,315,210,735,840,420,315,210])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([336,336,0,0,0,0,0,0,0,168,336,84,0],[84,168,840,756,1008,420,0,504,672,336,0,336,588]))) (NatBT.leaf (([210,210,0,0,0,0,210,0,0,0,210,210,210],[210,0,630,840,840,420,0,210,840,420,210,420,420])))) (NatBT.node (NatBT.leaf (([0,0,280,280,0,140,0,0,280,0,0,0,280],[560,700,140,0,0,280,840,420,280,560,840,700,280]))) (NatBT.leaf (([280,0,0,280,0,0,0,0,0,280,280,0,140],[0,560,840,280,560,0,280,840,420,140,420,700,560]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,336,336,0,84,0,0,0,0,0,0,336,168],[756,84,0,672,336,1008,420,0,504,840,588,168,336]))) (NatBT.leaf (([0,0,168,336,168,0,0,0,168,168,0,168,84],[672,840,168,168,0,336,840,504,84,252,756,420,504])))) (NatBT.leaf (([0,336,336,0,0,0,0,0,168,0,252,168,0],[672,168,252,756,588,840,504,0,336,672,336,0,588])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,280,0,0,0,0,140,0,0,280,140,140,0],[140,280,840,700,840,420,0,560,700,280,0,280,560]))) (NatBT.leaf (([240,180,360,360,0,0,0,0,0,0,0,0,120],[360,360,240,180,420,540,720,600,540,660,840,720,0])))) (NatBT.node (NatBT.leaf (([420,0,0,280,0,0,0,0,140,140,280,0,0],[140,560,840,280,700,0,420,840,420,0,280,700,560]))) (NatBT.leaf (([280,280,0,280,0,140,140,0,0,0,0,0,140],[0,420,560,420,700,280,280,700,840,420,420,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,280,420,0,0,0,140,0,0,0,0,280,140],[700,0,140,700,420,980,420,0,560,840,560,140,280]))) (NatBT.leaf (([0,280,280,0,140,0,0,140,140,0,0,140,140],[840,280,0,560,280,840,560,0,420,840,560,140,280])))) (NatBT.leaf (([0,360,240,0,0,0,0,120,180,0,240,120,0],[660,180,240,840,600,840,420,0,360,720,240,0,540]))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([420,0,0,420,0,0,0,0,0,210,0,0,210],[0,630,630,0,420,0,420,1050,630,210,630,1050,210]))) (NatBT.leaf (([140,280,420,280,0,0,0,0,0,0,0,0,140],[420,280,140,280,420,700,700,420,560,840,840,560,0])))) (NatBT.node (NatBT.leaf (([0,0,360,360,0,0,0,0,240,60,0,240,0],[840,660,60,240,0,600,960,420,0,360,720,360,540]))) (NatBT.leaf (([336,336,0,0,0,168,0,0,0,0,168,84,168],[84,168,672,588,840,420,0,504,840,504,168,672,252]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,336,336,0,84,0,0,336,0,0,0,168],[672,756,84,0,0,336,1008,420,168,504,840,588,336]))) (NatBT.leaf (([280,0,140,280,0,280,0,0,0,0,0,0,280],[140,560,560,0,280,140,420,840,560,420,700,1120,0])))) (NatBT.leaf (([280,280,280,280,0,0,0,0,0,0,0,0,140],[280,280,280,280,560,560,560,560,700,700,700,700,0]))))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([210,210,0,0,0,0,210,210,0,0,210,0,210],[210,0,630,840,840,420,0,210,840,630,210,420,210]))) (NatBT.leaf (([420,210,0,420,0,0,0,0,0,0,0,0,210],[0,420,420,210,630,210,420,840,840,420,630,1050,0])))) (NatBT.node (NatBT.leaf (([0,0,210,210,210,0,0,0,210,210,0,0,210],[630,840,210,0,0,210,840,420,210,420,840,420,420]))) (NatBT.leaf (([420,0,280,280,140,0,0,0,0,0,0,0,140],[420,420,420,0,420,280,700,700,560,420,840,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([210,0,0,210,0,210,0,0,210,210,0,0,210],[210,840,630,0,210,0,420,840,420,210,420,840,420]))) (NatBT.leaf (([105,420,315,315,0,0,0,0,0,0,0,0,105],[315,315,105,420,525,735,630,420,630,840,735,525,0])))) (NatBT.node (NatBT.leaf (([0,0,240,360,120,0,0,0,240,240,0,60,0],[660,960,240,60,0,300,960,600,0,240,720,360,540]))) (NatBT.leaf (([252,168,336,0,0,0,168,168,0,0,0,0,168],[504,0,420,504,588,672,336,252,756,840,504,420,0])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,280,0,0,0,0,0,0,0,280,280,140,0],[140,280,840,700,840,420,0,560,560,280,0,280,700]))) (NatBT.leaf (([420,420,0,210,0,0,0,0,0,0,0,0,210],[0,210,420,420,840,420,210,630,1050,630,420,840,0])))) (NatBT.node (NatBT.leaf (([315,0,0,315,0,105,0,0,210,210,105,0,0],[210,840,735,105,420,0,525,945,315,0,315,735,525]))) (NatBT.leaf (([315,420,0,315,0,105,0,0,0,0,0,0,105],[0,420,420,420,735,420,315,735,840,525,420,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,280,280,0,140,0,0,140,0,0,140,140,140],[700,140,140,700,420,840,420,0,420,840,560,140,280]))) (NatBT.leaf (([0,0,336,336,0,0,0,0,336,168,0,84,0],[756,840,168,84,0,420,1008,504,0,336,672,336,588])))) (NatBT.leaf (([0,420,280,0,0,0,0,0,0,0,280,280,0],[560,0,280,980,700,980,280,0,420,700,280,0,560])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([336,336,0,0,0,0,0,84,0,0,336,0,168],[84,0,672,756,1008,420,0,336,840,588,168,504,336]))) (NatBT.leaf (([336,336,168,252,0,0,0,0,0,0,0,0,168],[168,252,336,336,672,504,420,588,840,672,588,756,0])))) (NatBT.node (NatBT.leaf (([280,0,0,280,0,0,0,0,140,280,280,0,0],[140,700,840,280,560,0,420,840,280,0,280,560,700]))) (NatBT.leaf (([0,420,420,0,0,0,0,0,210,0,0,210,0],[840,210,0,630,420,1050,630,0,420,840,420,0,420]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,168,336,0,0,0,168,168,0,0,84,168,168],[672,0,252,756,420,840,336,0,504,840,504,168,252]))) (NatBT.leaf (([336,336,0,0,0,0,0,0,0,84,168,336,0],[336,84,588,840,840,672,0,420,672,336,0,336,588])))) (NatBT.node (NatBT.leaf (([0,280,280,0,0,0,0,280,140,0,280,0,0],[700,140,280,840,560,840,420,0,280,840,280,0,420]))) (NatBT.leaf (([0,360,360,0,0,0,120,0,60,0,0,240,120],[660,60,120,720,480,960,420,0,600,840,480,120,300])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,420,0,0,0,0,0,0,0,280,140,140,0],[140,280,700,700,840,560,0,560,700,420,0,280,560]))) (NatBT.leaf (([360,360,0,0,0,0,0,120,0,0,240,60,120],[180,0,600,780,960,540,0,360,840,600,120,480,300])))) (NatBT.node (NatBT.leaf (([0,0,336,168,168,0,0,0,168,0,0,252,168],[924,504,0,252,0,588,840,168,168,504,840,336,420]))) (NatBT.leaf (([0,360,240,0,120,0,0,120,180,0,0,120,120],[780,300,0,600,360,840,540,0,480,840,480,120,300]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,420,420,0,0,0,0,0,420,0,0,0],[420,840,420,0,0,420,840,840,0,420,840,420,420]))) (NatBT.leaf (([0,360,240,360,60,0,0,120,0,0,0,0,120],[420,420,0,480,360,720,660,360,480,840,780,480,0])))) (NatBT.leaf (([420,0,0,420,0,0,0,0,0,210,210,0,0],[0,630,840,210,630,0,420,1050,420,0,420,840,420]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,280,0,0,0,280,0,0,0,0,280,0,140],[0,280,840,560,840,280,0,560,700,420,140,700,280]))) (NatBT.leaf (([360,360,240,180,0,0,0,0,0,0,0,0,120],[240,180,360,360,720,600,420,540,840,720,540,660,0])))) (NatBT.node (NatBT.leaf (([0,0,210,210,210,210,0,0,210,0,0,0,210],[630,840,210,0,0,210,840,420,210,420,840,630,210]))) (NatBT.leaf (([210,0,210,210,210,210,0,0,0,0,0,0,210],[420,630,420,0,210,210,630,630,420,420,840,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([360,0,0,240,120,120,0,0,180,120,0,0,120],[300,780,600,0,360,0,540,840,480,120,480,840,300]))) (NatBT.leaf (([360,360,0,0,0,0,0,0,0,180,240,120,0],[120,180,780,720,960,480,0,540,720,360,0,360,540])))) (NatBT.node (NatBT.leaf (([0,0,336,168,168,84,0,0,168,168,0,168,0],[840,756,252,168,0,504,840,420,0,336,672,252,504]))) (NatBT.leaf (([210,420,210,0,0,0,0,0,0,0,0,210,210],[420,0,210,630,630,840,210,210,840,840,420,420,210])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([360,360,0,0,0,0,0,0,0,240,240,60,0],[60,240,840,660,960,420,0,600,720,360,0,360,540]))) (NatBT.leaf (([420,420,0,0,0,0,0,0,0,0,0,420,0],[420,0,420,840,840,840,0,420,840,420,0,420,420])))) (NatBT.node (NatBT.leaf (([0,0,280,280,0,0,0,0,280,0,0,140,280],[700,560,0,140,0,420,840,280,280,560,840,560,420]))) (NatBT.leaf (([0,336,336,168,168,0,0,0,0,0,0,84,168],[588,336,0,420,336,756,672,168,504,840,840,336,84]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,420,280,0,140,0,0,0,0,0,140,140,140],[560,140,140,700,560,840,420,0,560,840,560,140,280]))) (NatBT.leaf (([0,0,420,280,0,0,0,0,140,280,0,140,0],[700,700,280,140,0,560,840,560,0,420,700,280,560])))) (NatBT.leaf (([0,280,420,0,0,0,0,0,280,0,0,280,0],[980,280,0,560,280,980,700,0,280,700,420,0,560])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([336,336,0,0,0,168,0,0,0,84,168,0,168],[0,252,756,504,840,336,0,588,840,504,168,672,252]))) (NatBT.leaf (([210,0,420,420,0,0,0,0,0,0,0,0,210],[420,420,210,0,210,420,840,630,420,630,1050,840,0])))) (NatBT.node (NatBT.leaf (([168,0,0,336,0,168,0,0,336,168,84,0,0],[336,1008,588,84,252,0,672,840,168,0,336,672,588]))) (NatBT.leaf (([280,280,0,140,0,0,280,0,0,0,0,0,280],[0,140,560,560,840,280,140,420,1120,560,420,700,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,210,210,0,0,0,0,210,0,0,210,210,210],[630,0,210,840,420,840,210,0,420,840,420,210,420]))) (NatBT.leaf (([0,280,280,0,0,0,280,0,0,0,0,280,140],[560,0,280,840,560,840,280,0,700,700,420,140,280])))) (NatBT.leaf (([0,336,336,0,0,0,168,0,84,0,168,168,0],[588,84,336,840,672,840,420,0,504,672,336,0,420]))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,0,0,280,0,0,140,0,0,280,0,0,280],[0,560,700,140,420,0,280,840,700,280,560,840,280]))) (NatBT.leaf (([140,280,280,280,0,0,0,0,0,0,0,0,280],[280,280,140,280,420,560,560,420,700,840,840,700,0])))) (NatBT.node (NatBT.leaf (([0,0,280,280,0,140,0,0,280,0,0,280,0],[840,700,140,280,0,560,840,420,0,280,560,420,560]))) (NatBT.leaf (([168,336,0,0,0,0,168,0,0,0,168,252,168],[252,0,504,924,840,588,0,168,840,504,168,336,420]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,336,336,0,168,0,0,168,84,0,0,168],[504,756,252,0,0,336,840,588,168,504,840,672,252]))) (NatBT.leaf (([336,84,336,336,0,0,0,0,0,0,0,0,168],[336,336,336,84,420,420,672,672,588,588,840,840,0])))) (NatBT.leaf (([336,0,0,168,0,168,0,0,84,168,336,0,0],[84,588,1008,336,672,0,252,840,336,0,168,672,588])))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,280,0,0,0,0,0,140,0,0,280,0,280],[140,0,560,700,840,420,0,280,840,700,280,560,280]))) (NatBT.leaf (([210,420,420,0,0,0,0,0,0,0,0,0,210],[420,0,210,420,630,840,420,210,840,1050,630,420,0])))) (NatBT.node (NatBT.leaf (([0,0,280,280,140,140,0,0,140,140,0,0,140],[560,840,280,0,0,280,840,560,140,420,840,560,280]))) (NatBT.leaf (([360,0,300,240,120,120,0,0,0,0,0,0,120],[420,480,480,0,360,300,660,720,480,420,780,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([360,0,0,360,120,0,0,0,60,240,0,0,120],[180,780,600,0,360,0,540,960,480,120,600,840,300]))) (NatBT.leaf (([280,280,0,0,0,0,0,0,0,140,280,280,0],[280,140,700,840,840,560,0,420,560,280,0,280,700])))) (NatBT.node (NatBT.leaf (([0,0,360,240,120,0,0,0,240,60,0,240,0],[960,660,60,240,0,600,960,300,0,360,720,240,540]))) (NatBT.leaf (([0,336,336,0,0,0,168,0,0,0,0,252,168],[588,0,168,756,504,924,336,0,672,840,504,168,252])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([168,336,0,0,0,0,168,0,0,168,168,252,0],[252,168,672,924,840,588,0,336,672,336,0,168,588]))) (NatBT.leaf (([280,420,140,280,0,0,0,0,0,0,0,0,140],[140,280,280,420,700,560,420,560,840,700,560,700,0])))) (NatBT.node (NatBT.leaf (([336,0,0,168,84,168,0,0,168,168,168,0,0],[252,756,840,168,504,0,420,840,336,0,252,672,504]))) (NatBT.leaf (([0,280,280,420,0,0,0,140,0,0,0,0,140],[420,420,0,420,280,700,700,420,420,840,840,560,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,360,360,0,120,0,0,0,0,0,60,240,120],[720,120,60,660,420,960,480,0,480,840,600,120,300]))) (NatBT.leaf (([0,0,280,280,0,0,0,0,280,280,0,0,140],[560,840,280,0,0,280,840,560,140,420,700,420,560])))) (NatBT.leaf (([0,420,280,0,0,0,0,0,140,0,140,280,0],[700,140,140,840,560,980,420,0,420,700,280,0,560])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,420,0,0,0,140,0,0,0,0,280,0,140],[0,140,700,700,980,420,0,420,840,560,140,560,280]))) (NatBT.leaf (([420,420,0,420,0,0,0,0,0,0,0,0,0],[0,420,420,420,840,420,420,840,840,420,420,840,0])))) (NatBT.node (NatBT.leaf (([240,0,0,360,0,120,0,0,240,240,60,0,0],[240,960,660,60,300,0,600,960,240,0,360,720,540]))) (NatBT.leaf (([0,420,280,0,0,0,0,0,280,0,140,140,0],[700,280,140,700,560,840,560,0,420,700,280,0,560]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,420,420,0,0,0,0,0,0,0,0,420,0],[840,0,0,840,420,1260,420,0,420,840,420,0,420]))) (NatBT.leaf (([280,0,0,280,280,0,0,0,0,280,0,0,140],[280,840,560,0,280,0,560,840,420,140,700,700,280])))) (NatBT.leaf (([0,280,420,0,0,0,0,0,140,0,140,280,0],[840,140,140,700,420,980,560,0,280,700,420,0,560]))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([336,0,0,336,0,0,84,0,0,336,0,0,168],[0,672,756,84,420,0,336,1008,588,168,504,840,336]))) (NatBT.leaf (([336,336,0,0,0,0,0,168,0,0,168,84,168],[252,0,504,756,840,588,0,336,840,672,168,504,252])))) (NatBT.node (NatBT.leaf (([0,0,210,420,0,0,0,0,210,210,0,210,0],[630,840,210,210,0,420,840,630,0,210,630,420,630]))) (NatBT.leaf (([280,280,140,420,0,0,0,0,0,0,0,0,140],[140,420,280,280,560,420,560,700,700,560,700,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,280,280,0,280,0,0,280,0,0,0,140],[560,840,280,0,0,280,840,560,140,420,700,700,280]))) (NatBT.leaf (([0,420,315,315,105,0,0,0,0,0,0,0,105],[420,420,0,420,420,735,735,315,525,840,840,420,0])))) (NatBT.leaf (([360,0,0,360,0,0,0,0,60,240,240,0,0],[60,660,840,240,600,0,420,960,360,0,360,720,540]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([210,420,0,0,0,210,0,0,0,0,210,0,210],[0,210,630,630,840,420,0,420,840,630,210,630,210]))) (NatBT.leaf (([315,420,315,105,0,0,0,0,0,0,0,0,105],[315,105,315,420,735,735,420,420,840,840,525,525,0])))) (NatBT.node (NatBT.leaf (([280,0,0,420,0,0,0,0,280,280,0,0,0],[280,980,560,0,280,0,700,980,280,0,420,700,560]))) (NatBT.leaf (([280,0,0,280,0,280,0,0,0,0,140,0,280],[0,560,700,140,420,0,280,840,560,280,560,1120,140]))))) (NatBT.node (NatBT.node (NatBT.leaf (([336,0,0,168,168,168,0,0,84,168,0,0,168],[252,756,672,0,336,0,420,840,504,168,504,840,252]))) (NatBT.leaf (([360,360,0,0,0,0,0,0,0,60,240,240,0],[240,60,660,840,960,600,0,420,720,360,0,360,540])))) (NatBT.node (NatBT.leaf (([0,280,280,0,0,0,0,140,280,0,140,140,0],[840,280,140,700,420,840,560,0,280,700,280,0,560]))) (NatBT.leaf (([280,420,280,0,0,0,0,0,0,0,0,140,140],[420,0,280,560,700,840,280,280,840,840,420,420,140])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([360,360,0,0,0,0,0,0,0,120,240,180,0],[180,120,720,780,960,540,0,480,720,360,0,360,540]))) (NatBT.leaf (([280,280,0,0,0,140,0,0,0,0,280,0,280],[0,140,700,560,840,280,0,420,840,560,280,700,280])))) (NatBT.node (NatBT.leaf (([0,0,420,280,0,140,0,0,140,0,0,140,140],[700,560,140,140,0,560,840,420,140,560,840,560,280]))) (NatBT.leaf (([0,280,280,0,0,0,0,280,140,0,0,0,280],[700,140,0,560,280,840,420,0,560,1120,560,280,140]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,280,420,0,0,0,140,280,0,0,0,140],[700,700,0,140,0,420,980,420,140,560,840,560,280]))) (NatBT.leaf (([0,0,336,168,168,0,0,0,168,168,0,252,0],[924,672,168,252,0,588,840,336,0,336,672,168,588])))) (NatBT.leaf (([280,0,0,420,0,0,0,0,140,280,140,0,0],[140,840,700,140,420,0,560,980,280,0,420,700,560])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([210,210,0,0,0,0,210,0,0,210,210,210,0],[210,210,840,840,840,420,0,420,630,210,0,210,630]))) (NatBT.leaf (([168,336,252,336,0,0,0,0,0,0,0,0,168],[252,336,168,336,504,588,588,504,672,756,756,672,0])))) (NatBT.node (NatBT.leaf (([420,0,0,280,0,0,0,0,140,280,140,0,0],[140,700,840,140,560,0,420,980,420,0,280,700,560]))) (NatBT.leaf (([168,336,0,252,0,168,168,0,0,0,0,0,168],[0,420,504,504,672,336,252,588,840,504,420,756,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,336,336,0,0,0,84,0,0,0,0,336,168],[672,0,84,756,420,1008,336,0,588,840,504,168,336]))) (NatBT.leaf (([0,360,360,0,120,0,0,0,60,0,0,240,120],[780,180,0,600,360,960,540,0,480,840,600,120,300])))) (NatBT.leaf (([0,336,168,0,0,0,0,168,84,0,336,168,0],[588,84,336,1008,672,840,252,0,336,672,168,0,588]))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,0,0,280,0,140,140,0,140,140,0,0,140],[140,700,700,140,420,0,420,840,560,140,420,840,280]))) (NatBT.leaf (([0,420,420,210,0,0,0,0,0,0,0,0,210],[420,210,0,420,420,840,630,210,630,1050,840,420,0])))) (NatBT.node (NatBT.leaf (([0,0,336,336,0,0,0,0,168,168,0,252,0],[756,672,168,252,0,588,840,504,0,336,672,336,588]))) (NatBT.leaf (([0,0,360,240,120,0,0,0,240,120,0,180,0],[900,720,120,180,0,540,960,360,0,360,720,240,540]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,280,280,140,0,0,140,280,0,0,0,140],[840,700,0,140,0,420,980,280,140,560,840,420,280]))) (NatBT.leaf (([240,60,360,360,0,120,0,0,0,0,0,0,120],[360,480,360,60,300,420,720,720,420,540,840,840,0])))) (NatBT.leaf (([210,210,210,420,0,0,0,0,0,0,0,0,210],[210,420,210,210,420,420,630,630,630,630,840,840,0])))))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,280,0,0,0,0,140,140,0,140,140,0,140],[140,140,700,700,840,420,0,420,840,560,140,420,280]))) (NatBT.leaf (([280,280,280,140,0,0,0,0,0,0,0,0,280],[280,140,280,280,560,560,420,420,840,840,700,700,0])))) (NatBT.node (NatBT.leaf (([0,0,168,336,168,0,0,168,168,84,0,0,168],[672,756,84,168,0,336,840,420,168,504,840,504,252]))) (NatBT.leaf (([140,0,280,280,280,0,0,0,0,0,0,0,280],[560,560,140,0,140,280,840,420,420,560,1120,700,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([168,0,0,336,0,168,168,0,84,168,0,0,168],[84,756,672,168,336,0,420,840,504,168,504,840,252]))) (NatBT.leaf (([180,360,360,240,0,0,0,0,0,0,0,0,120],[360,240,180,360,540,720,600,420,660,840,720,540,0])))) (NatBT.node (NatBT.leaf (([0,0,280,280,140,0,0,0,280,140,0,140,0],[840,840,140,140,0,420,980,420,0,280,700,280,560]))) (NatBT.leaf (([140,280,280,0,0,0,140,140,0,0,0,140,140],[560,0,280,700,560,840,280,140,700,840,420,280,140])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([420,210,0,0,0,0,0,0,0,210,210,210,0],[210,210,840,630,840,420,0,630,630,210,0,420,630]))) (NatBT.leaf (([336,252,168,336,0,0,0,0,0,0,0,0,168],[168,336,336,252,588,420,504,672,756,588,672,840,0])))) (NatBT.node (NatBT.leaf (([360,0,0,240,0,120,0,0,180,120,240,0,0],[180,660,840,240,600,0,420,840,360,0,240,720,540]))) (NatBT.leaf (([360,360,60,240,0,120,0,0,0,0,0,0,120],[60,360,480,360,720,420,300,720,840,540,420,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,280,280,0,140,0,0,0,0,0,0,280,280],[700,140,0,560,280,840,420,0,560,840,700,280,280]))) (NatBT.leaf (([0,420,210,0,0,0,0,0,0,0,210,210,210],[420,0,210,840,630,840,210,0,630,840,420,210,420])))) (NatBT.leaf (([0,420,315,0,0,0,0,0,105,0,210,210,0],[630,105,210,840,630,945,420,0,420,735,315,0,525])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([360,360,0,0,0,0,0,120,0,60,240,0,120],[120,60,660,720,960,480,0,420,840,600,120,480,300]))) (NatBT.leaf (([336,336,336,84,0,0,0,0,0,0,0,0,168],[336,84,336,336,672,672,420,420,840,840,588,588,0])))) (NatBT.node (NatBT.leaf (([280,0,0,280,0,0,140,0,280,280,0,0,0],[280,840,700,140,420,0,560,840,420,0,280,560,560]))) (NatBT.leaf (([0,280,280,0,0,0,0,0,280,0,0,280,140],[840,280,0,560,280,840,560,0,420,700,420,140,560]))))) (NatBT.node (NatBT.node (NatBT.leaf (([210,0,0,210,210,210,0,0,0,210,0,0,210],[210,840,630,0,210,0,420,840,420,210,630,840,210]))) (NatBT.leaf (([280,420,0,0,0,0,0,0,0,140,140,280,0],[280,140,560,840,840,700,0,420,700,420,0,280,560])))) (NatBT.node (NatBT.leaf (([0,280,280,0,0,0,140,0,280,0,0,280,0],[840,280,140,700,420,840,560,0,420,560,280,0,560]))) (NatBT.leaf (([0,280,280,0,0,0,140,140,140,0,0,140,140],[700,140,140,700,420,840,420,0,560,840,420,140,280])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([336,336,0,0,0,0,0,0,0,336,168,84,0],[84,336,840,588,840,420,0,672,672,336,0,336,588]))) (NatBT.leaf (([168,336,0,0,0,168,168,0,0,0,168,84,168],[84,168,672,756,840,420,0,336,840,504,168,504,252])))) (NatBT.node (NatBT.leaf (([0,0,360,240,120,120,0,0,120,0,0,180,120],[780,600,120,180,0,540,840,360,120,480,840,480,300]))) (NatBT.leaf (([0,280,280,0,280,0,0,0,0,0,0,280,140],[840,280,0,560,280,840,560,0,420,700,700,140,280]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,420,420,0,0,0,0,420,0,0,0,0],[840,840,0,0,0,420,1260,420,0,420,840,420,420]))) (NatBT.leaf (([0,140,280,280,280,0,0,0,0,0,0,0,280],[560,560,0,140,140,420,840,280,420,700,1120,560,0])))) (NatBT.leaf (([280,0,0,280,0,0,0,0,280,280,140,0,0],[280,840,700,140,420,0,560,840,280,0,280,560,700]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,280,0,0,0,0,0,0,0,140,280,0,280],[0,140,700,560,840,280,0,420,840,560,280,560,420]))) (NatBT.leaf (([420,280,140,280,0,0,0,0,0,0,0,0,140],[140,280,420,280,700,420,420,700,840,560,560,840,0])))) (NatBT.node (NatBT.leaf (([0,0,168,336,168,0,0,0,168,252,0,0,168],[504,924,252,0,0,168,840,588,168,336,840,504,420]))) (NatBT.leaf (([336,0,252,168,168,168,0,0,0,0,0,0,168],[420,504,504,0,336,252,588,672,504,420,756,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([420,0,0,210,210,0,0,0,0,210,0,0,210],[210,630,630,0,420,0,420,840,630,210,630,840,210]))) (NatBT.leaf (([168,336,0,0,0,0,168,0,0,84,168,336,0],[336,84,588,1008,840,672,0,252,672,336,0,168,588])))) (NatBT.node (NatBT.leaf (([0,0,280,280,140,0,0,0,140,140,0,280,0],[840,700,140,280,0,560,840,420,0,280,700,280,560]))) (NatBT.leaf (([336,336,168,84,0,0,0,168,0,0,0,0,168],[336,84,336,504,672,672,252,420,840,840,420,588,0])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([420,280,0,0,0,0,0,0,0,140,280,140,0],[140,140,840,700,980,420,0,560,700,280,0,420,560]))) (NatBT.leaf (([280,280,0,0,0,0,140,140,0,0,140,140,140],[280,0,560,840,840,560,0,280,840,560,140,420,280])))) (NatBT.node (NatBT.leaf (([0,0,420,420,0,0,0,0,0,0,0,420,0],[840,420,0,420,0,840,840,420,0,420,840,420,420]))) (NatBT.leaf (([0,420,210,210,210,0,0,0,0,0,0,0,210],[420,420,0,420,420,630,630,210,630,840,840,420,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,336,336,0,168,0,0,0,0,0,84,168,168],[672,168,84,588,420,840,504,0,504,840,672,168,252]))) (NatBT.leaf (([0,0,360,360,0,0,0,0,240,240,0,60,0],[660,840,240,60,0,420,960,600,0,360,720,360,540])))) (NatBT.leaf (([0,280,280,0,0,0,0,280,280,0,140,0,0],[840,280,140,700,420,840,560,0,280,840,280,0,420])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,420,0,0,0,140,0,0,0,140,140,0,140],[0,280,700,560,840,420,0,560,840,560,140,560,280]))) (NatBT.leaf (([280,140,280,280,0,0,0,0,0,0,0,0,280],[280,280,280,140,420,420,560,560,700,700,840,840,0])))) (NatBT.node (NatBT.leaf (([210,0,0,210,0,210,0,0,210,210,210,0,0],[210,840,840,210,420,0,420,840,210,0,210,630,630]))) (NatBT.leaf (([210,210,0,420,0,0,210,0,0,0,0,0,210],[0,420,420,420,630,210,420,630,840,420,630,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,210,420,0,0,0,210,0,0,0,0,210,210],[630,0,210,630,420,840,420,0,630,840,630,210,210]))) (NatBT.leaf (([0,168,336,0,0,0,168,168,84,0,0,168,168],[756,84,168,672,336,840,420,0,504,840,504,168,252])))) (NatBT.leaf (([0,420,420,0,0,0,0,0,0,0,210,210,0],[630,0,210,840,630,1050,420,0,420,840,420,0,420]))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([420,0,0,420,0,0,0,0,0,420,0,0,0],[0,840,840,0,420,0,420,1260,420,0,420,840,420]))) (NatBT.leaf (([0,420,420,420,0,0,0,0,0,0,0,0,0],[420,420,0,420,420,840,840,420,420,840,840,420,0])))) (NatBT.node (NatBT.leaf (([0,0,420,420,0,0,0,0,210,0,0,210,0],[840,630,0,210,0,630,1050,420,0,420,840,420,420]))) (NatBT.leaf (([280,280,0,0,0,0,280,0,0,0,0,140,280],[140,0,560,700,840,420,0,280,1120,560,280,560,140]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,420,280,0,140,0,0,140,140,0,0,140],[560,700,280,0,0,420,840,560,140,560,840,560,280]))) (NatBT.leaf (([0,336,168,252,168,0,0,168,0,0,0,0,168],[504,420,0,504,336,672,588,252,504,840,756,420,0])))) (NatBT.leaf (([360,0,0,240,0,120,0,0,60,240,240,0,0],[60,660,960,240,600,0,300,960,360,0,240,720,540])))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,280,0,0,0,0,280,0,0,140,0,0,280],[0,140,700,560,840,280,0,420,1120,560,280,560,140]))) (NatBT.leaf (([168,336,336,252,0,0,0,0,0,0,0,0,168],[336,252,168,336,504,672,588,420,672,840,756,588,0])))) (NatBT.node (NatBT.leaf (([0,0,360,240,120,120,0,0,120,180,0,0,120],[600,780,300,0,0,360,840,540,120,480,840,480,300]))) (NatBT.leaf (([420,0,210,210,210,0,0,0,0,0,0,0,210],[420,420,420,0,420,210,630,630,630,420,840,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([420,0,0,280,140,0,0,0,140,140,0,0,140],[280,700,560,0,420,0,560,840,560,140,560,840,280]))) (NatBT.leaf (([280,280,0,0,0,0,280,0,0,140,0,280,0],[280,140,700,840,840,560,0,420,840,280,0,280,420])))) (NatBT.node (NatBT.leaf (([0,0,210,210,210,0,0,0,210,210,0,210,0],[840,840,210,210,0,420,840,420,0,210,630,210,630]))) (NatBT.leaf (([60,360,360,0,0,0,120,0,0,0,0,240,120],[600,0,180,720,540,960,360,60,660,840,480,180,240])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([240,360,0,0,0,0,120,0,0,240,120,180,0],[180,240,720,780,840,540,0,480,720,360,0,240,540]))) (NatBT.leaf (([336,336,252,168,0,0,0,0,0,0,0,0,168],[252,168,336,336,672,588,420,504,840,756,588,672,0])))) (NatBT.node (NatBT.leaf (([336,0,0,168,0,168,0,0,168,168,252,0,0],[168,672,924,252,588,0,336,840,336,0,168,672,588]))) (NatBT.leaf (([420,280,280,140,0,0,0,0,0,0,0,0,140],[280,140,420,280,700,560,420,560,840,700,560,700,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,420,210,0,210,0,0,0,0,0,0,210,210],[630,210,0,630,420,840,420,0,630,840,630,210,210]))) (NatBT.leaf (([0,0,280,280,0,0,0,0,280,280,0,140,0],[700,840,280,140,0,420,840,560,0,280,560,280,700])))) (NatBT.leaf (([0,336,168,0,0,0,0,168,168,0,168,168,84],[672,168,168,840,504,840,336,0,420,756,252,84,504])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([315,420,0,0,0,105,0,0,0,105,210,0,105],[0,210,735,630,945,420,0,525,840,525,105,525,315]))) (NatBT.leaf (([280,140,280,420,0,0,0,0,0,0,0,0,140],[280,420,280,140,420,420,700,700,560,560,840,840,0])))) (NatBT.node (NatBT.leaf (([280,0,0,280,0,140,0,0,280,140,140,0,0],[280,840,700,140,420,0,560,840,280,0,280,700,560]))) (NatBT.leaf (([0,360,360,0,0,0,0,0,120,0,180,240,0],[720,120,180,780,540,960,480,0,360,720,360,0,540]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,420,420,0,0,0,0,0,0,0,420,0,0],[420,0,420,840,840,840,420,0,420,840,420,0,420]))) (NatBT.leaf (([168,0,0,336,0,168,0,0,252,168,0,0,168],[252,924,504,0,168,0,588,840,336,168,504,840,420])))) (NatBT.leaf (([0,280,280,0,0,0,0,0,280,0,140,280,0],[840,280,140,700,420,840,560,0,280,560,280,0,700]))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,0,0,420,0,0,140,0,0,280,0,0,140],[0,700,700,140,420,0,420,980,560,140,560,840,280]))) (NatBT.leaf (([336,336,0,0,0,0,0,0,0,0,336,84,168],[84,0,672,756,1008,420,0,336,840,504,168,504,420])))) (NatBT.node (NatBT.leaf (([0,0,336,336,0,0,0,0,168,252,0,168,0],[672,756,252,168,0,504,840,588,0,336,672,336,588]))) (NatBT.leaf (([0,336,336,0,168,0,0,0,0,0,0,336,84],[840,168,0,672,336,1008,504,0,420,756,588,84,336]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,420,420,0,0,0,0,210,0,0,0,210],[630,630,0,0,0,420,1050,420,210,630,1050,630,210]))) (NatBT.leaf (([60,360,360,240,120,0,0,0,0,0,0,0,120],[480,360,60,360,420,720,720,300,540,840,840,420,0])))) (NatBT.leaf (([168,0,0,336,0,168,0,0,252,168,168,0,0],[252,924,672,168,336,0,588,840,168,0,336,672,588]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([168,336,0,0,0,168,168,0,0,84,168,0,168],[0,252,756,672,840,336,0,420,840,504,168,504,252]))) (NatBT.leaf (([360,360,180,240,0,0,0,0,0,0,0,0,120],[180,240,360,360,720,540,420,600,840,660,540,720,0])))) (NatBT.node (NatBT.leaf (([336,0,0,336,0,0,0,0,252,168,168,0,0],[252,756,672,168,504,0,588,840,336,0,336,672,588]))) (NatBT.leaf (([280,0,0,280,0,0,0,0,0,280,140,0,280],[0,560,700,140,420,0,280,840,560,280,560,840,420]))))) (NatBT.node (NatBT.node (NatBT.leaf (([280,0,0,280,140,140,0,0,140,140,0,0,140],[280,840,560,0,280,0,560,840,420,140,560,840,280]))) (NatBT.leaf (([315,420,0,0,0,0,0,0,0,105,210,210,0],[210,105,630,840,945,630,0,420,735,420,0,315,525])))) (NatBT.node (NatBT.leaf (([0,168,336,0,0,0,0,168,336,0,84,168,0],[1008,336,84,588,252,840,672,0,168,672,336,0,588]))) (NatBT.leaf (([140,420,280,0,0,0,0,0,0,0,0,280,140],[560,0,140,700,560,980,280,140,700,840,420,280,280])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([420,420,0,0,0,0,0,0,0,210,210,0,0],[0,210,840,630,1050,420,0,630,840,420,0,420,420]))) (NatBT.leaf (([280,280,0,0,0,0,0,0,0,0,280,140,280],[140,0,560,700,840,420,0,280,840,560,280,560,420])))) (NatBT.node (NatBT.leaf (([0,0,360,360,0,120,0,0,240,0,0,60,120],[660,720,120,60,0,420,960,480,120,480,840,600,300]))) (NatBT.leaf (([0,168,336,0,0,0,0,168,252,0,0,168,168],[924,252,0,504,168,840,588,0,336,840,504,168,420]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,336,336,0,0,0,84,336,0,0,0,168],[756,672,0,84,0,420,1008,336,168,588,840,504,336]))) (NatBT.leaf (([0,0,360,240,120,0,0,0,120,240,0,180,0],[780,720,240,180,0,540,840,480,0,360,720,240,540])))) (NatBT.leaf (([0,336,168,0,84,0,0,168,168,0,168,168,0],[756,252,168,840,504,840,420,0,336,672,252,0,504])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([336,168,0,0,0,0,168,0,0,336,168,84,0],[84,336,1008,588,840,252,0,672,672,168,0,336,588]))) (NatBT.leaf (([168,252,336,336,0,0,0,0,0,0,0,0,168],[336,336,168,252,420,588,672,504,588,756,840,672,0])))) (NatBT.node (NatBT.leaf (([360,0,0,360,0,0,0,0,240,240,60,0,0],[240,840,660,60,420,0,600,960,360,0,360,720,540]))) (NatBT.leaf (([240,360,0,300,0,120,120,0,0,0,0,0,120],[0,420,480,480,720,360,300,660,840,480,420,780,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,360,360,0,0,0,120,0,0,0,60,240,120],[600,0,180,780,540,960,360,0,600,840,480,120,300]))) (NatBT.leaf (([0,336,168,0,168,0,0,168,84,0,0,168,168],[756,252,0,672,336,840,420,0,504,840,504,168,252])))) (NatBT.leaf (([0,280,280,0,0,0,0,140,140,0,280,140,0],[700,140,280,840,560,840,420,0,280,700,280,0,560]))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,0,0,280,0,280,0,0,140,0,0,0,280],[140,700,560,0,280,0,420,840,560,280,560,1120,140]))) (NatBT.leaf (([60,360,360,360,0,0,0,0,0,0,0,0,120],[360,360,60,360,420,720,720,420,540,840,840,540,0])))) (NatBT.node (NatBT.leaf (([0,0,420,280,0,0,0,0,140,140,0,280,0],[840,560,140,280,0,700,840,420,0,420,700,280,560]))) (NatBT.leaf (([0,0,336,336,0,0,0,0,168,84,0,336,0],[840,588,84,336,0,672,840,420,0,336,672,336,588]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,280,280,280,0,0,0,0,140,0,0,280],[560,700,140,0,0,280,840,420,280,560,1120,560,140]))) (NatBT.leaf (([280,0,420,280,0,140,0,0,0,0,0,0,140],[420,420,420,0,280,420,700,700,420,560,840,840,0])))) (NatBT.leaf (([252,168,336,336,0,0,0,0,0,0,0,0,168],[336,336,252,168,420,504,672,588,588,672,840,756,0]))))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([420,420,0,0,0,0,0,0,0,0,420,0,0],[0,0,840,840,1260,420,0,420,840,420,0,420,420]))) (NatBT.leaf (([240,360,360,180,0,0,0,0,0,0,0,0,120],[360,180,240,360,600,720,540,420,720,840,660,540,0])))) (NatBT.node (NatBT.leaf (([0,0,360,240,120,120,0,0,240,60,0,0,120],[720,780,180,0,0,360,960,420,120,480,840,480,300]))) (NatBT.leaf (([360,60,240,360,120,0,0,0,0,0,0,0,120],[360,480,360,60,420,300,720,720,540,420,840,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([210,0,0,210,0,210,210,0,0,210,0,0,210],[0,630,840,210,420,0,210,840,630,210,420,840,210]))) (NatBT.leaf (([140,420,280,280,0,0,0,0,0,0,0,0,140],[280,280,140,420,560,700,560,420,700,840,700,560,0])))) (NatBT.node (NatBT.leaf (([0,0,280,280,140,0,0,0,140,280,0,140,0],[700,840,280,140,0,420,840,560,0,280,700,280,560]))) (NatBT.leaf (([140,280,280,0,0,0,0,280,0,0,0,0,280],[560,0,140,560,420,840,280,140,700,1120,560,420,0])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,280,0,0,0,140,0,0,0,0,280,280,0],[280,140,700,840,840,560,0,420,560,280,0,420,560]))) (NatBT.leaf (([360,180,360,240,0,0,0,0,0,0,0,0,120],[360,240,360,180,540,540,600,600,660,660,720,720,0])))) (NatBT.node (NatBT.leaf (([360,0,0,240,0,120,0,0,120,240,180,0,0],[120,720,900,180,540,0,360,960,360,0,240,720,540]))) (NatBT.leaf (([280,420,0,280,0,140,0,0,0,0,0,0,140],[0,420,420,420,700,420,280,700,840,560,420,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,360,240,0,120,0,0,120,0,0,180,120,120],[600,120,180,780,540,840,360,0,480,840,480,120,300]))) (NatBT.leaf (([0,0,280,420,0,0,0,0,280,280,0,0,0],[560,980,280,0,0,280,980,700,0,280,700,420,560])))) (NatBT.leaf (([0,336,336,0,0,0,0,0,84,0,336,168,0],[588,84,336,840,672,840,420,0,336,672,336,0,588])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([420,420,0,0,0,0,0,0,0,0,210,0,210],[0,0,630,630,1050,420,0,420,1050,630,210,630,210]))) (NatBT.leaf (([210,420,210,210,0,0,0,0,0,0,0,0,210],[210,210,210,420,630,630,420,420,840,840,630,630,0])))) (NatBT.node (NatBT.leaf (([420,0,0,420,0,0,0,0,210,210,0,0,0],[210,840,630,0,420,0,630,1050,420,0,420,840,420]))) (NatBT.leaf (([0,336,168,0,0,0,0,168,168,0,252,168,0],[672,168,252,924,588,840,336,0,336,672,168,0,588]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,280,280,0,0,0,140,140,0,0,140,140,140],[560,0,280,840,560,840,280,0,560,840,420,140,280]))) (NatBT.leaf (([336,0,0,336,0,0,168,0,0,168,84,0,168],[0,504,756,252,588,0,336,840,672,168,504,840,252])))) (NatBT.leaf (([0,210,420,0,0,0,0,0,210,0,210,210,0],[840,210,210,630,420,840,630,0,210,630,420,0,630]))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([336,336,0,0,0,0,0,0,0,168,168,252,0],[252,168,672,756,840,588,0,504,672,336,0,336,588]))) (NatBT.leaf (([315,420,0,0,0,105,0,0,0,0,210,105,105],[105,105,630,735,945,525,0,420,840,525,105,525,315])))) (NatBT.node (NatBT.leaf (([0,0,336,336,0,0,0,0,336,84,0,168,0],[840,756,84,168,0,504,1008,420,0,336,672,336,588]))) (NatBT.leaf (([0,420,315,0,105,0,0,0,105,0,0,210,105],[735,210,0,630,420,945,525,0,525,840,525,105,315]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,280,280,0,0,0,0,280,140,0,0,280],[560,700,140,0,0,280,840,420,280,560,840,560,420]))) (NatBT.leaf (([0,280,280,280,140,0,0,140,0,0,0,0,140],[560,420,0,420,280,700,700,280,420,840,840,420,0])))) (NatBT.leaf (([280,0,0,280,0,280,0,0,280,0,140,0,0],[280,840,700,140,420,0,560,840,280,0,280,840,420]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,280,0,0,0,140,140,0,0,140,140,0,140],[0,280,840,560,840,280,0,560,840,420,140,560,280]))) (NatBT.leaf (([336,336,84,336,0,0,0,0,0,0,0,0,168],[84,336,336,336,672,420,420,672,840,588,588,840,0])))) (NatBT.node (NatBT.leaf (([0,0,210,210,210,0,0,210,210,0,0,0,210],[840,630,0,210,0,420,840,210,210,630,840,420,210]))) (NatBT.leaf (([336,0,0,336,0,0,0,0,336,168,84,0,0],[336,840,588,84,420,0,672,840,336,0,336,672,588]))))) (NatBT.node (NatBT.node (NatBT.leaf (([315,0,0,315,105,105,0,0,105,210,0,0,105],[210,840,630,0,315,0,525,945,420,105,525,840,315]))) (NatBT.leaf (([336,336,0,0,0,0,0,0,0,84,336,168,0],[168,84,756,840,1008,504,0,420,672,336,0,336,588])))) (NatBT.node (NatBT.leaf (([0,0,168,336,168,0,0,0,168,336,0,84,0],[588,1008,336,84,0,252,840,672,0,168,672,336,588]))) (NatBT.leaf (([180,360,360,0,0,0,0,0,0,0,0,240,120],[600,0,180,600,540,960,360,180,660,840,480,300,240])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([420,280,0,0,0,0,0,0,0,280,280,0,0],[0,280,980,560,980,280,0,700,700,280,0,420,560]))) (NatBT.leaf (([280,280,0,0,0,0,0,280,0,0,280,0,140],[280,0,560,840,840,560,0,280,700,700,140,420,280])))) (NatBT.node (NatBT.leaf (([0,0,280,280,0,0,0,280,280,0,0,0,140],[840,560,0,280,0,560,840,280,140,700,700,420,280]))) (NatBT.leaf (([0,210,210,210,210,0,0,210,0,0,0,0,210],[630,420,0,420,210,630,630,210,420,840,840,420,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,210,210,0,210,0,0,210,0,0,0,210,210],[840,210,0,630,210,840,420,0,420,840,630,210,210]))) (NatBT.leaf (([0,0,280,280,280,0,0,0,0,280,0,140,0],[700,840,280,140,0,420,840,560,0,280,840,280,420])))) (NatBT.leaf (([0,336,336,0,0,0,0,0,252,0,168,168,0],[756,252,168,672,504,840,588,0,336,672,336,0,588])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([336,168,0,0,0,0,168,84,0,168,168,168,0],[252,168,840,756,840,420,0,504,672,252,0,336,504]))) (NatBT.leaf (([420,0,210,420,0,0,0,0,0,0,0,0,210],[210,420,420,0,420,210,630,840,630,420,840,1050,0])))) (NatBT.node (NatBT.leaf (([280,0,0,280,140,0,0,0,0,280,280,0,0],[140,700,840,280,560,0,420,840,280,0,420,560,560]))) (NatBT.leaf (([280,140,0,280,0,280,0,0,0,0,0,0,280],[0,560,560,140,420,140,280,840,700,420,560,1120,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,280,280,0,0,0,0,0,0,0,140,280,280],[560,0,140,700,420,840,280,0,560,840,560,280,420]))) (NatBT.leaf (([0,336,336,0,0,0,168,0,84,0,0,168,168],[588,84,168,672,504,840,420,0,672,840,504,168,252])))) (NatBT.leaf (([0,280,280,0,140,0,0,0,0,0,280,280,0],[700,140,280,840,560,840,420,0,280,560,420,0,560]))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,0,0,280,0,0,0,0,140,280,0,0,280],[140,700,560,0,280,0,420,840,560,280,560,840,420]))) (NatBT.leaf (([0,210,420,420,0,0,0,0,0,0,0,0,210],[420,420,0,210,210,630,840,420,420,840,1050,630,0])))) (NatBT.node (NatBT.leaf (([0,0,420,280,0,0,0,0,280,0,0,280,0],[980,560,0,280,0,700,980,280,0,420,700,280,560]))) (NatBT.leaf (([336,336,0,0,0,84,0,0,0,0,336,0,168],[0,84,756,672,1008,336,0,420,840,504,168,588,336]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,420,210,0,210,0,0,210,0,0,0,210],[630,630,210,0,0,420,840,420,210,630,840,630,210]))) (NatBT.leaf (([210,0,210,420,0,0,0,0,0,210,0,0,210],[210,630,420,0,210,210,630,840,420,420,840,840,210])))) (NatBT.leaf (([336,168,252,336,0,0,0,0,0,0,0,0,168],[252,336,336,168,504,420,588,672,672,588,756,840,0])))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([210,210,0,0,0,0,210,0,0,210,210,0,210],[0,210,840,630,840,210,0,420,840,420,210,420,420]))) (NatBT.leaf (([210,210,420,210,0,0,0,0,0,0,0,0,210],[420,210,210,210,420,630,630,420,630,840,840,630,0])))) (NatBT.node (NatBT.leaf (([0,0,336,168,168,168,0,0,168,84,0,0,168],[672,756,252,0,0,336,840,420,168,504,840,504,252]))) (NatBT.leaf (([315,0,315,315,105,105,0,0,0,0,0,0,105],[420,525,420,0,315,315,735,735,420,420,840,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([420,0,0,280,140,0,0,0,0,280,0,0,140],[140,700,700,0,420,0,420,980,560,140,560,840,280]))) (NatBT.leaf (([280,280,0,0,0,0,0,0,0,0,280,280,140],[280,0,560,840,840,560,0,280,700,420,140,420,560])))) (NatBT.node (NatBT.leaf (([0,0,315,315,105,0,0,0,210,210,0,105,0],[735,840,210,105,0,420,945,525,0,315,735,315,525]))) (NatBT.leaf (([280,280,280,0,0,0,0,140,0,0,0,140,140],[560,0,280,560,560,840,280,280,700,840,420,420,140])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([210,420,0,0,0,0,0,0,0,210,210,210,0],[210,210,630,840,840,630,0,420,630,420,0,210,630]))) (NatBT.leaf (([336,252,336,168,0,0,0,0,0,0,0,0,168],[336,168,336,252,588,588,504,504,756,756,672,672,0])))) (NatBT.node (NatBT.leaf (([0,0,336,336,0,0,0,168,336,0,0,0,84],[840,672,0,168,0,504,1008,336,84,588,756,420,336]))) (NatBT.leaf (([84,168,336,336,0,0,0,168,0,0,0,0,168],[504,336,84,336,252,672,672,420,420,840,840,588,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,420,315,0,105,0,0,0,0,0,105,210,105],[630,105,105,735,525,945,420,0,525,840,525,105,315]))) (NatBT.leaf (([0,0,420,420,0,0,0,0,210,210,0,0,0],[630,840,210,0,0,420,1050,630,0,420,840,420,420])))) (NatBT.leaf (([0,336,336,0,0,0,0,0,168,0,84,336,0],[840,168,84,756,420,1008,504,0,336,672,336,0,588])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([336,336,0,0,0,168,0,0,0,0,336,0,84],[0,168,840,672,1008,336,0,504,756,420,84,588,336]))) (NatBT.leaf (([420,0,420,420,0,0,0,0,0,0,0,0,0],[420,420,420,0,420,420,840,840,420,420,840,840,0])))) (NatBT.node (NatBT.leaf (([280,0,0,280,0,140,0,0,140,280,140,0,0],[140,840,840,140,420,0,420,980,280,0,280,700,560]))) (NatBT.leaf (([336,168,84,336,0,0,168,0,0,0,0,0,168],[84,336,504,336,672,252,420,672,840,420,588,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,280,280,0,0,0,140,0,0,0,0,280,280],[560,0,140,700,420,840,280,0,700,840,560,280,280]))) (NatBT.leaf (([336,0,0,168,168,168,0,0,0,168,84,0,168],[168,672,756,84,420,0,336,840,504,168,504,840,252])))) (NatBT.leaf (([0,360,360,0,0,0,0,0,180,0,120,240,0],[780,180,120,720,480,960,540,0,360,720,360,0,540]))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([210,0,0,420,0,0,210,0,0,210,0,0,210],[0,630,630,210,420,0,420,840,630,210,630,840,210]))) (NatBT.leaf (([280,420,0,0,0,0,0,0,0,0,140,280,140],[280,0,420,840,840,700,0,280,840,560,140,420,420])))) (NatBT.node (NatBT.leaf (([0,0,280,280,0,0,0,0,280,140,0,280,0],[840,700,140,280,0,560,840,420,0,280,560,280,700]))) (NatBT.leaf (([240,360,180,360,0,0,0,0,0,0,0,0,120],[180,360,240,360,600,540,540,600,720,660,660,720,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,420,280,0,140,0,0,280,0,0,0,140],[700,700,140,0,0,420,980,420,140,560,840,560,280]))) (NatBT.leaf (([0,420,280,280,140,0,0,0,0,0,0,0,140],[420,420,0,420,420,700,700,280,560,840,840,420,0])))) (NatBT.leaf (([420,0,0,280,0,0,0,0,0,280,280,0,0],[0,560,980,280,700,0,280,980,420,0,280,700,560]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([210,210,0,0,0,210,210,0,0,0,210,0,210],[0,210,840,630,840,210,0,420,840,420,210,630,210]))) (NatBT.leaf (([360,360,360,60,0,0,0,0,0,0,0,0,120],[360,60,360,360,720,720,420,420,840,840,540,540,0])))) (NatBT.node (NatBT.leaf (([336,0,0,336,0,0,0,0,168,336,84,0,0],[168,840,756,84,420,0,504,1008,336,0,336,672,588]))) (NatBT.leaf (([280,0,0,280,0,140,140,0,0,140,140,0,140],[0,560,840,280,560,0,280,840,560,140,420,840,280]))))) (NatBT.node (NatBT.node (NatBT.leaf (([336,0,0,336,84,0,0,0,0,336,0,0,168],[84,756,672,0,336,0,420,1008,504,168,588,840,336]))) (NatBT.leaf (([280,420,0,0,0,0,0,0,0,0,280,280,0],[280,0,560,980,980,700,0,280,700,420,0,280,560])))) (NatBT.node (NatBT.leaf (([0,168,336,0,0,0,84,168,168,0,168,168,0],[840,168,252,756,420,840,504,0,252,672,336,0,504]))) (NatBT.leaf (([336,336,168,0,0,0,0,168,0,0,0,84,168],[420,0,336,588,672,756,168,336,840,840,336,504,84])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([315,420,0,0,0,0,0,0,0,210,210,105,0],[105,210,735,735,945,525,0,525,735,420,0,315,525]))) (NatBT.leaf (([240,360,0,0,0,120,120,0,0,0,120,180,120],[180,120,600,780,840,540,0,360,840,480,120,480,300])))) (NatBT.node (NatBT.leaf (([0,0,280,280,280,0,0,0,0,0,0,140,280],[700,560,0,140,0,420,840,280,280,560,1120,560,140]))) (NatBT.leaf (([0,210,210,0,0,0,0,210,210,0,0,210,210],[840,210,0,630,210,840,420,0,420,840,420,210,420]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,336,336,0,0,0,168,168,84,0,0,168],[672,588,84,168,0,504,840,420,168,672,840,504,252]))) (NatBT.leaf (([0,168,336,336,0,0,0,168,0,0,0,84,168],[588,336,0,420,168,756,672,336,336,840,840,504,84])))) (NatBT.leaf (([336,0,0,336,0,0,0,0,84,336,168,0,0],[84,756,840,168,504,0,420,1008,336,0,336,672,588])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([280,280,0,0,0,0,280,0,0,280,0,140,0],[140,280,840,700,840,420,0,560,840,280,0,280,420]))) (NatBT.leaf (([420,140,280,280,0,0,0,0,0,0,0,0,140],[280,280,420,140,560,420,560,700,700,560,700,840,0])))) (NatBT.node (NatBT.leaf (([336,0,0,336,0,0,0,0,168,168,252,0,0],[168,672,756,252,588,0,504,840,336,0,336,672,588]))) (NatBT.leaf (([210,420,0,210,0,210,0,0,0,0,0,0,210],[0,420,420,420,630,420,210,630,840,630,420,840,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,420,420,0,0,0,0,0,0,0,0,210,210],[630,0,0,630,420,1050,420,0,630,1050,630,210,210]))) (NatBT.leaf (([0,336,336,0,0,0,0,0,0,0,252,168,168],[504,0,252,756,588,840,336,0,504,840,504,168,420])))) (NatBT.leaf (([0,420,210,0,0,0,0,0,210,0,210,210,0],[630,210,210,840,630,840,420,0,420,630,210,0,630]))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([240,0,0,360,0,120,120,0,60,240,0,0,120],[60,780,720,120,360,0,420,960,480,120,480,840,300]))) (NatBT.leaf (([84,336,336,336,0,0,0,0,0,0,0,0,168],[336,336,84,336,420,672,672,420,588,840,840,588,0])))) (NatBT.node (NatBT.leaf (([0,0,420,210,0,0,0,0,210,210,0,210,0],[840,630,210,210,0,630,840,420,0,420,630,210,630]))) (NatBT.leaf (([0,0,315,315,105,0,0,0,210,105,0,210,0],[840,735,105,210,0,525,945,420,0,315,735,315,525]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,240,360,120,0,0,120,240,60,0,0,120],[720,780,60,120,0,360,960,420,120,480,840,480,300]))) (NatBT.leaf (([168,84,336,336,0,168,0,0,0,0,0,0,168],[336,504,336,84,252,420,672,672,420,588,840,840,0])))) (NatBT.leaf (([420,420,420,0,0,0,0,0,0,0,0,0,0],[420,0,420,420,840,840,420,420,840,840,420,420,0]))))))))))

private def leaf13 : LeafData :=
  { verts := [[336,168,336,336,0,0,168,168,336,168,168,168,168],[280,280,280,420,0,0,140,140,280,280,140,140,140],[336,168,336,336,0,0,168,168,168,336,168,168,168],[210,210,210,420,0,0,210,210,210,210,210,210,210],[420,420,420,420,0,0,0,0,420,0,420,0,0],[420,420,420,420,0,0,0,0,0,420,0,420,0],[280,280,280,280,0,0,280,0,280,280,0,280,280],[280,280,280,280,0,0,0,280,280,280,280,0,280],[210,210,420,420,0,0,210,0,210,210,210,210,210],[420,210,210,420,0,0,0,210,210,210,210,210,210],[280,280,280,280,0,0,0,0,280,280,280,280,280],[280,280,280,280,0,280,0,0,280,0,280,280,280],[280,280,420,280,0,140,140,0,280,140,140,280,140],[240,360,360,360,0,120,120,0,240,240,120,240,120],[280,280,420,280,0,140,140,0,140,280,140,280,140],[168,336,336,336,0,168,168,0,168,168,168,336,168],[210,420,420,210,0,210,0,0,210,210,210,210,210],[210,210,420,210,0,210,210,0,210,210,210,210,210],[168,336,336,336,0,168,168,0,336,168,168,168,168],[280,280,280,280,280,0,0,0,0,280,280,280,280],[420,280,280,280,140,0,0,140,280,140,280,140,140],[360,360,240,360,120,0,0,120,240,240,240,120,120],[420,280,280,280,140,0,0,140,140,280,280,140,140],[336,336,168,336,168,0,0,168,168,168,336,168,168],[420,420,210,210,210,0,0,0,210,210,210,210,210],[360,360,360,240,120,120,0,0,240,120,240,240,120],[315,420,315,315,105,105,0,0,210,210,210,210,105],[360,360,360,240,120,120,0,0,120,240,240,240,120],[280,420,280,280,140,140,0,0,140,140,280,280,140],[336,336,336,168,168,168,0,0,168,168,336,168,168],[280,420,280,280,140,140,0,0,280,140,280,140,140],[336,336,168,336,168,0,0,168,168,336,168,168,168],[280,420,280,280,140,140,0,0,140,280,140,280,140],[210,420,210,210,210,210,0,0,210,210,210,210,210],[420,210,210,210,210,0,0,210,210,210,210,210,210],[336,336,336,168,168,168,0,0,168,168,168,336,168]], wts := [66346,32607,3318,3318,3318,32607,17608,21658,41450,29030,65238,18601,38757,51707,7845,66816,9090,2411,58512,50074,37187,11657,56233,18315,33090,38563,3248,53553,13051,40225,6705,11198,22703,40225,131,2749,23062,4731,11636], tidx := [[0,1,0,2,3,4,5,6,7,8,9,10,11,12,11,13,14,15,13,9,16,17,16,18,19,20,21,20,22,23,22,24,25,14,8,26],[27,28,29,30,3,4,31,32,30,33,34,35,36,37,28,38,39,30,40,34,41,42,43,44,45,46,47,42,48,44,48,49,50,39,33,51],[52,53,54,55,56,57,58,59,55,60,59,61,62,63,64,65,66,67,65,68,69,70,71,72,73,74,75,76,77,78,77,79,80,81,73,78],[52,53,54,55,56,57,58,59,55,60,59,61,62,63,64,65,66,67,65,68,69,70,71,72,73,74,75,76,77,78,77,79,80,81,73,78],[52,53,54,55,56,57,58,59,55,60,59,61,62,63,64,65,66,67,65,68,69,70,71,72,73,74,75,76,77,78,77,79,80,81,73,78],[27,28,29,30,3,4,31,32,30,33,34,35,36,37,28,38,39,30,40,34,41,42,43,44,45,46,47,42,48,44,48,49,50,39,33,51],[82,83,82,84,85,86,87,88,89,90,91,91,92,93,92,94,95,89,96,97,98,99,98,100,101,102,103,102,104,105,106,100,104,101,107,108],[109,110,111,112,113,114,115,116,117,112,115,118,119,120,121,122,123,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,134,138,139,140],[141,142,143,144,56,57,145,146,144,147,146,148,149,150,151,152,153,153,154,155,156,157,158,159,160,161,162,163,164,165,164,143,151,153,160,166],[167,110,168,112,113,169,170,171,117,112,170,172,119,173,174,122,123,123,124,175,126,127,128,129,130,176,132,177,134,135,136,129,134,138,139,178],[179,180,181,182,113,169,183,184,185,182,183,186,187,188,189,190,191,191,179,192,193,194,195,196,197,198,199,200,201,202,193,203,195,197,197,204],[205,206,207,208,85,86,209,210,211,208,212,213,214,215,214,216,217,211,218,219,206,220,221,222,223,224,225,224,226,227,228,229,230,223,208,231],[205,206,207,208,232,86,209,233,211,208,213,212,234,215,214,216,217,211,235,219,221,220,221,222,223,224,225,224,226,236,228,237,230,223,208,216],[141,238,239,144,240,57,145,241,144,242,146,243,149,244,151,152,153,153,245,155,156,246,247,159,160,161,248,249,164,250,164,239,151,153,160,166],[251,252,253,254,255,255,256,257,254,258,257,257,252,259,260,261,262,263,264,257,265,266,265,267,268,269,270,271,272,273,272,274,272,275,276,273],[251,277,251,254,278,279,280,281,282,283,281,281,252,284,252,285,263,263,286,281,287,288,265,289,290,291,292,269,252,293,252,289,294,275,276,295],[296,206,207,208,232,86,209,210,211,208,212,213,214,215,214,216,217,211,235,219,221,220,221,222,223,224,225,224,226,227,228,229,230,223,208,216],[0,297,0,2,3,298,5,299,300,8,301,302,11,303,304,305,14,300,305,301,16,306,16,18,19,20,307,308,22,309,22,310,311,14,8,26],[253,312,253,254,279,313,281,314,315,254,281,314,316,317,316,285,318,263,319,314,252,320,252,289,275,321,322,321,323,324,323,289,252,275,276,324],[27,28,29,30,3,298,325,32,30,33,326,327,36,328,36,329,39,30,40,326,41,330,41,331,332,46,333,334,335,44,48,336,337,39,33,338],[339,53,54,55,56,57,58,59,55,60,59,61,62,63,64,340,66,67,341,342,69,70,71,72,73,74,75,76,77,343,77,344,80,81,73,78],[82,83,345,84,85,86,346,88,89,90,91,91,92,93,92,94,95,89,347,97,348,99,348,349,101,350,103,102,104,351,352,100,104,353,107,108],[354,355,356,182,113,114,357,358,359,182,357,186,360,361,362,190,191,191,354,363,193,194,195,364,197,198,199,365,201,202,193,203,195,197,197,366],[253,312,367,254,313,313,314,368,315,254,314,314,316,317,316,319,318,263,319,369,252,370,371,372,275,373,374,373,375,376,375,377,323,275,276,376],[378,277,378,379,279,279,281,281,282,283,281,380,381,382,381,383,384,384,285,385,386,387,386,388,389,390,391,390,392,393,392,388,252,394,389,393],[395,238,239,144,240,57,145,146,144,242,241,148,149,244,151,152,153,153,245,155,156,157,247,159,160,161,162,249,164,250,149,239,151,153,160,396],[52,53,54,55,240,57,58,397,55,60,59,398,399,63,64,65,400,67,340,68,69,70,71,72,73,74,75,76,77,343,77,79,80,81,73,343],[205,206,207,208,232,86,401,233,211,208,213,213,214,215,214,216,402,211,235,219,206,220,221,403,223,404,225,405,230,236,406,237,230,223,208,231],[407,408,407,409,278,278,410,280,409,258,280,411,412,413,412,414,415,416,414,280,265,288,265,267,290,417,418,417,419,293,419,267,419,415,276,420],[251,252,251,254,255,255,257,257,263,276,257,280,260,259,260,261,262,263,261,257,265,266,421,274,268,269,270,271,272,293,272,267,272,275,276,293],[367,422,423,254,313,313,314,368,315,424,314,281,316,317,316,319,318,263,285,369,371,370,371,289,425,373,374,373,375,426,375,377,375,425,427,376],[141,142,239,144,240,57,145,146,144,242,146,148,149,150,151,152,153,153,245,428,156,246,247,159,160,161,248,249,164,250,164,239,151,153,160,166],[429,83,82,84,232,86,87,430,89,431,432,432,92,93,92,94,95,89,96,433,348,434,348,100,101,350,435,350,104,436,106,349,104,101,107,437],[251,252,251,254,255,255,257,257,263,276,257,280,260,259,260,261,262,263,261,257,265,266,421,274,268,269,270,271,272,293,272,267,272,275,276,293],[407,438,251,254,278,278,410,280,254,258,280,411,252,439,252,285,275,263,286,281,265,288,265,267,290,269,292,269,294,293,294,289,294,275,276,420],[0,297,440,2,3,298,441,299,300,8,301,302,304,303,304,442,14,15,305,9,16,306,16,18,19,308,307,308,22,443,22,310,311,14,8,444],[179,355,181,182,113,169,357,184,185,182,183,186,187,188,189,445,191,191,354,363,193,194,195,196,197,446,447,200,201,202,193,203,201,197,197,204],[448,449,450,254,255,255,256,451,89,452,257,257,92,453,92,454,95,89,264,257,455,456,455,457,458,459,460,459,461,273,462,463,461,458,452,464],[82,465,345,431,232,86,87,430,89,431,432,432,92,466,92,94,95,89,347,433,348,99,348,100,101,102,103,350,104,436,106,100,104,101,107,108]], rOpt := some [[31],[24,25],[14,12,23],[22,4,16,26],[-1,-1,-14,-23,41],[-13,9,-9,-25,-18,31],[0,0,3,5,-9,0,7],[4,-2,2,6,5,-7,0,7],[24,7,-8,-3,-11,5,1,1,38],[12,14,16,2,11,1,-1,-1,-5,35],[0,0,0,0,0,0,0,0,0,0,7],[2,-2,1,4,3,-5,0,0,0,0,0,7],[6,-5,-15,-1,-10,0,1,1,11,-7,0,0,24],[8,1,-11,-6,-7,4,0,1,9,-5,0,0,8,20],[3,-2,-9,-1,-8,1,0,0,6,-3,0,0,5,3,19],[2,-8,-10,2,-13,-6,1,0,5,-4,0,0,5,3,3,14],[-10,-13,-19,3,-9,-6,1,1,12,-5,0,0,10,5,3,4,34],[12,-6,-4,17,-18,-9,1,1,8,-5,0,0,7,4,3,5,2,17],[11,-1,-7,0,-6,-2,1,2,9,-7,0,0,8,4,1,0,3,5,18],[0,0,3,4,-7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7],[-1,2,7,2,8,-1,-1,-1,-6,6,0,0,-6,-3,-1,-2,0,-2,-2,0,21],[-4,6,8,-2,9,2,-1,-1,-6,6,0,0,-6,-3,-2,-4,-1,-2,-4,0,1,19],[-10,4,14,2,10,-2,-1,-1,-10,8,0,0,-9,-5,-3,-3,-2,-4,-5,0,2,2,21],[-13,2,12,6,7,-6,-1,0,-6,4,0,0,-5,-3,-3,-8,0,-1,0,0,0,1,1,11],[-25,-7,3,6,1,-6,0,-1,-9,8,0,0,-6,-3,1,-1,3,-2,-6,0,3,2,4,1,35],[-12,-7,-8,-4,0,0,0,0,2,-1,0,0,2,0,2,2,2,0,0,0,1,-1,1,0,1,20],[-14,-3,-7,-6,2,3,0,0,0,1,0,0,0,0,0,0,1,-1,-2,0,0,1,1,0,1,1,18],[-19,-7,-5,-3,1,0,0,-1,-3,1,0,0,-1,-1,0,1,1,-2,-3,0,1,0,1,0,2,2,1,19],[-21,-12,-8,2,-4,-8,0,0,0,-2,0,0,2,0,1,3,3,0,-1,0,0,0,1,1,2,1,1,1,21],[-16,-9,-4,10,3,-7,0,0,-7,3,1,0,-5,-3,-2,-2,-1,-3,-5,0,1,0,0,2,1,0,0,1,1,11],[-11,-6,-4,3,-1,-3,0,0,1,0,0,0,2,0,0,0,2,0,0,0,0,0,1,1,1,1,1,1,1,1,19],[2,7,17,5,8,-1,-1,-1,-9,7,0,0,-8,-5,-2,-3,-3,-3,-10,0,1,1,1,1,0,-1,0,0,0,0,-1,11],[-9,-4,-3,-2,-3,-2,0,0,-1,1,0,0,0,-1,1,2,0,1,0,0,1,0,1,1,3,-1,0,1,1,0,-1,-1,21],[-9,-14,0,22,-9,-17,1,0,0,-1,0,0,2,0,2,4,2,1,-3,0,1,0,1,0,2,1,1,2,2,2,1,-3,0,19],[2,0,17,22,2,-15,0,0,-5,5,0,0,-5,-2,-1,-3,0,0,-1,0,2,1,1,2,1,-1,0,0,1,1,0,2,1,1,15],[-13,-10,-7,4,-7,-6,1,0,3,-5,0,0,4,2,3,5,1,1,0,0,-2,-1,0,-1,0,1,1,1,1,0,0,-4,-1,2,-2,12]] }


set_option maxRecDepth 4096 in
private theorem inv13_ok : checkInvRoot 13 adj13 minv13 12 2520 v13Stage0 = true := by decide
private theorem clip13_4_ok : checkCoordClip 13 4 v13Stage0 v13Stage1 = true := by decide
private theorem clip13_5_ok : checkCoordClip 13 5 v13Stage1 v13Stage2 = true := by decide
private theorem clip13_6_ok : checkCoordClip 13 6 v13Stage2 v13Stage3 = true := by decide
private theorem clip13_7_ok : checkCoordClip 13 7 v13Stage3 v13Stage4 = true := by decide
private theorem red13_ok : checkSegReduce 13 v13Stage4 leaf13.verts wits13 = true := by decide
private theorem rowBT13_ok : checkRowBT 13 adj13 rowBT13 = true := by decide
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem leaf13_ok : checkLeaf 13 2520 1024 rowBT13 leaf13 = true := by decide

/-- Main Theorem 1: Every feasible weight distribution on the 13-vertex square `i = 2`
Vega template (all 13 weighted degrees at least `1 / 3`) has a fractional half of
undirected edge energy at most `1 / 50`. -/
theorem vega13_square_i2_sparse_half (w : Fin 13 → ℝ)
    (hw_nn : ∀ i : Fin 13, 0 ≤ w i)
    (hw_sum : ∑ i : Fin 13, w i = 1)
    (hw_deg : ∀ r : Fin 13, (1 / 3 : ℝ) ≤ ∑ j : Fin 13, if adj13 r j then w j else 0) :
    HasSparseHalf adj13 w := by
  have h0 : InConvHull 2520 v13Stage0 w := inConvHull_of_inv adj13 minv13 12 2520 v13Stage0 inv13_ok w hw_sum hw_deg
  have h1 : InConvHull 2520 v13Stage1 w := inConvHull_of_coordClip 2520 (by norm_num) ⟨4, by omega⟩ _ _ clip13_4_ok w h0 (hw_nn _)
  have h2 : InConvHull 2520 v13Stage2 w := inConvHull_of_coordClip 2520 (by norm_num) ⟨5, by omega⟩ _ _ clip13_5_ok w h1 (hw_nn _)
  have h3 : InConvHull 2520 v13Stage3 w := inConvHull_of_coordClip 2520 (by norm_num) ⟨6, by omega⟩ _ _ clip13_6_ok w h2 (hw_nn _)
  have h4 : InConvHull 2520 v13Stage4 w := inConvHull_of_coordClip 2520 (by norm_num) ⟨7, by omega⟩ _ _ clip13_7_ok w h3 (hw_nn _)
  have h5 : InConvHullNat 2520 leaf13.verts w := inConvHull_of_segReduce 2520 (by norm_num) _ _ _ red13_ok w h4
  exact leaf_cert_sound adj13 adj13_sym 2520 1024 (by norm_num) (by norm_num) (by norm_num) rowBT13 rowBT13_ok leaf13 leaf13_ok w h5


/- ## Section 3: `12v_del_L2_i2` Data and Proof -/

def adj12 (i j : Fin 12) : Bool :=
  match i.1 with
  | 0 => j.1 == 2 || j.1 == 4 || j.1 == 6 || j.1 == 7 || j.1 == 10
  | 1 => j.1 == 3 || j.1 == 4 || j.1 == 5 || j.1 == 7 || j.1 == 8
  | 2 => j.1 == 0 || j.1 == 5 || j.1 == 8 || j.1 == 9
  | 3 => j.1 == 1 || j.1 == 6 || j.1 == 9 || j.1 == 10
  | 4 => j.1 == 0 || j.1 == 1 || j.1 == 9
  | 5 => j.1 == 1 || j.1 == 2 || j.1 == 6 || j.1 == 10
  | 6 => j.1 == 0 || j.1 == 3 || j.1 == 5 || j.1 == 8
  | 7 => j.1 == 0 || j.1 == 1 || j.1 == 11
  | 8 => j.1 == 1 || j.1 == 2 || j.1 == 6 || j.1 == 11
  | 9 => j.1 == 2 || j.1 == 3 || j.1 == 4 || j.1 == 11
  | 10 => j.1 == 0 || j.1 == 3 || j.1 == 5 || j.1 == 11
  | 11 => j.1 == 7 || j.1 == 8 || j.1 == 9 || j.1 == 10
  | _ => false

private lemma adj12_sym : ∀ i j : Fin 12, adj12 i j = adj12 j i := by decide


private def perm12 (i : Fin 12) : Fin 12 :=
  match i.1 with
  | 0 => ⟨1, by omega⟩ | 1 => ⟨0, by omega⟩ | 2 => ⟨3, by omega⟩ | 3 => ⟨2, by omega⟩
  | 4 => ⟨4, by omega⟩ | 5 => ⟨6, by omega⟩ | 6 => ⟨5, by omega⟩ | 7 => ⟨7, by omega⟩
  | 8 => ⟨10, by omega⟩ | 9 => ⟨9, by omega⟩ | 10 => ⟨8, by omega⟩ | _ => ⟨11, by omega⟩

private lemma perm12_invol : ∀ i : Fin 12, perm12 (perm12 i) = i := by decide
private lemma perm12_adj : ∀ i j : Fin 12, adj12 (perm12 i) (perm12 j) = adj12 i j := by decide

private def minv12 : List (List ℤ) :=
  [[6,-5,-1,-1,3,-4,7,3,-1,-1,-1,-1],
   [-5,6,-1,-1,3,7,-4,3,-1,-1,-1,-1],
   [-1,-1,2,-9,5,8,-3,-6,2,2,2,2],
   [-1,-1,-9,2,5,-3,8,-6,2,2,2,2],
   [3,3,5,5,-4,-2,-2,7,-6,5,-6,-6],
   [-4,7,8,-3,-2,10,-12,-2,-3,-3,8,-3],
   [7,-4,-3,8,-2,-12,10,-2,8,-3,-3,-3],
   [3,3,-6,-6,7,-2,-2,-4,5,-6,5,5],
   [-1,-1,2,2,-6,-3,8,5,2,2,-9,2],
   [-1,-1,2,2,5,-3,-3,-6,2,2,2,2],
   [-1,-1,2,2,-6,8,-3,5,-9,2,2,2],
   [-1,-1,2,2,-6,-3,-3,5,2,2,2,2]]

private def s0_12 : List (List ℤ) :=
  [[60,30,30,30,30,0,30,30,30,30,30,30],
   [30,60,30,30,30,30,0,30,30,30,30,30],
   [40,40,40,0,40,40,0,0,40,40,40,40],
   [40,40,0,40,40,0,40,0,40,40,40,40],
   [60,60,60,60,0,0,0,60,0,60,0,0],
   [0,120,120,0,0,120,-120,0,0,0,120,0],
   [120,0,0,120,0,-120,120,0,120,0,0,0],
   [60,60,0,0,60,0,0,0,60,0,60,60],
   [40,40,40,40,0,0,40,40,40,40,0,40],
   [40,40,40,40,40,0,0,0,40,40,40,40],
   [40,40,40,40,0,40,0,40,0,40,40,40],
   [40,40,40,40,0,0,0,40,40,40,40,40]]

set_option maxRecDepth 16384 in
private def rowBT12 : NatBT (List ℕ × List ℕ) :=
  NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([60,30,0,0,0,0,0,0,30,30,30,0],[30,30,120,90,120,60,90,90,30,0,60,90]))) (NatBT.leaf (([0,0,0,40,40,0,0,0,40,0,40,20],[80,120,40,40,0,40,80,20,20,100,60,80])))) (NatBT.leaf (([20,40,0,0,0,0,40,0,0,40,40,0],[80,0,60,160,100,120,20,60,80,0,20,80])))) (NatBT.node (NatBT.leaf (([0,0,48,24,24,24,0,24,24,0,12,0],[108,120,48,12,0,60,72,0,48,96,48,60]))) (NatBT.leaf (([0,0,40,40,0,0,0,40,40,0,0,20],[80,120,40,0,0,40,80,20,60,100,60,80]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,60,60,0,0,0,60,0,0,0,0],[120,120,0,0,0,60,60,0,60,120,60,60]))) (NatBT.leaf (([48,48,0,0,0,12,12,0,12,24,0,24],[12,24,96,84,120,60,72,120,84,24,84,36])))) (NatBT.node (NatBT.leaf (([48,48,0,0,0,24,0,0,24,24,0,12],[0,48,120,72,120,48,96,108,60,12,84,48]))) (NatBT.leaf (([0,0,50,30,20,10,0,30,20,0,20,0],[120,110,30,20,0,70,60,0,50,100,40,70])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([48,0,0,48,12,0,0,0,48,0,0,24],[12,108,96,0,48,0,144,72,24,84,120,48]))) (NatBT.leaf (([60,0,0,60,0,0,0,0,30,0,0,30],[0,90,90,0,60,0,150,90,30,90,150,30])))) (NatBT.leaf (([0,60,60,60,0,0,0,0,0,0,0,0],[60,60,0,60,60,120,60,60,120,120,60,0])))) (NatBT.node (NatBT.leaf (([40,0,0,40,40,0,0,0,40,0,0,20],[40,120,80,0,40,0,120,60,20,100,100,40]))) (NatBT.leaf (([0,0,20,0,20,20,0,20,20,40,40,0],[100,80,80,80,40,60,40,0,20,40,20,120]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,20,40,0,0,0,40,40,0,40,0],[100,120,40,40,0,60,80,0,20,60,40,120]))) (NatBT.leaf (([0,0,0,40,40,0,40,0,0,0,20,40],[100,80,0,60,0,60,40,40,80,120,80,20])))) (NatBT.node (NatBT.leaf (([0,0,40,40,40,0,0,0,0,0,20,40],[100,80,0,20,0,60,40,40,80,160,80,20]))) (NatBT.leaf (([20,40,20,0,0,0,20,0,0,40,40,0],[80,0,60,140,100,120,20,60,80,20,20,80]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([60,0,0,30,0,0,0,30,30,30,0,0],[30,90,120,30,90,0,120,60,0,30,90,90]))) (NatBT.leaf (([0,0,48,24,24,12,0,24,0,0,48,0],[144,84,12,48,0,96,36,0,48,96,36,72])))) (NatBT.leaf (([0,0,0,0,60,0,0,0,60,0,0,60],[60,120,60,0,0,0,60,60,60,120,60,60])))) (NatBT.node (NatBT.leaf (([40,40,40,0,20,0,0,0,0,0,0,40],[60,20,40,40,80,80,40,120,120,100,80,0]))) (NatBT.leaf (([0,40,0,0,40,0,40,0,0,0,20,40],[100,40,0,100,40,100,0,80,120,80,40,20]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,0,0,40,0,20,0,40,40,40,0],[100,80,80,100,40,60,40,0,20,40,0,120]))) (NatBT.leaf (([0,0,36,36,24,12,0,24,36,0,12,0],[96,132,48,12,0,48,84,0,36,96,48,72])))) (NatBT.node (NatBT.leaf (([0,40,0,0,0,0,20,20,50,20,30,0],[70,70,70,110,60,90,50,40,60,0,0,120]))) (NatBT.leaf (([0,48,48,0,12,0,0,0,0,24,48,0],[108,12,24,120,72,144,0,48,96,60,0,72])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,0,0,40,0,0,0,0,40,40,0,20],[0,80,120,40,80,0,120,60,20,60,100,80]))) (NatBT.leaf (([0,0,0,0,30,0,30,0,60,30,30,0],[90,90,90,90,30,60,60,0,30,30,0,120])))) (NatBT.node (NatBT.leaf (([45,45,0,0,0,0,15,0,0,30,30,15],[45,0,75,120,120,90,45,105,75,15,60,60]))) (NatBT.leaf (([0,45,30,0,15,0,15,0,0,0,45,30],[105,15,0,105,45,135,0,75,120,75,30,45]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,48,48,0,0,0,0,12,0,24,48,0],[108,12,24,120,72,144,0,48,96,48,0,84]))) (NatBT.leaf (([0,40,40,20,40,0,0,0,0,0,0,40],[80,60,0,40,40,80,20,80,120,140,60,0])))) (NatBT.node (NatBT.leaf (([0,0,20,20,30,0,20,20,20,0,0,50],[90,90,20,20,0,40,40,50,90,120,70,40]))) (NatBT.leaf (([48,0,0,24,0,24,0,12,24,24,0,24],[12,84,120,24,72,0,120,72,24,48,120,60])))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([60,30,30,30,0,0,0,0,0,0,0,30],[30,30,60,30,90,60,90,120,90,90,120,0]))) (NatBT.leaf (([0,0,30,30,30,0,30,0,60,0,0,0],[90,120,60,30,0,60,90,0,60,90,30,60])))) (NatBT.leaf (([0,0,16,0,12,32,0,32,12,32,44,0],[104,88,76,76,32,60,44,0,16,28,32,120])))) (NatBT.node (NatBT.leaf (([0,40,0,0,20,0,40,0,0,0,40,40],[100,20,0,120,40,120,0,80,120,60,40,40]))) (NatBT.leaf (([0,0,0,20,0,20,0,40,20,40,40,0],[80,100,80,80,40,40,60,0,0,20,40,140]))))) (NatBT.node (NatBT.node (NatBT.leaf (([60,30,0,30,0,0,0,0,0,30,0,30],[0,30,90,60,120,30,90,120,60,60,120,30]))) (NatBT.leaf (([48,48,0,0,0,12,0,0,48,24,0,0],[0,60,132,72,120,48,108,96,48,0,60,72])))) (NatBT.node (NatBT.leaf (([48,0,0,48,24,0,0,12,48,0,0,0],[36,132,96,0,48,0,144,48,0,72,96,60]))) (NatBT.leaf (([50,0,0,30,20,20,0,0,20,20,0,20],[20,90,110,20,70,0,120,70,20,70,120,40])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([48,0,0,24,24,24,0,0,24,12,0,24],[24,96,108,12,60,0,120,72,24,72,120,36]))) (NatBT.leaf (([0,0,40,40,0,0,0,40,0,0,20,40],[100,80,0,20,0,60,40,40,80,120,80,60])))) (NatBT.node (NatBT.leaf (([0,0,24,36,24,0,0,24,48,0,24,0],[96,132,48,24,0,48,84,0,24,84,36,96]))) (NatBT.leaf (([40,0,0,40,0,40,0,40,0,0,0,20],[40,120,80,0,40,0,120,60,20,60,140,40]))))) (NatBT.node (NatBT.node (NatBT.leaf (([48,48,12,0,0,24,0,0,0,24,0,24],[12,24,96,72,120,60,72,120,84,36,96,24]))) (NatBT.leaf (([0,48,36,0,0,0,12,12,0,24,36,12],[96,12,24,120,72,132,0,60,108,48,12,72])))) (NatBT.node (NatBT.leaf (([50,0,0,20,30,0,0,10,50,20,0,0],[40,110,120,20,70,0,120,50,0,50,70,80]))) (NatBT.leaf (([0,0,48,24,24,12,0,0,0,0,48,24],[120,60,12,48,0,96,36,24,72,120,60,48]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,0,0,40,0,0,0,20,40,40,0,0],[20,100,120,40,80,0,120,40,0,40,80,100]))) (NatBT.leaf (([0,48,48,0,24,0,0,0,0,12,48,0],[120,24,12,108,60,144,0,48,96,72,0,60])))) (NatBT.leaf (([0,20,40,40,0,0,0,40,0,0,0,40],[80,80,0,20,20,60,40,60,100,120,80,40])))) (NatBT.node (NatBT.leaf (([0,50,20,0,20,0,20,20,0,20,30,0],[110,40,20,120,70,120,0,50,90,40,0,70]))) (NatBT.leaf (([40,0,0,40,20,20,0,0,20,0,0,40],[20,100,80,0,40,0,120,80,40,100,140,20]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,30,0,30,0,30,30,30,0,30,0],[150,90,30,60,0,90,30,0,60,60,0,90]))) (NatBT.leaf (([0,0,40,40,20,0,0,20,20,0,0,40],[80,100,20,0,0,40,60,40,80,140,80,40])))) (NatBT.node (NatBT.leaf (([40,0,0,40,0,0,0,0,40,40,20,0],[20,80,120,60,80,20,120,40,0,40,80,100]))) (NatBT.leaf (([50,0,0,50,20,0,0,20,20,0,0,20],[40,110,70,0,50,0,120,70,20,90,120,40])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([0,48,24,0,12,0,24,24,0,24,24,0],[108,36,24,120,72,120,0,48,96,36,0,72]))) (NatBT.leaf (([0,0,40,40,0,0,40,40,20,0,0,0],[120,100,20,40,0,80,60,0,80,80,40,60])))) (NatBT.node (NatBT.leaf (([50,0,0,20,0,0,0,20,50,20,0,20],[20,90,120,20,70,0,120,70,20,40,90,90]))) (NatBT.leaf (([0,50,50,0,0,0,0,10,0,50,20,0],[80,10,50,120,100,120,0,50,100,50,0,80]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,48,24,0,24,0,24,12,0,0,24,24],[108,36,0,96,48,120,0,72,120,72,24,36]))) (NatBT.leaf (([40,0,40,0,40,20,0,0,0,0,0,40],[80,60,60,0,40,40,60,80,80,120,100,0])))) (NatBT.node (NatBT.leaf (([44,0,0,32,12,32,0,16,12,0,0,32],[28,104,88,0,44,0,120,76,32,76,140,28]))) (NatBT.leaf (([0,0,30,30,30,0,30,30,0,0,0,30],[120,90,0,30,0,60,30,30,90,120,60,30]))))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([48,48,0,0,0,0,0,0,24,24,36,0],[36,24,96,108,120,84,72,96,48,0,48,84]))) (NatBT.leaf (([40,40,0,20,0,0,40,0,0,0,0,40],[40,20,40,80,80,80,60,120,120,60,100,0])))) (NatBT.leaf (([0,44,44,0,0,0,0,32,0,16,44,0],[120,32,16,104,60,132,0,44,88,44,0,92])))) (NatBT.node (NatBT.leaf (([0,0,40,40,0,0,0,40,40,0,20,0],[100,120,40,20,0,60,80,0,40,80,40,100]))) (NatBT.leaf (([0,0,36,24,24,0,0,24,24,0,48,0],[132,96,24,48,0,84,48,0,36,84,24,96]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,40,40,20,0,20,20,20,0,20,0],[120,100,20,40,0,80,60,0,60,100,40,60]))) (NatBT.leaf (([0,48,36,0,0,0,12,24,0,24,36,0],[108,24,24,120,72,132,0,48,96,36,0,84])))) (NatBT.node (NatBT.leaf (([40,0,0,40,0,0,0,40,40,20,0,0],[40,120,100,20,60,0,120,40,0,40,80,100]))) (NatBT.leaf (([50,50,30,30,0,0,0,0,0,0,0,20],[30,30,50,50,100,80,80,120,100,80,100,0])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([45,45,15,30,0,15,0,0,0,0,0,30],[15,45,60,45,90,60,90,120,90,75,120,0]))) (NatBT.leaf (([0,0,0,60,0,0,0,0,60,0,60,0],[60,120,60,60,0,60,120,0,0,60,60,120])))) (NatBT.leaf (([20,40,40,40,0,0,0,0,0,0,0,40],[40,40,20,40,60,80,60,100,120,120,100,0])))) (NatBT.node (NatBT.leaf (([48,0,0,24,12,24,0,0,24,24,0,24],[12,84,120,24,72,0,120,72,24,60,120,48]))) (NatBT.leaf (([0,0,30,30,30,15,15,0,0,0,30,30],[105,75,15,45,0,75,45,30,75,120,75,30]))))) (NatBT.node (NatBT.node (NatBT.leaf (([60,30,0,0,0,0,30,0,0,30,0,30],[30,0,90,90,120,60,60,120,90,30,90,30]))) (NatBT.leaf (([0,0,36,36,24,12,12,12,0,0,24,24],[108,84,12,36,0,72,48,24,72,120,72,36])))) (NatBT.node (NatBT.leaf (([0,0,0,20,0,0,0,40,40,40,40,0],[80,100,80,80,40,40,60,0,0,20,20,160]))) (NatBT.leaf (([48,0,0,24,24,24,0,0,48,0,0,12],[24,120,120,0,48,0,144,60,12,60,108,48]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([60,0,0,60,0,0,0,0,0,60,0,0],[0,60,120,60,120,0,120,60,0,60,120,60]))) (NatBT.leaf (([0,48,48,0,0,0,0,0,0,24,48,12],[96,0,24,120,72,144,0,60,108,60,12,72])))) (NatBT.leaf (([0,0,24,48,24,0,24,24,0,0,12,24],[108,96,0,36,0,60,48,24,72,120,72,36])))) (NatBT.node (NatBT.leaf (([40,40,0,40,0,0,0,0,0,20,0,40],[0,40,60,60,100,40,80,120,80,80,120,20]))) (NatBT.leaf (([48,48,24,0,0,0,12,0,0,24,0,24],[36,0,72,84,120,84,48,120,108,48,72,24]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,0,20,20,0,20,20,40,40,20,0],[80,100,80,80,40,40,60,0,20,40,20,120]))) (NatBT.leaf (([0,0,36,36,24,12,12,24,12,0,0,24],[96,108,24,12,0,48,60,24,72,120,72,36])))) (NatBT.node (NatBT.leaf (([0,40,40,0,0,0,20,20,0,0,20,40],[100,20,0,80,40,120,0,80,140,80,40,40]))) (NatBT.leaf (([0,40,20,0,40,0,20,0,0,0,20,40],[100,40,0,80,40,100,0,80,120,100,40,20])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([0,40,40,0,20,0,0,0,0,40,40,0],[100,20,40,120,80,120,0,40,80,60,0,80]))) (NatBT.leaf (([0,40,40,0,0,0,0,0,20,40,40,0],[80,20,60,120,80,120,20,40,80,40,0,100])))) (NatBT.node (NatBT.leaf (([48,48,0,0,0,0,24,0,0,24,24,12],[48,0,72,120,120,96,48,108,84,12,60,48]))) (NatBT.leaf (([0,50,50,0,20,0,0,20,0,0,20,20],[110,40,0,70,50,120,0,70,120,90,20,40]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,45,30,0,30,0,15,0,0,0,30,30],[105,30,0,90,45,120,0,75,120,90,30,30]))) (NatBT.leaf (([40,40,0,0,0,40,0,0,20,40,0,0],[0,60,140,80,120,40,100,80,40,0,80,60])))) (NatBT.node (NatBT.leaf (([44,44,0,0,0,4,0,0,12,32,44,0],[44,16,92,120,120,88,60,88,44,0,48,88]))) (NatBT.leaf (([0,48,36,36,24,0,12,0,0,0,0,24],[72,60,0,60,48,96,36,72,120,120,60,0])))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([60,60,0,60,0,0,0,0,0,0,0,0],[0,60,60,60,120,60,120,120,60,60,120,0]))) (NatBT.leaf (([48,0,0,48,0,0,0,24,48,12,0,0],[24,120,108,12,60,0,144,48,0,48,96,84])))) (NatBT.leaf (([20,0,0,0,40,0,0,0,40,40,40,0],[80,80,100,80,60,40,60,20,0,40,20,120])))) (NatBT.node (NatBT.leaf (([48,48,48,12,0,0,0,0,0,0,0,24],[48,12,48,48,96,96,60,120,120,84,84,0]))) (NatBT.leaf (([48,0,12,24,24,24,0,0,24,0,0,24],[36,96,96,0,48,12,120,72,36,84,120,24]))))) (NatBT.node (NatBT.node (NatBT.leaf (([48,48,0,36,0,0,0,0,0,24,0,24],[0,36,72,72,120,48,84,120,72,60,108,24]))) (NatBT.leaf (([48,0,0,36,12,12,0,0,48,0,0,24],[12,108,108,0,48,0,144,72,24,72,120,48])))) (NatBT.node (NatBT.leaf (([40,0,20,40,0,0,0,0,40,0,0,40],[20,80,80,0,40,20,120,80,60,100,120,40]))) (NatBT.leaf (([0,0,30,30,30,0,15,0,30,0,45,0],[120,90,30,60,0,90,60,0,45,90,30,75])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,20,0,0,0,40,0,0,40,40,0,0],[0,80,160,60,100,20,120,60,20,0,80,80]))) (NatBT.leaf (([0,30,30,0,30,0,30,0,0,30,30,0],[120,30,30,120,60,120,0,30,90,60,0,60])))) (NatBT.node (NatBT.leaf (([45,45,0,0,0,15,0,0,30,30,0,15],[0,45,120,75,120,45,90,105,60,15,75,60]))) (NatBT.leaf (([45,0,0,30,15,15,0,0,45,30,0,0],[15,105,135,30,75,0,135,45,0,45,90,75]))))) (NatBT.node (NatBT.node (NatBT.leaf (([48,48,0,0,0,0,24,0,12,24,0,24],[24,12,84,96,120,72,60,120,96,24,72,36]))) (NatBT.leaf (([0,40,40,0,0,0,40,40,0,0,0,20],[120,40,0,80,40,120,0,60,140,60,20,40])))) (NatBT.node (NatBT.leaf (([48,0,0,36,0,0,0,24,48,24,0,0],[24,108,120,24,72,0,132,48,0,36,84,96]))) (NatBT.leaf (([0,0,48,24,24,24,0,0,36,0,0,24],[72,108,60,0,0,48,84,24,72,120,72,36]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,0,0,0,20,40,0,0,40,0,0,40],[20,100,120,0,40,0,120,80,40,60,120,40]))) (NatBT.leaf (([0,0,48,24,24,24,0,0,48,0,12,0],[84,120,72,12,0,60,96,0,48,96,48,60])))) (NatBT.leaf (([0,48,48,0,24,0,0,12,0,0,48,0],[132,36,0,96,48,144,0,48,96,72,0,60])))) (NatBT.node (NatBT.leaf (([0,50,20,0,30,0,20,0,0,0,30,30],[100,30,0,100,50,120,0,80,120,80,30,30]))) (NatBT.leaf (([0,0,20,20,30,0,20,20,40,0,30,0],[120,110,40,50,0,70,60,0,40,70,20,90]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,48,12,24,0,0,24,24,0,48,0],[144,84,24,48,0,96,36,0,48,84,12,96]))) (NatBT.leaf (([48,0,0,36,24,12,0,12,48,0,0,0],[36,132,108,0,48,0,144,48,0,60,96,60])))) (NatBT.node (NatBT.leaf (([0,20,40,0,40,0,0,0,0,0,40,40],[120,40,0,60,20,100,0,60,100,120,40,40]))) (NatBT.leaf (([48,12,0,24,0,24,0,0,24,24,0,24],[0,72,120,36,84,12,120,84,36,48,120,48])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([0,0,30,30,30,0,30,30,0,0,30,0],[150,90,0,60,0,90,30,0,60,90,30,60]))) (NatBT.leaf (([40,40,0,0,0,0,20,0,0,40,40,0],[60,0,80,140,120,100,40,80,60,0,40,80])))) (NatBT.node (NatBT.leaf (([0,0,0,20,40,0,0,0,40,40,40,0],[80,100,80,80,40,40,60,0,0,60,20,120]))) (NatBT.leaf (([0,0,36,36,24,12,0,12,36,0,0,24],[72,120,48,0,0,36,84,24,60,120,72,48]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,40,40,0,0,0,0,20,0,0,40,40],[100,20,0,80,40,120,0,80,120,80,40,60]))) (NatBT.leaf (([40,20,40,40,0,0,0,0,0,0,0,40],[40,40,40,20,60,60,80,100,100,120,120,0])))) (NatBT.node (NatBT.leaf (([40,0,20,40,0,40,0,0,0,0,0,40],[20,80,80,0,40,20,120,80,60,100,160,0]))) (NatBT.leaf (([0,0,40,40,0,40,0,20,0,0,0,40],[60,100,40,0,0,40,80,40,80,120,120,20])))))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,40,0,0,0,0,0,0,40,40,20,0],[20,40,120,100,120,60,80,80,40,0,40,100]))) (NatBT.leaf (([60,30,30,0,0,0,30,0,0,0,0,30],[60,0,60,60,90,90,60,120,120,60,90,0])))) (NatBT.leaf (([60,60,0,0,0,0,0,0,0,0,60,0],[60,0,60,120,120,120,60,120,60,0,60,60])))) (NatBT.node (NatBT.leaf (([20,0,40,40,0,0,0,40,40,0,0,0],[80,120,60,0,20,40,100,20,40,80,60,80]))) (NatBT.leaf (([0,40,40,0,0,0,40,0,0,20,0,40],[80,0,20,100,60,120,0,80,160,80,40,20]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,24,48,24,0,24,24,12,0,24,0],[120,108,12,48,0,72,60,0,48,96,48,60]))) (NatBT.leaf (([40,0,0,20,20,20,0,0,40,40,0,0],[20,100,140,40,80,0,120,40,0,40,80,80])))) (NatBT.node (NatBT.leaf (([40,40,0,0,0,40,0,0,0,40,0,20],[0,40,120,80,120,40,80,100,60,20,100,40]))) (NatBT.leaf (([40,40,0,0,0,0,40,0,0,20,0,40],[40,0,60,100,100,80,40,120,120,40,80,20])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,0,0,40,0,40,0,20,0,0,0,40],[20,100,80,0,40,0,120,80,40,80,160,20]))) (NatBT.leaf (([0,0,30,60,0,0,0,30,30,0,30,0],[90,120,30,30,0,60,90,0,30,90,60,90])))) (NatBT.leaf (([0,40,40,20,0,0,40,0,0,0,0,40],[80,20,0,80,40,120,20,80,160,100,60,0])))) (NatBT.node (NatBT.leaf (([40,0,0,40,40,0,0,0,20,0,0,40],[40,100,60,0,40,0,100,80,40,120,120,20]))) (NatBT.leaf (([0,45,30,0,30,0,15,0,0,0,45,15],[120,30,0,105,45,135,0,60,105,75,15,45]))))) (NatBT.node (NatBT.node (NatBT.leaf (([40,40,0,0,0,0,0,20,40,40,0,0],[20,60,120,80,120,40,80,80,40,0,40,100]))) (NatBT.leaf (([0,0,30,30,30,0,30,0,0,0,30,30],[120,60,0,60,0,90,30,30,90,120,60,30])))) (NatBT.node (NatBT.leaf (([40,0,0,0,0,0,0,40,40,40,20,0],[60,80,120,60,80,20,80,40,0,0,40,140]))) (NatBT.leaf (([48,0,0,24,12,24,0,0,48,24,0,0],[12,108,144,24,72,0,144,48,0,36,96,72]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,0,0,0,20,40,0,0,40,40,0,0],[20,100,160,40,80,0,120,40,0,20,80,80]))) (NatBT.leaf (([0,0,48,24,24,24,0,0,12,0,48,0],[120,84,36,48,0,96,60,0,48,96,48,60])))) (NatBT.leaf (([0,0,48,24,24,24,0,24,0,0,12,24],[108,96,24,12,0,60,48,24,72,120,72,36])))) (NatBT.node (NatBT.leaf (([50,0,0,20,20,0,0,20,50,20,0,0],[40,110,120,20,70,0,120,50,0,40,70,90]))) (NatBT.leaf (([0,40,40,20,0,0,0,0,0,0,40,40],[80,20,0,80,40,120,20,80,120,100,60,40]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,12,0,24,24,0,24,24,24,48,0],[108,96,72,72,24,60,48,0,12,36,24,120]))) (NatBT.leaf (([0,0,36,36,24,12,0,12,48,0,12,0],[84,132,60,12,0,48,96,0,36,96,48,72])))) (NatBT.node (NatBT.leaf (([0,20,0,0,0,0,0,40,40,40,40,0],[80,80,80,100,60,60,40,20,20,0,0,160]))) (NatBT.leaf (([0,50,50,0,10,0,0,0,0,50,20,0],[80,10,50,120,100,120,0,50,100,60,0,70])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([0,30,30,0,0,0,30,30,0,30,30,0],[120,30,30,120,60,120,0,30,90,30,0,90]))) (NatBT.leaf (([60,0,0,30,0,0,0,0,60,30,0,0],[0,90,150,30,90,0,150,60,0,30,90,90])))) (NatBT.node (NatBT.leaf (([40,40,0,0,0,0,40,0,0,40,20,0],[60,0,80,140,120,100,40,80,80,0,40,60]))) (NatBT.leaf (([50,50,50,10,0,0,0,0,0,0,0,20],[50,10,50,50,100,100,60,120,120,80,80,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,40,40,0,0,0,0,20,0,40,40,0],[100,20,40,120,80,120,0,40,80,40,0,100]))) (NatBT.leaf (([0,0,36,36,24,0,0,24,24,0,36,0],[120,108,24,36,0,72,60,0,36,96,36,84])))) (NatBT.node (NatBT.leaf (([0,0,40,40,40,0,0,0,20,0,0,40],[80,100,20,0,0,40,60,40,80,160,80,20]))) (NatBT.leaf (([48,0,0,24,12,24,0,0,48,0,0,24],[12,108,120,0,48,0,144,72,24,60,120,48])))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,40,40,0,0,20,0,0,0,0,0,40],[40,20,60,40,80,80,60,120,120,80,100,0]))) (NatBT.leaf (([48,48,36,12,0,0,12,0,0,0,0,24],[48,12,48,60,96,96,60,120,120,72,84,0])))) (NatBT.leaf (([0,0,0,60,0,0,0,60,0,60,0,0],[60,120,60,60,60,0,60,0,0,60,60,120])))) (NatBT.node (NatBT.leaf (([50,50,0,0,0,0,0,0,50,20,10,0],[10,50,120,80,120,60,100,100,50,0,50,80]))) (NatBT.leaf (([40,0,0,40,0,20,0,20,20,0,0,40],[20,100,80,0,40,0,120,80,40,80,140,40]))))) (NatBT.node (NatBT.node (NatBT.leaf (([40,40,0,0,0,40,0,0,0,20,0,40],[0,40,100,60,100,40,80,120,80,40,120,20]))) (NatBT.leaf (([48,0,0,36,24,12,0,0,36,0,0,24],[24,108,96,0,48,0,132,72,24,84,120,36])))) (NatBT.node (NatBT.leaf (([60,0,0,0,60,0,0,0,0,0,0,60],[60,60,60,0,60,0,60,120,60,120,120,0]))) (NatBT.leaf (([0,40,20,0,40,0,20,0,0,0,40,20],[120,40,0,100,40,120,0,60,100,80,20,40])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,0,0,40,0,0,0,0,40,20,0,40],[0,80,100,20,60,0,120,80,40,80,120,60]))) (NatBT.leaf (([60,30,0,0,0,0,0,0,60,30,0,0],[0,60,150,60,120,30,120,90,30,0,60,90])))) (NatBT.node (NatBT.leaf (([0,0,40,40,0,0,0,40,0,0,40,20],[120,80,0,40,0,80,40,20,60,100,60,80]))) (NatBT.leaf (([45,0,0,30,0,15,0,0,45,30,0,15],[0,90,135,30,75,0,135,60,15,45,105,75]))))) (NatBT.node (NatBT.node (NatBT.leaf (([40,40,20,0,0,0,0,0,0,40,0,40],[20,0,80,80,120,60,40,120,100,60,80,40]))) (NatBT.leaf (([40,0,0,20,0,20,0,0,40,40,0,20],[0,80,140,40,80,0,120,60,20,40,100,80])))) (NatBT.node (NatBT.leaf (([40,20,0,40,0,0,0,0,40,40,0,0],[0,80,120,60,100,20,120,60,20,40,80,80]))) (NatBT.leaf (([0,0,30,30,30,15,15,0,30,0,0,30],[75,105,45,15,0,45,75,30,75,120,75,30]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([60,0,0,30,30,0,0,0,30,0,0,30],[30,90,90,0,60,0,120,90,30,90,120,30]))) (NatBT.leaf (([0,40,40,0,0,0,0,40,0,0,40,20],[120,40,0,80,40,120,0,60,100,60,20,80])))) (NatBT.leaf (([48,48,0,0,0,0,0,0,36,24,24,0],[24,36,108,96,120,72,84,96,48,0,48,84])))) (NatBT.node (NatBT.leaf (([0,40,0,0,40,0,40,0,0,0,40,20],[120,40,0,120,40,120,0,60,100,60,20,40]))) (NatBT.leaf (([0,0,40,40,20,20,0,20,20,0,20,0],[100,120,40,20,0,60,80,0,40,100,60,60]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,40,0,40,20,0,0,40,0,40,0],[120,100,60,40,0,80,60,0,40,80,20,80]))) (NatBT.leaf (([48,0,0,36,24,12,0,24,36,0,0,0],[48,132,96,0,48,0,132,48,0,60,96,60])))) (NatBT.node (NatBT.leaf (([40,0,0,20,0,0,0,40,40,40,0,0],[40,100,120,40,80,0,100,40,0,20,60,120]))) (NatBT.leaf (([0,0,20,40,40,0,20,0,20,0,0,40],[80,100,20,20,0,40,60,40,80,140,80,20])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([0,40,40,0,0,0,20,20,0,40,20,0],[100,20,40,120,80,120,0,40,100,40,0,80]))) (NatBT.leaf (([60,30,0,0,0,0,30,0,0,30,30,0],[60,0,90,120,120,90,60,90,60,0,60,60])))) (NatBT.node (NatBT.leaf (([0,0,0,12,24,24,0,24,24,24,48,0],[96,108,72,72,24,48,60,0,0,36,36,120]))) (NatBT.leaf (([50,50,0,0,0,10,0,0,0,50,0,20],[0,10,110,100,150,50,60,120,70,20,80,50]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,40,40,0,0,0,40,20,0,0,0,40],[100,20,0,80,40,120,0,80,160,80,40,20]))) (NatBT.leaf (([48,0,36,36,24,12,0,0,0,0,0,24],[60,72,60,0,48,36,96,72,60,120,120,0])))) (NatBT.node (NatBT.leaf (([44,0,16,32,12,32,0,0,12,0,0,32],[28,88,88,0,44,16,120,76,48,92,140,12]))) (NatBT.leaf (([0,0,50,50,20,0,0,30,0,0,10,20],[110,100,0,10,0,60,50,20,70,140,70,40]))))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([60,60,0,0,0,0,0,0,60,0,0,0],[0,60,120,60,120,60,120,120,60,0,60,60]))) (NatBT.leaf (([0,0,30,30,30,0,30,30,30,0,0,0],[120,120,30,30,0,60,60,0,60,90,30,60])))) (NatBT.leaf (([0,0,0,40,40,0,0,0,40,20,40,0],[80,120,60,60,20,40,80,0,0,80,40,100])))) (NatBT.node (NatBT.leaf (([40,40,0,40,0,0,20,0,0,0,0,40],[20,40,40,60,80,60,80,120,100,80,120,0]))) (NatBT.leaf (([0,0,40,40,0,0,0,40,40,20,0,0],[80,120,60,20,20,40,80,0,40,80,40,100]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,20,40,40,0,0,0,40,0,0,40,0],[120,80,0,60,20,100,40,20,60,80,40,80]))) (NatBT.leaf (([48,48,0,0,0,12,0,0,36,24,12,0],[12,48,120,84,120,60,96,96,48,0,60,72])))) (NatBT.node (NatBT.leaf (([0,0,20,20,30,0,0,20,50,10,30,0],[100,120,60,40,10,50,70,0,20,70,20,110]))) (NatBT.leaf (([45,0,0,30,15,15,0,0,45,0,0,30],[15,105,105,0,45,0,135,75,30,75,120,45])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([48,48,12,24,0,24,0,0,0,0,0,24],[12,48,72,48,96,60,96,120,84,60,120,0]))) (NatBT.leaf (([0,0,0,0,60,0,0,0,0,0,60,60],[120,60,0,60,0,60,0,60,60,120,60,60])))) (NatBT.node (NatBT.leaf (([0,0,40,0,40,0,0,0,40,0,40,20],[120,80,40,40,0,80,40,20,60,100,20,80]))) (NatBT.leaf (([48,0,0,24,24,24,0,24,24,12,0,0],[48,120,108,12,60,0,120,48,0,48,96,60]))))) (NatBT.node (NatBT.node (NatBT.leaf (([40,40,0,0,0,20,0,0,0,40,0,40],[0,20,100,80,120,40,60,120,80,40,100,40]))) (NatBT.leaf (([0,40,40,0,0,0,0,0,0,40,40,20],[80,0,40,120,80,120,0,60,100,60,20,80])))) (NatBT.node (NatBT.leaf (([48,0,0,24,24,24,0,12,24,24,0,0],[36,108,120,24,72,0,120,48,0,48,96,60]))) (NatBT.leaf (([0,0,48,24,24,0,0,0,36,0,48,0],[120,84,36,48,0,96,60,0,48,96,24,84]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([48,0,0,48,0,0,0,12,48,24,0,0],[12,108,120,24,72,0,144,48,0,48,96,84]))) (NatBT.leaf (([40,0,0,40,40,0,0,0,40,20,0,0],[40,120,100,20,60,0,120,40,0,80,80,60])))) (NatBT.leaf (([0,60,0,0,60,0,0,0,0,0,0,60],[60,60,0,60,60,60,0,120,120,120,60,0])))) (NatBT.node (NatBT.leaf (([50,50,0,0,0,0,10,0,0,20,0,50],[10,0,70,80,120,60,50,150,110,50,100,20]))) (NatBT.leaf (([48,48,0,24,0,12,0,0,0,24,0,24],[0,36,84,72,120,48,84,120,72,48,108,24]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,20,0,0,40,0,40,0,40,40,0],[100,80,80,80,40,60,40,0,20,20,40,120]))) (NatBT.leaf (([0,0,36,36,24,12,12,12,24,0,0,24],[84,108,36,12,0,48,72,24,72,120,72,36])))) (NatBT.node (NatBT.leaf (([40,0,0,0,40,40,0,0,20,0,0,40],[40,100,100,0,40,0,100,80,40,80,120,20]))) (NatBT.leaf (([50,50,10,50,0,0,0,0,0,0,0,20],[10,50,50,50,100,60,100,120,80,80,120,0])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([0,60,60,0,0,0,0,60,0,0,0,0],[120,60,0,60,60,120,0,60,120,60,0,60]))) (NatBT.leaf (([0,0,0,40,40,0,40,0,20,0,40,0],[120,100,20,80,0,80,60,0,40,80,40,60])))) (NatBT.node (NatBT.leaf (([40,40,0,0,0,0,40,0,0,40,0,20],[40,0,80,120,120,80,40,100,100,20,60,40]))) (NatBT.leaf (([50,0,0,30,0,20,0,30,20,30,0,0],[30,100,120,30,80,0,120,50,0,30,100,80]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,40,20,0,20,0,20,0,0,0,40,40],[100,20,0,100,40,120,0,80,120,80,40,40]))) (NatBT.leaf (([48,0,48,24,24,12,0,0,0,0,0,24],[72,60,60,0,48,48,84,72,72,120,108,0])))) (NatBT.node (NatBT.leaf (([44,44,44,16,0,0,0,0,0,0,0,32],[44,16,44,44,88,88,60,120,120,92,92,0]))) (NatBT.leaf (([60,0,0,60,0,0,0,0,60,0,0,0],[0,120,120,0,60,0,180,60,0,60,120,60])))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([48,48,12,48,0,0,0,0,0,0,0,24],[12,48,48,48,96,60,96,120,84,84,120,0]))) (NatBT.leaf (([48,48,0,0,0,12,0,0,0,24,48,0],[48,12,84,120,120,96,60,96,48,0,60,72])))) (NatBT.leaf (([0,44,44,0,12,0,0,4,0,0,44,32],[104,16,0,88,44,132,0,76,120,88,32,48])))) (NatBT.node (NatBT.leaf (([50,50,20,10,0,0,0,0,0,0,0,50],[20,10,50,50,100,70,60,150,120,80,110,0]))) (NatBT.leaf (([48,48,0,12,0,12,12,0,0,24,0,24],[12,24,84,84,120,60,72,120,84,36,96,24]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,0,0,30,15,15,30,30,30,30,0],[105,105,75,75,30,45,45,0,15,30,15,120]))) (NatBT.leaf (([40,40,20,20,0,20,0,0,0,0,0,40],[20,40,60,40,80,60,80,120,100,80,120,0])))) (NatBT.node (NatBT.leaf (([0,48,24,0,0,0,24,24,12,24,24,0],[96,36,36,120,72,120,12,48,96,24,0,84]))) (NatBT.leaf (([48,0,0,36,12,12,0,0,48,24,0,0],[12,108,132,24,72,0,144,48,0,48,96,72])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,40,0,0,0,40,0,0,0,40,20,0],[20,40,120,100,120,60,80,80,40,0,80,60]))) (NatBT.leaf (([0,0,0,0,20,0,40,0,40,40,40,0],[100,60,80,120,40,80,40,0,40,20,0,120])))) (NatBT.node (NatBT.leaf (([45,45,0,15,0,15,0,0,0,30,0,30],[0,30,90,75,120,45,75,120,75,45,105,30]))) (NatBT.leaf (([45,45,0,0,0,15,0,0,45,30,0,0],[0,60,135,75,120,45,105,90,45,0,60,75]))))) (NatBT.node (NatBT.node (NatBT.leaf (([40,40,0,0,0,0,0,0,40,40,0,20],[0,40,120,80,120,40,80,100,60,20,60,80]))) (NatBT.leaf (([40,40,0,0,0,0,0,0,0,40,20,40],[20,0,80,100,120,60,40,120,80,40,80,60])))) (NatBT.node (NatBT.leaf (([0,0,40,0,40,40,0,0,20,0,0,40],[80,100,60,0,0,40,60,40,80,120,80,20]))) (NatBT.leaf (([0,12,48,24,24,0,0,0,0,0,48,24],[120,48,0,60,12,108,24,36,84,120,48,48]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([60,0,0,60,0,0,0,60,0,0,0,0],[60,120,60,0,60,0,120,60,0,60,120,60]))) (NatBT.leaf (([60,0,0,60,0,0,0,0,30,30,0,0],[0,90,120,30,90,0,150,60,0,60,120,60])))) (NatBT.leaf (([0,48,48,0,24,0,0,0,0,0,36,24],[108,24,0,84,48,132,0,72,120,96,24,36])))) (NatBT.node (NatBT.leaf (([0,40,0,0,0,0,40,0,20,40,40,0],[80,20,60,160,80,120,20,40,80,0,0,100]))) (NatBT.leaf (([40,40,0,0,0,20,0,0,20,40,20,0],[20,40,120,100,120,60,80,80,40,0,60,80]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,40,40,20,0,0,20,40,0,20,0],[100,120,40,20,0,60,80,0,40,100,40,80]))) (NatBT.leaf (([0,0,36,36,24,12,12,24,0,0,12,24],[108,96,12,24,0,60,48,24,72,120,72,36])))) (NatBT.node (NatBT.leaf (([0,0,24,48,24,0,0,24,36,0,24,0],[96,132,36,24,0,48,84,0,24,96,48,84]))) (NatBT.leaf (([50,50,10,0,0,0,0,0,0,50,0,20],[10,0,100,100,150,60,50,120,80,30,70,50])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([0,20,40,0,40,0,0,0,40,0,40,0],[120,80,40,60,20,100,40,20,60,80,0,80]))) (NatBT.leaf (([40,40,20,0,0,0,0,0,0,40,40,0],[60,0,80,120,120,100,40,80,60,20,40,80])))) (NatBT.node (NatBT.leaf (([48,48,0,24,0,24,0,0,0,12,0,24],[0,48,84,60,108,48,96,120,72,48,120,12]))) (NatBT.leaf (([0,0,30,30,30,15,0,0,45,0,0,30],[60,120,60,0,0,30,90,30,60,120,75,45]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,30,30,30,15,0,30,30,0,15,0],[105,135,45,15,0,45,75,0,30,90,45,75]))) (NatBT.leaf (([0,0,48,24,24,24,0,24,24,0,0,12],[96,120,48,0,0,48,72,12,60,108,60,48])))) (NatBT.node (NatBT.leaf (([0,44,44,0,0,0,0,16,0,32,44,0],[104,16,32,120,76,132,0,44,88,44,0,92]))) (NatBT.leaf (([50,50,0,0,0,0,0,0,0,50,10,20],[10,0,100,110,150,60,50,120,70,20,70,60]))))))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([45,45,0,0,0,0,0,0,30,30,30,0],[30,30,105,105,120,75,75,90,45,0,45,90]))) (NatBT.leaf (([0,0,50,50,20,0,0,30,20,0,10,0],[110,120,20,10,0,60,70,0,50,120,50,60])))) (NatBT.leaf (([48,48,0,0,0,0,24,0,12,24,24,0],[48,12,84,120,120,96,60,96,72,0,48,60])))) (NatBT.node (NatBT.leaf (([0,0,24,48,24,0,0,24,48,0,12,0],[84,144,48,12,0,36,96,0,24,96,48,84]))) (NatBT.leaf (([0,48,24,0,24,0,24,0,0,12,24,24],[96,24,12,108,60,120,0,72,120,72,24,36]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,48,24,24,0,0,24,12,0,48,0],[144,84,12,48,0,96,36,0,48,96,24,84]))) (NatBT.leaf (([48,0,0,36,0,12,0,24,36,24,0,0],[24,108,120,24,72,0,132,48,0,36,96,84])))) (NatBT.node (NatBT.leaf (([48,48,0,0,0,0,0,0,48,24,0,12],[0,48,120,72,120,48,96,108,60,12,60,72]))) (NatBT.leaf (([0,0,30,30,30,0,0,0,45,0,45,0],[105,105,45,45,0,75,75,0,30,90,30,90])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([60,0,0,0,0,0,0,0,60,0,0,60],[0,60,120,0,60,0,120,120,60,60,120,60]))) (NatBT.leaf (([0,30,30,0,0,0,30,30,0,0,30,30],[120,30,0,90,30,120,0,60,120,60,30,60])))) (NatBT.leaf (([0,48,24,36,24,0,24,0,0,0,0,24],[72,60,0,72,48,96,36,72,120,108,60,0])))) (NatBT.node (NatBT.leaf (([48,0,0,48,24,0,0,0,48,0,0,12],[24,120,96,0,48,0,144,60,12,84,108,48]))) (NatBT.leaf (([45,45,0,0,0,0,0,0,45,30,15,0],[15,45,120,90,120,60,90,90,45,0,45,90]))))) (NatBT.node (NatBT.node (NatBT.leaf (([40,40,0,0,0,0,20,0,40,40,0,0],[20,40,120,100,120,60,80,80,60,0,40,80]))) (NatBT.leaf (([0,0,36,36,24,0,12,12,0,0,36,24],[120,72,0,48,0,84,36,24,72,120,60,48])))) (NatBT.node (NatBT.leaf (([10,0,0,20,30,0,0,20,50,20,30,0],[80,120,80,50,30,30,80,10,0,50,30,120]))) (NatBT.leaf (([12,48,36,0,0,0,12,12,0,24,36,0],[96,12,36,120,84,132,12,60,96,36,12,72]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([45,0,0,30,0,15,0,30,30,30,0,0],[30,105,120,30,75,0,120,45,0,30,90,90]))) (NatBT.leaf (([0,0,36,36,24,12,12,12,12,0,36,0],[120,96,24,48,0,84,60,0,48,96,48,60])))) (NatBT.leaf (([0,0,40,40,0,0,0,40,20,0,0,40],[80,100,20,0,0,40,60,40,80,120,80,60])))) (NatBT.node (NatBT.leaf (([50,50,10,20,0,0,0,0,0,0,0,50],[10,20,50,50,100,60,70,150,110,80,120,0]))) (NatBT.leaf (([0,50,20,0,30,0,20,0,0,0,10,50],[80,30,0,80,50,100,0,100,140,100,50,10]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,60,0,0,0,0,60,0,60,0,0],[120,60,60,60,60,60,0,0,60,60,0,120]))) (NatBT.leaf (([0,0,40,20,40,20,0,0,40,0,20,0],[100,120,60,20,0,60,80,0,40,100,40,60])))) (NatBT.node (NatBT.leaf (([0,40,20,0,0,0,0,40,0,40,40,0],[100,40,40,120,80,100,0,40,60,20,0,120]))) (NatBT.leaf (([0,48,36,0,24,0,12,0,0,24,36,0],[108,24,24,120,72,132,0,48,96,60,0,60])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([48,0,0,24,0,24,0,24,24,24,0,12],[24,96,120,24,72,0,120,60,12,36,108,72]))) (NatBT.leaf (([0,0,20,0,20,0,20,20,40,40,20,0],[100,80,80,80,40,60,40,0,40,40,0,120])))) (NatBT.node (NatBT.leaf (([40,40,0,0,0,0,0,0,0,40,40,20],[40,0,80,120,120,80,40,100,60,20,60,80]))) (NatBT.leaf (([50,50,0,0,0,0,0,0,20,50,10,0],[10,20,120,110,150,60,70,100,50,0,50,80]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,40,40,0,0,0,40,20,0,40,0,0],[100,20,40,120,80,120,0,40,120,40,0,60]))) (NatBT.leaf (([0,30,30,30,30,0,30,0,0,0,0,30],[90,60,0,60,30,90,30,60,120,120,60,0])))) (NatBT.node (NatBT.leaf (([0,0,40,40,0,0,20,40,0,0,0,40],[100,80,0,20,0,60,40,40,100,120,80,40]))) (NatBT.leaf (([48,0,0,36,0,12,0,0,48,12,0,24],[0,96,120,12,60,0,144,72,24,60,120,60])))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([45,45,30,30,0,0,0,0,0,0,0,30],[30,30,45,45,90,75,75,120,105,90,105,0]))) (NatBT.leaf (([0,0,0,40,40,0,40,0,40,0,20,0],[100,120,40,60,0,60,80,0,40,80,40,60])))) (NatBT.leaf (([0,0,0,0,20,40,0,0,40,40,40,0],[60,100,120,80,40,40,80,0,0,20,40,120])))) (NatBT.node (NatBT.leaf (([20,0,0,40,40,0,0,0,40,0,40,0],[80,120,60,40,20,40,100,20,0,80,60,80]))) (NatBT.leaf (([20,0,0,0,0,0,0,40,40,40,40,0],[80,80,100,80,60,40,60,20,0,0,20,160]))))) (NatBT.node (NatBT.node (NatBT.leaf (([45,45,0,30,0,15,0,0,0,15,0,30],[0,45,75,60,105,45,90,120,75,60,120,15]))) (NatBT.leaf (([40,40,0,20,0,0,0,0,40,40,0,0],[0,60,120,80,120,40,100,80,40,20,60,80])))) (NatBT.node (NatBT.leaf (([40,0,0,0,40,40,0,0,40,0,0,20],[40,120,120,0,40,0,120,60,20,60,100,40]))) (NatBT.leaf (([50,40,0,0,0,20,0,0,20,50,0,0],[0,40,140,90,140,40,90,90,40,0,70,70])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,0,0,40,0,40,0,0,0,20,0,40],[0,80,100,20,60,0,120,80,40,80,160,20]))) (NatBT.leaf (([0,48,48,24,24,0,0,0,0,0,12,24],[84,48,0,60,48,108,24,72,120,120,48,12])))) (NatBT.node (NatBT.leaf (([0,0,20,20,30,0,10,20,50,0,30,0],[110,120,50,40,0,60,70,0,30,70,20,100]))) (NatBT.leaf (([45,45,0,0,0,0,0,0,15,30,45,0],[45,15,90,120,120,90,60,90,45,0,45,90]))))) (NatBT.node (NatBT.node (NatBT.leaf (([48,48,12,0,0,0,24,0,0,24,0,24],[36,0,72,96,120,84,48,120,108,36,72,24]))) (NatBT.leaf (([0,30,30,0,0,0,30,0,0,30,30,30],[90,0,30,120,60,120,0,60,120,60,30,60])))) (NatBT.node (NatBT.leaf (([48,12,0,24,0,24,0,24,24,24,0,0],[24,96,120,36,84,12,120,60,12,24,96,72]))) (NatBT.leaf (([48,36,0,0,0,24,0,0,48,24,0,0],[0,72,144,60,108,36,120,84,36,0,72,72]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,0,0,40,0,40,0,20,0,40,0,0],[20,100,120,40,80,0,120,40,0,40,120,60]))) (NatBT.leaf (([0,40,40,0,40,0,0,0,0,20,40,0],[120,40,20,100,60,120,0,40,80,80,0,60])))) (NatBT.leaf (([48,48,0,0,0,0,0,0,12,24,48,0],[48,12,84,120,120,96,60,96,48,0,48,84])))) (NatBT.node (NatBT.leaf (([0,40,40,0,40,0,0,0,0,0,40,20],[120,40,0,80,40,120,0,60,100,100,20,40]))) (NatBT.leaf (([10,0,20,20,30,0,0,20,50,0,30,0],[100,120,60,30,10,50,80,10,20,70,30,100]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,30,30,30,0,0,30,30,0,30,0],[120,120,30,30,0,60,60,0,30,90,30,90]))) (NatBT.leaf (([48,0,0,24,24,24,0,24,24,0,0,12],[48,120,96,0,48,0,120,60,12,60,108,48])))) (NatBT.node (NatBT.leaf (([60,0,0,0,0,0,0,60,0,60,0,0],[60,60,120,60,120,0,60,60,0,0,60,120]))) (NatBT.leaf (([0,0,50,50,20,0,0,30,10,0,20,0],[120,110,10,20,0,70,60,0,50,120,50,60])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([0,60,0,0,60,0,0,0,0,0,60,0],[120,60,0,120,60,120,0,60,60,60,0,60]))) (NatBT.leaf (([48,48,0,0,0,0,12,0,0,24,36,12],[48,0,72,120,120,96,48,108,72,12,60,60])))) (NatBT.node (NatBT.leaf (([0,50,20,0,10,0,20,0,0,0,30,50],[80,10,0,100,50,120,0,100,140,80,50,30]))) (NatBT.leaf (([50,0,0,30,20,20,0,20,20,0,0,20],[40,110,90,0,50,0,120,70,20,70,120,40]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,60,0,0,0,0,0,0,0,0,60,60],[60,0,0,120,60,120,0,120,120,60,60,60]))) (NatBT.leaf (([40,20,0,40,40,0,0,0,0,0,0,40],[40,80,40,20,60,20,80,100,60,120,120,0])))) (NatBT.node (NatBT.leaf (([44,40,0,32,0,32,0,0,0,0,0,32],[0,64,76,40,84,40,108,116,72,64,140,0]))) (NatBT.leaf (([0,0,60,60,0,0,0,0,60,0,0,0],[60,120,60,0,0,60,120,0,60,120,60,60]))))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([48,48,0,0,0,0,0,0,48,24,12,0],[12,48,120,84,120,60,96,96,48,0,48,84]))) (NatBT.leaf (([20,40,40,0,0,0,40,0,0,0,0,40],[80,0,20,80,60,120,20,100,160,80,60,0])))) (NatBT.leaf (([0,0,44,32,12,4,0,32,12,0,44,0],[132,92,16,44,0,88,48,0,44,88,36,88])))) (NatBT.node (NatBT.leaf (([40,40,0,40,20,0,0,0,0,0,0,40],[20,60,40,40,80,40,80,120,80,100,120,0]))) (NatBT.leaf (([0,0,24,36,24,0,0,12,48,0,36,0],[96,120,48,36,0,60,84,0,24,84,36,96]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,40,40,40,0,0,0,20,0,40,0],[120,100,20,40,0,80,60,0,40,120,40,60]))) (NatBT.leaf (([0,48,36,0,12,0,12,12,0,24,36,0],[108,24,24,120,72,132,0,48,96,48,0,72])))) (NatBT.node (NatBT.leaf (([50,0,0,20,30,0,0,0,50,0,0,30],[30,100,100,0,50,0,120,80,30,80,100,50]))) (NatBT.leaf (([50,0,0,30,0,20,0,10,20,50,0,0],[10,80,140,50,100,0,120,50,0,30,100,80])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,40,20,0,0,40,0,0,0,0,0,40],[20,40,80,40,80,60,80,120,100,60,120,0]))) (NatBT.leaf (([60,0,0,60,0,0,0,30,30,0,0,0],[30,120,90,0,60,0,150,60,0,60,120,60])))) (NatBT.leaf (([0,0,48,24,24,0,0,24,0,0,48,12],[144,72,0,48,0,96,24,12,60,108,36,72])))) (NatBT.node (NatBT.leaf (([20,0,40,40,40,0,0,0,0,0,0,40],[80,80,20,0,20,40,60,60,80,160,100,0]))) (NatBT.leaf (([0,45,30,0,0,0,15,0,0,30,45,15],[90,0,30,135,75,135,0,60,105,45,15,75]))))) (NatBT.node (NatBT.node (NatBT.leaf (([45,45,0,0,0,15,15,0,0,30,0,30],[15,15,90,90,120,60,60,120,90,30,90,30]))) (NatBT.leaf (([48,0,0,36,24,12,0,0,48,0,0,12],[24,120,108,0,48,0,144,60,12,72,108,48])))) (NatBT.node (NatBT.leaf (([48,48,0,0,0,0,24,0,0,24,12,24],[36,0,72,108,120,84,48,120,96,24,72,36]))) (NatBT.leaf (([0,0,36,36,24,0,0,12,36,0,36,0],[108,108,36,36,0,72,72,0,36,96,36,84]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([48,0,0,24,12,24,0,24,24,24,0,0],[36,108,120,24,72,0,120,48,0,36,96,72]))) (NatBT.leaf (([48,0,0,24,24,24,0,0,48,12,0,0],[24,120,132,12,60,0,144,48,0,48,96,60])))) (NatBT.leaf (([0,0,48,24,24,0,0,24,0,0,36,24],[132,72,0,36,0,84,24,24,72,120,48,60])))) (NatBT.node (NatBT.leaf (([48,48,0,12,0,0,24,0,0,24,0,24],[24,12,72,96,120,72,60,120,96,36,84,24]))) (NatBT.leaf (([50,50,0,0,0,0,20,0,0,20,0,40],[20,0,70,90,120,70,50,140,110,40,90,20]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,20,0,40,0,0,0,40,40,40,0],[100,80,80,80,40,60,40,0,20,60,0,120]))) (NatBT.leaf (([0,0,40,20,40,20,0,0,20,0,0,40],[80,100,40,0,0,40,60,40,80,140,80,20])))) (NatBT.node (NatBT.leaf (([0,40,40,0,0,0,20,40,0,20,20,0],[120,40,20,100,60,120,0,40,100,40,0,80]))) (NatBT.leaf (([50,50,0,0,0,0,0,0,10,50,0,20],[0,10,110,100,150,50,60,120,70,20,70,60])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([0,40,20,0,20,0,20,0,0,40,40,0],[100,20,40,140,80,120,0,40,80,40,0,80]))) (NatBT.leaf (([0,40,0,0,0,0,20,20,40,40,20,0],[60,60,80,120,80,80,40,40,60,0,0,120])))) (NatBT.node (NatBT.leaf (([50,50,0,0,0,0,20,0,0,20,30,10],[50,0,70,120,120,100,50,110,80,10,60,50]))) (NatBT.leaf (([0,50,50,0,0,0,0,30,0,30,20,0],[100,30,30,100,80,120,0,50,100,50,0,80]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,40,40,0,20,0,0,0,0,0,40,40],[100,20,0,80,40,120,0,80,120,100,40,40]))) (NatBT.leaf (([40,0,0,40,0,20,0,20,20,40,0,0],[20,100,120,40,80,0,120,40,0,40,100,80])))) (NatBT.node (NatBT.leaf (([44,44,0,0,0,28,0,0,0,32,0,32],[0,28,104,76,120,44,72,120,76,32,104,32]))) (NatBT.leaf (([0,20,40,40,0,0,40,0,0,0,0,40],[80,40,0,60,20,100,40,60,140,120,80,0])))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([48,48,36,24,0,0,0,0,0,0,0,24],[36,24,48,48,96,84,72,120,108,84,96,0]))) (NatBT.leaf (([50,0,0,50,0,0,0,30,20,30,0,0],[30,100,100,30,80,0,120,50,0,50,100,80])))) (NatBT.leaf (([0,20,40,0,0,0,0,40,0,40,40,0],[120,40,40,100,60,100,0,20,60,40,0,120])))) (NatBT.node (NatBT.leaf (([48,48,24,36,0,0,0,0,0,0,0,24],[24,36,48,48,96,72,84,120,96,84,108,0]))) (NatBT.leaf (([40,0,20,40,0,20,0,0,20,0,0,40],[20,80,80,0,40,20,120,80,60,100,140,20]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,0,0,30,0,30,30,30,30,30,0],[120,90,60,90,30,60,30,0,30,30,0,120]))) (NatBT.leaf (([48,48,12,36,0,12,0,0,0,0,0,24],[12,48,60,48,96,60,96,120,84,72,120,0])))) (NatBT.node (NatBT.leaf (([0,48,36,0,0,0,0,24,0,24,48,0],[108,24,24,120,72,132,0,48,84,36,0,96]))) (NatBT.leaf (([50,50,0,0,0,10,0,0,20,50,0,0],[0,30,130,100,150,50,80,100,50,0,60,70])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([48,48,0,0,0,24,0,0,24,24,12,0],[12,48,120,84,120,60,96,96,48,0,72,60]))) (NatBT.leaf (([0,0,30,30,30,0,0,0,60,0,30,0],[90,120,60,30,0,60,90,0,30,90,30,90])))) (NatBT.node (NatBT.leaf (([48,48,0,0,0,0,0,0,36,24,0,24],[0,36,108,72,120,48,84,120,72,24,72,60]))) (NatBT.leaf (([45,0,0,30,30,15,0,0,45,15,0,0],[30,120,120,15,60,0,135,45,0,60,90,60]))))) (NatBT.node (NatBT.node (NatBT.leaf (([40,40,0,0,0,0,0,0,20,40,0,40],[0,20,100,80,120,40,60,120,80,40,80,60]))) (NatBT.leaf (([48,48,0,0,0,12,12,0,0,24,12,24],[24,12,84,96,120,72,60,120,84,24,84,36])))) (NatBT.node (NatBT.leaf (([0,0,48,24,24,24,0,24,12,0,0,24],[96,108,36,0,0,48,60,24,72,120,72,36]))) (NatBT.leaf (([0,48,36,0,24,0,12,12,0,0,36,12],[120,36,0,96,48,132,0,60,108,72,12,48]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,0,0,40,20,0,0,0,40,0,0,40],[20,100,80,0,40,0,120,80,40,100,120,40]))) (NatBT.leaf (([60,30,0,60,0,0,0,0,0,0,0,30],[0,60,60,30,90,30,120,120,60,90,150,0])))) (NatBT.leaf (([0,48,24,0,24,0,24,24,0,0,24,12],[120,48,0,96,48,120,0,60,108,60,12,48])))) (NatBT.node (NatBT.leaf (([20,40,0,0,0,0,0,0,40,40,40,0],[40,40,100,120,100,80,60,60,40,0,20,120]))) (NatBT.leaf (([0,0,40,40,20,0,0,20,20,0,40,0],[120,100,20,40,0,80,60,0,40,100,40,80]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,12,48,24,0,0,24,48,0,24,0],[84,144,48,24,0,36,96,0,12,84,48,96]))) (NatBT.leaf (([60,0,0,30,30,0,0,0,60,0,0,0],[30,120,120,0,60,0,150,60,0,60,90,60])))) (NatBT.node (NatBT.leaf (([0,0,0,40,40,0,40,0,20,0,0,40],[80,100,20,40,0,40,60,40,80,120,80,20]))) (NatBT.leaf (([48,48,0,36,0,12,0,0,0,12,0,24],[0,48,72,60,108,48,96,120,72,60,120,12])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([0,0,30,30,30,0,15,30,15,0,30,0],[135,105,15,45,0,75,45,0,45,90,30,75]))) (NatBT.leaf (([40,40,0,0,0,0,40,0,20,40,0,0],[40,20,100,120,120,80,60,80,80,0,40,60])))) (NatBT.node (NatBT.leaf (([40,40,0,40,0,0,0,0,20,0,0,40],[0,60,60,40,80,40,100,120,80,80,120,20]))) (NatBT.leaf (([0,0,50,30,20,20,0,30,10,0,0,20],[100,110,30,0,0,50,60,20,70,120,70,40]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,40,40,0,0,0,40,40,0,20,0,0],[120,40,20,100,60,120,0,40,120,40,0,60]))) (NatBT.leaf (([40,0,40,40,0,20,0,0,0,0,0,40],[40,60,60,0,40,40,100,80,80,120,140,0])))) (NatBT.node (NatBT.leaf (([44,0,0,32,12,32,0,0,12,16,0,32],[12,88,104,16,60,0,120,76,32,76,140,28]))) (NatBT.leaf (([0,48,24,0,0,0,24,24,0,24,24,12],[96,24,24,120,72,120,0,60,108,36,12,72])))))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([60,60,0,0,0,0,0,0,0,60,0,0],[0,0,120,120,180,60,60,120,60,0,60,60]))) (NatBT.leaf (([48,48,24,12,0,0,24,0,0,0,0,24],[48,12,48,72,96,96,60,120,120,60,84,0])))) (NatBT.leaf (([50,50,0,0,0,0,20,0,10,20,30,0],[50,10,80,120,120,100,60,100,70,0,50,60])))) (NatBT.node (NatBT.leaf (([0,0,40,40,0,40,0,40,0,0,20,0],[100,120,40,20,0,60,80,0,40,80,80,60]))) (NatBT.leaf (([0,40,40,0,0,0,0,0,0,20,40,40],[80,0,20,100,60,120,0,80,120,80,40,60]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,0,0,60,0,0,0,60,0,60,0],[120,120,60,60,0,60,60,0,0,60,0,120]))) (NatBT.leaf (([48,0,0,36,0,12,0,12,48,24,0,0],[12,108,132,24,72,0,144,48,0,36,96,84])))) (NatBT.node (NatBT.leaf (([40,0,0,40,0,40,0,40,0,20,0,0],[40,120,100,20,60,0,120,40,0,40,120,60]))) (NatBT.leaf (([0,50,50,30,20,0,0,0,0,0,10,20],[80,50,0,60,50,110,30,70,120,120,50,10])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,0,0,40,0,0,0,20,40,0,0,40],[20,100,80,0,40,0,120,80,40,80,120,60]))) (NatBT.leaf (([0,0,30,60,0,0,30,30,0,0,0,30],[90,90,0,30,0,60,60,30,90,120,90,30])))) (NatBT.leaf (([0,20,40,40,40,0,0,0,0,0,0,40],[80,80,0,20,20,60,40,60,100,160,80,0])))) (NatBT.node (NatBT.leaf (([60,0,60,60,0,0,0,0,0,0,0,0],[60,60,60,0,60,60,120,60,60,120,120,0]))) (NatBT.leaf (([0,45,30,0,15,0,15,0,0,30,45,0],[105,15,30,135,75,135,0,45,90,45,0,75]))))) (NatBT.node (NatBT.node (NatBT.leaf (([40,40,0,0,0,0,0,20,0,40,40,0],[60,20,80,120,120,80,40,80,40,0,40,100]))) (NatBT.leaf (([20,0,0,40,40,0,0,0,40,0,0,40],[40,120,60,0,20,0,100,60,40,120,100,40])))) (NatBT.node (NatBT.leaf (([40,0,0,20,0,40,0,40,0,40,0,0],[40,100,120,40,80,0,100,40,0,20,100,80]))) (NatBT.leaf (([48,0,0,24,0,24,0,0,48,24,0,12],[0,96,144,24,72,0,144,60,12,36,108,72]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,0,0,40,20,0,0,0,40,40,0,0],[20,100,120,40,80,0,120,40,0,60,80,80]))) (NatBT.leaf (([48,48,0,0,0,24,0,0,36,24,0,0],[0,60,132,72,120,48,108,96,48,0,72,60])))) (NatBT.leaf (([0,0,40,0,40,40,0,0,0,0,20,40],[100,80,40,20,0,60,40,40,80,120,80,20])))) (NatBT.node (NatBT.leaf (([50,0,0,20,10,0,0,0,50,0,0,50],[10,80,100,0,50,0,120,100,50,80,120,50]))) (NatBT.leaf (([48,48,36,0,0,0,0,0,0,24,0,24],[36,0,72,72,120,84,48,120,108,60,72,24]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,0,12,24,0,24,24,48,24,24,0],[96,108,72,72,24,48,60,0,24,36,12,120]))) (NatBT.leaf (([0,0,40,40,40,0,0,0,40,0,20,0],[100,120,40,20,0,60,80,0,40,120,40,60])))) (NatBT.node (NatBT.leaf (([0,0,40,40,0,0,0,40,0,20,40,0],[120,80,20,60,20,80,40,0,40,80,40,100]))) (NatBT.leaf (([0,50,50,20,20,0,0,0,0,0,20,20],[90,40,0,70,50,120,20,70,120,110,40,20])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([0,45,30,0,0,0,15,30,0,30,30,0],[105,30,30,120,75,120,0,45,90,30,0,90]))) (NatBT.leaf (([60,30,0,0,0,0,0,0,30,30,0,30],[0,30,120,60,120,30,90,120,60,30,90,60])))) (NatBT.node (NatBT.leaf (([48,48,0,0,0,0,0,0,0,24,48,12],[48,0,72,120,120,96,48,108,60,12,60,72]))) (NatBT.leaf (([50,50,0,0,0,0,0,0,10,50,20,0],[20,10,110,120,150,70,60,100,50,0,50,80]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,30,30,0,30,0,30,0,0,0,30,30],[120,30,0,90,30,120,0,60,120,90,30,30]))) (NatBT.leaf (([0,0,36,36,24,0,0,12,48,0,24,0],[96,120,48,24,0,60,84,0,36,96,36,84])))) (NatBT.node (NatBT.leaf (([0,0,40,40,0,20,0,40,0,0,0,40],[80,100,20,0,0,40,60,40,80,120,100,40]))) (NatBT.leaf (([60,0,0,0,0,0,0,0,60,0,60,0],[60,60,120,60,60,60,120,60,0,0,60,120])))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,40,20,40,0,0,0,0,0,0,0,40],[20,40,40,40,80,60,80,120,100,100,120,0]))) (NatBT.leaf (([0,0,36,36,24,12,12,12,48,0,0,0],[84,132,60,12,0,48,96,0,48,96,48,60])))) (NatBT.leaf (([0,0,12,0,24,0,24,24,48,24,24,0],[108,96,72,72,24,60,48,0,36,36,0,120])))) (NatBT.node (NatBT.leaf (([60,60,60,0,0,0,0,0,0,0,0,0],[60,0,60,60,120,120,60,120,120,60,60,0]))) (NatBT.leaf (([40,40,0,40,0,20,0,0,0,0,0,40],[0,60,60,40,80,40,100,120,80,80,140,0]))))) (NatBT.node (NatBT.node (NatBT.leaf (([48,48,0,12,0,24,0,0,0,24,0,24],[0,36,96,72,120,48,84,120,72,36,108,24]))) (NatBT.leaf (([40,0,0,20,20,20,0,0,40,0,0,40],[20,100,100,0,40,0,120,80,40,80,120,40])))) (NatBT.node (NatBT.leaf (([50,0,0,20,30,0,0,0,30,0,0,50],[30,80,80,0,50,0,100,100,50,100,120,30]))) (NatBT.leaf (([0,10,50,30,20,0,0,30,20,0,20,0],[120,100,20,30,10,80,50,10,60,100,30,70])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([45,45,0,0,0,15,0,0,30,30,15,0],[15,45,120,90,120,60,90,90,45,0,60,75]))) (NatBT.leaf (([60,0,0,30,0,0,0,0,60,0,0,30],[0,90,120,0,60,0,150,90,30,60,120,60])))) (NatBT.node (NatBT.leaf (([0,0,40,20,0,0,0,40,40,0,40,0],[120,100,40,40,0,80,60,0,40,60,20,120]))) (NatBT.leaf (([48,48,0,0,0,24,0,0,0,24,12,24],[12,24,96,84,120,60,72,120,72,24,96,36]))))) (NatBT.node (NatBT.node (NatBT.leaf (([48,48,0,0,0,24,0,0,12,24,0,24],[0,36,108,72,120,48,84,120,72,24,96,36]))) (NatBT.leaf (([0,48,36,0,24,0,12,24,0,0,36,0],[132,48,0,96,48,132,0,48,96,60,0,60])))) (NatBT.node (NatBT.leaf (([50,20,0,20,0,0,0,20,50,20,0,0],[20,90,120,40,90,20,120,70,20,20,70,90]))) (NatBT.leaf (([0,0,48,24,24,24,0,0,0,0,36,24],[108,72,24,36,0,84,48,24,72,120,72,36]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([45,0,0,30,30,15,0,0,30,0,0,30],[30,105,90,0,45,0,120,75,30,90,120,30]))) (NatBT.leaf (([0,48,48,0,12,0,0,24,0,0,48,0],[132,36,0,96,48,144,0,48,96,60,0,72])))) (NatBT.leaf (([0,0,40,40,0,0,20,40,40,0,0,0],[100,120,40,20,0,60,80,0,60,80,40,80])))) (NatBT.node (NatBT.leaf (([0,48,48,0,24,0,0,0,0,0,48,12],[120,24,0,96,48,144,0,60,108,84,12,48]))) (NatBT.leaf (([0,0,36,36,24,0,12,12,24,0,36,0],[120,96,24,48,0,84,60,0,48,96,36,72]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,20,40,40,0,0,0,40,0,40,0],[100,120,40,40,0,60,80,0,20,100,40,80]))) (NatBT.leaf (([40,0,0,20,40,20,0,0,40,0,0,20],[40,120,100,0,40,0,120,60,20,80,100,40])))) (NatBT.node (NatBT.leaf (([40,20,0,0,0,0,0,0,40,40,40,0],[40,40,120,100,100,60,80,60,20,0,40,120]))) (NatBT.leaf (([0,0,50,50,20,0,0,30,10,0,0,20],[100,110,10,0,0,50,60,20,70,140,70,40])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([0,40,40,0,0,0,0,40,0,20,40,0],[120,40,20,100,60,120,0,40,80,40,0,100]))) (NatBT.leaf (([48,48,0,0,0,0,12,0,12,24,36,0],[48,12,84,120,120,96,60,96,60,0,48,72])))) (NatBT.node (NatBT.leaf (([0,0,0,10,30,0,20,20,50,20,30,0],[100,110,70,70,20,50,60,0,20,40,10,120]))) (NatBT.leaf (([0,0,50,30,20,20,0,30,0,0,10,20],[110,100,20,10,0,60,50,20,70,120,70,40]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,40,40,0,20,0,20,0,0,0,20,40],[100,20,0,80,40,120,0,80,140,100,40,20]))) (NatBT.leaf (([50,10,20,20,30,0,0,0,0,0,0,50],[50,50,50,10,60,30,70,110,80,120,120,0])))) (NatBT.node (NatBT.leaf (([48,0,0,48,24,0,0,0,36,0,0,24],[24,108,84,0,48,0,132,72,24,96,120,36]))) (NatBT.leaf (([0,0,60,60,0,0,0,0,0,0,60,0],[120,60,0,60,0,120,60,0,60,120,60,60]))))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,40,0,0,0,20,0,0,0,40,40,0],[40,20,100,120,120,80,60,80,40,0,60,80]))) (NatBT.leaf (([0,0,24,48,24,0,12,24,48,0,0,0],[84,144,48,12,0,36,96,0,36,96,48,72])))) (NatBT.leaf (([0,0,40,40,0,40,0,40,0,0,0,20],[80,120,40,0,0,40,80,20,60,100,100,40])))) (NatBT.node (NatBT.leaf (([0,40,0,0,20,0,40,0,0,40,40,0],[100,20,40,160,80,120,0,40,80,20,0,80]))) (NatBT.leaf (([48,0,0,24,0,24,0,24,24,24,12,0],[36,96,120,36,72,12,120,48,0,24,96,84]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,40,40,0,0,0,40,20,0,40,0],[120,100,20,40,0,80,60,0,40,80,40,100]))) (NatBT.leaf (([40,40,0,0,0,20,0,0,40,40,0,0],[0,60,140,80,120,40,100,80,40,0,60,80])))) (NatBT.node (NatBT.leaf (([0,0,40,20,40,0,0,0,40,0,40,0],[120,100,40,40,0,80,60,0,40,100,20,80]))) (NatBT.leaf (([50,50,10,30,0,20,0,0,0,0,0,20],[10,50,70,50,100,60,100,120,80,60,120,0])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,20,0,40,0,40,0,0,0,0,0,40],[0,80,80,20,60,20,120,100,60,80,160,0]))) (NatBT.leaf (([0,0,40,40,0,0,40,40,0,0,0,20],[120,80,0,40,0,80,40,20,100,100,60,40])))) (NatBT.node (NatBT.leaf (([0,0,0,40,40,0,20,0,40,0,40,0],[100,120,40,60,0,60,80,0,20,80,40,80]))) (NatBT.leaf (([45,0,0,30,30,15,0,0,45,0,0,15],[30,120,105,0,45,0,135,60,15,75,105,45]))))) (NatBT.node (NatBT.node (NatBT.leaf (([40,40,0,0,0,0,20,0,0,40,0,40],[20,0,80,100,120,60,40,120,100,40,80,40]))) (NatBT.leaf (([0,40,0,0,0,0,40,0,0,40,40,20],[80,0,40,160,80,120,0,60,100,20,20,80])))) (NatBT.node (NatBT.leaf (([48,0,0,48,12,0,0,0,48,24,0,0],[12,108,120,24,72,0,144,48,0,60,96,72]))) (NatBT.leaf (([45,0,0,30,0,15,0,0,45,30,15,0],[15,90,135,45,75,15,135,45,0,30,90,90]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([60,0,0,0,60,0,0,0,60,0,0,0],[60,120,120,0,60,0,120,60,0,60,60,60]))) (NatBT.leaf (([40,0,0,40,0,0,0,40,40,0,0,20],[40,120,80,0,40,0,120,60,20,60,100,80])))) (NatBT.leaf (([0,0,40,40,0,0,40,20,0,0,0,40],[100,60,0,40,0,80,40,40,120,120,80,20])))) (NatBT.node (NatBT.leaf (([40,40,0,20,0,0,0,0,0,40,0,40],[0,20,80,80,120,40,60,120,80,60,100,40]))) (NatBT.leaf (([50,50,0,10,0,0,0,0,0,20,0,50],[0,10,70,70,120,50,60,150,100,60,110,20]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,20,0,0,0,0,40,40,40,40,0],[100,80,80,80,40,60,40,0,20,20,0,160]))) (NatBT.leaf (([0,0,30,30,30,0,30,0,30,0,0,30],[90,90,30,30,0,60,60,30,90,120,60,30])))) (NatBT.node (NatBT.leaf (([40,0,40,40,0,0,0,0,20,0,0,40],[40,60,60,0,40,40,100,80,80,120,120,20]))) (NatBT.leaf (([50,0,0,50,0,0,0,10,20,50,0,0],[10,80,120,50,100,0,120,50,0,50,100,80])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([0,48,48,0,0,0,0,24,0,12,48,0],[120,24,12,108,60,144,0,48,96,48,0,84]))) (NatBT.leaf (([0,0,30,30,30,0,30,0,30,0,30,0],[120,90,30,60,0,90,60,0,60,90,30,60])))) (NatBT.node (NatBT.leaf (([40,40,0,0,0,0,20,0,0,40,20,20],[40,0,80,120,120,80,40,100,80,20,60,60]))) (NatBT.leaf (([50,0,0,30,20,20,0,30,20,10,0,0],[50,120,100,10,60,0,120,50,0,50,100,60]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,48,48,0,12,0,0,0,0,0,48,24],[108,12,0,96,48,144,0,72,120,84,24,48]))) (NatBT.leaf (([48,12,24,48,24,0,0,0,0,0,0,24],[48,72,48,12,60,36,96,84,60,120,120,0])))) (NatBT.node (NatBT.leaf (([44,0,0,32,0,32,0,28,12,32,0,0],[28,104,120,32,76,0,120,44,0,32,108,72]))) (NatBT.leaf (([0,60,60,0,0,0,0,0,0,0,60,0],[120,0,0,120,60,180,0,60,120,60,0,60])))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([60,60,0,0,0,0,0,0,0,0,0,60],[0,0,60,60,120,60,60,180,120,60,120,0]))) (NatBT.leaf (([48,48,0,0,0,12,12,0,0,24,36,0],[48,12,84,120,120,96,60,96,60,0,60,60])))) (NatBT.leaf (([0,0,0,0,40,40,0,0,40,20,40,0],[80,120,100,60,20,40,80,0,0,40,40,100])))) (NatBT.node (NatBT.leaf (([40,40,40,20,0,0,0,0,0,0,0,40],[40,20,40,40,80,80,60,120,120,100,100,0]))) (NatBT.leaf (([0,48,24,12,24,0,24,0,0,0,24,24],[96,36,0,96,48,120,12,72,120,84,36,24]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,0,0,40,20,0,0,40,40,40,0],[80,100,100,80,40,40,60,0,0,40,20,120]))) (NatBT.leaf (([0,48,36,0,24,0,12,0,0,0,36,24],[108,24,0,96,48,132,0,72,120,84,24,36])))) (NatBT.node (NatBT.leaf (([0,60,0,0,0,0,0,0,60,0,60,0],[60,60,60,120,60,120,60,60,60,0,0,120]))) (NatBT.leaf (([50,0,0,30,10,20,0,0,20,50,0,0],[10,80,140,50,100,0,120,50,0,40,100,70])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([40,0,0,0,0,40,0,0,40,40,0,20],[0,80,160,40,80,0,120,60,20,20,100,80]))) (NatBT.leaf (([0,0,36,0,24,0,0,24,24,24,48,0],[132,72,48,72,24,84,24,0,36,60,0,120])))) (NatBT.node (NatBT.leaf (([40,0,0,0,0,40,0,0,40,40,20,0],[20,80,160,60,80,20,120,40,0,0,80,100]))) (NatBT.leaf (([45,45,0,0,0,0,15,0,0,30,45,0],[60,0,75,135,120,105,45,90,60,0,45,75]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,60,60,0,0,0,0,0,0,60,0,0],[60,0,60,120,120,120,0,60,120,60,0,60]))) (NatBT.leaf (([48,24,0,36,0,12,0,0,36,0,0,24],[0,84,96,24,72,24,132,96,48,60,120,36])))) (NatBT.node (NatBT.leaf (([0,0,24,48,24,0,24,24,12,0,0,24],[96,108,12,24,0,48,60,24,72,120,72,36]))) (NatBT.leaf (([0,0,30,30,30,0,15,0,0,0,45,30],[120,60,0,60,0,90,30,30,75,120,60,45]))))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([48,0,0,24,24,24,0,12,24,0,0,24],[36,108,96,0,48,0,120,72,24,72,120,36]))) (NatBT.leaf (([0,0,30,60,0,0,30,30,30,0,0,0],[90,120,30,30,0,60,90,0,60,90,60,60])))) (NatBT.leaf (([0,40,40,0,40,0,0,0,0,0,20,40],[100,40,0,60,40,100,0,80,120,120,40,20])))) (NatBT.node (NatBT.leaf (([0,60,0,0,0,0,0,60,0,60,0,0],[60,60,60,120,120,60,0,60,60,0,0,120]))) (NatBT.leaf (([0,0,0,12,24,12,12,12,48,24,36,0],[84,108,84,72,24,48,72,0,12,36,24,120]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,40,40,0,20,0,40,0,0,40,0],[120,100,20,40,0,80,60,0,40,80,60,80]))) (NatBT.leaf (([0,0,40,20,40,20,0,0,0,0,20,40],[100,80,20,20,0,60,40,40,80,140,80,20])))) (NatBT.node (NatBT.leaf (([0,0,40,40,0,0,20,40,20,0,20,0],[120,100,20,40,0,80,60,0,60,80,40,80]))) (NatBT.leaf (([20,40,40,0,0,0,0,0,0,40,40,0],[80,0,60,120,100,120,20,60,80,40,20,80])))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (([0,0,20,40,40,0,20,0,20,0,40,0],[120,100,20,60,0,80,60,0,40,100,40,60]))) (NatBT.leaf (([48,48,12,0,0,12,12,0,0,24,0,24],[24,12,84,84,120,72,60,120,96,36,84,24])))) (NatBT.node (NatBT.leaf (([48,48,0,48,0,0,0,0,0,12,0,24],[0,48,60,60,108,48,96,120,72,72,120,12]))) (NatBT.leaf (([0,0,48,24,24,0,0,24,24,0,36,0],[132,96,24,36,0,84,48,0,48,96,24,84]))))) (NatBT.node (NatBT.node (NatBT.leaf (([0,0,40,0,40,40,0,0,40,0,20,0],[100,120,80,20,0,60,80,0,40,80,40,60]))) (NatBT.leaf (([0,0,36,36,24,12,0,12,48,0,0,12],[72,132,60,0,0,36,96,12,48,108,60,60])))) (NatBT.node (NatBT.leaf (([40,40,0,0,0,0,0,0,20,40,40,0],[40,20,100,120,120,80,60,80,40,0,40,100]))) (NatBT.leaf (([0,48,24,0,0,0,24,12,0,24,24,24],[84,12,24,120,72,120,0,72,120,48,24,60])))))))))))

private def leaf12_0 : LeafData :=
  { verts := [[60,30,30,30,30,0,30,30,30,30,30,30],[45,45,30,30,30,15,15,30,30,30,30,30],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,20,40,40,0,20,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,24,48,24,0,24,24,48,24,24,24],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,20,0,20,20,40,40,20,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [93013,102872,102872,6005,32804,1,32804,6005,32804,23580,19581,6005,32804,153400,19581,32804,93013,25789,24059,24730,6775,177276], tidx := [[0,1,2,2,3,4,5,6,2,2,7,2],[8,9,10,11,12,13,14,15,11,11,11,11],[8,9,10,11,12,13,14,15,11,11,11,11],[16,17,18,19,20,21,22,23,24,19,25,24],[26,27,28,29,30,31,32,33,29,29,34,35],[8,36,37,11,12,38,14,15,11,11,39,11],[26,27,28,29,30,31,32,33,29,29,34,35],[16,17,18,19,20,21,22,23,24,19,25,24],[26,27,28,29,30,31,32,33,29,29,34,35],[26,27,28,29,20,40,32,33,29,29,41,42],[0,43,44,2,3,45,5,6,2,2,46,2],[16,17,18,19,20,21,22,23,24,19,25,24],[26,27,28,29,30,31,32,33,29,29,34,35],[16,17,47,48,20,49,22,33,24,48,25,24],[0,43,44,2,3,45,5,6,2,2,46,2],[26,27,28,29,30,31,32,33,29,29,34,35],[0,1,2,2,3,4,5,6,2,2,7,2],[50,51,52,53,54,55,56,57,58,52,59,59],[60,61,62,63,64,65,66,67,68,69,70,71],[72,73,74,11,12,75,76,15,11,11,39,11],[77,78,79,80,81,82,83,67,84,85,86,87],[88,89,90,91,64,92,93,67,94,91,95,96]], rOpt := some [[23],[5,35],[0,0,10],[7,1,0,14],[-31,-3,0,-27,43],[-2,-1,0,2,-2,17],[7,11,0,-2,10,-10,37],[2,-21,0,5,11,5,9,56],[2,14,0,-2,0,-4,5,-21,22],[5,1,0,5,-5,0,1,1,0,11],[0,0,0,0,0,0,0,0,0,0,10],[2,6,0,1,-4,-1,-2,-12,2,1,0,11]] }

private def leaf12_1 : LeafData :=
  { verts := [[60,30,30,30,30,0,30,30,30,30,30,30],[45,45,30,30,30,15,15,30,30,30,30,30],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,20,40,40,0,20,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,24,48,24,0,24,24,48,24,24,24],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,20,0,20,20,40,40,20,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [87783,342,159586,9367,94235,94235,9367,65265,65265,13922,65265,13922,9367,87783,342,9367,31896,2916,2916,31896,2916,2916,31896,2916,31896,31896,31896,51392,5810], tidx := [[0,1,2,2,3,4,5,6,97,2,7,2],[0,1,2,2,3,4,5,6,98,2,99,2],[100,101,102,103,3,104,105,15,103,103,102,106],[100,101,102,103,3,107,108,15,103,103,102,109],[8,9,10,11,12,13,14,15,11,11,11,11],[8,9,10,11,12,13,14,15,11,11,11,11],[100,101,102,103,3,107,108,15,103,103,102,109],[16,17,18,19,20,21,22,23,24,24,25,24],[16,17,18,19,20,21,22,23,24,24,25,24],[0,43,44,2,3,45,5,6,110,2,46,2],[16,17,18,19,20,21,22,23,24,24,25,24],[0,43,44,2,3,45,5,6,110,2,46,2],[100,101,102,103,3,107,108,15,103,103,102,109],[0,1,2,2,3,4,5,6,97,2,7,2],[0,1,2,2,3,4,5,6,98,2,99,2],[100,101,102,103,3,107,108,15,103,103,102,109],[50,51,52,53,111,112,56,57,113,58,114,114],[115,116,117,118,54,119,120,121,122,123,124,124],[115,116,117,118,54,119,120,121,122,123,124,124],[50,51,52,53,111,112,56,57,113,58,114,114],[115,116,117,118,54,119,120,121,122,123,124,124],[115,116,117,118,54,119,120,121,122,123,124,124],[50,51,52,53,111,112,56,57,113,58,114,114],[115,116,117,118,54,119,120,121,122,123,124,124],[50,51,52,53,111,112,56,57,113,58,114,114],[50,51,52,53,111,112,56,57,113,58,114,114],[50,51,52,53,111,112,56,57,113,58,114,114],[50,51,52,53,54,55,56,57,125,58,59,59],[89,126,127,91,64,128,129,67,130,94,131,132]], rOpt := some [[27],[6,27],[0,0,10],[0,-1,0,15],[-1,7,3,-35,41],[-5,1,1,-1,2,16],[5,1,0,1,-2,-6,14],[-7,-26,1,2,0,4,-3,42],[2,6,0,0,1,-1,1,-9,11],[6,7,0,4,-3,0,1,-2,2,32],[0,0,0,0,0,0,0,0,0,0,9],[0,0,0,4,-5,0,0,-1,0,0,0,10]] }

private def leaf12_2 : LeafData :=
  { verts := [[60,30,30,30,30,0,30,30,30,30,30,30],[45,45,30,30,30,15,15,30,30,30,30,30],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,24,48,24,0,24,24,48,24,24,24],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,20,40,40,0,20,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [87802,323,159586,9367,13144,175325,9367,65265,65265,13922,65265,13922,9367,87802,323,9367,31895,2916,2916,31895,2916,2916,31895,2916,31895,31895,31895,51398,5810], tidx := [[0,1,2,2,3,4,5,6,97,2,7,2],[0,1,2,2,3,4,5,6,98,2,99,2],[100,101,102,103,3,104,105,15,103,103,102,106],[100,101,102,103,3,107,108,15,103,103,102,109],[8,9,10,133,12,13,14,15,11,11,11,11],[8,9,10,134,12,13,14,15,11,11,11,11],[100,101,102,103,3,107,108,15,103,103,102,109],[16,17,18,19,20,21,22,23,24,19,25,24],[16,17,18,19,20,21,22,23,24,19,25,24],[0,43,44,2,3,45,5,6,110,2,46,2],[16,17,18,19,20,21,22,23,24,19,25,24],[0,43,44,2,3,45,5,6,110,2,46,2],[100,101,102,103,3,107,108,15,103,103,102,109],[0,1,2,2,3,4,5,6,97,2,7,2],[0,1,2,2,3,4,5,6,98,2,99,2],[100,101,102,103,3,107,108,15,103,103,102,109],[50,51,52,135,111,112,56,57,113,53,114,114],[115,116,117,136,54,119,120,121,122,118,124,124],[115,116,117,136,54,119,120,121,122,118,124,124],[50,51,52,135,111,112,56,57,113,53,114,114],[115,116,117,136,54,119,120,121,122,118,124,124],[115,116,117,136,54,119,120,121,122,118,124,124],[50,51,52,135,111,112,56,57,113,53,114,114],[115,116,117,136,54,119,120,121,122,118,124,124],[50,51,52,135,111,112,56,57,113,53,114,114],[50,51,52,135,111,112,56,57,113,53,114,114],[50,51,52,135,111,112,56,57,113,53,114,114],[50,51,52,135,54,55,56,57,125,53,59,59],[89,126,127,137,64,128,129,67,130,91,131,132]], rOpt := some [[27],[6,27],[0,0,10],[2,1,0,22],[-4,6,2,-32,43],[-5,1,1,-1,2,16],[5,1,0,2,-1,-6,14],[-7,-26,1,-1,-3,4,-3,42],[2,7,0,0,2,-1,1,-8,11],[1,-1,-1,7,-7,0,0,0,1,12],[0,0,0,0,0,0,0,0,0,0,9],[0,0,0,4,-5,0,0,-1,0,0,0,11]] }

private def leaf12_3 : LeafData :=
  { verts := [[45,45,30,30,30,15,15,30,30,30,30,30],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,24,48,24,0,24,24,48,24,24,24],[50,50,20,20,30,0,20,20,50,20,30,50],[40,40,40,40,20,0,20,20,40,40,20,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [166015,19005,2542,7500,117441,30111,28930,25571,28930,30111,28930,30111,28930,5332,5332,28930,166015,19005,5332,4297,4297,4297,4297,4297,19005,4297,62929,94354,6475,8627,570,1055,25175,19170,6808,4555], tidx := [[1,2,2,3,4,5,138,2,2,7,2],[9,10,134,139,140,141,142,143,143,143,143],[9,144,134,139,140,141,142,143,143,143,143],[9,10,133,12,13,14,145,11,11,11,11],[9,10,134,12,13,14,145,11,11,11,11],[17,18,19,20,21,22,146,24,19,25,24],[27,28,29,30,31,32,147,29,29,34,35],[36,37,148,12,38,14,145,11,11,39,11],[27,28,29,30,31,32,147,29,29,34,35],[17,18,19,20,21,22,146,24,19,25,24],[27,28,29,30,31,32,147,29,29,34,35],[17,18,19,20,21,22,146,24,19,25,24],[27,28,29,30,31,32,147,29,29,34,35],[101,102,103,3,75,149,150,103,151,102,151],[101,102,103,3,75,149,150,103,151,102,151],[27,28,29,30,31,32,147,29,29,34,35],[1,2,2,3,4,5,138,2,2,7,2],[9,10,134,139,140,141,142,143,143,143,143],[101,102,103,3,75,149,150,103,151,102,151],[51,52,135,111,112,56,152,58,52,114,114],[51,52,135,111,112,56,152,58,52,114,114],[51,52,135,111,112,56,152,58,52,114,114],[51,52,135,111,112,56,152,58,52,114,114],[51,52,135,111,112,56,152,58,52,114,114],[9,10,134,139,140,141,142,143,143,143,143],[51,52,135,111,112,56,152,58,52,114,114],[116,153,154,54,155,120,156,123,153,124,124],[51,52,135,54,55,56,152,58,52,59,59],[51,157,158,159,112,56,152,58,157,114,114],[17,18,160,30,49,161,146,24,160,41,24],[27,47,162,163,164,32,145,29,165,39,11],[116,117,135,54,155,120,156,123,117,124,114],[89,166,167,64,65,168,169,94,69,170,171],[172,44,2,3,107,173,138,2,2,102,2],[174,74,103,3,75,76,145,103,151,39,11],[17,175,2,3,21,22,146,24,2,25,24]], rOpt := some [[24],[0,8],[5,2,15],[-19,-4,-38,35],[-2,0,-2,0,10],[0,0,-5,0,-5,16],[2,0,0,3,-3,1,10],[12,0,1,-3,-1,2,2,36],[1,0,3,-2,0,0,0,0,7],[0,0,0,0,0,0,0,0,0,7],[0,0,0,-3,2,0,-2,0,0,0,9]] }

private def leaf12_4 : LeafData :=
  { verts := [[45,45,30,30,30,15,15,30,30,30,30,30],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,24,48,24,0,24,24,48,24,24,24],[50,50,20,20,30,0,20,20,50,20,30,50],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,20,0,20,20,40,40,20,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [34085,121153,25961,7602,6072,8311,9189,25961,78085,86538,78085,78085,23189,25961,121153,7602,25961,41959,5245,5245,41959,5245,5245,41959,5245,41959,41959,7602,41959], tidx := [[176,177,178,3,179,180,181,182,183,177,177],[1,2,2,3,4,5,138,97,2,7,2],[101,102,103,3,107,108,150,103,103,102,109],[9,10,134,139,140,141,142,143,143,143,143],[9,144,134,139,140,141,142,143,143,143,143],[9,10,133,12,13,14,145,11,11,11,11],[9,10,134,12,13,14,145,11,11,11,11],[101,102,103,3,107,108,150,103,103,102,109],[17,18,19,20,21,22,146,24,24,25,24],[36,37,148,12,38,14,145,11,11,39,11],[17,18,19,20,21,22,146,24,24,25,24],[17,18,19,20,21,22,146,24,24,25,24],[17,47,48,20,49,22,184,24,24,25,24],[101,102,103,3,107,108,150,103,103,102,109],[1,2,2,3,4,5,138,97,2,7,2],[9,10,134,139,140,141,142,143,143,143,143],[101,102,103,3,107,108,150,103,103,102,109],[51,52,135,111,112,56,152,113,58,114,114],[116,117,136,54,119,120,185,122,123,124,124],[116,117,136,54,119,120,185,122,123,124,124],[51,52,135,111,112,56,152,113,58,114,114],[116,117,136,54,119,120,185,122,123,124,124],[116,117,136,54,119,120,185,122,123,124,124],[51,52,135,111,112,56,152,113,58,114,114],[116,117,136,54,119,120,185,122,123,124,124],[51,52,135,111,112,56,152,113,58,114,114],[51,52,135,111,112,56,152,113,58,114,114],[9,10,134,139,140,141,142,143,143,143,143],[51,52,135,111,112,56,152,113,58,114,114]], rOpt := none }

private def leaf12_5 : LeafData :=
  { verts := [[45,45,30,30,30,15,15,30,30,30,30,30],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,24,48,24,0,24,24,48,24,24,24],[60,60,0,0,60,0,0,0,60,0,60,60],[50,50,20,20,30,0,20,20,50,20,30,50],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [138721,28015,16857,16857,138721,16857,23788,66628,65841,939,1176,48817,7100,24963,20337,20473,35522,6850,138891,116499,32442,4398,7156,35365,35365], tidx := [[1,2,2,3,4,5,6,138,2,7,2],[27,28,29,20,40,32,33,147,29,41,42],[101,102,103,3,75,149,15,150,151,102,151],[101,102,103,3,75,149,15,150,151,102,151],[1,2,2,3,4,5,6,138,2,7,2],[101,102,103,3,75,149,15,150,151,102,151],[116,153,154,54,155,120,57,156,153,124,124],[51,52,135,54,55,56,57,152,52,59,59],[78,79,80,81,186,83,67,187,188,86,87],[73,74,189,12,190,191,15,145,11,39,11],[51,153,135,54,55,56,57,152,52,59,114],[172,44,2,3,192,193,6,138,2,194,2],[17,18,19,30,21,22,23,146,19,195,196],[27,28,160,30,31,32,23,197,29,34,35],[17,47,48,20,49,22,23,146,48,25,24],[89,90,167,64,92,168,67,198,199,95,96],[9,10,134,12,13,14,15,142,11,143,143],[17,18,29,30,31,200,23,146,19,34,196],[27,28,29,30,40,32,33,147,29,34,42],[9,10,134,12,140,141,15,145,11,143,143],[27,201,29,30,31,32,33,197,160,41,35],[27,28,29,30,31,32,202,203,29,34,204],[51,157,158,159,205,206,207,208,157,209,210],[89,90,167,64,92,168,67,169,199,211,171],[89,90,167,64,92,168,67,169,199,211,171]], rOpt := some [[31],[1,9],[4,7,14],[-13,-34,-44,39],[-3,0,-1,0,10],[7,-3,-3,5,-6,23],[-18,4,3,-14,6,0,34],[0,0,0,0,0,0,0,8],[2,3,4,-3,0,0,-1,0,9],[2,-1,-1,3,-1,1,-4,0,0,9],[1,0,0,1,0,0,-2,0,0,0,8]] }

private def leaf12_6 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,24,48,24,0,24,24,48,24,24,24],[50,50,20,20,30,0,20,20,50,20,30,50],[40,40,40,40,0,0,20,40,40,40,20,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [162733,183717,28001,28098,33951,28098,28001,28098,28001,28098,28098,162733,10143,4715,4715,10143,4715,4715,10143,4715,10143,10143,10143,50473,80283,511,1001,2151,13121,3609,33198,12169], tidx := [[4,2,2,3,5,138,2,2,7,2],[13,10,134,12,14,145,11,11,11,11],[21,18,19,20,22,146,24,19,25,24],[31,28,29,30,32,147,35,29,34,35],[38,37,148,12,14,145,11,11,39,11],[31,28,29,30,32,147,35,29,34,35],[21,18,19,20,22,146,24,19,25,24],[31,28,29,30,32,147,35,29,34,35],[21,18,19,20,22,146,24,19,25,24],[31,28,29,30,32,147,35,29,34,35],[31,28,29,30,32,147,35,29,34,35],[4,2,2,3,5,138,2,2,7,2],[112,52,135,111,56,152,58,52,114,114],[119,117,136,54,120,185,212,117,124,124],[119,117,136,54,120,185,212,117,124,124],[112,52,135,111,56,152,58,52,114,114],[119,117,136,54,120,185,212,117,124,124],[119,117,136,54,120,185,212,117,124,124],[112,52,135,111,56,152,58,52,114,114],[119,117,136,54,120,185,212,117,124,124],[112,52,135,111,56,152,58,52,114,114],[112,52,135,111,56,152,58,52,114,114],[112,52,135,111,56,152,58,52,114,114],[155,153,154,54,120,156,212,153,124,124],[55,52,135,54,56,152,213,52,59,59],[107,2,2,3,173,138,2,2,102,2],[31,214,133,163,32,145,215,165,34,11],[49,175,216,217,22,146,218,219,25,24],[65,220,221,64,222,169,223,224,170,71],[21,175,2,3,22,225,226,2,227,228],[192,44,2,3,5,138,2,2,194,2],[75,102,103,3,229,150,103,109,102,106]], rOpt := some [[10],[0,7],[1,2,20],[-1,-3,-42,28],[-6,0,-5,0,13],[-2,0,0,3,0,12],[0,0,0,-2,3,-3,21],[0,0,7,-4,0,0,0,8],[0,0,0,0,0,0,0,0,7],[0,0,-2,-2,0,-4,1,0,0,10]] }

private def leaf12_7 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,24,48,24,0,24,24,48,24,24,24],[50,50,20,20,30,0,20,20,50,20,30,50],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,20,40,40,40,20,40]], wts := [97005,203248,17840,15771,2388,6114,12585,33259,33259,12585,33259,6114,12585,1110,1429,33259,30545,33259,97005,17840,38802,38802,38802,38802,38802,17840,34645,101624], tidx := [[4,2,2,3,5,138,97,2,7,2],[104,102,103,3,105,150,103,106,102,103],[140,10,134,139,141,142,143,143,143,143],[140,144,134,139,141,142,143,143,143,143],[230,18,19,20,231,232,24,19,25,24],[233,44,234,20,22,235,24,234,25,24],[21,18,19,20,22,146,24,19,25,24],[31,28,29,30,32,147,35,29,34,35],[31,28,29,30,32,147,35,29,34,35],[21,18,19,20,22,146,24,19,25,24],[31,28,29,30,32,147,35,29,34,35],[233,44,234,20,22,235,24,234,25,24],[21,18,19,20,22,146,24,19,25,24],[233,44,234,217,236,235,218,234,227,218],[21,18,19,217,236,146,218,19,227,218],[31,28,29,30,32,147,35,29,34,35],[49,47,48,20,22,184,24,48,25,24],[31,28,29,30,32,147,35,29,34,35],[4,2,2,3,5,138,97,2,7,2],[140,10,134,139,141,142,143,143,143,143],[119,117,136,54,120,185,122,117,124,212],[119,117,136,54,120,185,122,117,124,212],[119,117,136,54,120,185,122,117,124,212],[119,117,136,54,120,185,122,117,124,212],[119,117,136,54,120,185,122,117,124,212],[140,10,134,139,141,142,143,143,143,143],[55,52,135,54,56,152,125,52,59,213],[237,238,221,64,239,240,241,242,243,241]], rOpt := none }

private def leaf12_8 : LeafData :=
  { verts := [[44,44,44,32,12,32,0,32,12,32,44,32],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,24,48,24,0,24,24,48,24,24,24],[60,60,0,0,60,0,0,0,60,0,60,60],[50,50,20,20,30,0,20,20,50,20,30,50],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [176753,51296,77051,19079,19081,6913,24226,19081,19079,19081,83663,19079,19081,6367,6367,19081,176753,77051,6367,3182,3182,3182,32214,3182,3182,77051,3182,17212,4276,53281], tidx := [[244,2,2,3,5,6,138,2,7,2],[245,102,103,3,105,15,150,106,102,106],[246,10,134,139,141,15,142,143,143,143],[247,18,19,20,22,23,146,19,25,24],[248,28,29,30,32,33,147,29,34,35],[249,37,148,12,14,15,145,11,39,11],[250,214,162,163,251,202,203,162,252,204],[248,28,29,30,32,33,147,29,34,35],[247,18,19,20,22,23,146,19,25,24],[248,28,29,30,32,33,147,29,34,35],[253,28,29,20,32,33,147,29,41,42],[247,18,19,20,22,23,146,19,25,24],[248,28,29,30,32,33,147,29,34,35],[245,102,103,3,149,15,150,151,102,151],[245,102,103,3,149,15,150,151,102,151],[248,28,29,30,32,33,147,29,34,35],[244,2,2,3,5,6,138,2,7,2],[246,10,134,139,141,15,142,143,143,143],[245,102,103,3,149,15,150,151,102,151],[254,52,135,111,56,57,152,52,114,114],[254,52,135,111,56,57,152,52,114,114],[254,52,135,111,56,57,152,52,114,114],[244,255,256,3,257,258,259,255,7,255],[254,52,135,111,56,57,152,52,114,114],[254,52,135,111,56,57,152,52,114,114],[246,10,134,139,141,15,142,143,143,143],[254,52,135,111,56,57,152,52,114,114],[260,52,135,54,56,57,152,52,59,59],[261,90,262,64,93,67,169,91,263,96],[264,265,80,266,267,67,187,268,269,228]], rOpt := some [[13],[3,11],[0,2,8],[-4,-25,-31,55],[-3,-2,-1,1,11],[-8,-19,-10,17,-6,32],[-1,-3,-2,3,0,6,20],[1,4,4,-8,0,-1,0,8],[-13,-3,0,-1,2,3,1,-1,14],[2,4,2,-3,1,-6,0,0,0,8]] }

private def leaf12_9 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,24,48,24,0,24,24,48,24,24,24],[60,60,0,0,60,0,0,0,60,0,60,60],[50,50,20,20,30,0,20,20,50,20,30,50],[40,40,40,40,40,0,0,0,40,40,40,40],[44,44,44,32,12,32,0,32,12,32,44,32],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [197005,26795,25637,4311,4311,143436,4311,12192,12192,197005,25637,12192,4084,4084,4084,4084,4084,25637,91023,10373,111393,62353,62353], tidx := [[4,2,2,3,5,6,138,2,244,2],[104,102,103,3,105,15,150,106,245,106],[140,10,134,139,141,15,142,143,246,143],[21,18,19,20,22,23,146,19,247,24],[21,18,19,20,22,23,146,19,247,24],[40,28,29,20,32,33,147,29,253,42],[21,18,19,20,22,23,146,19,247,24],[75,102,103,3,149,15,150,151,245,151],[75,102,103,3,149,15,150,151,245,151],[4,2,2,3,5,6,138,2,244,2],[140,10,134,139,141,15,142,143,246,143],[75,102,103,3,149,15,150,151,245,151],[119,117,136,54,120,121,185,117,270,124],[119,117,136,54,120,121,185,117,270,124],[119,117,136,54,120,121,185,117,270,124],[119,117,136,54,120,121,185,117,270,124],[119,117,136,54,120,121,185,117,270,124],[140,10,134,139,141,15,142,143,246,143],[155,153,154,54,120,57,156,153,270,124],[55,52,135,54,56,57,152,52,260,59],[186,271,80,81,267,67,187,188,264,87],[92,90,167,64,168,67,169,91,261,171],[92,90,167,64,168,67,169,91,261,171]], rOpt := some [[19],[1,14],[0,1,13],[0,-23,-34,75],[-8,-1,1,-3,15],[13,0,-3,7,-8,42],[0,0,0,0,0,0,10],[0,1,3,-7,-1,0,0,12],[-1,0,0,-1,1,-4,0,0,12],[-2,0,0,-1,-1,-1,0,0,0,12]] }

private def leaf12_10 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[40,40,40,0,40,40,0,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,24,48,24,0,24,24,48,24,24,24],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [17299,9294,144861,144861,9294,24465,24465,24465,194217,9294,17299,9294,30020,65879,5525,29443,41601,46422,73766,73766,25415,1971,25660], tidx := [[4,2,3,5,6,97,2,7,2],[107,102,3,108,15,103,109,102,109],[13,10,12,14,15,11,11,11,11],[13,10,12,14,15,11,11,11,11],[107,102,3,108,15,103,109,102,109],[21,18,20,22,23,24,19,25,24],[21,18,20,22,23,24,19,25,24],[21,18,20,22,23,24,19,25,24],[49,47,20,22,33,24,48,25,24],[107,102,3,108,15,103,109,102,109],[4,2,3,5,6,97,2,7,2],[107,102,3,108,15,103,109,102,109],[155,153,54,120,57,122,153,124,124],[237,238,64,239,272,241,242,243,273],[274,275,64,276,272,241,224,263,273],[277,220,64,276,278,279,224,243,280],[49,18,30,22,23,196,19,25,196],[281,255,3,282,258,97,255,177,255],[65,90,64,222,67,283,69,95,71],[65,90,64,222,67,283,69,95,71],[190,74,12,14,15,11,11,39,11],[284,153,54,285,57,122,153,59,59],[286,287,288,289,278,290,291,292,292]], rOpt := some [[20],[-9,13],[9,-15,39],[-11,0,-2,31],[-14,44,20,-5,55],[2,-10,-7,1,-14,9],[-2,5,-5,0,3,0,8],[0,0,0,0,0,0,0,8],[0,-11,-7,2,-14,1,0,0,9]] }

private def leaf12_11 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[40,40,40,0,40,40,0,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [35231,11035,152667,152667,11035,14854,14854,14854,188863,11035,35231,11035,34207,4058,31099,6567,2206,30792,14405,30792,20530,20530,19649,38453,38453,4313,20943,4313,36953,36953], tidx := [[4,2,3,6,97,2,7,2],[107,102,3,15,103,109,102,109],[13,10,12,15,11,11,11,11],[13,10,12,15,11,11,11,11],[107,102,3,15,103,109,102,109],[21,18,20,23,24,19,25,24],[21,18,20,23,24,19,25,24],[21,18,20,23,24,19,25,24],[49,47,20,33,24,48,25,24],[107,102,3,15,103,109,102,109],[4,2,3,6,97,2,7,2],[107,102,3,15,103,109,102,109],[155,153,54,57,122,153,124,124],[237,238,64,272,241,242,243,273],[293,220,64,294,295,224,243,296],[75,102,12,15,11,11,39,11],[49,18,30,23,196,160,34,196],[65,166,64,67,283,69,170,71],[192,44,3,6,98,2,194,2],[65,166,64,67,283,69,170,71],[237,275,64,272,241,224,263,273],[237,275,64,272,241,224,263,273],[297,287,288,278,290,291,292,292],[65,90,64,67,283,69,95,71],[65,90,64,67,283,69,95,71],[286,287,288,278,290,291,292,292],[237,275,64,278,279,224,243,296],[286,287,288,278,290,291,292,292],[21,18,30,23,196,19,25,196],[21,18,30,23,196,19,25,196]], rOpt := some [[18],[-9,16],[4,-25,35],[-20,30,26,59],[1,-6,-9,-16,10],[-2,3,-2,3,-1,8],[0,0,0,0,0,0,7],[4,-8,-7,-15,0,-1,0,8]] }

private def leaf12_12 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[40,40,40,0,40,40,0,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [100396,371,114005,114005,29117,11863,22329,11863,29117,11863,120356,13318,29117,11863,107202,371,371,13318,11863,100396,371,371,194734], tidx := [[4,2,3,6,2,7,2],[75,102,3,15,151,102,151],[13,10,12,15,11,11,11],[13,10,12,15,11,11,11],[21,18,20,23,19,25,24],[31,28,30,33,29,34,35],[38,37,12,15,11,39,11],[31,28,30,33,29,34,35],[21,18,20,23,19,25,24],[31,28,30,33,29,34,35],[40,28,20,33,29,41,42],[45,44,3,6,2,46,2],[21,18,20,23,19,25,24],[31,28,30,33,29,34,35],[49,47,20,33,48,25,24],[75,102,3,15,151,102,151],[75,102,3,15,151,102,151],[45,44,3,6,2,46,2],[31,28,30,33,29,34,35],[4,2,3,6,2,7,2],[75,102,3,15,151,102,151],[75,102,3,15,151,102,151],[65,62,64,67,69,70,71]], rOpt := some [[8],[0,10],[0,-29,50],[0,-18,12,59],[0,4,-8,-1,12],[0,3,-5,-2,-1,9],[0,2,1,-15,-2,0,10]] }

private def leaf12_13 : LeafData :=
  { verts := [[60,30,30,30,30,0,30,30,30,30,30,30],[48,48,24,48,24,0,24,24,48,24,24,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,48,24,24,24,0,24,24,24,48,24],[60,30,30,30,30,0,30,0,60,30,30,30],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,20,0,20,20,40,40,20,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [163211,6694,9568,9568,9568,181083,9568,13975,13975,9568,163211,6694,13975,6694,51422,52145,49760,16879,16879,3974,57257,14021,24399,14540,8317,49152,2543,2543,97,32972,32972,1350], tidx := [[0,5,2,2,3,4,298,6,2,2,7,2],[8,141,10,134,139,140,8,15,143,143,143,143],[26,32,28,29,30,31,299,33,29,29,34,35],[26,32,28,29,30,31,299,33,29,29,34,35],[26,32,28,29,30,31,299,33,29,29,34,35],[26,32,28,29,20,40,299,33,29,29,41,42],[26,32,28,29,30,31,299,33,29,29,34,35],[100,149,102,103,3,75,100,15,103,151,102,151],[100,149,102,103,3,75,100,15,103,151,102,151],[26,32,28,29,30,31,299,33,29,29,34,35],[0,5,2,2,3,4,298,6,2,2,7,2],[8,141,10,134,139,140,8,15,143,143,143,143],[100,149,102,103,3,75,100,15,103,151,102,151],[8,141,10,134,139,140,8,15,143,143,143,143],[50,56,52,135,54,55,300,57,58,52,59,59],[88,222,90,167,64,92,301,67,94,91,211,171],[77,267,79,302,159,303,304,67,305,85,269,87],[77,267,79,80,266,186,304,67,84,188,86,87],[77,267,79,80,266,186,304,67,84,188,86,87],[26,32,47,160,30,40,299,23,24,160,34,196],[89,168,90,167,64,92,301,67,94,199,95,96],[60,168,90,167,64,92,301,67,94,199,95,96],[72,191,74,148,12,190,72,15,11,11,39,11],[16,22,47,19,30,49,306,23,24,19,25,196],[307,193,44,2,3,107,298,6,2,2,194,2],[26,32,28,160,30,31,299,23,29,29,34,35],[77,83,271,80,266,186,304,67,84,188,86,87],[77,83,271,80,266,186,304,67,84,188,86,87],[26,32,28,160,30,31,299,23,19,160,34,196],[8,14,10,134,12,140,8,15,11,11,143,143],[8,14,10,134,12,140,8,15,11,11,143,143],[50,206,308,158,159,112,300,207,309,157,114,210]], rOpt := some [[29],[9,30],[0,0,7],[7,-1,0,16],[-30,8,0,-57,38],[-7,-3,0,5,-5,12],[15,17,0,-20,4,-7,44],[-6,-3,0,-10,-11,9,17,35],[10,5,0,6,7,-8,-8,-17,16],[6,-2,0,11,-7,1,0,1,0,8],[3,2,0,-7,9,-6,-4,-7,2,0,10],[0,1,0,0,2,-1,-2,-3,0,0,0,8]] }

private def leaf12_14 : LeafData :=
  { verts := [[60,30,30,30,30,0,30,30,30,30,30,30],[48,48,24,48,24,0,24,24,48,24,24,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,48,24,24,24,0,24,24,24,48,24],[60,30,30,30,30,0,30,0,60,30,30,30],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,20,0,20,20,40,40,20,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [89640,130300,16941,12976,4166,158145,16941,73337,73337,4794,73337,4794,16941,89640,12976,16941,39624,39624,39624,39624,39624,12976,39624,2646], tidx := [[0,5,2,2,3,4,298,6,97,2,7,2],[100,105,102,103,3,104,100,15,103,103,102,106],[100,108,102,103,3,107,100,15,103,103,102,109],[8,141,10,134,139,140,8,15,143,143,143,143],[8,141,144,134,139,140,8,15,143,143,143,143],[8,14,10,134,12,13,8,15,11,11,11,11],[100,108,102,103,3,107,100,15,103,103,102,109],[16,22,18,19,20,21,306,23,24,24,25,24],[16,22,18,19,20,21,306,23,24,24,25,24],[0,5,44,2,3,45,298,6,110,2,46,2],[16,22,18,19,20,21,306,23,24,24,25,24],[0,5,44,2,3,45,298,6,110,2,46,2],[100,108,102,103,3,107,100,15,103,103,102,109],[0,5,2,2,3,4,298,6,97,2,7,2],[8,141,10,134,139,140,8,15,143,143,143,143],[100,108,102,103,3,107,100,15,103,103,102,109],[50,56,52,135,111,112,300,57,113,58,114,114],[50,56,52,135,111,112,300,57,113,58,114,114],[50,56,52,135,111,112,300,57,113,58,114,114],[50,56,52,135,111,112,300,57,113,58,114,114],[50,56,52,135,111,112,300,57,113,58,114,114],[8,141,10,134,139,140,8,15,143,143,143,143],[50,56,52,135,111,112,300,57,113,58,114,114],[60,66,62,310,64,65,311,67,312,68,70,71]], rOpt := some [[25],[6,16],[0,0,11],[-1,0,1,16],[1,4,-5,-28,42],[-8,-2,0,0,1,14],[13,1,0,-2,1,-6,47],[-6,-5,0,4,-3,-2,10,51],[1,1,0,-1,1,0,-2,-9,12],[3,1,1,4,-5,-1,3,-6,0,31],[0,1,0,1,0,0,0,-1,0,1,14],[0,-1,1,4,-5,0,-1,-1,0,0,0,12]] }

private def leaf12_15 : LeafData :=
  { verts := [[48,48,36,36,24,12,12,24,36,24,36,24],[48,48,24,48,24,0,24,24,48,24,24,24],[40,40,40,20,40,20,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,36,36,24,12,12,12,48,24,36,24],[60,30,30,30,30,0,30,0,60,30,30,30],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,20,0,0,20,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [3789,61741,5968,64908,99890,25560,54673,54673,25560,70839,70839,70839,25560,61741,5968,54673,6817,25560,17710,17710,17710,6368,17710,17710,54673,17710,91678], tidx := [[313,180,177,178,3,313,314,258,182,177,177,177],[282,5,2,2,3,5,298,6,97,2,7,2],[282,5,2,2,3,5,298,6,98,2,99,2],[315,257,255,316,3,315,314,258,317,255,318,255],[319,105,102,103,3,319,100,15,103,106,102,106],[320,108,102,103,3,320,100,15,103,109,102,109],[13,141,143,134,139,13,8,15,143,143,143,143],[13,141,143,134,139,13,8,15,143,143,143,143],[320,108,102,103,3,320,100,15,103,109,102,109],[321,22,322,19,20,323,306,23,24,24,25,24],[321,22,322,19,20,323,306,23,24,24,25,24],[321,22,322,19,20,323,306,23,24,24,25,24],[320,108,102,103,3,320,100,15,103,109,102,109],[282,5,2,2,3,5,298,6,97,2,7,2],[282,5,2,2,3,5,298,6,98,2,99,2],[13,141,143,134,139,13,8,15,143,143,143,143],[320,108,102,103,3,320,100,15,103,109,74,109],[320,108,102,103,3,320,100,15,103,109,102,109],[324,56,52,135,111,325,300,57,113,114,114,114],[324,56,52,135,111,325,300,57,113,114,114,114],[324,56,52,135,111,325,300,57,113,114,114,114],[319,105,102,103,3,319,100,15,103,106,194,106],[324,56,52,135,111,325,300,57,113,114,114,114],[324,56,52,135,111,325,300,57,113,114,114,114],[13,141,143,134,139,13,8,15,143,143,143,143],[324,56,52,135,111,325,300,57,113,114,114,114],[324,56,52,135,54,325,300,57,125,114,59,59]], rOpt := none }

private def leaf12_16 : LeafData :=
  { verts := [[48,48,36,36,24,12,12,24,36,24,36,24],[48,48,24,48,24,0,24,24,48,24,24,24],[40,40,40,20,40,20,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,36,36,24,12,12,12,48,24,36,24],[60,30,30,30,30,0,30,0,60,30,30,30],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,20,0,0,20,40,40,40,40]], wts := [4599,74914,85892,33990,48944,48944,33990,36353,15984,36353,36353,5070,36353,5070,33990,36353,74914,48944,2918,33990,46756,46756,46756,46756,46756,5582,48944,3883,18589,3883], tidx := [[326,5,327,2,3,328,298,6,329,2,46,2],[282,5,2,2,3,5,298,6,97,2,7,2],[319,105,102,103,3,319,100,15,103,106,102,106],[320,108,102,103,3,320,100,15,103,109,102,109],[13,141,143,134,139,13,8,15,143,143,143,143],[13,141,143,134,139,13,8,15,143,143,143,143],[320,108,102,103,3,320,100,15,103,109,102,109],[330,32,331,29,30,332,299,33,35,29,34,29],[333,14,334,148,12,333,8,15,11,11,39,11],[330,32,331,29,30,332,299,33,35,29,34,29],[330,32,331,29,30,332,299,33,35,29,34,29],[326,5,327,2,3,328,298,6,110,2,46,2],[330,32,331,29,30,332,299,33,35,29,34,29],[326,5,327,2,3,328,298,6,110,2,46,2],[320,108,102,103,3,320,100,15,103,109,102,109],[330,32,331,29,30,332,299,33,35,29,34,29],[282,5,2,2,3,5,298,6,97,2,7,2],[13,141,143,134,139,13,8,15,143,143,143,143],[320,108,102,103,3,320,100,15,103,109,74,109],[320,108,102,103,3,320,100,15,103,109,102,109],[335,120,117,136,54,335,115,121,122,117,124,117],[335,120,117,136,54,335,115,121,122,117,124,117],[335,120,117,136,54,335,115,121,122,117,124,117],[335,120,117,136,54,335,115,121,122,117,124,117],[335,120,117,136,54,335,115,121,122,117,124,117],[315,257,255,256,3,315,314,258,317,255,7,255],[13,141,143,134,139,13,8,15,143,143,143,143],[324,56,52,135,54,325,300,57,125,52,59,114],[336,129,337,137,64,338,301,67,130,339,131,94],[340,239,341,221,64,342,343,272,241,242,243,344]], rOpt := none }

private def leaf12_17 : LeafData :=
  { verts := [[48,48,36,36,24,12,12,24,36,24,36,24],[48,48,24,48,24,0,24,24,48,24,24,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,36,36,24,12,12,12,48,24,36,24],[60,30,30,30,30,0,30,0,60,30,30,30],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,20,40,20,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [24016,59356,65832,108634,25947,69006,5201,650,729,25947,70451,70451,70451,25947,59356,69006,25947,17961,17961,17961,17961,17961,69006,17961,94877], tidx := [[313,180,177,178,3,313,314,258,182,177,177,177],[282,5,2,2,3,5,298,6,97,2,7,2],[315,257,255,316,3,315,314,258,317,255,318,255],[319,105,102,103,3,319,100,15,103,102,102,106],[320,108,102,103,3,320,100,15,103,102,102,109],[13,141,10,134,139,13,8,15,143,143,143,143],[13,141,144,134,139,13,8,15,143,143,143,143],[141,14,10,133,12,141,8,15,11,143,11,11],[141,14,10,134,12,141,8,15,11,143,11,11],[320,108,102,103,3,320,100,15,103,102,102,109],[321,22,18,19,20,323,306,23,24,322,25,24],[321,22,18,19,20,323,306,23,24,322,25,24],[321,22,18,19,20,323,306,23,24,322,25,24],[320,108,102,103,3,320,100,15,103,102,102,109],[282,5,2,2,3,5,298,6,97,2,7,2],[13,141,10,134,139,13,8,15,143,143,143,143],[320,108,102,103,3,320,100,15,103,102,102,109],[324,56,52,135,111,325,300,57,113,52,114,114],[324,56,52,135,111,325,300,57,113,52,114,114],[324,56,52,135,111,325,300,57,113,52,114,114],[324,56,52,135,111,325,300,57,113,52,114,114],[324,56,52,135,111,325,300,57,113,52,114,114],[13,141,10,134,139,13,8,15,143,143,143,143],[324,56,52,135,111,325,300,57,113,52,114,114],[324,56,52,135,54,325,300,57,125,52,59,59]], rOpt := none }

private def leaf12_18 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,36,36,24,12,12,24,36,24,36,24],[40,40,40,20,40,20,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,36,36,24,12,12,12,48,24,36,24],[60,30,30,30,30,0,30,0,60,30,30,30],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [107295,4,78247,78247,4,4,107295,78247,4,78247,67213,122709,522,522,16491,41508,161,8378,23231,23231,33319,8196,8196,3487,47108,410,20188,561,3893,18492,53508,6999,4954,7707], tidx := [[4,282,2,2,3,5,298,6,97,2,7,2],[107,320,102,103,3,320,100,15,103,109,102,109],[140,13,143,134,139,13,8,15,143,143,143,143],[140,13,143,134,139,13,8,15,143,143,143,143],[107,320,102,103,3,320,100,15,103,109,102,109],[107,320,102,103,3,320,100,15,103,109,102,109],[4,282,2,2,3,5,298,6,97,2,7,2],[140,13,143,134,139,13,8,15,143,143,143,143],[107,320,102,103,3,320,100,15,103,109,102,109],[140,13,143,134,139,13,8,15,143,143,143,143],[155,335,153,154,54,335,115,57,122,153,124,124],[55,324,52,135,54,325,300,57,125,52,59,59],[119,335,117,135,54,335,115,57,122,117,59,114],[119,335,117,135,54,335,115,57,122,117,59,114],[345,346,347,160,30,348,349,23,196,160,34,196],[274,350,351,352,64,353,354,294,295,224,243,296],[274,340,351,355,64,356,354,294,295,242,243,296],[13,141,143,148,12,141,8,15,11,11,39,11],[31,330,347,160,30,357,299,23,35,160,34,35],[31,330,347,160,30,357,299,23,35,160,34,35],[112,324,358,359,111,360,361,57,113,358,114,114],[4,4,255,256,3,4,298,258,97,255,7,255],[4,4,255,256,3,4,298,258,97,255,7,255],[49,321,362,48,20,323,306,23,24,48,25,24],[49,321,322,19,30,323,306,23,196,19,25,196],[155,363,153,135,54,325,115,57,364,153,59,59],[107,320,102,103,3,365,100,15,103,366,102,106],[38,367,143,29,12,332,8,15,11,11,39,11],[286,335,368,136,288,335,369,278,290,291,292,292],[55,324,153,135,54,325,300,57,125,153,59,59],[107,320,102,103,3,365,100,15,103,366,102,109],[65,370,199,167,64,371,301,67,283,69,95,132],[155,324,153,135,54,325,115,57,125,153,59,59],[21,321,347,160,30,348,306,23,196,160,195,196]], rOpt := some [[19],[2,14],[7,6,19],[0,4,3,10],[2,-21,-16,-17,25],[-4,0,0,1,-1,9],[-34,9,9,13,-16,6,24],[-7,-18,2,-1,4,12,25,42],[1,4,0,0,-1,-3,-5,-9,8],[0,0,0,0,0,0,0,0,0,7],[1,1,0,0,0,-1,-1,-2,0,0,7],[1,3,1,1,-2,-1,-2,-3,0,0,0,8]] }

private def leaf12_19 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,36,36,24,12,12,24,36,24,36,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,36,36,24,12,12,12,48,24,36,24],[60,30,30,30,30,0,30,0,60,30,30,30],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,20,40,20,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [18256,1106,45538,69430,101379,29027,57503,30250,29027,67586,6708,67586,67586,29027,18256,1106,45538,57503,29027,16897,1148,1148,16897,1148,1148,16897,1148,16897,16897,57503,16897,112513], tidx := [[45,326,372,2,3,328,298,6,98,327,46,2],[281,315,255,178,3,315,314,258,317,255,99,255],[4,282,2,2,3,5,298,6,97,2,7,2],[281,315,255,316,3,315,314,258,317,255,318,255],[104,319,102,103,3,319,100,15,103,102,102,106],[107,320,102,103,3,320,100,15,103,102,102,109],[140,13,10,134,139,13,8,15,143,143,143,143],[140,13,144,134,139,13,8,15,143,143,143,143],[107,320,102,103,3,320,100,15,103,102,102,109],[21,321,18,19,20,323,306,23,24,322,25,24],[38,333,37,148,12,333,8,15,11,334,39,11],[21,321,18,19,20,323,306,23,24,322,25,24],[21,321,18,19,20,323,306,23,24,322,25,24],[107,320,102,103,3,320,100,15,103,102,102,109],[45,326,372,2,3,328,298,6,98,327,46,2],[281,315,255,178,3,315,314,258,317,255,99,255],[4,282,2,2,3,5,298,6,97,2,7,2],[140,13,10,134,139,13,8,15,143,143,143,143],[107,320,102,103,3,320,100,15,103,102,102,109],[112,324,52,135,111,325,300,57,113,52,114,114],[119,335,117,136,54,335,115,121,122,117,124,124],[119,335,117,136,54,335,115,121,122,117,124,124],[112,324,52,135,111,325,300,57,113,52,114,114],[119,335,117,136,54,335,115,121,122,117,124,124],[119,335,117,136,54,335,115,121,122,117,124,124],[112,324,52,135,111,325,300,57,113,52,114,114],[119,335,117,136,54,335,115,121,122,117,124,124],[112,324,52,135,111,325,300,57,113,52,114,114],[112,324,52,135,111,325,300,57,113,52,114,114],[140,13,10,134,139,13,8,15,143,143,143,143],[112,324,52,135,111,325,300,57,113,52,114,114],[55,324,52,135,54,325,300,57,125,52,59,59]], rOpt := none }

private def leaf12_20 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,24,48,24,0,24,24,48,24,24,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,36,36,24,12,12,12,48,24,36,24],[50,50,20,20,30,0,20,20,50,20,30,50],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,20,0,40,20,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [175079,47389,44184,44184,44184,175079,47389,4754,28704,28704,4754,28704,28704,4754,28704,4754,4754,47389,4754,78741,84093,6533,1178,276,5891,10374,59051,5520], tidx := [[4,5,2,2,3,5,138,97,2,255,2],[140,141,10,134,139,13,142,143,143,143,143],[21,22,18,19,20,323,146,24,19,373,24],[21,22,18,19,20,323,146,24,19,373,24],[21,22,18,19,20,323,146,24,19,373,24],[4,5,2,2,3,5,138,97,2,255,2],[140,141,10,134,139,13,142,143,143,143,143],[112,56,52,135,111,325,152,113,52,114,114],[119,120,117,136,54,335,185,122,117,124,124],[119,120,117,136,54,335,185,122,117,124,124],[112,56,52,135,111,325,152,113,52,114,114],[119,120,117,136,54,335,185,122,117,124,124],[119,120,117,136,54,335,185,122,117,124,124],[112,56,52,135,111,325,152,113,52,114,114],[119,120,117,136,54,335,185,122,117,124,124],[112,56,52,135,111,325,152,113,52,114,114],[112,56,52,135,111,325,152,113,52,114,114],[140,141,10,134,139,13,142,143,143,143,143],[112,56,52,135,111,325,152,113,52,114,114],[155,120,153,154,54,335,156,122,153,124,124],[55,56,52,135,54,325,152,125,52,59,59],[237,239,238,221,64,342,240,241,242,243,273],[374,375,376,377,163,378,379,380,165,381,380],[382,129,238,355,64,383,198,384,242,243,96],[274,276,275,221,64,356,198,241,224,71,96],[119,385,117,359,111,335,185,386,117,387,124],[388,93,166,167,64,389,198,390,69,71,132],[391,22,44,2,3,323,146,24,219,392,393]], rOpt := some [[32],[-1,12],[-1,6,15],[-2,1,3,10],[16,-9,-25,-30,41],[8,5,2,-2,2,30],[-2,5,2,4,-4,4,20],[1,-12,-4,2,-2,-1,-3,14],[-1,1,1,2,-2,0,1,0,8],[0,0,0,0,0,0,0,0,0,8],[0,0,0,0,0,0,0,0,0,0,7]] }

private def leaf12_21 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,24,48,24,0,24,24,48,24,24,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,36,36,24,12,12,12,48,24,36,24],[50,50,20,20,30,0,20,20,50,20,30,50],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,20,0,40,20,40,40,40]], wts := [113361,113361,15078,8417,8922,7494,9426,15078,17354,25314,23989,64170,25314,17354,25314,17354,25314,9942,9942,15078,25314,113361,8417,9942,15078,38242,20735,38242,38242,38242,38242,8417,28455,60075], tidx := [[4,5,2,2,3,5,138,97,2,7,255],[104,105,102,103,3,319,150,103,106,102,102],[107,108,102,103,3,320,150,103,109,102,102],[140,141,10,134,139,13,142,143,143,143,143],[140,141,144,134,139,13,142,143,143,143,143],[13,14,10,133,12,141,145,11,11,11,11],[13,14,10,134,12,141,145,11,11,11,11],[107,108,102,103,3,320,150,103,109,102,102],[21,22,18,19,20,323,146,24,19,25,373],[31,32,28,29,30,332,147,35,29,34,394],[38,14,37,148,12,333,145,11,11,39,395],[396,251,214,162,163,330,203,204,162,252,397],[31,32,28,29,30,332,147,35,29,34,394],[21,22,18,19,20,323,146,24,19,25,373],[31,32,28,29,30,332,147,35,29,34,394],[21,22,18,19,20,323,146,24,19,25,373],[31,32,28,29,30,332,147,35,29,34,394],[75,149,102,103,3,398,150,103,151,102,102],[75,149,102,103,3,398,150,103,151,102,102],[107,108,102,103,3,320,150,103,109,102,102],[31,32,28,29,30,332,147,35,29,34,394],[4,5,2,2,3,5,138,97,2,7,255],[140,141,10,134,139,13,142,143,143,143,143],[75,149,102,103,3,398,150,103,151,102,102],[107,108,102,103,3,320,150,103,109,102,102],[119,120,117,136,54,335,185,122,117,124,124],[286,399,287,400,288,335,401,290,287,402,402],[119,120,117,136,54,335,185,122,117,124,124],[119,120,117,136,54,335,185,122,117,124,124],[119,120,117,136,54,335,185,122,117,124,124],[119,120,117,136,54,335,185,122,117,124,124],[140,141,10,134,139,13,142,143,143,143,143],[55,56,52,135,54,325,152,125,52,59,59],[237,239,238,221,64,342,240,241,242,243,243]], rOpt := none }

private def leaf12_22 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,24,48,24,0,24,24,48,24,24,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,36,36,24,12,12,12,48,24,36,24],[60,60,0,0,60,0,0,0,60,0,60,60],[50,50,20,20,30,0,20,20,50,20,30,50],[40,40,40,40,20,20,0,20,20,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [1431,107097,50522,49477,6535,1517,31507,10180,10068,28810,6535,65431,65431,11900,65431,13152,13152,6535,1431,107097,50522,1517,31507,2358,13152,6535,38682,38682,38682,38682,38682,31507,38682,24848,1300], tidx := [[403,105,106,182,3,404,15,405,106,106,106],[4,5,2,2,3,5,6,138,255,7,2],[75,76,102,151,3,406,15,407,102,102,151],[104,105,102,103,3,319,15,150,102,102,106],[107,108,102,103,3,320,15,150,102,102,109],[403,105,106,103,3,404,15,150,106,106,106],[140,141,10,134,139,13,15,142,143,143,143],[140,141,144,134,139,13,15,142,143,143,143],[13,14,10,133,12,141,15,145,11,11,11],[13,14,10,134,12,141,15,145,11,11,11],[107,108,102,103,3,320,15,150,102,102,109],[21,22,18,19,20,323,23,146,373,25,24],[21,22,18,19,20,323,23,146,373,25,24],[40,32,28,29,20,332,33,147,408,41,42],[21,22,18,19,20,323,23,146,373,25,24],[75,149,102,103,3,398,15,150,102,102,151],[75,149,102,103,3,398,15,150,102,102,151],[107,108,102,103,3,320,15,150,102,102,109],[403,105,106,182,3,404,15,405,106,106,106],[4,5,2,2,3,5,6,138,255,7,2],[75,76,102,151,3,406,15,407,102,102,151],[403,105,106,103,3,404,15,150,106,106,106],[140,141,10,134,139,13,15,142,143,143,143],[107,108,74,103,3,320,15,150,102,74,109],[75,149,102,103,3,398,15,150,102,102,151],[107,108,102,103,3,320,15,150,102,102,109],[112,56,52,135,111,325,57,152,114,114,114],[112,56,52,135,111,325,57,152,114,114,114],[112,56,52,135,111,325,57,152,114,114,114],[112,56,52,135,111,325,57,152,114,114,114],[112,56,52,135,111,325,57,152,114,114,114],[140,141,10,134,139,13,15,142,143,143,143],[112,56,52,135,111,325,57,152,114,114,114],[128,129,127,137,64,338,67,409,410,131,132],[65,66,62,310,64,411,67,412,413,70,71]], rOpt := none }

private def leaf12_23 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,24,48,24,0,24,24,48,24,24,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,36,36,24,12,12,12,48,24,36,24],[60,60,0,0,60,0,0,0,60,0,60,60],[50,50,20,20,30,0,20,20,50,20,30,50],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,20,20,0,20,20,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [78311,78311,70968,4782,8785,8785,4782,8785,18749,7430,4782,8785,7430,8785,78311,78311,19875,19875,19875,19875,18668,19875,18668,87462,11895,115123,221292], tidx := [[4,5,2,2,3,5,6,138,2,255,2],[4,5,2,2,3,5,6,138,2,255,2],[104,105,102,103,3,319,15,150,106,102,106],[21,22,18,19,20,323,23,146,19,373,24],[31,32,28,29,30,332,33,147,29,408,35],[31,32,28,29,30,332,33,147,29,408,35],[21,22,18,19,20,323,23,146,19,373,24],[31,32,28,29,30,332,33,147,29,408,35],[40,32,28,29,20,332,33,147,29,408,42],[45,5,44,2,3,328,6,138,2,414,2],[21,22,18,19,20,323,23,146,19,373,24],[31,32,28,29,30,332,33,147,29,408,35],[45,5,44,2,3,328,6,138,2,414,2],[31,32,28,29,30,332,33,147,29,408,35],[4,5,2,2,3,5,6,138,2,255,2],[4,5,2,2,3,5,6,138,2,255,2],[119,120,117,136,54,335,121,185,117,117,124],[119,120,117,136,54,335,121,185,117,117,124],[119,120,117,136,54,335,121,185,117,117,124],[119,120,117,136,54,335,121,185,117,117,124],[281,257,255,256,3,315,258,259,255,255,255],[119,120,117,136,54,335,121,185,117,117,124],[281,257,255,256,3,315,258,259,255,255,255],[155,120,153,154,54,335,57,156,153,117,124],[55,56,52,135,54,325,57,152,52,114,59],[186,267,265,302,159,415,67,187,268,416,87],[92,93,90,167,64,389,67,169,199,413,96]], rOpt := some [[36],[-10,27],[1,-1,13],[-1,-1,1,16],[5,19,10,21,92],[2,3,-1,-9,-1,19],[-1,-10,-12,-13,-36,2,37],[-1,-1,-1,-3,-9,2,2,15],[0,0,0,0,1,0,-1,0,11],[4,3,5,-2,13,4,-12,0,0,23],[-1,1,1,1,3,0,-2,0,0,0,12]] }

private def leaf12_24 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,36,36,24,12,12,12,48,24,36,24],[40,40,40,20,40,20,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[45,45,30,30,30,15,15,0,45,30,45,30],[60,30,30,30,30,0,30,0,60,30,30,30],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [100301,80595,80595,100301,80595,80595,58112,139527,41631,5617,5617,1062,248,27035,111,2046,15317,15317,14099,48975,942,50856,39696,12041,37193,6449,61,3639], tidx := [[4,5,2,2,3,417,298,6,97,2,7,2],[140,13,143,134,139,9,8,15,143,143,143,143],[140,13,143,134,139,9,8,15,143,143,143,143],[4,5,2,2,3,417,298,6,97,2,7,2],[140,13,143,134,139,9,8,15,143,143,143,143],[140,13,143,134,139,9,8,15,143,143,143,143],[155,335,153,154,54,418,115,57,122,153,124,124],[55,325,52,135,54,419,300,57,125,52,59,59],[237,353,351,352,64,420,343,294,295,224,243,296],[55,360,358,359,111,421,300,57,113,358,59,114],[55,360,358,359,111,421,300,57,113,358,59,114],[422,348,347,160,30,423,349,23,196,160,424,196],[40,332,143,29,163,36,8,15,11,11,252,11],[55,325,153,135,54,419,115,57,125,153,59,59],[281,4,255,256,3,425,0,258,97,255,7,255],[21,323,362,48,20,426,306,23,24,48,25,24],[427,365,102,103,3,101,100,15,103,366,102,106],[427,365,102,103,3,101,100,15,103,366,102,106],[119,335,153,359,54,418,115,57,122,153,59,59],[21,323,322,19,30,428,306,23,24,19,25,196],[119,335,287,136,288,116,115,278,290,291,292,292],[40,332,347,160,30,423,299,23,35,160,34,35],[107,365,102,103,3,101,100,15,103,366,102,366],[21,348,322,160,30,429,306,23,196,160,34,196],[4,4,2,255,3,417,298,258,97,255,7,255],[107,365,102,103,3,101,100,15,103,366,102,106],[277,356,351,352,64,420,354,278,279,224,243,280],[21,348,347,160,30,429,306,23,196,160,195,196]], rOpt := some [[17],[-2,8],[2,1,21],[-1,2,4,10],[4,-8,-18,-23,28],[2,1,6,2,-2,22],[-37,7,10,13,-14,2,22],[-30,1,-6,-9,12,8,20,35],[6,0,1,2,-2,-1,-4,-6,8],[0,0,0,0,0,0,0,0,0,7],[2,0,1,1,-1,0,-1,-2,0,0,7],[2,1,2,3,-3,0,-1,-2,0,0,0,8]] }

private def leaf12_25 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,36,36,24,12,12,12,48,24,36,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[45,45,30,30,30,15,15,0,45,30,45,30],[60,30,30,30,30,0,30,0,60,30,30,30],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,20,40,20,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [18257,1106,45538,69430,101379,29027,57540,30139,29027,67586,6708,67586,67586,29027,18257,1106,45538,57540,29027,16897,1148,1148,16897,1148,1148,16897,1148,16897,16897,57540,16897,112513], tidx := [[45,328,372,2,3,430,298,6,98,327,46,2],[281,315,255,178,3,431,314,258,317,255,99,255],[4,5,2,2,3,417,298,6,97,2,7,2],[281,315,255,316,3,431,314,258,317,255,318,255],[104,319,102,103,3,101,100,15,103,102,102,106],[107,320,102,103,3,101,100,15,103,102,102,109],[140,13,10,134,139,9,8,15,143,143,143,143],[140,13,144,134,139,9,8,15,143,143,143,143],[107,320,102,103,3,101,100,15,103,102,102,109],[21,323,18,19,20,428,306,23,24,322,25,24],[38,333,37,148,12,36,8,15,11,334,39,11],[21,323,18,19,20,428,306,23,24,322,25,24],[21,323,18,19,20,428,306,23,24,322,25,24],[107,320,102,103,3,101,100,15,103,102,102,109],[45,328,372,2,3,430,298,6,98,327,46,2],[281,315,255,178,3,431,314,258,317,255,99,255],[4,5,2,2,3,417,298,6,97,2,7,2],[140,13,10,134,139,9,8,15,143,143,143,143],[107,320,102,103,3,101,100,15,103,102,102,109],[112,325,52,135,111,419,300,57,113,52,114,114],[119,335,117,136,54,432,115,121,122,117,124,124],[119,335,117,136,54,432,115,121,122,117,124,124],[112,325,52,135,111,419,300,57,113,52,114,114],[119,335,117,136,54,432,115,121,122,117,124,124],[119,335,117,136,54,432,115,121,122,117,124,124],[112,325,52,135,111,419,300,57,113,52,114,114],[119,335,117,136,54,432,115,121,122,117,124,124],[112,325,52,135,111,419,300,57,113,52,114,114],[112,325,52,135,111,419,300,57,113,52,114,114],[140,13,10,134,139,9,8,15,143,143,143,143],[112,325,52,135,111,419,300,57,113,52,114,114],[55,325,52,135,54,419,300,57,125,52,59,59]], rOpt := none }

private def leaf12_26 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,36,36,24,12,12,12,48,24,36,24],[50,50,50,30,20,20,0,30,20,50,20,20],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[45,45,30,30,30,15,15,0,45,30,45,30],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [99839,81185,81185,99839,81185,17139,81185,57974,79535,3212,9284,80857,49755,9015,57295,10527,20651,10527,5569,15114,11838,2932,5650,4625,15594,3724,7933,41683,3724], tidx := [[4,5,433,2,3,417,6,97,2,7,2],[140,13,434,134,139,9,15,143,143,143,143],[140,13,434,134,139,9,15,143,143,143,143],[4,5,433,2,3,417,6,97,2,7,2],[140,13,434,134,139,9,15,143,143,143,143],[281,315,435,256,3,431,258,317,255,177,255],[140,13,434,134,139,9,15,143,143,143,143],[155,335,436,154,54,418,57,122,153,124,124],[55,325,437,135,54,419,57,125,52,59,59],[21,323,438,19,30,428,23,196,160,41,196],[422,348,439,160,30,429,23,196,160,195,196],[112,360,440,359,111,421,57,113,358,114,114],[31,357,441,160,30,423,23,35,160,34,35],[192,328,433,2,3,430,6,110,2,194,2],[21,323,438,19,30,428,23,196,19,25,196],[427,365,442,103,3,101,15,103,366,102,106],[277,353,443,221,64,420,294,295,224,243,296],[427,365,442,103,3,101,15,103,366,102,106],[155,335,436,136,54,432,121,122,117,124,387],[112,360,440,359,111,421,121,113,358,114,114],[237,444,445,355,64,446,272,241,242,263,273],[21,323,439,19,30,428,23,196,160,195,196],[237,383,445,355,64,446,67,384,242,263,132],[447,389,448,167,64,449,67,283,339,95,71],[237,356,443,352,64,420,294,295,242,243,296],[140,13,434,450,139,9,15,143,143,143,143],[286,335,451,136,288,116,278,290,291,292,292],[107,365,442,103,3,101,15,103,109,102,366],[140,13,434,450,139,9,15,143,143,143,143]], rOpt := some [[16],[-1,9],[2,1,23],[0,0,0,7],[-11,-5,-5,0,34],[3,3,2,0,-6,23],[-6,11,-5,0,15,11,50],[2,-2,1,0,-4,-2,-9,8],[1,0,0,0,-3,0,0,0,7],[1,0,0,0,-3,-1,-2,0,0,7],[2,0,1,0,-6,-1,-4,0,0,0,8]] }

private def leaf12_27 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,36,36,24,12,12,12,48,24,36,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,20,40,40,0,20,0,40,40,40,40],[50,50,50,30,20,20,0,30,20,50,20,20],[45,45,30,30,30,15,15,0,45,30,45,30],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [79878,165710,165710,62105,6076,32134,6076,62105,6076,65000,12761,62105,6076,12761,6076,79878,11963,11963,11963,11963,11963,75446,41392,41392], tidx := [[4,5,2,2,433,417,6,97,2,7,2],[13,141,10,11,452,9,15,11,11,11,11],[13,141,10,11,452,9,15,11,11,11,11],[21,323,18,19,453,428,23,24,19,25,24],[31,332,28,29,441,454,33,35,29,34,35],[38,333,37,11,455,36,15,11,11,39,11],[31,332,28,29,441,454,33,35,29,34,35],[21,323,18,19,453,428,23,24,19,25,24],[31,332,28,29,441,454,33,35,29,34,35],[40,332,28,29,456,454,33,42,29,41,42],[45,328,44,2,457,430,6,110,2,46,2],[21,323,18,19,453,428,23,24,19,25,24],[31,332,28,29,441,454,33,35,29,34,35],[45,328,44,2,457,430,6,110,2,46,2],[31,332,28,29,441,454,33,35,29,34,35],[4,5,2,2,433,417,6,97,2,7,2],[119,335,117,118,436,432,121,122,117,124,124],[119,335,117,118,436,432,121,122,117,124,124],[119,335,117,118,436,432,121,122,117,124,124],[119,335,117,118,436,432,121,122,117,124,124],[119,335,117,118,436,432,121,122,117,124,124],[155,335,153,458,436,418,57,122,153,124,124],[55,325,52,53,437,419,57,125,52,59,59],[65,411,62,63,459,460,67,312,69,70,71]], rOpt := some [[7],[0,32],[0,0,7],[0,-1,0,9],[0,2,0,-10,22],[0,7,0,4,-5,25],[0,6,0,10,-1,7,52],[0,-1,0,-4,2,-3,-14,10],[0,-1,0,2,-3,1,1,0,8],[0,0,0,0,0,0,0,0,0,7],[0,-1,0,-1,0,-1,-3,0,0,0,8]] }

private def leaf12_28 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,36,36,24,12,12,12,48,24,36,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[50,50,50,30,20,20,0,30,20,50,20,20],[45,45,30,30,30,15,15,0,45,30,45,30],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,20,40,40,0,20,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [29537,66459,191993,24388,15687,132679,6212,71773,71773,71773,66459,24388,5602,28717,29537,28717,28717,28717,28717,24388,28717,43626], tidx := [[45,328,327,2,461,430,6,329,2,46,2],[4,5,2,2,433,417,6,97,2,7,2],[104,319,102,103,442,101,15,103,103,102,106],[140,13,10,134,434,9,15,143,11,143,143],[13,141,10,133,452,9,15,11,11,11,11],[13,141,10,134,452,9,15,11,11,11,11],[230,462,18,19,463,428,23,24,19,25,24],[21,323,18,19,453,428,23,24,19,25,24],[21,323,18,19,453,428,23,24,19,25,24],[21,323,18,19,453,428,23,24,19,25,24],[4,5,2,2,433,417,6,97,2,7,2],[140,13,10,134,434,9,15,143,11,143,143],[464,465,52,135,466,419,57,113,53,114,114],[112,325,52,135,440,419,57,113,53,114,114],[286,335,287,400,467,116,278,290,468,402,402],[112,325,52,135,440,419,57,113,53,114,114],[112,325,52,135,440,419,57,113,53,114,114],[112,325,52,135,440,419,57,113,53,114,114],[112,325,52,135,440,419,57,113,53,114,114],[140,13,10,134,434,9,15,143,11,143,143],[112,325,52,135,440,419,57,113,53,114,114],[55,325,52,135,437,419,57,125,53,59,59]], rOpt := none }

private def leaf12_29 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,20,40,40,0,20,0,40,40,40,40],[50,50,50,50,20,0,0,30,20,50,20,20],[48,48,36,36,24,12,12,12,48,24,36,24],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [62128,8758,163784,163784,8758,55335,12904,12904,55335,12904,4622,55335,12904,2680,4622,8758,12904,62128,8758,105287,45910,23493,25581,2535,2535,7292,17651,21938,67051], tidx := [[4,2,2,433,5,6,97,2,7,2],[107,102,103,469,320,15,103,109,102,109],[13,10,11,470,141,15,11,11,11,11],[13,10,11,470,141,15,11,11,11,11],[107,102,103,469,320,15,103,109,102,109],[21,18,19,471,323,23,24,19,25,24],[31,28,29,472,332,33,35,29,34,35],[31,28,29,472,332,33,35,29,34,35],[21,18,19,471,323,23,24,19,25,24],[31,28,29,472,332,33,35,29,34,35],[45,44,2,433,328,6,110,2,46,2],[21,18,19,471,323,23,24,19,25,24],[31,28,29,472,332,33,35,29,34,35],[49,47,48,471,323,33,24,48,25,24],[45,44,2,433,328,6,110,2,46,2],[107,102,103,469,320,15,103,109,102,109],[31,28,29,472,332,33,35,29,34,35],[4,2,2,433,5,6,97,2,7,2],[107,102,103,469,320,15,103,109,102,109],[155,153,458,436,335,57,122,153,124,124],[55,52,53,437,325,57,125,52,59,59],[65,62,63,473,411,67,312,69,70,71],[237,238,474,475,342,272,241,242,243,273],[40,28,474,475,378,15,11,242,39,11],[40,28,474,475,378,15,11,242,39,11],[476,47,11,470,477,15,11,11,39,11],[75,102,11,470,333,15,11,11,39,11],[119,153,118,436,335,57,364,117,59,59],[4,255,2,433,4,258,97,255,7,255]], rOpt := some [[8],[0,7],[2,0,17],[-2,0,-11,12],[-2,0,2,3,28],[4,0,6,2,6,57],[-2,0,-3,0,-2,-16,9],[1,0,6,-4,-1,-1,-1,9],[0,0,0,0,0,-1,1,0,7],[-1,0,-1,0,-1,-5,0,0,0,7]] }

private def leaf12_30 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,20,40,40,0,20,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,36,36,24,12,12,12,48,24,36,24],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[50,50,50,50,20,0,0,30,20,50,20,20],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [38078,63942,156381,14512,7395,97441,97441,14512,54122,54122,5981,54122,9671,5981,14512,38078,63942,7395,14512,2992,15216,2076,2076,15216,2076,2076,2992,15216,2076,12676,15216,15216,7395,15216,108708], tidx := [[281,255,316,3,315,258,317,435,99,255],[4,2,2,3,5,6,97,433,7,2],[104,102,103,3,319,15,103,478,102,106],[107,102,103,3,320,15,103,469,102,109],[140,10,11,139,13,15,143,434,143,143],[13,10,11,12,141,15,11,470,11,11],[13,10,11,12,141,15,11,470,11,11],[107,102,103,3,320,15,103,469,102,109],[21,18,19,20,323,23,24,471,25,24],[21,18,19,20,323,23,24,471,25,24],[45,44,2,3,328,6,110,433,46,2],[21,18,19,20,323,23,24,471,25,24],[49,47,48,20,323,33,24,471,25,24],[45,44,2,3,328,6,110,433,46,2],[107,102,103,3,320,15,103,469,102,109],[281,255,316,3,315,258,317,435,99,255],[4,2,2,3,5,6,97,433,7,2],[140,10,11,139,13,15,143,434,143,143],[107,102,103,3,320,15,103,469,102,109],[112,479,480,111,481,258,113,440,114,114],[112,52,53,111,325,57,113,440,114,114],[119,117,118,54,335,121,122,436,124,124],[119,117,118,54,335,121,122,436,124,124],[112,52,53,111,325,57,113,440,114,114],[119,117,118,54,335,121,122,436,124,124],[119,117,118,54,335,121,122,436,124,124],[112,479,480,111,481,258,113,440,114,114],[112,52,53,111,325,57,113,440,114,114],[119,117,118,54,335,121,122,436,124,124],[281,255,316,3,315,258,317,435,7,255],[112,52,53,111,325,57,113,440,114,114],[112,52,53,111,325,57,113,440,114,114],[140,10,11,139,13,15,143,434,143,143],[112,52,53,111,325,57,113,440,114,114],[55,52,53,54,325,57,125,437,59,59]], rOpt := none }

private def leaf12_31 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[40,40,40,0,40,40,0,0,40,40,40,40],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,36,36,24,12,12,12,48,24,36,24],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,20,40,40,0,20,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [17361,82130,13892,174374,14337,22366,10978,14946,117470,14337,58125,58125,58125,14337,17361,82130,22366,14337,26996,1667,1667,26996,1667,1667,26996,1667,6844,26996,26996,22366,26996,41958], tidx := [[281,255,178,3,315,258,317,316,99,255],[4,2,2,3,5,6,97,2,7,2],[281,255,316,3,315,258,317,316,318,255],[104,102,103,3,319,15,103,103,102,106],[107,102,103,3,320,15,103,103,102,109],[140,10,134,139,13,15,143,11,143,143],[140,144,134,139,13,15,143,11,143,143],[13,10,133,12,141,15,11,11,11,11],[13,10,134,12,141,15,11,11,11,11],[107,102,103,3,320,15,103,103,102,109],[21,18,19,20,323,23,24,19,25,24],[21,18,19,20,323,23,24,19,25,24],[21,18,19,20,323,23,24,19,25,24],[107,102,103,3,320,15,103,103,102,109],[281,255,178,3,315,258,317,316,99,255],[4,2,2,3,5,6,97,2,7,2],[140,10,134,139,13,15,143,11,143,143],[107,102,103,3,320,15,103,103,102,109],[112,52,135,111,325,57,113,53,114,114],[119,117,136,54,335,121,122,118,124,124],[119,117,136,54,335,121,122,118,124,124],[112,52,135,111,325,57,113,53,114,114],[119,117,136,54,335,121,122,118,124,124],[119,117,136,54,335,121,122,118,124,124],[112,52,135,111,325,57,113,53,114,114],[119,117,136,54,335,121,122,118,124,124],[281,255,256,3,315,258,317,316,7,255],[112,52,135,111,325,57,113,53,114,114],[112,52,135,111,325,57,113,53,114,114],[140,10,134,139,13,15,143,11,143,143],[112,52,135,111,325,57,113,53,114,114],[55,52,135,54,325,57,125,53,59,59]], rOpt := none }

private def leaf12_32 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,36,36,24,12,12,12,48,24,36,24],[40,40,40,0,40,40,0,0,40,40,40,40],[45,45,30,30,30,15,15,0,45,30,45,30],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,48,24,24,24,0,0,48,24,48,24],[60,30,30,30,30,0,30,0,60,30,30,30],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [9809,151424,151424,9809,6455,6455,6455,97601,9809,9809,59592,1,1703,1703,21308,111497,22673,23897,5039,133,121478,62756,62756,36749,58245], tidx := [[107,320,102,101,3,107,100,15,103,109,102,109],[13,141,10,9,12,13,8,15,11,11,11,11],[13,141,10,9,12,13,8,15,11,11,11,11],[107,320,102,101,3,107,100,15,103,109,102,109],[21,323,18,428,20,482,306,23,24,19,25,24],[21,323,18,428,20,482,306,23,24,19,25,24],[21,323,18,428,20,482,306,23,24,19,25,24],[49,323,47,426,20,483,306,33,24,48,25,24],[107,320,102,101,3,107,100,15,103,109,102,109],[107,320,102,101,3,107,100,15,103,109,102,109],[155,335,153,418,54,155,115,57,122,153,124,124],[55,325,52,419,54,464,300,57,125,52,59,59],[119,335,117,116,288,119,115,15,290,291,143,143],[119,335,117,116,288,119,115,15,290,291,143,143],[40,332,28,423,30,484,299,23,35,160,34,35],[65,485,166,449,64,486,301,67,283,69,95,71],[21,323,18,487,217,482,306,23,24,216,25,218],[277,353,220,420,64,488,354,294,295,242,243,273],[49,323,18,426,20,483,306,33,24,48,41,24],[192,328,44,417,3,489,298,6,110,2,194,2],[281,5,255,425,3,5,298,6,97,255,7,2],[49,323,18,426,20,483,306,23,24,48,25,24],[49,323,18,426,20,483,306,23,24,48,25,24],[190,333,74,36,12,38,72,15,11,11,39,11],[237,356,275,490,64,491,354,294,241,224,243,273]], rOpt := some [[11],[-7,30],[-5,-1,14],[-5,1,6,18],[12,-1,-17,-7,34],[-1,3,0,7,9,23],[-13,19,-3,-1,9,4,50],[-13,3,30,39,25,16,2,45],[2,0,-5,-8,-7,-3,0,-9,9],[-1,0,3,2,-2,1,0,1,0,9],[0,0,-1,-1,-1,-1,0,-2,0,0,8],[1,-1,-5,-5,-6,-3,-1,-6,0,0,0,9]] }

private def leaf12_33 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,36,36,24,12,12,12,48,24,36,24],[40,40,40,0,40,40,0,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,48,24,24,24,0,0,48,24,48,24],[45,45,30,30,30,15,15,0,45,30,45,30],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [50542,11647,157751,157751,11647,13308,13308,13308,135530,11647,50542,11647,45184,49663,15891,64122,802,802,29386,99656,8756,8756,4854,11156,42541,8919,1997,5000,8919,3540], tidx := [[4,5,2,3,5,417,6,97,2,7,2],[107,320,102,3,107,101,15,103,109,102,109],[13,141,10,12,13,9,15,11,11,11,11],[13,141,10,12,13,9,15,11,11,11,11],[107,320,102,3,107,101,15,103,109,102,109],[21,323,18,20,482,428,23,24,19,25,24],[21,323,18,20,482,428,23,24,19,25,24],[21,323,18,20,482,428,23,24,19,25,24],[49,323,47,20,483,426,33,24,48,25,24],[107,320,102,3,107,101,15,103,109,102,109],[4,5,2,3,5,417,6,97,2,7,2],[107,320,102,3,107,101,15,103,109,102,109],[155,335,153,54,155,418,57,122,153,124,124],[237,342,238,64,492,490,272,241,242,243,273],[190,333,74,12,38,9,15,11,11,39,11],[49,323,18,30,482,428,23,24,19,25,196],[119,335,287,288,286,432,15,290,291,292,292],[119,335,287,288,286,432,15,290,291,292,292],[21,323,18,30,482,426,23,196,19,25,24],[65,485,166,64,486,449,67,283,69,95,71],[284,493,153,54,155,418,57,364,153,59,59],[284,493,153,54,155,418,57,364,153,59,59],[21,323,18,30,482,428,23,196,160,25,196],[49,323,47,20,483,426,23,24,48,41,24],[277,353,220,64,494,495,294,295,224,243,296],[281,4,255,3,281,431,258,97,255,177,255],[496,497,47,20,498,454,33,42,29,41,42],[277,353,220,64,488,490,278,279,224,243,296],[281,4,255,3,281,431,258,97,255,177,255],[284,493,153,54,155,419,57,122,153,59,59]], rOpt := some [[12],[2,32],[-8,1,18],[1,-5,-27,32],[0,5,4,2,28],[0,2,11,-5,6,18],[-17,-1,22,27,23,38,40],[5,0,-6,-7,-6,-11,-10,9],[0,0,3,-2,1,2,1,0,8],[0,0,0,0,0,0,0,0,0,7],[5,0,-6,-6,-5,-8,-8,0,0,0,8]] }

private def leaf12_34 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[40,40,40,0,40,40,0,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,48,24,24,24,0,0,48,24,48,24],[48,48,36,36,24,12,12,12,48,24,36,24],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [35749,11683,150944,150944,11683,26227,26227,26227,178330,11683,35749,11683,39209,50084,13300,36201,2981,334,2981,143020,44746,9040,18356,11191], tidx := [[4,2,3,5,5,6,97,2,7,2],[107,102,3,107,320,15,103,109,102,109],[13,10,12,13,141,15,11,11,11,11],[13,10,12,13,141,15,11,11,11,11],[107,102,3,107,320,15,103,109,102,109],[21,18,20,482,323,23,24,19,25,24],[21,18,20,482,323,23,24,19,25,24],[21,18,20,482,323,23,24,19,25,24],[49,47,20,483,323,33,24,48,25,24],[107,102,3,107,320,15,103,109,102,109],[4,2,3,5,5,6,97,2,7,2],[107,102,3,107,320,15,103,109,102,109],[155,153,54,155,335,57,122,153,124,124],[237,238,64,492,342,272,241,242,243,273],[75,74,12,190,477,15,11,11,39,11],[49,18,217,482,323,499,218,216,25,218],[40,28,30,484,332,33,35,160,41,35],[286,287,288,286,500,15,290,291,143,292],[40,28,30,484,332,33,35,160,41,35],[65,90,64,486,485,67,283,69,95,71],[277,220,64,494,353,294,295,224,243,296],[192,44,3,489,328,6,110,2,194,2],[297,287,288,297,500,278,501,291,292,292],[297,287,288,297,500,278,290,291,292,292]], rOpt := some [[18],[-11,13],[1,-18,39],[2,7,1,28],[-2,3,-3,4,31],[-19,32,19,27,-10,57],[3,-7,-4,-7,2,-13,8],[0,6,-6,2,0,4,0,8],[0,-1,0,-1,0,-1,0,0,7],[4,-7,-4,-6,2,-12,0,1,0,8]] }

private def leaf12_35 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[40,40,40,0,40,40,0,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,48,24,24,24,0,0,48,24,48,24],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [35364,8686,155787,155787,8686,16450,16450,16450,143763,8686,35364,8686,5569,40020,22902,688,17172,134711,11156,46757,38580,39650,9692,31873,39650], tidx := [[4,2,3,5,6,97,2,7,2],[107,102,3,107,15,103,109,102,109],[13,10,12,13,15,11,11,11,11],[13,10,12,13,15,11,11,11,11],[107,102,3,107,15,103,109,102,109],[21,18,20,482,23,24,19,25,24],[21,18,20,482,23,24,19,25,24],[21,18,20,482,23,24,19,25,24],[49,47,20,483,33,24,48,25,24],[107,102,3,107,15,103,109,102,109],[4,2,3,5,6,97,2,7,2],[107,102,3,107,15,103,109,102,109],[286,287,288,286,278,290,287,402,402],[155,153,54,155,57,122,153,124,124],[237,238,64,492,272,241,242,243,273],[40,28,30,484,23,35,160,34,35],[75,102,12,38,15,11,11,39,11],[65,90,64,486,67,283,69,95,71],[286,287,288,286,278,501,291,292,292],[277,220,64,494,294,295,224,243,296],[237,275,64,491,272,241,224,263,273],[49,47,20,482,23,24,48,25,24],[192,44,3,489,6,329,2,194,2],[49,18,217,482,499,24,216,25,218],[49,47,20,482,23,24,48,25,24]], rOpt := some [[19],[-11,13],[4,-9,39],[5,5,-5,28],[-19,41,9,18,56],[3,-10,-5,-5,-14,9],[-1,4,-6,1,3,0,8],[1,-1,0,-1,-2,0,0,7],[2,-8,-4,-4,-12,0,0,0,8]] }

private def leaf12_36 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[40,40,40,0,40,40,0,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,48,24,24,24,0,0,48,24,48,24],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [100392,371,114006,114006,29118,11864,22325,11864,29118,11864,120357,13322,29118,11864,107196,371,371,13322,11864,100392,371,371,194735], tidx := [[4,2,3,5,6,2,7,2],[75,102,3,75,15,151,102,151],[13,10,12,13,15,11,11,11],[13,10,12,13,15,11,11,11],[21,18,20,482,23,19,25,24],[31,28,30,498,33,29,34,35],[38,37,12,38,15,11,39,11],[31,28,30,498,33,29,34,35],[21,18,20,482,23,19,25,24],[31,28,30,498,33,29,34,35],[40,28,20,498,33,29,41,42],[45,44,3,489,6,2,46,2],[21,18,20,482,23,19,25,24],[31,28,30,498,33,29,34,35],[49,47,20,483,33,48,25,24],[75,102,3,75,15,151,102,151],[75,102,3,75,15,151,102,151],[45,44,3,489,6,2,46,2],[31,28,30,498,33,29,34,35],[4,2,3,5,6,2,7,2],[75,102,3,75,15,151,102,151],[75,102,3,75,15,151,102,151],[65,62,64,486,67,69,70,71]], rOpt := some [[8],[0,10],[0,-29,50],[0,-1,5,30],[0,-18,13,7,59],[0,4,-8,-2,0,12],[0,3,-5,0,-2,-1,9],[0,2,1,-1,-15,-2,0,11]] }

private def leaf12_37 : LeafData :=
  { verts := [[60,30,30,30,30,0,30,30,30,30,30,30],[48,48,24,48,24,0,24,24,48,24,24,24],[60,30,30,30,30,0,30,0,60,30,30,30],[40,40,0,40,40,0,40,0,40,40,40,40],[50,50,50,50,20,0,0,30,20,50,20,20],[48,48,48,24,24,24,0,24,24,24,48,24],[60,60,60,60,0,0,0,0,60,0,60,0],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [2710,38197,48752,48752,8165,17683,17682,17683,8165,17683,31633,8165,17683,31633,17683,38197,48752,2242,2242,2242,2242,2242,48752,2242,25286,133083,10616,13473,76517,8510,70906,122749,6500,76275,23233], tidx := [[0,5,298,2,433,45,6,6,329,2,46,2],[0,5,298,2,433,4,6,6,97,2,7,2],[8,141,8,134,434,140,139,15,143,143,143,143],[8,141,8,134,434,140,139,15,143,143,143,143],[16,22,306,19,471,21,502,23,24,19,25,24],[26,32,299,29,472,31,502,33,35,29,34,35],[8,14,8,148,470,38,12,15,11,11,39,11],[26,32,299,29,472,31,502,33,35,29,34,35],[16,22,306,19,471,21,502,23,24,19,25,24],[26,32,299,29,472,31,502,33,35,29,34,35],[0,5,298,2,433,45,6,6,110,2,46,2],[16,22,306,19,471,21,502,23,24,19,25,24],[26,32,299,29,472,31,502,33,35,29,34,35],[0,5,298,2,433,45,6,6,110,2,46,2],[26,32,299,29,472,31,502,33,35,29,34,35],[0,5,298,2,433,4,6,6,97,2,7,2],[8,141,8,134,434,140,139,15,143,143,143,143],[50,56,300,135,440,112,503,57,113,52,114,114],[50,56,300,135,440,112,503,57,113,52,114,114],[50,56,300,135,440,112,503,57,113,52,114,114],[50,56,300,135,440,112,503,57,113,52,114,114],[50,56,300,135,440,112,503,57,113,52,114,114],[8,141,8,134,434,140,139,15,143,143,143,143],[50,56,300,135,440,112,503,57,113,52,114,114],[115,120,115,154,436,155,503,57,122,153,124,124],[50,56,300,135,437,55,503,57,125,52,59,59],[504,239,343,221,475,237,505,272,241,242,243,273],[504,276,354,221,506,274,507,278,279,224,508,280],[50,509,361,359,440,112,503,57,113,358,114,114],[100,229,100,103,510,427,258,15,103,366,102,106],[115,385,115,136,436,119,503,121,386,117,387,387],[8,141,8,134,470,13,12,15,11,11,11,143],[115,511,115,135,436,119,503,121,386,117,114,114],[89,129,301,512,513,447,505,67,283,339,95,71],[0,282,298,2,435,4,6,258,97,2,7,255]], rOpt := some [[38],[1,9],[10,1,40],[1,0,0,8],[-1,0,-6,0,9],[-7,-2,-12,-1,-1,26],[-15,-2,3,-9,-5,3,56],[-2,-1,45,-4,-4,8,26,26],[1,0,-2,1,0,-1,-3,-1,8],[0,0,0,0,0,0,0,0,0,8],[0,0,0,0,0,0,0,0,0,0,8],[-1,0,-8,1,0,-1,-3,-2,0,0,0,8]] }

private def leaf12_38 : LeafData :=
  { verts := [[60,30,30,30,30,0,30,30,30,30,30,30],[48,48,24,48,24,0,24,24,48,24,24,24],[60,30,30,30,30,0,30,0,60,30,30,30],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,48,24,24,24,0,24,24,24,48,24],[60,60,60,60,0,0,0,0,60,0,60,0],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[50,50,50,50,20,0,0,30,20,50,20,20],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [63192,136445,10683,1688,34012,34012,15601,50768,10683,58648,58648,58648,10683,63192,1688,34012,11,10683,45769,4051,45769,4051,24580,45769,3,3,45769,45769,34012,45769,53966], tidx := [[0,5,298,2,3,4,6,6,97,433,7,2],[100,105,100,103,3,104,139,15,103,478,102,106],[100,108,100,103,3,107,6,15,103,469,102,109],[100,105,100,103,3,403,139,15,103,478,106,106],[8,141,8,134,139,140,139,15,143,434,143,143],[8,141,8,134,139,140,139,15,143,434,143,143],[8,14,8,133,12,13,12,15,11,470,11,11],[8,14,8,134,12,13,12,15,11,470,11,11],[100,108,100,103,3,107,6,15,103,469,102,109],[16,22,306,19,20,21,502,23,24,471,25,24],[16,22,306,19,20,21,502,23,24,471,25,24],[16,22,306,19,20,21,502,23,24,471,25,24],[100,108,100,103,3,107,6,15,103,469,102,109],[0,5,298,2,3,4,6,6,97,433,7,2],[100,105,100,103,3,403,139,15,103,478,106,106],[8,141,8,134,139,140,139,15,143,434,143,143],[100,108,100,103,3,107,6,15,103,469,74,109],[100,108,100,103,3,107,6,15,103,469,102,109],[50,56,300,135,111,112,503,57,113,440,114,114],[514,515,514,516,139,140,139,15,517,434,143,143],[50,56,300,135,111,112,503,57,113,440,114,114],[514,515,514,516,139,140,139,15,517,434,143,143],[314,257,314,256,3,281,258,258,317,435,177,255],[50,56,300,135,111,112,503,57,113,440,114,114],[100,105,100,103,3,104,139,15,103,478,194,106],[314,257,314,256,3,281,258,258,317,435,7,255],[50,56,300,135,111,112,503,57,113,440,114,114],[50,56,300,135,111,112,503,57,113,440,114,114],[8,141,8,134,139,140,139,15,143,434,143,143],[50,56,300,135,111,112,503,57,113,440,114,114],[518,519,520,521,64,128,505,67,283,513,131,132]], rOpt := some [[25],[1,13],[16,1,30],[3,0,1,14],[-12,0,-18,-14,41],[-9,0,-7,0,-1,16],[-31,0,8,-13,12,2,50],[-8,0,31,0,-14,0,29,42],[2,0,-3,1,0,0,-4,-3,13],[-4,0,-7,-3,7,1,0,-3,0,16],[0,0,0,0,0,0,0,0,0,0,12],[2,0,3,3,-8,0,0,0,0,-1,0,14]] }

private def leaf12_39 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,24,48,24,0,24,24,48,24,24,24],[60,30,30,30,30,0,30,0,60,30,30,30],[40,40,0,40,40,0,40,0,40,40,40,40],[50,50,50,50,20,0,0,30,20,50,20,20],[48,48,36,36,24,12,12,12,48,24,36,24],[60,60,60,60,0,0,0,0,60,0,60,0],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [67077,9144,50465,50465,76052,3784,16642,47535,16642,3784,16642,7301,3784,16642,7301,16642,67077,50465,50465,24010,176878,532,2146,532,3559,3559,21989,7364,7364,7364,37101,82151,57496,1520,37101], tidx := [[4,5,298,2,433,5,6,6,97,2,7,2],[104,105,100,103,478,319,139,15,103,106,102,106],[140,141,8,134,434,13,139,15,143,143,143,143],[140,141,8,134,434,13,139,15,143,143,143,143],[13,14,8,134,470,141,12,15,11,11,11,11],[21,22,306,19,471,323,502,23,24,19,25,24],[31,32,299,29,472,332,502,33,35,29,34,35],[38,14,8,148,470,333,12,15,11,11,39,11],[31,32,299,29,472,332,502,33,35,29,34,35],[21,22,306,19,471,323,502,23,24,19,25,24],[31,32,299,29,472,332,502,33,35,29,34,35],[45,5,298,2,433,328,6,6,110,2,46,2],[21,22,306,19,471,323,502,23,24,19,25,24],[31,32,299,29,472,332,502,33,35,29,34,35],[45,5,298,2,433,328,6,6,110,2,46,2],[31,32,299,29,472,332,502,33,35,29,34,35],[4,5,298,2,433,5,6,6,97,2,7,2],[140,141,8,134,434,13,139,15,143,143,143,143],[140,141,8,134,434,13,139,15,143,143,143,143],[155,120,115,154,436,335,503,57,122,153,124,124],[55,56,300,135,437,325,503,57,125,52,59,59],[396,32,299,162,472,332,502,15,11,29,252,11],[422,32,299,160,472,348,502,23,196,29,195,196],[396,32,299,162,472,332,502,15,11,29,252,11],[119,385,115,135,436,335,503,121,386,117,114,114],[119,385,115,135,436,335,503,121,386,117,114,114],[274,276,354,221,506,356,507,294,295,224,243,296],[447,129,301,167,513,371,505,67,283,69,95,71],[447,129,301,167,513,371,505,67,283,69,95,71],[447,129,301,167,513,371,505,67,283,69,95,71],[447,129,301,512,513,485,507,67,283,339,95,132],[119,385,115,136,436,335,503,121,386,117,387,387],[112,509,361,359,440,360,503,57,113,358,114,114],[237,129,354,512,475,485,507,67,283,224,263,132],[447,129,301,512,513,485,507,67,283,339,95,132]], rOpt := some [[34],[-2,12],[-13,9,37],[-3,-1,1,12],[3,-2,-7,0,9],[2,1,6,-3,0,17],[22,5,1,-41,1,9,42],[1,9,47,-10,-2,11,9,33],[0,-2,-6,2,0,-1,-1,-2,9],[0,0,0,0,0,0,0,0,0,8],[1,-2,-6,1,0,-1,0,-1,1,0,9],[0,-1,-6,1,0,-1,0,-3,0,0,-1,9]] }

private def leaf12_40 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,24,48,24,0,24,24,48,24,24,24],[60,30,30,30,30,0,30,0,60,30,30,30],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,36,36,24,12,12,12,48,24,36,24],[60,60,60,60,0,0,0,0,60,0,60,0],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[50,50,50,50,20,0,0,30,20,50,20,20],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [56036,126000,13007,2545,51191,51191,1842,2030,13007,64285,64285,64285,13007,56036,2545,51191,13007,43195,1204,43195,1204,29647,43195,11957,43195,43195,51191,43195,45877,2834], tidx := [[4,5,298,2,3,5,6,6,97,433,7,2],[104,105,100,103,3,319,139,15,103,478,102,106],[107,108,100,103,3,320,6,15,103,469,102,109],[403,105,100,103,3,404,139,15,103,478,106,106],[140,141,8,134,139,13,139,15,143,434,143,143],[140,141,8,134,139,13,139,15,143,434,143,143],[13,14,8,133,12,141,12,15,11,470,11,11],[13,14,8,134,12,141,12,15,11,470,11,11],[107,108,100,103,3,320,6,15,103,469,102,109],[21,22,306,19,20,323,502,23,24,471,25,24],[21,22,306,19,20,323,502,23,24,471,25,24],[21,22,306,19,20,323,502,23,24,471,25,24],[107,108,100,103,3,320,6,15,103,469,102,109],[4,5,298,2,3,5,6,6,97,433,7,2],[403,105,100,103,3,404,139,15,103,478,106,106],[140,141,8,134,139,13,139,15,143,434,143,143],[107,108,100,103,3,320,6,15,103,469,102,109],[112,56,300,135,111,325,503,57,113,440,114,114],[140,515,514,516,139,522,139,15,517,434,143,143],[112,56,300,135,111,325,503,57,113,440,114,114],[140,515,514,516,139,522,139,15,517,434,143,143],[281,257,314,256,3,315,258,258,317,435,177,255],[112,56,300,135,111,325,503,57,113,440,114,114],[281,257,314,256,3,315,258,258,317,435,7,255],[112,56,300,135,111,325,503,57,113,440,114,114],[112,56,300,135,111,325,503,57,113,440,114,114],[140,141,8,134,139,13,139,15,143,434,143,143],[112,56,300,135,111,325,503,57,113,440,114,114],[128,519,520,521,64,523,505,67,283,513,131,132],[65,66,311,310,64,411,507,67,312,473,70,71]], rOpt := some [[19],[0,14],[-19,3,31],[-1,1,2,13],[13,0,-18,-8,41],[3,2,2,0,1,21],[8,-2,-10,-4,12,4,58],[-13,0,19,3,-9,2,37,42],[1,0,-1,0,0,0,-4,-2,12],[6,0,-6,-2,8,0,0,-3,0,16],[0,0,0,0,0,0,0,0,0,0,12],[-2,1,4,2,-7,0,0,-1,0,0,0,14]] }

private def leaf12_41 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,24,48,24,0,24,24,48,24,24,24],[48,48,36,36,24,12,12,12,48,24,36,24],[40,40,0,40,40,0,40,0,40,40,40,40],[50,50,50,50,20,0,0,30,20,50,20,20],[60,60,60,60,0,0,0,0,60,0,60,0],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [1,30060,83904,83904,15800,15800,15800,29079,15800,29079,15800,30060,83904,8348,11627,11627,8348,11627,11627,8348,11627,8348,8348,83904,8348,23889,200102,25278,1371,19592,1738,10258,18303,5099,24475,3785,18303,55270], tidx := [[45,5,328,2,433,6,6,329,2,46,2],[4,5,5,2,433,6,6,97,2,7,2],[140,141,13,134,434,139,15,143,143,143,143],[140,141,13,134,434,139,15,143,143,143,143],[31,32,332,29,472,502,33,35,29,34,35],[31,32,332,29,472,502,33,35,29,34,35],[31,32,332,29,472,502,33,35,29,34,35],[45,5,328,2,433,6,6,110,2,46,2],[31,32,332,29,472,502,33,35,29,34,35],[45,5,328,2,433,6,6,110,2,46,2],[31,32,332,29,472,502,33,35,29,34,35],[4,5,5,2,433,6,6,97,2,7,2],[140,141,13,134,434,139,15,143,143,143,143],[112,56,325,135,440,503,57,113,52,114,114],[119,120,335,136,436,503,121,122,117,124,124],[119,120,335,136,436,503,121,122,117,124,124],[112,56,325,135,440,503,57,113,52,114,114],[119,120,335,136,436,503,121,122,117,124,124],[119,120,335,136,436,503,121,122,117,124,124],[112,56,325,135,440,503,57,113,52,114,114],[119,120,335,136,436,503,121,122,117,124,124],[112,56,325,135,440,503,57,113,52,114,114],[112,56,325,135,440,503,57,113,52,114,114],[140,141,13,134,434,139,15,143,143,143,143],[112,56,325,135,440,503,57,113,52,114,114],[155,120,335,154,436,503,57,122,153,124,124],[55,56,325,135,437,503,57,125,52,59,59],[128,129,338,137,513,505,67,130,339,131,132],[31,32,357,29,472,502,23,196,29,34,196],[447,129,485,512,513,505,67,283,224,95,132],[104,229,365,103,510,139,15,103,366,143,143],[112,509,335,135,436,503,57,125,117,114,114],[274,276,356,221,506,507,294,295,224,243,296],[447,129,485,512,513,505,67,283,339,131,96],[427,229,365,103,510,258,15,103,366,102,106],[21,524,323,19,525,502,23,196,19,195,196],[274,276,356,221,506,507,294,295,224,243,296],[447,129,485,512,513,505,67,283,69,95,71]], rOpt := some [[30],[-1,12],[2,-1,14],[0,0,0,10],[0,-3,-3,0,13],[4,-7,9,-3,-11,50],[12,-2,29,10,-24,20,52],[-1,0,-3,-1,2,-2,-5,9],[0,0,0,0,0,-2,-1,0,9],[-1,0,-2,-1,2,-1,-4,0,0,8],[-1,0,-3,-1,2,-2,-5,0,0,0,9]] }

private def leaf12_42 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,24,48,24,0,24,24,48,24,24,24],[48,48,36,36,24,12,12,12,48,24,36,24],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[60,60,60,60,0,0,0,0,60,0,60,0],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[50,50,50,50,20,0,0,30,20,50,20,20],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [50582,140415,10298,48951,48951,10298,55639,7385,55639,55639,10298,50582,48951,10298,47129,3492,47129,3492,47129,35843,47129,47129,48951,47129,70099], tidx := [[4,5,5,2,3,6,6,97,433,7,2],[104,105,319,103,3,139,15,103,478,102,106],[107,108,320,103,3,6,15,103,469,102,109],[140,141,13,134,139,139,15,143,434,143,143],[140,141,13,134,139,139,15,143,434,143,143],[107,108,320,103,3,6,15,103,469,102,109],[21,22,323,19,20,502,23,24,471,25,24],[38,14,333,148,12,12,15,11,470,39,11],[21,22,323,19,20,502,23,24,471,25,24],[21,22,323,19,20,502,23,24,471,25,24],[107,108,320,103,3,6,15,103,469,102,109],[4,5,5,2,3,6,6,97,433,7,2],[140,141,13,134,139,139,15,143,434,143,143],[107,108,320,103,3,6,15,103,469,102,109],[112,56,325,135,111,503,57,113,440,114,114],[140,515,522,516,139,139,15,517,434,143,143],[112,56,325,135,111,503,57,113,440,114,114],[140,515,522,516,139,139,15,517,434,143,143],[112,56,325,135,111,503,57,113,440,114,114],[281,257,315,256,3,258,258,317,435,7,255],[112,56,325,135,111,503,57,113,440,114,114],[112,56,325,135,111,503,57,113,440,114,114],[140,141,13,134,139,139,15,143,434,143,143],[112,56,325,135,111,503,57,113,440,114,114],[128,519,523,521,64,505,67,283,513,131,132]], rOpt := some [[20],[0,12],[3,0,16],[1,0,0,13],[-3,0,-3,-5,48],[-16,0,-8,-5,1,59],[-10,0,-6,1,-28,42,42],[1,0,0,0,1,-2,-1,12],[1,0,0,-1,9,-3,-4,0,16],[0,0,0,0,1,-2,-2,0,0,13],[1,0,1,1,-8,0,0,0,0,0,14]] }

private def leaf12_43 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,36,36,24,12,12,12,48,24,36,24],[60,30,30,30,30,0,30,0,60,30,30,30],[40,40,0,40,40,0,40,0,40,40,40,40],[50,50,50,50,20,0,0,30,20,50,20,20],[48,48,48,24,24,24,0,0,48,24,48,24],[60,60,60,60,0,0,0,0,60,0,60,0],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [3384,96677,5834,78599,78599,3981,6476,5834,14113,13511,54119,13511,14113,13511,2688,14113,13511,2688,5834,13511,96677,78599,1605,5834,8001,1,8001,8001,8001,1,8001,35967,78599,76678,166101,13900], tidx := [[45,328,298,2,433,328,6,6,329,2,46,2],[4,5,298,2,433,5,6,6,97,2,7,2],[107,320,100,103,469,107,6,15,103,109,102,109],[140,13,8,134,434,140,139,15,143,143,143,143],[140,13,8,134,434,140,139,15,143,143,143,143],[13,141,8,133,470,13,12,15,11,11,11,11],[13,141,8,134,470,13,12,15,11,11,11,11],[107,320,100,103,469,107,6,15,103,109,102,109],[21,323,306,19,471,482,502,23,24,19,25,24],[31,332,299,29,472,498,502,33,35,29,34,35],[38,333,8,148,470,38,12,15,11,11,39,11],[31,332,299,29,472,498,502,33,35,29,34,35],[21,323,306,19,471,482,502,23,24,19,25,24],[31,332,299,29,472,498,502,33,35,29,34,35],[45,328,298,2,433,489,6,6,110,2,46,2],[21,323,306,19,471,482,502,23,24,19,25,24],[31,332,299,29,472,498,502,33,35,29,34,35],[45,328,298,2,433,489,6,6,110,2,46,2],[107,320,100,103,469,107,6,15,103,109,102,109],[31,332,299,29,472,498,502,33,35,29,34,35],[4,5,298,2,433,5,6,6,97,2,7,2],[140,13,8,134,434,140,139,15,143,143,143,143],[107,320,100,103,469,107,6,15,103,109,74,109],[107,320,100,103,469,107,6,15,103,109,102,109],[119,335,115,136,436,119,503,121,122,117,124,124],[140,522,514,516,434,140,139,15,517,143,143,143],[119,335,115,136,436,119,503,121,122,117,124,124],[119,335,115,136,436,119,503,121,122,117,124,124],[119,335,115,136,436,119,503,121,122,117,124,124],[140,522,514,516,434,140,139,15,517,143,143,143],[119,335,115,136,436,119,503,121,122,117,124,124],[281,315,314,256,435,281,258,258,317,255,7,255],[140,13,8,134,434,140,139,15,143,143,143,143],[155,335,115,154,436,155,503,57,122,153,124,124],[55,325,300,135,437,464,503,57,125,52,59,59],[237,342,343,221,475,492,505,272,241,242,243,273]], rOpt := some [[17],[0,9],[-34,2,27],[0,0,0,8],[4,0,-2,0,9],[8,1,-3,0,2,21],[14,9,-3,0,5,21,43],[3,9,2,0,5,22,39,28],[-3,-3,0,0,-2,-7,-13,-3,9],[1,0,0,0,0,0,-2,-1,0,10],[0,0,0,0,0,0,0,0,0,0,8],[0,-1,0,0,0,-3,-5,-3,0,0,0,8]] }

private def leaf12_44 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,36,36,24,12,12,12,48,24,36,24],[60,30,30,30,30,0,30,0,60,30,30,30],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,48,24,24,24,0,0,48,24,48,24],[60,60,60,60,0,0,0,0,60,0,60,0],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[50,50,50,50,20,0,0,30,20,50,20,20],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [10878,12290,24338,2805,65903,104921,23802,49169,49169,1036,1112,23802,72581,72581,15957,72581,614,15957,23802,10878,24338,49169,23802,28316,28316,28316,8399,28316,28316,49169,28316,46363,6003,17262], tidx := [[281,315,314,178,3,281,258,258,317,435,99,255],[45,328,298,2,3,328,6,6,329,433,46,2],[4,5,298,2,3,5,6,6,97,433,7,2],[526,527,314,316,3,526,258,258,317,435,7,255],[281,315,314,316,3,281,258,258,317,435,318,255],[104,319,100,103,3,104,139,15,103,478,102,106],[107,320,100,103,3,107,6,15,103,469,102,109],[140,13,8,134,139,140,139,15,143,434,143,143],[140,13,8,134,139,140,139,15,143,434,143,143],[13,141,8,133,12,13,12,15,11,470,11,11],[13,141,8,134,12,13,12,15,11,470,11,11],[107,320,100,103,3,107,6,15,103,469,102,109],[21,323,306,19,20,482,502,23,24,471,25,24],[21,323,306,19,20,482,502,23,24,471,25,24],[45,328,298,2,3,489,6,6,110,433,46,2],[21,323,306,19,20,482,502,23,24,471,25,24],[49,323,306,48,20,483,502,33,24,471,25,24],[45,328,298,2,3,489,6,6,110,433,46,2],[107,320,100,103,3,107,6,15,103,469,102,109],[281,315,314,178,3,281,258,258,317,435,99,255],[4,5,298,2,3,5,6,6,97,433,7,2],[140,13,8,134,139,140,139,15,143,434,143,143],[107,320,100,103,3,107,6,15,103,469,102,109],[112,325,300,135,111,464,503,57,113,440,114,114],[112,325,300,135,111,464,503,57,113,440,114,114],[112,325,300,135,111,464,503,57,113,440,114,114],[281,315,314,256,3,281,258,258,317,435,7,255],[112,325,300,135,111,464,503,57,113,440,114,114],[112,325,300,135,111,464,503,57,113,440,114,114],[140,13,8,134,139,140,139,15,143,434,143,143],[112,325,300,135,111,464,503,57,113,440,114,114],[55,325,300,135,54,464,503,57,125,437,59,59],[528,529,311,310,64,530,507,67,312,473,95,71],[65,411,311,310,64,486,507,67,312,473,70,71]], rOpt := none }

private def leaf12_45 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,36,36,24,12,12,12,48,24,36,24],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[48,48,48,24,24,24,0,0,48,24,48,24],[60,60,60,60,0,0,0,0,60,0,60,0],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [40764,6688,78324,78324,6688,6688,40764,78324,6688,78324,52951,122354,3764,14671,3764,20107,24171,24171,51265,33916,9408,2257,2536,19006,1554,97174,4292,1554,45634,561,4722,4722,4722,6783,15793,27439,6783,20925], tidx := [[4,5,2,3,5,6,6,97,2,7,2],[107,320,103,3,107,6,15,103,109,102,109],[140,13,134,139,140,139,15,143,143,143,143],[140,13,134,139,140,139,15,143,143,143,143],[107,320,103,3,107,6,15,103,109,102,109],[107,320,103,3,107,6,15,103,109,102,109],[4,5,2,3,5,6,6,97,2,7,2],[140,13,134,139,140,139,15,143,143,143,143],[107,320,103,3,107,6,15,103,109,102,109],[140,13,134,139,140,139,15,143,143,143,143],[155,335,154,54,155,503,57,122,153,124,124],[55,325,135,54,464,503,57,125,52,59,59],[21,348,160,30,484,502,23,196,160,195,196],[237,353,352,64,488,507,294,295,224,243,296],[21,348,160,30,484,502,23,196,160,195,196],[31,357,160,30,484,502,23,196,160,34,196],[31,357,160,30,484,502,23,35,160,34,35],[31,357,160,30,484,502,23,35,160,34,35],[21,323,19,30,482,502,23,196,19,195,196],[427,365,103,3,427,139,15,103,366,102,109],[45,328,2,3,531,6,6,110,2,194,2],[119,335,136,139,140,503,15,517,143,143,143],[31,332,29,163,38,502,15,11,11,39,11],[55,325,135,54,155,503,57,125,153,59,59],[155,335,136,54,119,503,57,122,153,59,59],[4,4,255,3,281,258,258,97,255,7,255],[155,335,359,54,119,503,57,122,153,59,59],[155,335,136,54,119,503,57,122,153,59,59],[112,360,359,111,532,503,57,113,358,114,114],[21,323,160,30,482,502,23,196,160,195,196],[140,13,450,139,140,139,15,143,143,143,143],[140,13,450,139,140,139,15,143,143,143,143],[140,13,450,139,140,139,15,143,143,143,143],[277,356,352,64,488,507,294,295,224,243,296],[45,5,2,3,5,6,6,110,2,7,2],[4,5,2,3,5,6,6,110,2,7,2],[277,356,352,64,488,507,294,295,224,243,296],[274,342,221,64,491,505,272,241,242,263,273]], rOpt := some [[15],[1,9],[1,1,11],[-14,-11,-16,26],[1,1,-7,-1,19],[-5,-6,-33,18,14,26],[-3,2,-21,0,20,24,35],[1,1,7,-4,-3,-5,-1,8],[2,1,2,-3,0,0,0,0,8],[0,1,9,-4,-5,-6,-1,0,0,8],[2,1,4,-3,-3,-3,-7,0,0,0,9]] }

private def leaf12_46 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,48,24,24,24,0,0,48,24,48,24],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[60,60,60,60,0,0,0,0,60,0,60,0],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [52089,4443,81888,81888,4443,4443,52089,81888,4443,4253,4253,81888,41250,225139,4495,8693,2100,2100,2100,2100,2165,28148,49960,54737,63534,63534,40510], tidx := [[4,5,2,3,6,6,97,2,7,2],[107,107,103,3,6,15,103,109,102,109],[140,140,134,139,139,15,143,143,143,143],[140,140,134,139,139,15,143,143,143,143],[107,107,103,3,6,15,103,109,102,109],[107,107,103,3,6,15,103,109,102,109],[4,5,2,3,6,6,97,2,7,2],[140,140,134,139,139,15,143,143,143,143],[107,107,103,3,6,15,103,109,102,109],[140,140,516,139,139,15,517,143,143,143],[140,140,516,139,139,15,517,143,143,143],[140,140,134,139,139,15,143,143,143,143],[155,155,154,54,503,57,122,153,124,124],[55,464,135,54,503,57,125,52,59,59],[237,492,221,64,505,272,241,242,243,273],[55,155,135,54,503,57,125,153,114,114],[21,484,19,30,502,23,196,160,195,196],[21,484,19,30,502,23,196,160,195,196],[21,484,19,30,502,23,196,160,195,196],[21,484,19,30,502,23,196,160,195,196],[21,533,160,30,502,23,196,160,195,196],[284,119,136,54,503,57,122,153,59,59],[274,491,352,64,507,294,295,242,243,296],[31,498,29,30,502,33,42,29,34,42],[281,281,316,3,258,258,97,255,177,255],[281,281,316,3,258,258,97,255,177,255],[107,107,182,3,258,15,103,366,102,366]], rOpt := some [[23],[0,11],[3,-5,20],[-6,12,-28,19],[-4,18,-26,11,29],[1,4,-6,9,24,44],[1,-4,6,-3,-7,-1,9],[1,-1,3,-1,0,0,0,8],[1,-4,4,-2,-5,0,0,0,9],[1,0,3,-4,-3,-8,0,0,0,10]] }

private def leaf12_47 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,48,24,24,24,0,0,48,24,48,24],[60,60,60,60,0,0,0,60,0,60,0,0],[60,60,60,60,0,0,0,0,60,0,60,0],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [9238,11064,61633,61633,61633,61633,11064,9851,9851,9851,95016,11064,9238,61633,11064,150788,61633,28398,171065,61853,7858,36553,12181,22700,82], tidx := [[4,5,3,6,6,97,2,7,2],[107,107,3,6,15,103,109,102,109],[140,140,139,139,15,143,143,143,143],[140,140,139,139,15,143,143,143,143],[13,13,12,12,15,11,11,11,11],[13,13,12,12,15,11,11,11,11],[107,107,3,6,15,103,109,102,109],[422,533,30,502,23,196,534,195,196],[422,533,30,502,23,196,534,195,196],[422,533,30,502,23,196,534,195,196],[49,483,20,502,33,24,48,25,24],[107,107,3,6,15,103,109,102,109],[4,5,3,6,6,97,2,7,2],[140,140,139,139,15,143,143,143,143],[107,107,3,6,15,103,109,102,109],[281,281,3,258,258,317,255,177,255],[140,140,139,139,15,143,143,143,143],[155,155,54,503,57,122,153,124,124],[55,464,54,503,57,125,52,59,59],[237,492,64,505,272,241,242,243,273],[21,482,30,502,23,24,160,25,196],[65,494,64,507,294,295,224,243,296],[40,484,30,502,33,35,160,41,42],[65,494,64,507,67,295,224,170,71],[55,119,54,503,57,122,117,59,59]], rOpt := some [[17],[2,12],[-3,-2,32],[-4,5,28,22],[-11,8,33,19,47],[2,-3,-16,-11,-4,11],[1,0,-6,-1,0,0,9],[0,-1,-8,-4,3,1,0,10],[3,-2,-7,-3,-13,0,0,-1,10]] }

private def leaf12_48 : LeafData :=
  { verts := [[48,48,48,24,24,24,0,24,24,24,48,24],[48,48,48,24,24,24,0,0,48,24,48,24],[60,60,60,60,0,0,0,60,0,60,0,0],[60,60,60,60,0,0,0,0,60,0,60,0],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [3485,3485,3485,5217,5217,74070,1634,14564,28828,28828,28828,28828,28828,14564,9945,21863,9945,9945,9945,4568,4568,4568,121892,3750,4568,1969,3750,14564,4568,3485,3485,74070,28828,14564,5365,4191,5713,5713,28828,28828,5817,28828,5365,11258,118137,15061,15061,15061,15061,115583], tidx := [[45,531,3,6,6,2,46,2],[45,531,3,6,6,2,46,2],[45,531,3,6,6,2,46,2],[45,328,3,6,6,2,46,2],[45,328,3,6,6,2,46,2],[4,5,3,6,6,2,7,2],[281,281,3,258,258,255,318,255],[107,107,3,6,15,109,102,109],[140,140,139,139,15,143,143,143],[140,140,139,139,15,143,143,143],[13,13,12,12,15,11,11,11],[13,13,12,12,15,11,11,11],[140,140,139,139,15,143,143,143],[107,107,3,6,15,109,102,109],[422,533,30,502,23,534,195,196],[345,484,30,502,23,160,424,535],[422,533,30,502,23,534,195,196],[422,533,30,502,23,534,195,196],[422,533,30,502,23,534,195,196],[31,498,30,502,33,29,34,35],[31,498,30,502,33,29,34,35],[31,498,30,502,33,29,34,35],[40,498,20,502,33,29,41,42],[45,489,3,6,6,2,46,2],[31,498,30,502,33,29,34,35],[49,483,20,502,33,48,25,24],[45,489,3,6,6,2,46,2],[107,107,3,6,15,109,102,109],[31,498,30,502,33,29,34,35],[45,531,3,6,6,2,46,2],[45,531,3,6,6,2,46,2],[4,5,3,6,6,2,7,2],[140,140,139,139,15,143,143,143],[107,107,3,6,15,109,102,109],[284,536,54,503,57,537,59,59],[284,155,54,503,57,153,538,538],[539,536,54,503,57,537,59,59],[539,536,54,503,57,537,59,59],[140,140,139,139,15,143,143,143],[140,140,139,139,15,143,143,143],[281,281,3,258,258,255,177,255],[140,140,139,139,15,143,143,143],[284,536,54,503,57,537,59,59],[155,155,54,503,57,153,124,124],[55,464,54,503,57,52,59,59],[128,540,64,505,67,339,131,132],[128,540,64,505,67,339,131,132],[128,540,64,505,67,339,131,132],[128,540,64,505,67,339,131,132],[65,486,64,507,67,69,70,71]], rOpt := none }

private def leaf12_49 : LeafData :=
  { verts := [[60,30,30,30,30,0,30,30,30,30,30,30],[48,48,24,48,24,0,24,24,48,24,24,24],[60,30,30,30,30,0,30,0,60,30,30,30],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[60,60,60,60,0,0,0,0,60,0,60,0],[60,30,30,60,0,0,30,30,30,30,30,30],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,20,0,0,20,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [68766,146473,7932,40027,40027,7020,8587,7932,61089,30253,61089,61089,7932,68766,40027,7932,42497,8146,42497,8146,42497,30477,42497,42497,40027,42497,41855], tidx := [[0,5,298,2,3,6,0,6,97,2,7,2],[100,105,100,103,3,139,100,15,103,106,102,106],[100,108,100,103,3,6,100,15,103,109,102,109],[8,141,8,134,139,139,8,15,143,143,143,143],[8,141,8,134,139,139,8,15,143,143,143,143],[8,14,8,133,12,12,541,15,11,11,11,11],[8,14,8,134,12,12,541,15,11,11,11,11],[100,108,100,103,3,6,100,15,103,109,102,109],[16,22,306,19,20,502,542,23,24,24,25,24],[8,14,8,148,12,12,541,15,11,11,39,11],[16,22,306,19,20,502,542,23,24,24,25,24],[16,22,306,19,20,502,542,23,24,24,25,24],[100,108,100,103,3,6,100,15,103,109,102,109],[0,5,298,2,3,6,0,6,97,2,7,2],[8,141,8,134,139,139,8,15,143,143,143,143],[100,108,100,103,3,6,100,15,103,109,102,109],[50,56,300,135,111,503,50,57,113,114,114,114],[514,515,514,516,139,139,514,15,517,143,143,143],[50,56,300,135,111,503,50,57,113,114,114,114],[514,515,514,516,139,139,514,15,517,143,143,143],[50,56,300,135,111,503,50,57,113,114,114,114],[314,257,314,256,3,258,314,258,317,255,7,255],[50,56,300,135,111,503,50,57,113,114,114,114],[50,56,300,135,111,503,50,57,113,114,114,114],[8,141,8,134,139,139,8,15,143,143,143,143],[50,56,300,135,111,503,50,57,113,114,114,114],[518,519,520,521,64,505,543,67,283,94,131,132]], rOpt := some [[20],[0,12],[5,0,36],[1,0,0,12],[-8,0,-17,-4,45],[-42,0,-2,0,6,44],[6,0,9,0,-2,-1,34],[-27,0,22,0,-10,29,4,39],[4,0,-2,0,0,-4,0,-3,13],[1,0,4,1,-8,1,0,0,0,14],[4,0,-1,0,1,-3,0,-3,-1,1,15],[1,0,4,1,-8,1,0,0,0,1,1,14]] }

private def leaf12_50 : LeafData :=
  { verts := [[60,30,30,30,30,0,30,30,30,30,30,30],[48,48,24,48,24,0,24,24,48,24,24,24],[60,30,30,30,30,0,30,0,60,30,30,30],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[60,60,60,60,0,0,0,0,60,0,60,0],[60,30,30,60,0,0,30,30,30,30,30,30],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[40,40,40,40,0,40,0,40,0,40,40,40],[40,40,40,40,20,0,0,20,40,40,40,40]], wts := [72544,146653,9987,46636,46636,3560,4709,9987,38131,19182,38131,38131,38131,9987,38131,72544,46636,9987,4528,42004,42004,4528,42004,42004,4528,42004,31764,4528,4528,46636,4528,11206,32078], tidx := [[0,5,298,2,3,6,0,6,97,2,7,2],[100,105,100,103,3,139,100,15,103,106,102,106],[100,108,100,103,3,6,100,15,103,109,102,109],[8,141,8,134,139,139,8,15,143,143,143,143],[8,141,8,134,139,139,8,15,143,143,143,143],[8,14,8,133,12,12,541,15,11,11,11,11],[8,14,8,134,12,12,541,15,11,11,11,11],[100,108,100,103,3,6,100,15,103,109,102,109],[26,32,299,29,30,502,544,33,35,29,34,29],[8,14,8,148,12,12,541,15,11,11,39,11],[26,32,299,29,30,502,544,33,35,29,34,29],[26,32,299,29,30,502,544,33,35,29,34,29],[26,32,299,29,30,502,544,33,35,29,34,29],[100,108,100,103,3,6,100,15,103,109,102,109],[26,32,299,29,30,502,544,33,35,29,34,29],[0,5,298,2,3,6,0,6,97,2,7,2],[8,141,8,134,139,139,8,15,143,143,143,143],[100,108,100,103,3,6,100,15,103,109,102,109],[50,56,300,135,111,503,50,57,113,52,114,114],[115,120,115,136,54,503,545,121,122,117,124,117],[115,120,115,136,54,503,545,121,122,117,124,117],[50,56,300,135,111,503,50,57,113,52,114,114],[115,120,115,136,54,503,545,121,122,117,124,117],[115,120,115,136,54,503,545,121,122,117,124,117],[50,56,300,135,111,503,50,57,113,52,114,114],[115,120,115,136,54,503,545,121,122,117,124,117],[314,257,314,256,3,258,314,258,317,255,7,255],[50,56,300,135,111,503,50,57,113,52,114,114],[50,56,300,135,111,503,50,57,113,52,114,114],[8,141,8,134,139,139,8,15,143,143,143,143],[50,56,300,135,111,503,50,57,113,52,114,114],[89,129,301,137,64,505,546,67,130,339,131,94],[504,239,343,221,64,505,547,272,241,242,243,344]], rOpt := some [[26],[0,13],[15,0,39],[1,0,0,13],[-31,0,-10,-5,42],[-40,0,-2,-1,-6,42],[10,0,5,0,-2,-2,33],[-16,0,10,1,-21,28,1,36],[6,0,-2,0,4,-7,0,-6,14],[5,0,1,1,-6,0,0,0,0,14],[3,0,-1,0,2,-4,0,-2,0,0,13],[4,0,1,0,-4,0,0,-1,0,0,0,14]] }

private def leaf12_51 : LeafData :=
  { verts := [[60,30,30,30,30,0,30,30,30,30,30,30],[48,48,24,48,24,0,24,24,48,24,24,24],[60,30,30,30,30,0,30,0,60,30,30,30],[40,40,0,40,40,0,40,0,40,40,40,40],[60,60,60,60,0,0,0,60,0,60,0,0],[60,60,60,60,0,0,0,0,60,0,60,0],[60,60,0,0,60,0,0,0,60,0,60,60],[40,40,40,40,0,0,40,40,40,40,0,40],[40,40,40,40,40,0,0,0,40,40,40,40],[60,30,30,60,0,0,30,30,30,30,30,30],[40,40,40,40,0,0,0,40,40,40,40,40]], wts := [20972,6021,6021,47129,47129,47129,84176,84176,20972,6021,47129,16987,29914,29914,16987,29914,29914,16987,29914,6021,16987,16987,47129,16987,24679,97976,28883,15343,75672,8832,75672], tidx := [[0,5,298,2,3,6,6,97,2,0,2],[100,105,100,103,3,139,15,103,106,100,106],[100,105,100,103,3,139,15,103,106,100,106],[8,141,8,134,139,139,15,143,143,8,143],[8,141,8,134,139,139,15,143,143,8,143],[8,141,8,134,139,139,15,143,143,8,143],[0,5,298,2,3,6,6,110,2,0,2],[0,5,298,2,3,6,6,110,2,0,2],[0,5,298,2,3,6,6,97,2,0,2],[100,105,100,103,3,139,15,103,106,100,106],[8,141,8,134,139,139,15,143,143,8,143],[50,56,300,135,111,503,57,113,52,50,114],[115,120,115,136,54,503,121,122,117,545,124],[115,120,115,136,54,503,121,122,117,545,124],[50,56,300,135,111,503,57,113,52,50,114],[115,120,115,136,54,503,121,122,117,545,124],[115,120,115,136,54,503,121,122,117,545,124],[50,56,300,135,111,503,57,113,52,50,114],[115,120,115,136,54,503,121,122,117,545,124],[100,105,100,103,3,139,15,103,106,100,106],[50,56,300,135,111,503,57,113,52,50,114],[50,56,300,135,111,503,57,113,52,50,114],[8,141,8,134,139,139,15,143,143,8,143],[50,56,300,135,111,503,57,113,52,50,114],[115,120,115,154,54,503,57,122,153,545,124],[50,56,300,135,54,503,57,125,52,50,59],[89,129,301,137,64,505,67,130,339,546,132],[115,511,115,359,111,503,121,386,117,361,387],[89,129,301,167,64,548,67,283,69,546,96],[16,524,349,160,30,502,23,196,160,549,196],[89,129,301,167,64,548,67,283,69,546,96]], rOpt := some [[48],[4,13],[12,9,39],[6,4,7,12],[-23,-17,-37,-19,28],[-22,-14,7,-18,-5,42],[-3,-27,34,9,-21,17,35],[2,1,-8,2,4,-9,0,9],[3,2,0,2,0,-4,0,0,8],[7,5,-3,4,5,-15,-2,0,0,11],[2,5,3,0,-2,2,-4,-1,0,0,9]] }

private def leavesBT12 : NatBT LeafData :=
  NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (leaf12_0)) (NatBT.leaf (leaf12_32))) (NatBT.node (NatBT.leaf (leaf12_16)) (NatBT.leaf (leaf12_48)))) (NatBT.node (NatBT.node (NatBT.leaf (leaf12_8)) (NatBT.leaf (leaf12_40))) (NatBT.leaf (leaf12_24)))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (leaf12_4)) (NatBT.leaf (leaf12_36))) (NatBT.leaf (leaf12_20))) (NatBT.node (NatBT.node (NatBT.leaf (leaf12_12)) (NatBT.leaf (leaf12_44))) (NatBT.leaf (leaf12_28))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (leaf12_2)) (NatBT.leaf (leaf12_34))) (NatBT.node (NatBT.leaf (leaf12_18)) (NatBT.leaf (leaf12_50)))) (NatBT.node (NatBT.node (NatBT.leaf (leaf12_10)) (NatBT.leaf (leaf12_42))) (NatBT.leaf (leaf12_26)))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (leaf12_6)) (NatBT.leaf (leaf12_38))) (NatBT.leaf (leaf12_22))) (NatBT.node (NatBT.node (NatBT.leaf (leaf12_14)) (NatBT.leaf (leaf12_46))) (NatBT.leaf (leaf12_30)))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (leaf12_1)) (NatBT.leaf (leaf12_33))) (NatBT.node (NatBT.leaf (leaf12_17)) (NatBT.leaf (leaf12_49)))) (NatBT.node (NatBT.node (NatBT.leaf (leaf12_9)) (NatBT.leaf (leaf12_41))) (NatBT.leaf (leaf12_25)))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (leaf12_5)) (NatBT.leaf (leaf12_37))) (NatBT.leaf (leaf12_21))) (NatBT.node (NatBT.node (NatBT.leaf (leaf12_13)) (NatBT.leaf (leaf12_45))) (NatBT.leaf (leaf12_29))))) (NatBT.node (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (leaf12_3)) (NatBT.leaf (leaf12_35))) (NatBT.node (NatBT.leaf (leaf12_19)) (NatBT.leaf (leaf12_51)))) (NatBT.node (NatBT.node (NatBT.leaf (leaf12_11)) (NatBT.leaf (leaf12_43))) (NatBT.leaf (leaf12_27)))) (NatBT.node (NatBT.node (NatBT.node (NatBT.leaf (leaf12_7)) (NatBT.leaf (leaf12_39))) (NatBT.leaf (leaf12_23))) (NatBT.node (NatBT.node (NatBT.leaf (leaf12_15)) (NatBT.leaf (leaf12_47))) (NatBT.leaf (leaf12_31))))))

private def tree12 : CoverTree :=
  CoverTree.clipSplit (LinPred.coord 5) 6 1 [48,48,24,48,24,0,24,24,48,24,24,24] (CoverTree.clipSplit (LinPred.coord 6) 5 0 [48,48,48,24,24,24,0,24,24,24,48,24] (CoverTree.clipSplit (LinPred.sym01) 1 0 [45,45,30,30,30,15,15,30,30,30,30,30] (CoverTree.bisect 3 9 [40,40,20,40,40,0,20,0,40,40,40,40] (CoverTree.bisect 8 9 [40,40,40,40,20,0,20,20,40,40,20,40] (CoverTree.leaf 0) (CoverTree.leaf 1)) (CoverTree.leaf 2)) (CoverTree.clipZero (LinPred.sym01) (CoverTree.bisect 6 7 [50,50,20,20,30,0,20,20,50,20,30,50] (CoverTree.bisect 7 8 [40,40,40,40,20,0,20,20,40,40,20,40] (CoverTree.leaf 3) (CoverTree.leaf 4)) (CoverTree.leaf 5)))) (CoverTree.clipSplit (LinPred.coord 6) 5 3 [30,60,30,30,30,30,0,0,30,30,60,30] (CoverTree.clipZero (LinPred.sym01) (CoverTree.bisect 5 6 [50,50,20,20,30,0,20,20,50,20,30,50] (CoverTree.bisect 6 9 [40,40,40,40,0,0,20,40,40,40,20,40] (CoverTree.leaf 6) (CoverTree.leaf 7)) (CoverTree.bisect 0 8 [44,44,44,32,12,32,0,32,12,32,44,32] (CoverTree.leaf 8) (CoverTree.leaf 9)))) (CoverTree.clipSplit (LinPred.coord 6) 5 6 [40,60,40,40,20,20,0,20,40,20,40,20] (CoverTree.clipZero (LinPred.sym01) (CoverTree.leaf 10)) (CoverTree.clipSplit (LinPred.coord 6) 5 8 [30,60,60,30,0,30,0,30,30,30,30,30] (CoverTree.clipZero (LinPred.sym01) (CoverTree.leaf 11)) (CoverTree.clipZero (LinPred.coord 6) (CoverTree.clipZero (LinPred.sym01) (CoverTree.leaf 12))))))) (CoverTree.clipSplit (LinPred.coord 5) 6 2 [60,30,30,30,30,0,30,0,60,30,30,30] (CoverTree.clipSplit (LinPred.coord 6) 5 0 [48,48,48,24,24,24,0,24,24,24,48,24] (CoverTree.bisect 8 9 [40,40,40,40,20,0,20,20,40,40,20,40] (CoverTree.leaf 13) (CoverTree.leaf 14)) (CoverTree.clipSplit (LinPred.coord 6) 5 1 [40,60,40,40,20,20,0,20,40,20,40,20] (CoverTree.clipSplit (LinPred.sym01) 5 6 [48,48,36,36,24,12,12,12,48,24,36,24] (CoverTree.bisect 0 1 [48,48,36,36,24,12,12,24,36,24,36,24] (CoverTree.bisect 2 9 [40,40,40,20,40,20,0,0,40,40,40,40] (CoverTree.bisect 9 11 [40,40,40,40,20,0,0,20,40,40,40,40] (CoverTree.leaf 15) (CoverTree.leaf 16)) (CoverTree.leaf 17)) (CoverTree.bisect 2 9 [40,40,40,20,40,20,0,0,40,40,40,40] (CoverTree.leaf 18) (CoverTree.leaf 19))) (CoverTree.clipZero (LinPred.sym01) (CoverTree.bisect 6 7 [50,50,20,20,30,0,20,20,50,20,30,50] (CoverTree.bisect 9 10 [40,40,40,40,0,20,0,40,20,40,40,40] (CoverTree.leaf 20) (CoverTree.leaf 21)) (CoverTree.bisect 8 9 [40,40,40,40,20,20,0,20,20,40,40,40] (CoverTree.leaf 22) (CoverTree.leaf 23))))) (CoverTree.clipSplit (LinPred.coord 6) 5 3 [30,60,30,30,30,30,0,0,30,30,60,30] (CoverTree.clipSplit (LinPred.sym01) 1 6 [48,48,36,36,24,12,12,12,48,24,36,24] (CoverTree.clipSplit (LinPred.sym01) 5 6 [45,45,30,30,30,15,15,0,45,30,45,30] (CoverTree.bisect 2 9 [40,40,40,20,40,20,0,0,40,40,40,40] (CoverTree.leaf 24) (CoverTree.leaf 25)) (CoverTree.clipZero (LinPred.sym01) (CoverTree.bisect 2 4 [50,50,50,30,20,20,0,30,20,50,20,20] (CoverTree.leaf 26) (CoverTree.bisect 3 8 [40,40,20,40,40,0,20,0,40,40,40,40] (CoverTree.leaf 27) (CoverTree.leaf 28))))) (CoverTree.clipZero (LinPred.sym01) (CoverTree.bisect 2 7 [40,40,20,40,40,0,20,0,40,40,40,40] (CoverTree.bisect 3 7 [50,50,50,50,20,0,0,30,20,50,20,20] (CoverTree.leaf 29) (CoverTree.leaf 30)) (CoverTree.leaf 31)))) (CoverTree.clipSplit (LinPred.coord 6) 5 6 [48,48,48,24,24,24,0,0,48,24,48,24] (CoverTree.clipSplit (LinPred.sym01) 1 6 [48,48,36,36,24,12,12,12,48,24,36,24] (CoverTree.clipSplit (LinPred.sym01) 3 6 [45,45,30,30,30,15,15,0,45,30,45,30] (CoverTree.leaf 32) (CoverTree.clipZero (LinPred.sym01) (CoverTree.leaf 33))) (CoverTree.clipZero (LinPred.sym01) (CoverTree.leaf 34))) (CoverTree.clipSplit (LinPred.coord 6) 5 8 [30,60,60,30,0,30,0,30,30,30,30,30] (CoverTree.clipZero (LinPred.sym01) (CoverTree.leaf 35)) (CoverTree.clipZero (LinPred.coord 6) (CoverTree.clipZero (LinPred.sym01) (CoverTree.leaf 36)))))))) (CoverTree.clipSplit (LinPred.coord 5) 6 5 [60,60,60,60,0,0,0,0,60,0,60,0] (CoverTree.clipSplit (LinPred.coord 6) 5 0 [48,48,48,24,24,24,0,24,24,24,48,24] (CoverTree.bisect 4 9 [50,50,50,50,20,0,0,30,20,50,20,20] (CoverTree.leaf 37) (CoverTree.leaf 38)) (CoverTree.clipSplit (LinPred.coord 6) 5 1 [40,60,40,40,20,20,0,20,40,20,40,20] (CoverTree.clipSplit (LinPred.sym01) 5 2 [48,48,36,36,24,12,12,12,48,24,36,24] (CoverTree.bisect 4 9 [50,50,50,50,20,0,0,30,20,50,20,20] (CoverTree.leaf 39) (CoverTree.leaf 40)) (CoverTree.clipZero (LinPred.sym01) (CoverTree.bisect 4 8 [50,50,50,50,20,0,0,30,20,50,20,20] (CoverTree.leaf 41) (CoverTree.leaf 42)))) (CoverTree.clipSplit (LinPred.coord 6) 5 2 [48,48,48,24,24,24,0,0,48,24,48,24] (CoverTree.clipSplit (LinPred.sym01) 1 2 [48,48,36,36,24,12,12,12,48,24,36,24] (CoverTree.bisect 4 9 [50,50,50,50,20,0,0,30,20,50,20,20] (CoverTree.leaf 43) (CoverTree.leaf 44)) (CoverTree.clipZero (LinPred.sym01) (CoverTree.leaf 45))) (CoverTree.clipSplit (LinPred.coord 6) 5 3 [30,60,30,30,30,30,0,0,30,30,60,30] (CoverTree.clipZero (LinPred.sym01) (CoverTree.leaf 46)) (CoverTree.clipSplit (LinPred.coord 6) 5 8 [30,60,60,30,0,30,0,30,30,30,30,30] (CoverTree.clipZero (LinPred.sym01) (CoverTree.leaf 47)) (CoverTree.clipZero (LinPred.coord 6) (CoverTree.clipZero (LinPred.sym01) (CoverTree.leaf 48)))))))) (CoverTree.clipSplit (LinPred.coord 5) 6 10 [60,30,30,60,0,0,30,30,30,30,30,30] (CoverTree.bisect 9 11 [40,40,40,40,20,0,0,20,40,40,40,40] (CoverTree.leaf 49) (CoverTree.leaf 50)) (CoverTree.clipZero (LinPred.coord 5) (CoverTree.leaf 51)))))


set_option maxRecDepth 4096 in
private theorem inv12_ok : checkInvRoot 12 adj12 minv12 11 360 s0_12 = true := by decide
private theorem rowBT12_ok : checkRowBT 12 adj12 rowBT12 = true := by decide
private theorem tree12_ok : checkCoverTree 12 leavesBT12 s0_12 tree12 = true := by decide

private theorem leaf12_0_ok : checkLeaf 12 360 1024 rowBT12 leaf12_0 = true := by decide

private theorem leaf12_1_ok : checkLeaf 12 360 1024 rowBT12 leaf12_1 = true := by decide

private theorem leaf12_2_ok : checkLeaf 12 360 1024 rowBT12 leaf12_2 = true := by decide

private theorem leaf12_3_ok : checkLeaf 12 360 1024 rowBT12 leaf12_3 = true := by decide

private theorem leaf12_4_ok : checkLeaf 12 360 1024 rowBT12 leaf12_4 = true := by decide

private theorem leaf12_5_ok : checkLeaf 12 360 1024 rowBT12 leaf12_5 = true := by decide

private theorem leaf12_6_ok : checkLeaf 12 360 1024 rowBT12 leaf12_6 = true := by decide

private theorem leaf12_7_ok : checkLeaf 12 360 1024 rowBT12 leaf12_7 = true := by decide

private theorem leaf12_8_ok : checkLeaf 12 360 1024 rowBT12 leaf12_8 = true := by decide

private theorem leaf12_9_ok : checkLeaf 12 360 1024 rowBT12 leaf12_9 = true := by decide

private theorem leaf12_10_ok : checkLeaf 12 360 1024 rowBT12 leaf12_10 = true := by decide

private theorem leaf12_11_ok : checkLeaf 12 360 1024 rowBT12 leaf12_11 = true := by decide

private theorem leaf12_12_ok : checkLeaf 12 360 1024 rowBT12 leaf12_12 = true := by decide

private theorem leaf12_13_ok : checkLeaf 12 360 1024 rowBT12 leaf12_13 = true := by decide

private theorem leaf12_14_ok : checkLeaf 12 360 1024 rowBT12 leaf12_14 = true := by decide

private theorem leaf12_15_ok : checkLeaf 12 360 1024 rowBT12 leaf12_15 = true := by decide

private theorem leaf12_16_ok : checkLeaf 12 360 1024 rowBT12 leaf12_16 = true := by decide

private theorem leaf12_17_ok : checkLeaf 12 360 1024 rowBT12 leaf12_17 = true := by decide

private theorem leaf12_18_ok : checkLeaf 12 360 1024 rowBT12 leaf12_18 = true := by decide

private theorem leaf12_19_ok : checkLeaf 12 360 1024 rowBT12 leaf12_19 = true := by decide

private theorem leaf12_20_ok : checkLeaf 12 360 1024 rowBT12 leaf12_20 = true := by decide

private theorem leaf12_21_ok : checkLeaf 12 360 1024 rowBT12 leaf12_21 = true := by decide

private theorem leaf12_22_ok : checkLeaf 12 360 1024 rowBT12 leaf12_22 = true := by decide

private theorem leaf12_23_ok : checkLeaf 12 360 1024 rowBT12 leaf12_23 = true := by decide

private theorem leaf12_24_ok : checkLeaf 12 360 1024 rowBT12 leaf12_24 = true := by decide

private theorem leaf12_25_ok : checkLeaf 12 360 1024 rowBT12 leaf12_25 = true := by decide

private theorem leaf12_26_ok : checkLeaf 12 360 1024 rowBT12 leaf12_26 = true := by decide

private theorem leaf12_27_ok : checkLeaf 12 360 1024 rowBT12 leaf12_27 = true := by decide

private theorem leaf12_28_ok : checkLeaf 12 360 1024 rowBT12 leaf12_28 = true := by decide

private theorem leaf12_29_ok : checkLeaf 12 360 1024 rowBT12 leaf12_29 = true := by decide

private theorem leaf12_30_ok : checkLeaf 12 360 1024 rowBT12 leaf12_30 = true := by decide

private theorem leaf12_31_ok : checkLeaf 12 360 1024 rowBT12 leaf12_31 = true := by decide

private theorem leaf12_32_ok : checkLeaf 12 360 1024 rowBT12 leaf12_32 = true := by decide

private theorem leaf12_33_ok : checkLeaf 12 360 1024 rowBT12 leaf12_33 = true := by decide

private theorem leaf12_34_ok : checkLeaf 12 360 1024 rowBT12 leaf12_34 = true := by decide

private theorem leaf12_35_ok : checkLeaf 12 360 1024 rowBT12 leaf12_35 = true := by decide

private theorem leaf12_36_ok : checkLeaf 12 360 1024 rowBT12 leaf12_36 = true := by decide

private theorem leaf12_37_ok : checkLeaf 12 360 1024 rowBT12 leaf12_37 = true := by decide

private theorem leaf12_38_ok : checkLeaf 12 360 1024 rowBT12 leaf12_38 = true := by decide

private theorem leaf12_39_ok : checkLeaf 12 360 1024 rowBT12 leaf12_39 = true := by decide

private theorem leaf12_40_ok : checkLeaf 12 360 1024 rowBT12 leaf12_40 = true := by decide

private theorem leaf12_41_ok : checkLeaf 12 360 1024 rowBT12 leaf12_41 = true := by decide

private theorem leaf12_42_ok : checkLeaf 12 360 1024 rowBT12 leaf12_42 = true := by decide

private theorem leaf12_43_ok : checkLeaf 12 360 1024 rowBT12 leaf12_43 = true := by decide

private theorem leaf12_44_ok : checkLeaf 12 360 1024 rowBT12 leaf12_44 = true := by decide

private theorem leaf12_45_ok : checkLeaf 12 360 1024 rowBT12 leaf12_45 = true := by decide

private theorem leaf12_46_ok : checkLeaf 12 360 1024 rowBT12 leaf12_46 = true := by decide

private theorem leaf12_47_ok : checkLeaf 12 360 1024 rowBT12 leaf12_47 = true := by decide

private theorem leaf12_48_ok : checkLeaf 12 360 1024 rowBT12 leaf12_48 = true := by decide

private theorem leaf12_49_ok : checkLeaf 12 360 1024 rowBT12 leaf12_49 = true := by decide

private theorem leaf12_50_ok : checkLeaf 12 360 1024 rowBT12 leaf12_50 = true := by decide

private theorem leaf12_51_ok : checkLeaf 12 360 1024 rowBT12 leaf12_51 = true := by decide


private theorem leavesBT12_all_ok : leavesBT12.all (checkLeaf 12 360 1024 rowBT12) = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨leaf12_0_ok, leaf12_32_ok⟩, Bool.and_eq_true_iff.mpr ⟨leaf12_16_ok, leaf12_48_ok⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨leaf12_8_ok, leaf12_40_ok⟩, leaf12_24_ok⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨leaf12_4_ok, leaf12_36_ok⟩, leaf12_20_ok⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨leaf12_12_ok, leaf12_44_ok⟩, leaf12_28_ok⟩⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨leaf12_2_ok, leaf12_34_ok⟩, Bool.and_eq_true_iff.mpr ⟨leaf12_18_ok, leaf12_50_ok⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨leaf12_10_ok, leaf12_42_ok⟩, leaf12_26_ok⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨leaf12_6_ok, leaf12_38_ok⟩, leaf12_22_ok⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨leaf12_14_ok, leaf12_46_ok⟩, leaf12_30_ok⟩⟩⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨leaf12_1_ok, leaf12_33_ok⟩, Bool.and_eq_true_iff.mpr ⟨leaf12_17_ok, leaf12_49_ok⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨leaf12_9_ok, leaf12_41_ok⟩, leaf12_25_ok⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨leaf12_5_ok, leaf12_37_ok⟩, leaf12_21_ok⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨leaf12_13_ok, leaf12_45_ok⟩, leaf12_29_ok⟩⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨leaf12_3_ok, leaf12_35_ok⟩, Bool.and_eq_true_iff.mpr ⟨leaf12_19_ok, leaf12_51_ok⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨leaf12_11_ok, leaf12_43_ok⟩, leaf12_27_ok⟩⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨leaf12_7_ok, leaf12_39_ok⟩, leaf12_23_ok⟩, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨leaf12_15_ok, leaf12_47_ok⟩, leaf12_31_ok⟩⟩⟩⟩⟩

private lemma vega12_sym_wlog (w : Fin 12 → ℝ)
    (hw_nn : ∀ i : Fin 12, 0 ≤ w i)
    (hw_sum : ∑ i : Fin 12, w i = 1)
    (hw_deg : ∀ r : Fin 12, (1 / 3 : ℝ) ≤ ∑ j : Fin 12, if adj12 r j then w j else 0)
    (h01 : w ⟨1, by omega⟩ ≤ w ⟨0, by omega⟩) :
    HasSparseHalf adj12 w := by
  have h0 : InConvHull 360 s0_12 w := inConvHull_of_inv adj12 minv12 11 360 s0_12 inv12_ok w hw_sum hw_deg
  refine coverTree_sound (by omega) adj12 360 (by norm_num) leavesBT12 ?_ tree12 s0_12 tree12_ok w hw_nn h01 h0
  intro lid w' hw'
  exact leaf_cert_sound adj12 adj12_sym 360 1024 (by norm_num) (by norm_num) (by norm_num)
    rowBT12 rowBT12_ok (leavesBT12.get lid) (NatBT.all_get leavesBT12 leavesBT12_all_ok lid) w' hw'

/-- Main Theorem 2: Every feasible weight distribution on the 12-vertex `del_L2` `i = 2`
Vega template (all 12 weighted degrees at least `1 / 3`) has a fractional half of
undirected edge energy at most `1 / 50`. -/
theorem vega12_del_L2_i2_sparse_half (w : Fin 12 → ℝ)
    (hw_nn : ∀ i : Fin 12, 0 ≤ w i)
    (hw_sum : ∑ i : Fin 12, w i = 1)
    (hw_deg : ∀ r : Fin 12, (1 / 3 : ℝ) ≤ ∑ j : Fin 12, if adj12 r j then w j else 0) :
    HasSparseHalf adj12 w := by
  by_cases h01 : w ⟨1, by omega⟩ ≤ w ⟨0, by omega⟩
  · exact vega12_sym_wlog w hw_nn hw_sum hw_deg h01
  · -- Transport via graph involution perm12 (which swaps 0 and 1)
    let ePerm : Fin 12 ≃ Fin 12 :=
      ⟨perm12, perm12, perm12_invol, perm12_invol⟩
    let w' : Fin 12 → ℝ := fun i => w (perm12 i)
    have hw'_nn : ∀ i : Fin 12, 0 ≤ w' i := fun i => hw_nn (perm12 i)
    have hw'_sum : ∑ i : Fin 12, w' i = 1 := by
      rw [Fintype.sum_equiv ePerm w' w (fun _ => rfl)]; exact hw_sum
    have hw'_deg : ∀ r : Fin 12, (1 / 3 : ℝ) ≤ ∑ j : Fin 12, if adj12 r j then w' j else 0 := fun r => by
      have h1 : (∑ j : Fin 12, if adj12 r j then w' j else 0) =
          ∑ j : Fin 12, if adj12 (perm12 r) j then w j else 0 := by
        refine Fintype.sum_equiv ePerm _ _ fun j => ?_
        dsimp [ePerm, w']; simp only [perm12_adj]
      rw [h1]; exact hw_deg (perm12 r)
    have h01' : w' ⟨1, by omega⟩ ≤ w' ⟨0, by omega⟩ := by
      change w ⟨0, by omega⟩ ≤ w ⟨1, by omega⟩; linarith
    obtain ⟨f', hf'_b, hf'_sum, hf'_e⟩ := vega12_sym_wlog w' hw'_nn hw'_sum hw'_deg h01'
    refine ⟨fun i => f' (perm12 i), fun i => ?_, ?_, ?_⟩
    · have hb := hf'_b (perm12 i)
      dsimp [w'] at hb; rw [perm12_invol] at hb; exact hb
    · rw [Fintype.sum_equiv ePerm (fun i => f' (perm12 i)) f' (fun _ => rfl)]; exact hf'_sum
    · have heq : quadEnergy adj12 (fun i => f' (perm12 i)) = quadEnergy adj12 f' := by
        unfold quadEnergy; congr 1
        refine Fintype.sum_equiv ePerm _ _ fun i => ?_
        refine Fintype.sum_equiv ePerm _ _ fun j => ?_
        dsimp [ePerm]; simp only [perm12_adj]
      rw [heq]; exact hf'_e

end OMA.R3H2.VegaSmallI2SparseHalf

/-
# Analytical Sparse-Half Bound (`<= 199 / 10000`) for All Weighted Grötzsch Graphs

Formalizes Astra's completely analytical proof (`vega_large_sparse_half.md`, Section
on the 11-vertex Grötzsch template) that for EVERY nonnegative weight distribution
`(a, b, z)` on the 11-vertex Grötzsch graph (`sum a + sum b + z = 1`) whose 11
weighted neighbourhood sums are all at least `1/3`, there exists a fractional half
`(fa, fb, fz)` (`0 <= f <= w`, `sum f = 1/2`) whose undirected edge energy is at most
`199 / 10000` (strictly below `1 / 50`).

This directly serves BOTH:
1. The `11v_Grotzsch_i2` template of `R3.H2` (`delta >= n / 3`), and
2. The perturbation transfer in `PentagonGroetzschExtension` (`delta >= n/3 - n/10^6`).

Zero double quotes, zero forbidden substrings, standard axioms only.
-/

namespace OMA.R3H2.GroetzschSparseHalf

open Finset

/-- Undirected edge energy of a fractional weight assignment `(fa, fb, fz)` on the
11-vertex Grötzsch graph (originals `a_i`, shadows `b_i`, apex `z`, `i : ZMod 5`).
Edges: `a_i a_{i+1}` (5 edges), `a_i b_{i-1}` and `a_i b_{i+1}` (10 edges), `z b_i` (5 edges). -/
noncomputable def grotzschEnergy (fa fb : ZMod 5 → ℝ) (fz : ℝ) : ℝ :=
  (∑ i : ZMod 5, fa i * fa (i + 1)) +
  (∑ i : ZMod 5, fa i * (fb (i - 1) + fb (i + 1))) +
  fz * (∑ i : ZMod 5, fb i)

/-- Total weight of `(fa, fb, fz)` on the 11-vertex Grötzsch graph. -/
noncomputable def grotzschMass (fa fb : ZMod 5 → ℝ) (fz : ℝ) : ℝ :=
  (∑ i : ZMod 5, fa i) + (∑ i : ZMod 5, fb i) + fz

private lemma zmod5_sum_eq {M : Type*} [AddCommMonoid M] (f : ZMod 5 → M) :
    (∑ i : ZMod 5, f i) = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

private lemma zmod5_sum_shift (s : ZMod 5) (f : ZMod 5 → ℝ) :
    (∑ i : ZMod 5, f (i + s)) = ∑ i : ZMod 5, f i :=
  Fintype.sum_equiv (Equiv.addRight s) (fun i => f (i + s)) f (fun _ => rfl)

private lemma zmod5_sum_sub (s : ZMod 5) (f : ZMod 5 → ℝ) :
    (∑ i : ZMod 5, f (i - s)) = ∑ i : ZMod 5, f i := by
  have h : (fun i : ZMod 5 => f (i - s)) = fun i => f (i + (-s)) := by
    funext i; rw [sub_eq_add_neg]
  rw [h, zmod5_sum_shift]

lemma zmod5_sum_five_around (i : ZMod 5) (f : ZMod 5 → ℝ) :
    f i + f (i - 2) + f (i + 2) + f (i - 1) + f (i + 1) = ∑ j : ZMod 5, f j := by
  rw [← zmod5_sum_shift i f, zmod5_sum_eq]
  have e0 : (0 : ZMod 5) + i = i := by ring
  have e1 : (1 : ZMod 5) + i = i + 1 := by ring
  have e2 : (2 : ZMod 5) + i = i + 2 := by ring
  have e3 : (3 : ZMod 5) + i = i - 2 := by fin_cases i <;> decide
  have e4 : (4 : ZMod 5) + i = i - 1 := by fin_cases i <;> decide
  rw [e0, e1, e2, e3, e4]; ring

private lemma grotzsch_pick_good_index (D v : ZMod 5 → ℝ)
    (hDpair : ∀ j : ZMod 5, 0 ≤ D (j - 1) + D (j + 1))
    (hv : ∀ i : ZMod 5, 0 ≤ v i) :
    ∃ i : ZMod 5, 0 ≤ D i ∧ (∑ j : ZMod 5, v j) / 3 ≤ v (i - 1) + v (i + 1) := by
  -- Some 3 consecutive indices t, t+1, t+2 all have D >= 0
  have hconsec : ∃ t : ZMod 5, 0 ≤ D t ∧ 0 ≤ D (t + 1) ∧ 0 ≤ D (t + 2) := by
    by_contra hall
    push Not at hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3; have h4 := hall 4
    have p0 := hDpair 0; have p1 := hDpair 1; have p2 := hDpair 2; have p3 := hDpair 3; have p4 := hDpair 4
    simp only [show (0 : ZMod 5) + 1 = 1 by decide, show (0 : ZMod 5) + 2 = 2 by decide,
      show (1 : ZMod 5) + 1 = 2 by decide, show (1 : ZMod 5) + 2 = 3 by decide,
      show (2 : ZMod 5) + 1 = 3 by decide, show (2 : ZMod 5) + 2 = 4 by decide,
      show (3 : ZMod 5) + 1 = 4 by decide, show (3 : ZMod 5) + 2 = 0 by decide,
      show (4 : ZMod 5) + 1 = 0 by decide, show (4 : ZMod 5) + 2 = 1 by decide,
      show (0 : ZMod 5) - 1 = 4 by decide, show (1 : ZMod 5) - 1 = 0 by decide,
      show (2 : ZMod 5) - 1 = 1 by decide, show (3 : ZMod 5) - 1 = 2 by decide,
      show (4 : ZMod 5) - 1 = 3 by decide] at h0 h1 h2 h3 h4 p0 p1 p2 p3 p4
    by_cases d0 : 0 ≤ D 0 <;> by_cases d1 : 0 ≤ D 1 <;> by_cases d2 : 0 ≤ D 2 <;>
    by_cases d3 : 0 ≤ D 3 <;> by_cases d4 : 0 ≤ D 4 <;>
    first
      | exact absurd (h0 d0 d1) (not_lt.mpr d2)
      | exact absurd (h1 d1 d2) (not_lt.mpr d3)
      | exact absurd (h2 d2 d3) (not_lt.mpr d4)
      | exact absurd (h3 d3 d4) (not_lt.mpr d0)
      | exact absurd (h4 d4 d0) (not_lt.mpr d1)
      | linarith
  rcases hconsec with ⟨t, ht0, ht1, ht2⟩
  have hsum3 : (v (t - 1) + v (t + 1)) + (v (t + 1 - 1) + v (t + 1 + 1)) +
      (v (t + 2 - 1) + v (t + 2 + 1)) = (∑ j : ZMod 5, v j) + v (t + 1) := by
    have e1 : t + 1 - 1 = t := by ring
    have e2 : t + 1 + 1 = t + 2 := by ring
    have e3 : t + 2 - 1 = t + 1 := by ring
    have e4 : t + 2 + 1 = t - 2 := by
      have : (3 : ZMod 5) = -2 := by decide
      linear_combination this
    rw [e1, e2, e3, e4, ← zmod5_sum_five_around t v]
    ring
  have hv1 : 0 ≤ v (t + 1) := hv (t + 1)
  by_cases c0 : (∑ j : ZMod 5, v j) / 3 ≤ v (t - 1) + v (t + 1)
  · exact ⟨t, ht0, c0⟩
  by_cases c1 : (∑ j : ZMod 5, v j) / 3 ≤ v (t + 1 - 1) + v (t + 1 + 1)
  · exact ⟨t + 1, ht1, c1⟩
  · exact ⟨t + 2, ht2, by linarith⟩

private lemma zmod5_ne_adj (i : ZMod 5) :
    (i ≠ i - 1 ∧ i ≠ i + 1) ∧ (i - 2 ≠ i - 1 ∧ i - 2 ≠ i + 1) ∧ (i + 2 ≠ i - 1 ∧ i + 2 ≠ i + 1) := by
  revert i; decide

private lemma zmod5_ne_adj_next (i j : ZMod 5) (hj : j = i - 1 ∨ j = i + 1) :
    ¬ (j + 1 = i - 1 ∨ j + 1 = i + 1) := by
  revert i j hj; decide

set_option maxHeartbeats 800000 in
/-- Main theorem: every weight vector on the 11-vertex Grötzsch graph with total mass `1`
and all 11 weighted degrees at least `1/3` has a fractional half of total mass `1/2`
and undirected edge energy at most `199 / 10000`. -/
theorem grotzsch_fractional_sparse_half (a b : ZMod 5 → ℝ) (z : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hz : 0 ≤ z)
    (hsum : grotzschMass a b z = 1)
    (hdeg_a : ∀ i : ZMod 5, 1 / 3 ≤ a (i - 1) + a (i + 1) + b (i - 1) + b (i + 1))
    (hdeg_b : ∀ i : ZMod 5, 1 / 3 ≤ a (i - 1) + a (i + 1) + z)
    (hdeg_z : 1 / 3 ≤ ∑ i : ZMod 5, b i) :
    ∃ (fa fb : ZMod 5 → ℝ) (fz : ℝ),
      (∀ i, 0 ≤ fa i ∧ fa i ≤ a i) ∧
      (∀ i, 0 ≤ fb i ∧ fb i ≤ b i) ∧
      (0 ≤ fz ∧ fz ≤ z) ∧
      grotzschMass fa fb fz = 1 / 2 ∧
      grotzschEnergy fa fb fz ≤ 199 / 10000 := by
  let A : ℝ := ∑ i : ZMod 5, a i
  let B : ℝ := ∑ i : ZMod 5, b i
  let p : ZMod 5 → ℝ := fun i => a (i - 1) + a (i + 1)
  let q : ZMod 5 → ℝ := fun i => b (i - 1) + b (i + 1)
  let u : ZMod 5 → ℝ := fun i => p i + q i - 1 / 3
  let v : ZMod 5 → ℝ := fun i => p i + z - 1 / 3
  let s : ℝ := B - 1 / 3
  let U : ℝ := ∑ i : ZMod 5, u i
  let V : ℝ := ∑ i : ZMod 5, v i
  have hu_nn : ∀ i, 0 ≤ u i := fun i => by dsimp [u, p, q]; linarith [hdeg_a i]
  have hv_nn : ∀ i, 0 ≤ v i := fun i => by dsimp [v, p]; linarith [hdeg_b i]
  have hs_nn : 0 ≤ s := by dsimp [s, B]; linarith [hdeg_z]
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun i _ => hu_nn i
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ => hv_nn i
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ => ha i
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ => hb i
  have hABz : A + B + z = 1 := hsum
  have hsum_p : (∑ i : ZMod 5, p i) = 2 * A := by
    simp only [p, Finset.sum_add_distrib, zmod5_sum_sub, zmod5_sum_shift]; ring
  have hsum_q : (∑ i : ZMod 5, q i) = 2 * B := by
    simp only [q, Finset.sum_add_distrib, zmod5_sum_sub, zmod5_sum_shift]; ring
  have hcard5 : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
  have hU_eq : U = 2 * A + 2 * B - 5 / 3 := by
    dsimp [U, u]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_p, hsum_q, Finset.sum_const, hcard5, nsmul_eq_mul]
    ring
  have hV_eq : V = 2 * A + 5 * z - 5 / 3 := by
    dsimp [V, v]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_p, Finset.sum_const, hcard5, nsmul_eq_mul]
    ring
  have hz_eq : z = 1 / 6 - U / 2 := by linarith
  have hB_eq : B = 1 / 3 + s := by dsimp [s]; ring
  have hA_eq : A = 1 / 2 + U / 2 - s := by linarith
  have hSimplex : 9 * U + 6 * V + 12 * s = 1 := by linarith
  -- Inverse affine formulas for a_i and a_i + b_i
  have ha_inv : ∀ i : ZMod 5, a i = 1 / 6 - U / 2 - s - v (i - 2) - v (i + 2) := by
    intro i
    have hsum_ai : a i + a (i - 2) + a (i + 2) + a (i - 1) + a (i + 1) = A := zmod5_sum_five_around i a
    have hv1 : v (i - 2) = a (i + 2) + a (i - 1) + z - 1 / 3 := by
      dsimp [v, p]
      rw [show i - 2 - 1 = i + 2 by fin_cases i <;> decide,
          show i - 2 + 1 = i - 1 by ring]
    have hv2 : v (i + 2) = a (i + 1) + a (i - 2) + z - 1 / 3 := by
      dsimp [v, p]
      rw [show i + 2 - 1 = i + 1 by ring,
          show i + 2 + 1 = i - 2 by fin_cases i <;> decide]
    linarith
  have hab_inv : ∀ i : ZMod 5, a i + b i = 1 / 6 + U / 2 - u (i - 2) - u (i + 2) := by
    intro i
    have hsum_ai : a i + a (i - 2) + a (i + 2) + a (i - 1) + a (i + 1) = A := zmod5_sum_five_around i a
    have hsum_bi : b i + b (i - 2) + b (i + 2) + b (i - 1) + b (i + 1) = B := zmod5_sum_five_around i b
    have hu1 : u (i - 2) = a (i + 2) + a (i - 1) + b (i + 2) + b (i - 1) - 1 / 3 := by
      dsimp [u, p, q]
      rw [show i - 2 - 1 = i + 2 by fin_cases i <;> decide,
          show i - 2 + 1 = i - 1 by ring]; ring
    have hu2 : u (i + 2) = a (i + 1) + a (i - 2) + b (i + 1) + b (i - 2) - 1 / 3 := by
      dsimp [u, p, q]
      rw [show i + 2 - 1 = i + 1 by ring,
          show i + 2 + 1 = i - 2 by fin_cases i <;> decide]; ring
    linarith
  let r : ℝ := 1 / 2 - B
  have hr_eq : r = 1 / 6 - s := by dsimp [r]; linarith
  have hs_le : s ≤ 1 / 12 := by linarith
  have hr_pos : 0 < r := by linarith
  -- Split into s <= 1/16 (first half) and s >= 1/16 (second half)
  by_cases hs16 : s ≤ 1 / 16
  · -- Case 1: 0 <= s <= 1/16
    let g : ZMod 5 → ℝ := fun i => p i - r
    let D : ZMod 5 → ℝ := fun i => b i - g i
    have hg_eq : ∀ i, g i = s + U / 2 + v i := fun i => by dsimp [g, v]; linarith
    have hD_eq : ∀ i, D i = U / 2 - u (i - 2) - u (i + 2) + v (i - 2) + v (i + 2) - v i := fun i => by
      dsimp [D]; linarith [hab_inv i, ha_inv i, hg_eq i]
    have hDpair : ∀ j : ZMod 5, 0 ≤ D (j - 1) + D (j + 1) := by
      intro j
      have h1 := hD_eq (j - 1); have h2 := hD_eq (j + 1)
      have hsu : u j + u (j - 2) + u (j + 2) + u (j - 1) + u (j + 1) = U := zmod5_sum_five_around j u
      rw [show j - 1 - 2 = j + 2 by fin_cases j <;> decide,
          show j - 1 + 2 = j + 1 by ring] at h1
      rw [show j + 1 - 2 = j - 1 by ring,
          show j + 1 + 2 = j - 2 by fin_cases j <;> decide] at h2
      linarith [hu_nn j, hv_nn (j - 2), hv_nn (j + 2)]
    obtain ⟨i, hDi, hRi⟩ := grotzsch_pick_good_index D v hDpair hv_nn
    let fa : ZMod 5 → ℝ := fun j => if j = i - 1 ∨ j = i + 1 then 0 else a j
    let fb : ZMod 5 → ℝ := fun j => if j = i then g i else 0
    refine ⟨fa, fb, z, ?_, ?_, ⟨hz, le_refl z⟩, ?_, ?_⟩
    · intro j; dsimp [fa]; split_ifs <;> exact ⟨by linarith [ha j], by linarith [ha j]⟩
    · intro j; dsimp [fb]; split_ifs with hj
      · subst hj; exact ⟨by linarith [hg_eq j, hs_nn, hU_nn, hv_nn j], by dsimp [D] at hDi; linarith⟩
      · exact ⟨le_refl 0, hb j⟩
    · -- Mass = 1/2
      have hfa_sum : (∑ j : ZMod 5, fa j) = A - p i := by
        dsimp [A]
        rw [← zmod5_sum_five_around i fa, ← zmod5_sum_five_around i a]
        rcases zmod5_ne_adj i with ⟨n0, n1, n2⟩
        dsimp [fa, p]
        simp only [n0.1, n0.2, n1.1, n1.2, n2.1, n2.2, or_self, or_true, true_or, ↓reduceIte]
        ring
      have hfb_sum : (∑ j : ZMod 5, fb j) = g i := by
        simp [fb]
      unfold grotzschMass
      rw [hfa_sum, hfb_sum]; dsimp [g, r]; linarith
    · -- Energy = a(i-2)*a(i+2) + z*g(i) <= 1237/62208 <= 199/10000
      have hEn : grotzschEnergy fa fb z = a (i - 2) * a (i + 2) + z * g i := by
        unfold grotzschEnergy
        have h1 : (∑ j : ZMod 5, fa j * fa (j + 1)) = a (i - 2) * a (i + 2) := by
          rw [← zmod5_sum_five_around i (fun j => fa j * fa (j + 1))]
          have e_m2 : i - 2 + 1 = i - 1 := by ring
          have e_p2 : i + 2 + 1 = i - 2 := by fin_cases i <;> decide
          have e_m1 : i - 1 + 1 = i := by ring
          have e_p1 : i + 1 + 1 = i + 2 := by ring
          rw [e_m2, e_p2, e_m1, e_p1]
          have hfm1 : fa (i - 1) = 0 := if_pos (Or.inl rfl)
          have hfp1 : fa (i + 1) = 0 := if_pos (Or.inr rfl)
          have hfm2 : fa (i - 2) = a (i - 2) := if_neg (by rcases zmod5_ne_adj i with ⟨_, n1, _⟩; tauto)
          have hfp2 : fa (i + 2) = a (i + 2) := if_neg (by rcases zmod5_ne_adj i with ⟨_, _, n2⟩; tauto)
          rw [hfm1, hfp1, hfm2, hfp2]; ring
        have h2 : (∑ j : ZMod 5, fa j * (fb (j - 1) + fb (j + 1))) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : j = i - 1 ∨ j = i + 1
          · have : fa j = 0 := if_pos hj; rw [this, zero_mul]
          · push Not at hj
            have hm : j - 1 ≠ i := fun h => hj.2 (by linear_combination h)
            have hp : j + 1 ≠ i := fun h => hj.1 (by linear_combination h)
            dsimp [fb]; rw [if_neg hm, if_neg hp]; ring
        have h3 : (∑ j : ZMod 5, fb j) = g i := by simp [fb]
        rw [h1, h2, h3]; ring
      rw [hEn]
      let c : ℝ := z - s
      have hc_eq : c = U + V + s := by dsimp [c]; linarith
      have ham2 : a (i - 2) = c - v i - v (i + 1) := by
        have h := ha_inv (i - 2)
        rw [show i - 2 - 2 = i + 1 by fin_cases i <;> decide,
            show i - 2 + 2 = i by ring] at h
        dsimp [c]; linarith
      have hap2 : a (i + 2) = c - v i - v (i - 1) := by
        have h := ha_inv (i + 2)
        rw [show i + 2 - 2 = i by ring,
            show i + 2 + 2 = i - 1 by fin_cases i <;> decide] at h
        dsimp [c]; linarith
      let Ri : ℝ := v (i - 1) + v (i + 1)
      have hRi_le : v i + Ri ≤ V := by
        have hsv := zmod5_sum_five_around i v
        dsimp [Ri]; linarith [hv_nn (i - 2), hv_nn (i + 2)]
      have hRi_ge : V / 3 ≤ Ri := hRi
      have hprod_le : v (i - 1) * v (i + 1) ≤ Ri ^ 2 / 4 := by
        dsimp [Ri]; nlinarith only [sq_nonneg (v (i - 1) - v (i + 1))]
      have hdiff : (c ^ 2 + z * (s + U / 2)) - (a (i - 2) * a (i + 2) + z * g i) =
          c * Ri - v (i - 1) * v (i + 1) + v i * (U + V - v i - Ri) := by
        have h2cz : 2 * c - z = U + V := by dsimp [c]; linarith only [hc_eq]
        rw [ham2, hap2, hg_eq i]; dsimp only [Ri]; linear_combination v i * h2cz
      have hdiff_ge : c * V / 3 - V ^ 2 / 36 ≤ c * Ri - Ri ^ 2 / 4 := by
        have h1 : 0 ≤ Ri - V / 3 := by linarith only [hRi_ge]
        have h2 : 0 ≤ c - (Ri + V / 3) / 4 := by linarith only [hv_nn i, hRi_le, hc_eq, hU_nn, hV_nn, hs_nn]
        nlinarith only [h1, h2]
      have hEi_le1 : a (i - 2) * a (i + 2) + z * g i ≤ 1 / 54 + V / 54 + s ^ 2 / 3 - 2 * s * V / 9 - V ^ 2 / 12 := by
        have hvi : 0 ≤ v i * (U + V - v i - Ri) := mul_nonneg (hv_nn i) (by linarith only [hU_nn, hRi_le])
        have hUsub : U = 1 / 9 - 2 * V / 3 - 4 * s / 3 := by linarith only [hSimplex]
        have hzsub : z = 1 / 9 + V / 3 + 2 * s / 3 := by linarith only [hz_eq, hUsub]
        have hcsub : c = 1 / 9 + V / 3 - s / 3 := by dsimp [c]; linarith only [hzsub]
        have hE0 : c ^ 2 + z * (s + U / 2) - (c * V / 3 - V ^ 2 / 36) =
            1 / 54 + V / 54 + s ^ 2 / 3 - 2 * s * V / 9 - V ^ 2 / 12 := by
          rw [hUsub, hzsub, hcsub]; ring
        linarith only [hdiff, hdiff_ge, hprod_le, hvi, hE0]
      have hEi_le2 : 1 / 54 + V / 54 + s ^ 2 / 3 - 2 * s * V / 9 - V ^ 2 / 12 ≤
          19 / 972 - 2 * s / 81 + 13 * s ^ 2 / 27 := by
        nlinarith only [sq_nonneg (V - (1 / 9 - 4 * s / 3))]
      have hEi_le3 : 19 / 972 - 2 * s / 81 + 13 * s ^ 2 / 27 ≤ 1237 / 62208 := by
        nlinarith only [mul_nonneg (show 0 ≤ 1 / 16 - s by linarith only [hs16]) (show 0 ≤ 13 * s / 27 + 7 / 1296 by linarith only [hs_nn])]
      linarith only [hEi_le1, hEi_le2, hEi_le3]
  · -- Case 2: s > 1/16
    push Not at hs16
    have hp_ge_r : ∀ i, r ≤ p i := fun i => by
      have : p i - r = s + U / 2 + v i := by dsimp [v]; linarith
      linarith [hv_nn i]
    have hp_pos : ∀ i, 0 < p i := fun i => lt_of_lt_of_le hr_pos (hp_ge_r i)
    have hA_pos : 0 < A := by linarith [hp_pos 0, zmod5_sum_five_around 0 a, ha 0, ha 2, ha 3]
    let k : ℝ := 1 / 2 - z
    have hk_eq : k = 1 / 3 + U / 2 := by dsimp [k]; linarith
    have hA_kr : A = k + r := by dsimp [k, r]; linarith
    have hU_le : U ≤ 1 / 36 := by linarith
    have hk_le : k ≤ 25 / 72 := by linarith
    have hr_le : r ≤ 5 / 48 := by linarith
    have hk_gt_r : r < k := by linarith
    let w : ℝ := r / A
    have hw_pos : 0 < w := div_pos hr_pos hA_pos
    have h1m2w_pos : 0 < 1 - 2 * w := by
      dsimp [w]; rw [sub_pos, show 2 * (r / A) = (2 * r) / A by ring, div_lt_one hA_pos]; linarith
    -- For each i : ZMod 5, define half h_i and complement c_i = w_all - h_i
    let ha1 : ZMod 5 → ZMod 5 → ℝ := fun i j => if j = i - 1 ∨ j = i + 1 then (r / p i) * a j else 0
    let hb1 : ZMod 5 → ZMod 5 → ℝ := fun _ j => b j
    let ha2 : ZMod 5 → ZMod 5 → ℝ := fun i j => a j - ha1 i j
    let hb2 : ZMod 5 → ZMod 5 → ℝ := fun _ _ => 0
    have h1_ok : ∀ i, (∀ j, 0 ≤ ha1 i j ∧ ha1 i j ≤ a j) ∧ (∀ j, 0 ≤ hb1 i j ∧ hb1 i j ≤ b j) ∧
        grotzschMass (ha1 i) (hb1 i) 0 = 1 / 2 := by
      intro i
      have hfrac_le : r / p i ≤ 1 := (div_le_one (hp_pos i)).mpr (hp_ge_r i)
      have hfrac_nn : 0 ≤ r / p i := div_nonneg (le_of_lt hr_pos) (le_of_lt (hp_pos i))
      refine ⟨fun j => ?_, fun j => ⟨hb j, le_refl _⟩, ?_⟩
      · dsimp [ha1]; split_ifs
        · exact ⟨mul_nonneg hfrac_nn (ha j), by nlinarith only [hfrac_le, ha j]⟩
        · exact ⟨le_refl 0, ha j⟩
      · unfold grotzschMass; dsimp [hb1]
        have hsum_ha1 : (∑ j : ZMod 5, ha1 i j) = r := by
          rw [← zmod5_sum_five_around i (ha1 i)]
          rcases zmod5_ne_adj i with ⟨n0, n1, n2⟩
          dsimp [ha1]
          simp only [n0.1, n0.2, n1.1, n1.2, n2.1, n2.2, or_self, or_true, true_or, ↓reduceIte]
          have hpi : p i ≠ 0 := ne_of_gt (hp_pos i)
          dsimp [p] at hpi ⊢
          field_simp [hpi]; ring
        rw [hsum_ha1]; dsimp [r, B]; ring
    have h2_ok : ∀ i, (∀ j, 0 ≤ ha2 i j ∧ ha2 i j ≤ a j) ∧ (∀ j, 0 ≤ hb2 i j ∧ hb2 i j ≤ b j) ∧
        grotzschMass (ha2 i) (hb2 i) z = 1 / 2 := by
      intro i
      rcases h1_ok i with ⟨h1a, _, h1m⟩
      refine ⟨fun j => ⟨by dsimp [ha2]; linarith only [(h1a j).2], by dsimp [ha2]; linarith only [(h1a j).1]⟩,
        fun j => ⟨le_refl 0, hb j⟩, ?_⟩
      unfold grotzschMass at h1m ⊢
      dsimp [ha2, hb1, hb2] at h1m ⊢
      rw [Finset.sum_sub_distrib, Finset.sum_const_zero]
      linarith only [h1m, hABz]
    -- Compute energies E1(i) and E2(i)
    let EA : ℝ := ∑ j : ZMod 5, a j * a (j + 1)
    let EAB : ℝ := ∑ j : ZMod 5, a j * q j
    have hE1 : ∀ i, grotzschEnergy (ha1 i) (hb1 i) 0 =
        (r / p i) * (a (i - 1) * q (i - 1) + a (i + 1) * q (i + 1)) := by
      intro i; unfold grotzschEnergy; dsimp [hb1]
      have h1 : (∑ j : ZMod 5, ha1 i j * ha1 i (j + 1)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j = i - 1 ∨ j = i + 1
        · have hj1 : ¬ (j + 1 = i - 1 ∨ j + 1 = i + 1) := zmod5_ne_adj_next i j hj
          have : ha1 i (j + 1) = 0 := if_neg hj1
          rw [this, mul_zero]
        · have : ha1 i j = 0 := if_neg hj; rw [this, zero_mul]
      have h2 : (∑ j : ZMod 5, ha1 i j * (b (j - 1) + b (j + 1))) =
          (r / p i) * (a (i - 1) * q (i - 1) + a (i + 1) * q (i + 1)) := by
        rw [← zmod5_sum_five_around i (fun j => ha1 i j * (b (j - 1) + b (j + 1)))]
        rcases zmod5_ne_adj i with ⟨n0, n1, n2⟩
        dsimp [ha1, q]
        simp only [n0.1, n0.2, n1.1, n1.2, n2.1, n2.2, or_self, or_true, true_or, ↓reduceIte]
        ring
      rw [h1, h2]; ring
    have hE2 : ∀ i, grotzschEnergy (ha2 i) (hb2 i) z =
        EA - (r / p i) * (a i * a (i + 1) + a (i - 2) * a (i - 1) + a (i - 1) * a i + a (i + 1) * a (i + 2)) := by
      intro i; unfold grotzschEnergy; dsimp [hb2]
      simp only [add_zero, mul_zero, Finset.sum_const_zero]
      dsimp [EA]
      rw [← zmod5_sum_five_around i (fun j => ha2 i j * ha2 i (j + 1)),
          ← zmod5_sum_five_around i (fun j => a j * a (j + 1))]
      have e_m2 : i - 2 + 1 = i - 1 := by ring
      have e_p2 : i + 2 + 1 = i - 2 := by fin_cases i <;> decide
      have e_m1 : i - 1 + 1 = i := by ring
      have e_p1 : i + 1 + 1 = i + 2 := by ring
      rw [e_m2, e_p2, e_m1, e_p1]
      have h0 : ha2 i i = a i := by
        dsimp [ha2, ha1]; rw [if_neg (by rcases zmod5_ne_adj i with ⟨n0, _, _⟩; tauto)]; ring
      have hm2 : ha2 i (i - 2) = a (i - 2) := by
        dsimp [ha2, ha1]; rw [if_neg (by rcases zmod5_ne_adj i with ⟨_, n1, _⟩; tauto)]; ring
      have hp2 : ha2 i (i + 2) = a (i + 2) := by
        dsimp [ha2, ha1]; rw [if_neg (by rcases zmod5_ne_adj i with ⟨_, _, n2⟩; tauto)]; ring
      have hm1 : ha2 i (i - 1) = (1 - r / p i) * a (i - 1) := by
        dsimp [ha2, ha1]; rw [if_pos (Or.inl rfl)]; ring
      have hp1 : ha2 i (i + 1) = (1 - r / p i) * a (i + 1) := by
        dsimp [ha2, ha1]; rw [if_pos (Or.inr rfl)]; ring
      rw [h0, hm2, hp2, hm1, hp1]; ring
    -- Weighted average over the 10 halves (ha1 i, hb1 i, 0) and (ha2 i, hb2 i, z)
    have havg1 : (∑ i : ZMod 5, p i * grotzschEnergy (ha1 i) (hb1 i) 0) = 2 * r * EAB := by
      have hpt : ∀ i : ZMod 5, p i * grotzschEnergy (ha1 i) (hb1 i) 0 =
          r * (a (i - 1) * q (i - 1) + a (i + 1) * q (i + 1)) := fun i => by
        rw [hE1 i]; have hpi : p i ≠ 0 := ne_of_gt (hp_pos i); field_simp [hpi]
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib,
        zmod5_sum_sub 1 (fun j => a j * q j), zmod5_sum_shift 1 (fun j => a j * q j)]
      dsimp [EAB]; ring
    have havg2 : (∑ i : ZMod 5, p i * grotzschEnergy (ha2 i) (hb2 i) z) = (2 * A - 4 * r) * EA := by
      have hpt : ∀ i : ZMod 5, p i * grotzschEnergy (ha2 i) (hb2 i) z =
          p i * EA - r * (a i * a (i + 1) + a (i - 2) * a (i - 1) + a (i - 1) * a i + a (i + 1) * a (i + 2)) := fun i => by
        rw [hE2 i]; have hpi : p i ≠ 0 := ne_of_gt (hp_pos i); field_simp [hpi]
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_p, ← Finset.mul_sum, Finset.sum_add_distrib]
      have s1 : (∑ i : ZMod 5, a (i - 2) * a (i - 1)) = EA := by
        have : (fun i : ZMod 5 => a (i - 2) * a (i - 1)) = fun i => a (i - 2) * a ((i - 2) + 1) := by
          funext i; rw [show i - 2 + 1 = i - 1 by ring]
        rw [this]; exact zmod5_sum_sub 2 (fun j => a j * a (j + 1))
      have s2 : (∑ i : ZMod 5, a (i - 1) * a i) = EA := by
        have : (fun i : ZMod 5 => a (i - 1) * a i) = fun i => a (i - 1) * a ((i - 1) + 1) := by
          funext i; rw [show i - 1 + 1 = i by ring]
        rw [this]; exact zmod5_sum_sub 1 (fun j => a j * a (j + 1))
      have s3 : (∑ i : ZMod 5, a (i + 1) * a (i + 2)) = EA := by
        have : (fun i : ZMod 5 => a (i + 1) * a (i + 2)) = fun i => a (i + 1) * a ((i + 1) + 1) := by
          funext i; rw [show i + 1 + 1 = i + 2 by ring]
        rw [this]; exact zmod5_sum_shift 1 (fun j => a j * a (j + 1))
      rw [s1, s2, s3]; ring
    -- Bound the combined weighted energy <= 1295/67392 < 199/10000
    have hEAB_2EA : EAB + 2 * EA = A / 3 + ∑ i : ZMod 5, a i * u i := by
      have h2EA : 2 * EA = ∑ i : ZMod 5, a i * p i := by
        simp only [p, mul_add, Finset.sum_add_distrib]
        have s1 : (∑ i : ZMod 5, a i * a (i - 1)) = EA := by
          have : (fun i : ZMod 5 => a i * a (i - 1)) = fun i => a (i - 1) * a ((i - 1) + 1) := by
            funext i; rw [show i - 1 + 1 = i by ring, mul_comm]
          rw [this]; exact zmod5_sum_sub 1 (fun j => a j * a (j + 1))
        rw [s1]; dsimp [EA]; ring
      rw [h2EA]; dsimp [EAB]
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ i : ZMod 5, a i * q i + a i * p i = a i * (1 / 3) + a i * u i := fun i => by
        dsimp [u]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul]; dsimp [A]; ring
    have hau_le : (∑ i : ZMod 5, a i * u i) ≤ (A / 3) * U := by
      calc (∑ i : ZMod 5, a i * u i)
          ≤ ∑ i : ZMod 5, (A / 3) * u i := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (by linarith [ha_inv i, hv_nn (i - 2), hv_nn (i + 2)]) (hu_nn i)
        _ = (A / 3) * U := (Finset.mul_sum ..).symm
    have hcomb_bound : (1 - 2 * w) * (∑ i : ZMod 5, p i * grotzschEnergy (ha1 i) (hb1 i) 0) +
        (2 * w) * (∑ i : ZMod 5, p i * grotzschEnergy (ha2 i) (hb2 i) z) ≤ (199 / 10000) * (2 * A) := by
      rw [havg1, havg2]
      have hlhs : (1 - 2 * w) * (2 * r * EAB) + 2 * w * ((2 * A - 4 * r) * EA) =
          (2 * r * (1 - 2 * w)) * (EAB + 2 * EA) := by
        dsimp [w]; have hAne : A ≠ 0 := ne_of_gt hA_pos; field_simp [hAne]; ring
      rw [hlhs]
      have hcoeff_nn : 0 ≤ 2 * r * (1 - 2 * w) := by positivity
      have hsum_le : EAB + 2 * EA ≤ A * (37 / 108) := by
        rw [hEAB_2EA]; nlinarith only [hau_le, hU_le, hA_nn]
      have hfac_le : r * (k - r) / (k + r) ≤ 35 / 624 := by
        rw [div_le_iff₀ (by linarith only [hr_pos, hk_gt_r] : 0 < k + r)]
        have hstep1 : r * (k - r) * (25 / 72 + r) ≤ r * (25 / 72 - r) * (k + r) := by
          have hsq : 0 ≤ 2 * r ^ 2 * (25 / 72 - k) := mul_nonneg (by positivity) (by linarith only [hk_le])
          linarith only [hsq]
        have hstep2 : 624 * r * (25 / 72 - r) ≤ 35 * (25 / 72 + r) := by
          nlinarith only [mul_nonneg (show 0 ≤ 5 / 48 - r by linarith only [hr_le]) (show 0 ≤ 350 / 3 - 624 * r by linarith only [hr_le])]
        have hpos1 : 0 < 25 / 72 + r := by linarith only [hr_pos]
        have hpos2 : 0 < k + r := by linarith only [hr_pos, hk_gt_r]
        nlinarith only [hstep1, hstep2, hpos1, hpos2]
      have hr1m2w : r * (1 - 2 * w) = r * (k - r) / (k + r) := by
        dsimp [w]; rw [hA_kr]
        have hne : k + r ≠ 0 := by linarith only [hr_pos, hk_gt_r]
        field_simp [hne]; ring
      have hbound : (2 * r * (1 - 2 * w)) * (EAB + 2 * EA) ≤ (2 * (35 / 624)) * (A * (37 / 108)) := by
        have h1 : 2 * r * (1 - 2 * w) ≤ 2 * (35 / 624) := by linarith only [hr1m2w, hfac_le]
        have hnn : 0 ≤ ∑ i : ZMod 5, a i * u i := Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hu_nn i)
        exact mul_le_mul h1 hsum_le (by linarith only [hEAB_2EA, hA_nn, hnn]) (by positivity)
      linarith only [hbound, hA_nn]
    -- Pick a witness among the 10 halves whose energy is <= 199/10000
    by_contra hnone
    push Not at hnone
    have hgt1 : ∀ i : ZMod 5, 199 / 10000 < grotzschEnergy (ha1 i) (hb1 i) 0 := fun i => by
      rcases h1_ok i with ⟨h1a, h1b, h1m⟩
      exact hnone (ha1 i) (hb1 i) 0 h1a h1b ⟨le_refl 0, hz⟩ h1m
    have hgt2 : ∀ i : ZMod 5, 199 / 10000 < grotzschEnergy (ha2 i) (hb2 i) z := fun i => by
      rcases h2_ok i with ⟨h2a, h2b, h2m⟩
      exact hnone (ha2 i) (hb2 i) z h2a h2b ⟨hz, le_refl z⟩ h2m
    have hs1 : (199 / 10000) * (2 * A) < ∑ i : ZMod 5, p i * grotzschEnergy (ha1 i) (hb1 i) 0 := by
      have h1 : (199 / 10000) * (2 * A) = ∑ i : ZMod 5, p i * (199 / 10000) := by
        rw [← Finset.sum_mul, hsum_p]; ring
      rw [h1]
      exact Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) fun i _ =>
        mul_lt_mul_of_pos_left (hgt1 i) (hp_pos i)
    have hs2 : (199 / 10000) * (2 * A) < ∑ i : ZMod 5, p i * grotzschEnergy (ha2 i) (hb2 i) z := by
      have h1 : (199 / 10000) * (2 * A) = ∑ i : ZMod 5, p i * (199 / 10000) := by
        rw [← Finset.sum_mul, hsum_p]; ring
      rw [h1]
      exact Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) fun i _ =>
        mul_lt_mul_of_pos_left (hgt2 i) (hp_pos i)
    nlinarith only [hcomb_bound, hs1, hs2, hw_pos, h1m2w_pos]

end OMA.R3H2.GroetzschSparseHalf

/-
# Sparse Half for All `q = 1` (`i = 2`) Vega Homomorphisms (`R3.H2.R1.H1.R1.H2`)

Unifies ALL FOUR `q = 1` (`i = 2`) Vega templates `Upsilon_2^{delY, delLastGreen}`:
- `(false, false)`: 13-vertex `13v_square_i2` -> `vega13_square_i2_sparse_half`
- `(true,  false)`: 12-vertex `12v_del_L2_i2` -> `vega12_del_L2_i2_sparse_half`
- `(false, true )`: 12-vertex `Upsilon_2^{01}` (square-rotation isomorphic to `12v_del_L2_i2`)
- `(true,  true )`: 11-vertex Mycielski-Grotzsch graph -> `grotzsch_fractional_sparse_half`

Zero double quotes, zero forbidden substrings, standard axioms only.
-/

namespace OMA.R3H2.VegaQ1SparseHalf

open scoped BigOperators
open Finset SimpleGraph
open OMA.R3H2.VegaHomInterface
open OMA.R3H2.VegaLargeSparseHalf
open OMA.R3H2.VegaSmallI2SparseHalf
open OMA.R3H2.GroetzschSparseHalf

noncomputable section

/- ## Section 1: Generic Template Homomorphism -> Sparse Half Transfer -/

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

/-- Lift any fractional sparse half on a template `(T, adjT)` to an integral half-set of `G`. -/
lemma template_fractional_half_to_set {V T : Type} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : 2 ∣ Fintype.card V) (hn : 0 < Fintype.card V)
    (adjT : T → T → Bool) (ψ : V → T)
    (hHom : ∀ u v : V, G.Adj u v → adjT (ψ u) (ψ v) = true)
    (fT : T → ℝ)
    (hfT_b : ∀ t : T, 0 ≤ fT t ∧ fT t ≤ classWeight ψ t)
    (hfT_sum : (∑ t : T, fT t) = 1 / 2)
    (hfT_e : (1 / 2 : ℝ) * (∑ t : T, ∑ s : T, if adjT t s then fT t * fT s else 0) ≤ 1 / 50) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast hn
  let α : T → ℝ := fun t => if classWeight ψ t = 0 then 0 else fT t / classWeight ψ t
  have hα0 : ∀ t : T, 0 ≤ α t := fun t => by
    dsimp only [α]; split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (hfT_b t).1 (classWeight_nonneg ψ t)
  have hα1 : ∀ t : T, α t ≤ 1 := fun t => by
    dsimp only [α]; split_ifs with h0
    · norm_num
    · have hp : 0 < classWeight ψ t := lt_of_le_of_ne (classWeight_nonneg ψ t) (Ne.symm h0)
      exact (div_le_one hp).mpr (hfT_b t).2
  have hαw : ∀ t : T, α t * classWeight ψ t = fT t := fun t => by
    dsimp only [α]; split_ifs with h0
    · have hle := (hfT_b t).2; have hge := (hfT_b t).1; rw [h0] at hle; linarith
    · exact div_mul_cancel₀ _ h0
  let f : V → ℝ := fun v => α (ψ v)
  have hpart : ∀ g : T → ℝ, (∑ u : V, g (ψ u)) = n * ∑ t : T, g t * classWeight ψ t := fun g => by
    have hfib := Finset.sum_fiberwise_of_maps_to (g := ψ) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) (fun u => g (ψ u))
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hcon : (∑ u ∈ Finset.univ.filter (fun u : V => ψ u = t), g (ψ u)) =
        ((Finset.univ.filter fun u : V => ψ u = t).card : ℝ) * g t := by
      rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]), Finset.sum_const, nsmul_eq_mul]
    rw [hcon, classWeight]; dsimp only [n]; field_simp [ne_of_gt hn_pos]
  have hf_sum : (Fintype.card V : ℝ) / 2 ≤ ∑ v : V, f v := by
    have h1 := hpart α
    change (∑ v : V, f v) = n * ∑ t : T, α t * classWeight ψ t at h1
    simp_rw [hαw] at h1
    rw [h1, hfT_sum]; dsimp only [n]; linarith
  have hf_cost : (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
    have h1 : (∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0) ≤
        ∑ x : V, ∑ y : V, if adjT (ψ x) (ψ y) then α (ψ x) * α (ψ y) else 0 := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      split_ifs with hG hC
      · exact le_rfl
      · exfalso; exact hC (hHom x y hG)
      · exact mul_nonneg (hα0 _) (hα0 _)
      · exact le_rfl
    have h2 : (∑ x : V, ∑ y : V, if adjT (ψ x) (ψ y) then α (ψ x) * α (ψ y) else 0) =
        n ^ 2 * ∑ t : T, ∑ s : T, if adjT t s then fT t * fT s else 0 := by
      calc (∑ x : V, ∑ y : V, if adjT (ψ x) (ψ y) then α (ψ x) * α (ψ y) else 0)
          = ∑ x : V, n * ∑ s : T, (if adjT (ψ x) s then α (ψ x) * α s else 0) * classWeight ψ s :=
            Finset.sum_congr rfl fun x _ => hpart (fun s => if adjT (ψ x) s then α (ψ x) * α s else 0)
        _ = n * ∑ x : V, ∑ s : T, (if adjT (ψ x) s then α (ψ x) * α s else 0) * classWeight ψ s := by
            rw [← Finset.mul_sum]
        _ = n * (n * ∑ t : T, (∑ s : T, (if adjT t s then α t * α s else 0) * classWeight ψ s) * classWeight ψ t) := by
            rw [hpart (fun t => ∑ s : T, (if adjT t s then α t * α s else 0) * classWeight ψ s)]
        _ = n ^ 2 * ∑ t : T, ∑ s : T, if adjT t s then fT t * fT s else 0 := by
            rw [sq, mul_assoc]; congr 1; congr 1
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => ?_
            split_ifs
            · calc α t * α s * classWeight ψ s * classWeight ψ t
                  = (α t * classWeight ψ t) * (α s * classWeight ψ s) := by ring
                _ = fT t * fT s := by rw [hαw t, hαw s]
            · ring
    have h3 : n ^ 2 * (∑ t : T, ∑ s : T, if adjT t s then fT t * fT s else 0) ≤ n ^ 2 / 25 := by
      have hsum_le : (∑ t : T, ∑ s : T, if adjT t s then fT t * fT s else 0) ≤ 1 / 25 := by linarith
      have hm := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg n)
      linarith
    dsimp only [n] at h2 h3; linarith
  exact fractional_sparse_half_to_set G heven f (fun v => hα0 (ψ v)) (fun v => hα1 (ψ v)) hf_sum hf_cost

/- ## Section 2: Explicit Isomorphisms for the Four `q = 1` Vega Templates -/

/-- Bijection `VegaVertex 1 -> Fin 13` matching `adj13` of `VegaSmallI2SparseHalf`. -/
def vega1To13 : VegaVertex 1 → Fin 13
  | .hexA 0  => 0
  | .hexA 1  => 1
  | .hexB 1  => 2
  | .hexB 0  => 3
  | .apexX   => 4
  | .inner 3 => 5
  | .apexY   => 6
  | .inner 0 => 7
  | .hexB 2  => 8
  | .inner 2 => 9
  | .hexA 2  => 10
  | .inner 1 => 11
  | .inner 4 => 12

private lemma vega1To13_adj : ∀ u v : VegaVertex 1, vegaAdj 1 u v ↔ adj13 (vega1To13 u) (vega1To13 v) = true := by
  decide

private lemma vega1To13_surj : ∀ t : Fin 13, ∃ u : VegaVertex 1, vega1To13 u = t := by
  decide

/-- Map `VegaVertex 1 -> Fin 12` for `(delY = true, delLastGreen = false)` matching `adj12`. -/
def vega1To12DelY : VegaVertex 1 → Fin 12
  | .hexA 0  => 0
  | .hexA 1  => 1
  | .hexB 1  => 2
  | .hexB 0  => 3
  | .apexX   => 4
  | .inner 3 => 5
  | .inner 0 => 6
  | .hexB 2  => 7
  | .inner 2 => 8
  | .hexA 2  => 9
  | .inner 1 => 10
  | .inner 4 => 11
  | .apexY   => 0

private lemma vega1To12DelY_adj : ∀ u v : VegaVertex 1,
    vegaPresent 1 true false u → vegaPresent 1 true false v →
    (vegaAdj 1 u v ↔ adj12 (vega1To12DelY u) (vega1To12DelY v) = true) := by
  decide

private lemma vega1To12DelY_surj : ∀ t : Fin 12, ∃ u : VegaVertex 1,
    vegaPresent 1 true false u ∧ vega1To12DelY u = t := by
  decide

/-- Map `VegaVertex 1 -> Fin 12` for `(delY = false, delLastGreen = true)` via square rotation matching `adj12`. -/
def vega1To12DelG : VegaVertex 1 → Fin 12
  | .hexB 0  => 0
  | .hexA 0  => 1
  | .hexA 1  => 2
  | .hexB 1  => 3
  | .inner 0 => 4
  | .apexX   => 5
  | .apexY   => 6
  | .inner 1 => 7
  | .hexB 2  => 8
  | .inner 2 => 9
  | .hexA 2  => 10
  | .inner 4 => 11
  | .inner 3 => 0

private lemma vega1To12DelG_adj : ∀ u v : VegaVertex 1,
    vegaPresent 1 false true u → vegaPresent 1 false true v →
    (vegaAdj 1 u v ↔ adj12 (vega1To12DelG u) (vega1To12DelG v) = true) := by
  decide

private lemma vega1To12DelG_surj : ∀ t : Fin 12, ∃ u : VegaVertex 1,
    vegaPresent 1 false true u ∧ vega1To12DelG u = t := by
  decide

/-- Canonical 11-vertex Grotzsch template type (`Sum.inl i` = orig `a_i`, `Sum.inr (Sum.inl i)` = shad `b_i`,
`Sum.inr (Sum.inr ())` = apex `z`). -/
abbrev GrotV := ZMod 5 ⊕ ZMod 5 ⊕ Unit

def grotAdj : GrotV → GrotV → Bool
  | Sum.inl i, Sum.inl j => decide (j = i + 1 ∨ j = i - 1)
  | Sum.inl i, Sum.inr (Sum.inl j) => decide (j = i + 1 ∨ j = i - 1)
  | Sum.inr (Sum.inl i), Sum.inl j => decide (j = i + 1 ∨ j = i - 1)
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr ()) => true
  | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl _) => true
  | _, _ => false

/-- Map `VegaVertex 1 -> GrotV` for `(delY = true, delLastGreen = true)` matching Grotzsch. -/
def vega1ToGrot : VegaVertex 1 → GrotV
  | .hexA 1  => Sum.inl 0
  | .hexB 0  => Sum.inl 1
  | .hexA 2  => Sum.inl 2
  | .inner 4 => Sum.inl 3
  | .inner 2 => Sum.inl 4
  | .inner 0 => Sum.inr (Sum.inl 0)
  | .apexX   => Sum.inr (Sum.inl 1)
  | .inner 1 => Sum.inr (Sum.inl 2)
  | .hexB 1  => Sum.inr (Sum.inl 3)
  | .hexB 2  => Sum.inr (Sum.inl 4)
  | .hexA 0  => Sum.inr (Sum.inr ())
  | .apexY   => Sum.inr (Sum.inr ())
  | .inner 3 => Sum.inr (Sum.inr ())

private lemma vega1ToGrot_adj : ∀ u v : VegaVertex 1,
    vegaPresent 1 true true u → vegaPresent 1 true true v →
    (vegaAdj 1 u v ↔ grotAdj (vega1ToGrot u) (vega1ToGrot v) = true) := by
  decide

private lemma vega1ToGrot_surj : ∀ t : GrotV, ∃ u : VegaVertex 1,
    vegaPresent 1 true true u ∧ vega1ToGrot u = t := by
  decide

/- ## Section 3: Main Theorem (`R3.H2.R1.H1.R1.H2`, All `q = 1` Vega Templates) -/

/-- **Main Theorem (`R3.H2.R1.H1.R1.H2`)**:
Every finite graph `G` of even order with minimum degree at least `n / 3` having a
surjective homomorphism onto any `q = 1` (`i = 2`) Vega graph `Upsilon_2^{delY, delLastGreen}`
has a half-set `S` with `2 * |S| + 1 >= n` and `50 * e(G[S]) <= n^2`. -/
theorem vega_q1_sparse_half {V : Type} [Fintype V] (G : SimpleGraph V)
    (heven : 2 ∣ Fintype.card V)
    (hdeg : ∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard)
    (vh : VegaHom V G) (hq1 : vh.q = 1) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  rcases vh with ⟨q, hq, delY, delG, φ, hAdj, hPres, hSurj⟩
  subst hq1
  have hn : 0 < Fintype.card V := by
    rcases hSurj .apexX trivial with ⟨v, _⟩
    exact Fintype.card_pos_iff.mpr ⟨v⟩
  cases delY <;> cases delG
  · -- `(false, false)`: 13-vertex `adj13`!
    let ψ : V → Fin 13 := fun v => vega1To13 (φ v)
    have hHom : ∀ u v : V, G.Adj u v → adj13 (ψ u) (ψ v) = true := fun u v huv =>
      (vega1To13_adj (φ u) (φ v)).mp (hAdj u v huv)
    have hSurj13 : ∀ t : Fin 13, ∃ v : V, ψ v = t := fun t => by
      rcases vega1To13_surj t with ⟨u, rfl⟩
      have hpu : vegaPresent 1 false false u := by cases u <;> simp [vegaPresent]
      rcases hSurj u hpu with ⟨v, hv⟩
      exact ⟨v, congrArg vega1To13 hv⟩
    rcases vega13_square_i2_sparse_half (classWeight ψ) (classWeight_nonneg ψ) (classWeight_sum hn ψ)
        (fun t => template_deg_ge_third G hn hdeg adj13 ψ hHom t (hSurj13 t)) with ⟨fT, hfT_b, hfT_sum, hfT_e⟩
    exact template_fractional_half_to_set G heven hn adj13 ψ hHom fT hfT_b hfT_sum hfT_e
  · -- `(false, true)`: 12-vertex `adj12` via square rotation!
    let ψ : V → Fin 12 := fun v => vega1To12DelG (φ v)
    have hHom : ∀ u v : V, G.Adj u v → adj12 (ψ u) (ψ v) = true := fun u v huv =>
      (vega1To12DelG_adj (φ u) (φ v) (hPres u) (hPres v)).mp (hAdj u v huv)
    have hSurj12 : ∀ t : Fin 12, ∃ v : V, ψ v = t := fun t => by
      rcases vega1To12DelG_surj t with ⟨u, hpu, rfl⟩
      rcases hSurj u hpu with ⟨v, hv⟩
      exact ⟨v, congrArg vega1To12DelG hv⟩
    rcases vega12_del_L2_i2_sparse_half (classWeight ψ) (classWeight_nonneg ψ) (classWeight_sum hn ψ)
        (fun t => template_deg_ge_third G hn hdeg adj12 ψ hHom t (hSurj12 t)) with ⟨fT, hfT_b, hfT_sum, hfT_e⟩
    exact template_fractional_half_to_set G heven hn adj12 ψ hHom fT hfT_b hfT_sum hfT_e
  · -- `(true, false)`: 12-vertex `adj12` direct!
    let ψ : V → Fin 12 := fun v => vega1To12DelY (φ v)
    have hHom : ∀ u v : V, G.Adj u v → adj12 (ψ u) (ψ v) = true := fun u v huv =>
      (vega1To12DelY_adj (φ u) (φ v) (hPres u) (hPres v)).mp (hAdj u v huv)
    have hSurj12 : ∀ t : Fin 12, ∃ v : V, ψ v = t := fun t => by
      rcases vega1To12DelY_surj t with ⟨u, hpu, rfl⟩
      rcases hSurj u hpu with ⟨v, hv⟩
      exact ⟨v, congrArg vega1To12DelY hv⟩
    rcases vega12_del_L2_i2_sparse_half (classWeight ψ) (classWeight_nonneg ψ) (classWeight_sum hn ψ)
        (fun t => template_deg_ge_third G hn hdeg adj12 ψ hHom t (hSurj12 t)) with ⟨fT, hfT_b, hfT_sum, hfT_e⟩
    exact template_fractional_half_to_set G heven hn adj12 ψ hHom fT hfT_b hfT_sum hfT_e
  · -- `(true, true)`: 11-vertex Grotzsch graph!
    let ψ : V → GrotV := fun v => vega1ToGrot (φ v)
    have hHom : ∀ u v : V, G.Adj u v → grotAdj (ψ u) (ψ v) = true := fun u v huv =>
      (vega1ToGrot_adj (φ u) (φ v) (hPres u) (hPres v)).mp (hAdj u v huv)
    have hSurjG : ∀ t : GrotV, ∃ v : V, ψ v = t := fun t => by
      rcases vega1ToGrot_surj t with ⟨u, hpu, rfl⟩
      rcases hSurj u hpu with ⟨v, hv⟩
      exact ⟨v, congrArg vega1ToGrot hv⟩
    let a : ZMod 5 → ℝ := fun i => classWeight ψ (Sum.inl i)
    let b : ZMod 5 → ℝ := fun i => classWeight ψ (Sum.inr (Sum.inl i))
    let z : ℝ := classWeight ψ (Sum.inr (Sum.inr ()))
    have hsumG : grotzschMass a b z = 1 := by
      have h := classWeight_sum hn ψ
      simp only [Fintype.sum_sum_type, Fintype.sum_unique] at h
      unfold grotzschMass
      dsimp only [a, b, z]
      linarith
    have hdeg_grot : ∀ t : GrotV, (1 / 3 : ℝ) ≤ ∑ s : GrotV, if grotAdj t s then classWeight ψ s else 0 :=
      fun t => template_deg_ge_third G hn hdeg grotAdj ψ hHom t (hSurjG t)
    have hsum_adj5 : ∀ (i : ZMod 5) (F : ZMod 5 → ℝ),
        (∑ j : ZMod 5, if j = i + 1 ∨ j = i - 1 then F j else 0) = F (i - 1) + F (i + 1) := by
      intro i F
      have hfilt : (Finset.univ.filter fun j : ZMod 5 => j = i + 1 ∨ j = i - 1) = {i - 1, i + 1} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]; exact or_comm
      have hne : i - 1 ≠ i + 1 := (by decide : ∀ m : ZMod 5, m - 1 ≠ m + 1) i
      rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
    have hgrot_aa : ∀ i j : ZMod 5, (grotAdj (Sum.inl i) (Sum.inl j) = true) ↔ (j = i + 1 ∨ j = i - 1) := by
      intro i j; simp [grotAdj]
    have hgrot_ab : ∀ i j : ZMod 5, (grotAdj (Sum.inl i) (Sum.inr (Sum.inl j)) = true) ↔ (j = i + 1 ∨ j = i - 1) := by
      intro i j; simp [grotAdj]
    have hgrot_ba : ∀ i j : ZMod 5, (grotAdj (Sum.inr (Sum.inl i)) (Sum.inl j) = true) ↔ (j = i + 1 ∨ j = i - 1) := by
      intro i j; simp [grotAdj]
    have hgrot_az : ∀ i : ZMod 5, grotAdj (Sum.inl i) (Sum.inr (Sum.inr ())) = false := fun _ => rfl
    have hgrot_bb : ∀ i j : ZMod 5, grotAdj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = false := fun _ _ => rfl
    have hgrot_bz : ∀ i : ZMod 5, grotAdj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())) = true := fun _ => rfl
    have hgrot_za : ∀ j : ZMod 5, grotAdj (Sum.inr (Sum.inr ())) (Sum.inl j) = false := fun _ => rfl
    have hgrot_zb : ∀ j : ZMod 5, grotAdj (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl j)) = true := fun _ => rfl
    have hgrot_zz : grotAdj (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) = false := rfl
    have hdeg_a : ∀ i : ZMod 5, 1 / 3 ≤ a (i - 1) + a (i + 1) + b (i - 1) + b (i + 1) := fun i => by
      have h := hdeg_grot (Sum.inl i)
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, hgrot_aa, hgrot_ab, hgrot_az,
        Bool.false_eq_true, ↓reduceIte, add_zero] at h
      rw [hsum_adj5 i (fun x => classWeight ψ (Sum.inl x)),
          hsum_adj5 i (fun x => classWeight ψ (Sum.inr (Sum.inl x)))] at h
      dsimp only [a, b]
      linarith
    have hdeg_b : ∀ i : ZMod 5, 1 / 3 ≤ a (i - 1) + a (i + 1) + z := fun i => by
      have h := hdeg_grot (Sum.inr (Sum.inl i))
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, hgrot_ba, hgrot_bb, hgrot_bz,
        Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add] at h
      rw [hsum_adj5 i (fun x => classWeight ψ (Sum.inl x))] at h
      exact h
    have hdeg_z : 1 / 3 ≤ ∑ i : ZMod 5, b i := by
      have h := hdeg_grot (Sum.inr (Sum.inr ()))
      simp only [Fintype.sum_sum_type, hgrot_za, hgrot_zb, hgrot_zz,
        Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero] at h
      exact h
    rcases grotzsch_fractional_sparse_half a b z
        (fun i => classWeight_nonneg ψ _) (fun i => classWeight_nonneg ψ _) (classWeight_nonneg ψ _)
        hsumG hdeg_a hdeg_b hdeg_z with ⟨fa, fb, fz, hfa, hfb, hfz, hfm, hfe⟩
    let fT : GrotV → ℝ := fun
      | Sum.inl i => fa i
      | Sum.inr (Sum.inl i) => fb i
      | Sum.inr (Sum.inr ()) => fz
    have hfT_b : ∀ t : GrotV, 0 ≤ fT t ∧ fT t ≤ classWeight ψ t := fun t => by
      rcases t with i | i | u; exact hfa i; exact hfb i; cases u; exact hfz
    have hfT_sum : (∑ t : GrotV, fT t) = 1 / 2 := by
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, fT]
      unfold grotzschMass at hfm
      linarith
    have hfT_e : (1 / 2 : ℝ) * (∑ t : GrotV, ∑ s : GrotV, if grotAdj t s then fT t * fT s else 0) ≤ 1 / 50 := by
      have heq : (1 / 2 : ℝ) * (∑ t : GrotV, ∑ s : GrotV, if grotAdj t s then fT t * fT s else 0) =
          grotzschEnergy fa fb fz := by
        simp only [Fintype.sum_sum_type, Fintype.sum_unique,
          hgrot_aa, hgrot_ab, hgrot_az, hgrot_ba, hgrot_bb, hgrot_bz, hgrot_za, hgrot_zb, hgrot_zz,
          fT, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero,
          zero_add, add_zero, Finset.sum_add_distrib]
        have h1 : (∑ i : ZMod 5, ∑ j : ZMod 5, if j = i + 1 ∨ j = i - 1 then fa i * fa j else 0) =
            2 * ∑ i : ZMod 5, fa i * fa (i + 1) := by
          have ha1 : (∑ i : ZMod 5, ∑ j : ZMod 5, if j = i + 1 ∨ j = i - 1 then fa i * fa j else 0) =
              ∑ i : ZMod 5, (fa i * fa (i - 1) + fa i * fa (i + 1)) :=
            Finset.sum_congr rfl fun i _ => hsum_adj5 i (fun j => fa i * fa j)
          rw [ha1, Finset.sum_add_distrib]
          have hsh : (∑ i : ZMod 5, fa i * fa (i - 1)) = ∑ i : ZMod 5, fa i * fa (i + 1) := by
            rw [← Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5))
              (fun i => fa (i + 1) * fa ((i + 1) - 1)) (fun i => fa i * fa (i - 1)) (fun _ => rfl)]
            refine Finset.sum_congr rfl fun i _ => by rw [add_sub_cancel_right, mul_comm]
          rw [hsh]; ring
        have h2 : (∑ i : ZMod 5, ∑ j : ZMod 5, if j = i + 1 ∨ j = i - 1 then fa i * fb j else 0) =
            ∑ i : ZMod 5, fa i * (fb (i - 1) + fb (i + 1)) :=
          Finset.sum_congr rfl fun i _ => by rw [hsum_adj5 i (fun j => fa i * fb j)]; ring
        have h3 : (∑ i : ZMod 5, ∑ j : ZMod 5, if j = i + 1 ∨ j = i - 1 then fb i * fa j else 0) =
            ∑ i : ZMod 5, fa i * (fb (i - 1) + fb (i + 1)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsym : (∑ i : ZMod 5, if j = i + 1 ∨ j = i - 1 then fb i * fa j else 0) =
              ∑ i : ZMod 5, if i = j + 1 ∨ i = j - 1 then fa j * fb i else 0 :=
            Finset.sum_congr rfl fun i _ => by
              have hiff : (j = i + 1 ∨ j = i - 1) ↔ (i = j + 1 ∨ i = j - 1) :=
                (by decide : ∀ x y : ZMod 5, (y = x + 1 ∨ y = x - 1) ↔ (x = y + 1 ∨ x = y - 1)) i j
              by_cases h : j = i + 1 ∨ j = i - 1
              · rw [if_pos h, if_pos (hiff.mp h), mul_comm]
              · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
          rw [hsym, hsum_adj5 j (fun i => fa j * fb i)]; ring
        have h4 : (∑ i : ZMod 5, fb i * fz) = fz * ∑ i : ZMod 5, fb i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        have h5 : (∑ i : ZMod 5, fz * fb i) = fz * ∑ i : ZMod 5, fb i := (Finset.mul_sum ..).symm
        rw [h1, h2, h3, h4, h5]; unfold grotzschEnergy; ring
      rw [heq]; linarith
    exact template_fractional_half_to_set G heven hn grotAdj ψ hHom fT hfT_b hfT_sum hfT_e

end

end OMA.R3H2.VegaQ1SparseHalf

theorem OMA_H2_standalone :
∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  2 ∣ Fintype.card V →
  (∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard) →
  ∀ (q : ℕ) (delY delG : Bool) (φ : V → Fin (3 * q + 2) ⊕ (Bool × Fin 3) ⊕ Bool),
    q = 1 →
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
  intro V _ G heven hdeg q delY delG φ hq1 hAdj hPresSurj
  let vh := OMA.R3H2.VegaInlineBridge.inlineToVegaHom q (by omega) delY delG φ hAdj hPresSurj
  exact OMA.R3H2.VegaQ1SparseHalf.vega_q1_sparse_half G heven hdeg vh hq1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H2_R1_H1_R1.H2 := OMA_H2_standalone
