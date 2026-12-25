import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1.R1 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R1.H1
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R1
open Turing Finset
open scoped BigOperators

/-- Unshifted clean detectors have small uniform acceptance. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
    p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
  let pack := fun (d : ℕ) (y : ℕ → ℕ) =>
    (List.range (2*d)).flatMap fun i => List.ofFn fun j : Fin d => (y i).testBit j.val
  let col := fun (d : ℕ) (x : List Bool) (i : ℕ) =>
    ∑ j ∈ range d, ((x.drop (2*d))[i*d+j]?.getD false).toNat * 2^j
  ∀ (D : ℕ × List Bool × List Bool × List Bool → Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) D) →
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) (fun p => !D p)) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      let d := n.sqrt / 2
      let r := 2*d
      let q : ℕ := 2^d
      let Seeds := Fin q × (Fin r → Fin (q / (8*r) + 1))
      let obs := fun (z : (Fin n → Bool) × (Fin (coins.eval n) → Bool)) (θ : Seeds) (j : ℕ) =>
        let x := List.ofFn z.1
        let e := fun i => if hi : i < r then (θ.2 ⟨i,hi⟩).val else 0
        D (n, x, List.ofFn z.2, pack d (fun i =>
          θ.1.val * col d x i + e i + if i = j then q/2 else 0))
      let packZ := fun b : Fin (2*d) → ZMod (2^d) =>
        (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten
      let base := fun (z : (Fin n → Bool) × (Fin (coins.eval n) → Bool)) (j : ℕ) =>
        𝔼 b : (Fin (2*d) → ZMod (2^d)),
          ((D (n, List.ofFn z.1, List.ofFn z.2,
            packZ (b + fun i : Fin (2*d) =>
              if i.val = j then ((q/2 : ℕ) : ZMod (2^d)) else 0))).toNat : ℚ)
      (∀ z θ, obs z θ r = false) →
        (𝔼 z : ((Fin n → Bool) × (Fin (coins.eval n) → Bool)), base z r) < 1 / (n : ℚ)^k

/-- Every coordinate shift has small modular advantage, with one threshold for all shifts. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
    p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
  let pack := fun (d : ℕ) (y : ℕ → ℕ) =>
    (List.range (2*d)).flatMap fun i => List.ofFn fun j : Fin d => (y i).testBit j.val
  let col := fun (d : ℕ) (x : List Bool) (i : ℕ) =>
    ∑ j ∈ range d, ((x.drop (2*d))[i*d+j]?.getD false).toNat * 2^j
  ∀ (D : ℕ × List Bool × List Bool × List Bool → Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) D) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      let d := n.sqrt / 2
      let r := 2*d
      let q : ℕ := 2^d
      let Seeds := Fin q × (Fin r → Fin (q / (8*r) + 1))
      let obs := fun (z : (Fin n → Bool) × (Fin (coins.eval n) → Bool)) (θ : Seeds) (j : ℕ) =>
        let x := List.ofFn z.1
        let e := fun i => if hi : i < r then (θ.2 ⟨i,hi⟩).val else 0
        D (n, x, List.ofFn z.2, pack d (fun i =>
          θ.1.val * col d x i + e i + if i = j then q/2 else 0))
      let packZ := fun b : Fin (2*d) → ZMod (2^d) =>
        (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten
      let base := fun (z : (Fin n → Bool) × (Fin (coins.eval n) → Bool)) (j : ℕ) =>
        𝔼 b : (Fin (2*d) → ZMod (2^d)),
          ((D (n, List.ofFn z.1, List.ofFn z.2,
            packZ (b + fun i : Fin (2*d) =>
              if i.val = j then ((q/2 : ℕ) : ZMod (2^d)) else 0))).toNat : ℚ)
      ∀ j < r, (𝔼 z : ((Fin n → Bool) × (Fin (coins.eval n) → Bool)),
        ((𝔼 θ : Seeds, (obs z θ j).toNat : ℚ) - base z j)) < 1 / (n : ℚ)^k

/-- Boolean complement closure and invariance of the uniform base under coordinate shifts. -/
def H3 : Prop :=
  ∀ (D : ℕ × List Bool × List Bool × List Bool → Bool),
    let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
      List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) D) →
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) (fun p => !D p)) ∧
    ∀ (n : ℕ) (coins : Polynomial ℕ) (j : ℕ),
      let d := n.sqrt / 2
      let r := 2*d
      let q : ℕ := 2^d
      let packZ := fun b : Fin (2*d) → ZMod (2^d) =>
        (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten
      let base := fun (z : (Fin n → Bool) × (Fin (coins.eval n) → Bool)) (j : ℕ) =>
        𝔼 b : (Fin (2*d) → ZMod (2^d)),
          ((D (n, List.ofFn z.1, List.ofFn z.2,
            packZ (b + fun i : Fin (2*d) =>
              if i.val = j then ((q/2 : ℕ) : ZMod (2^d)) else 0))).toNat : ℚ)
      (𝔼 z : ((Fin n → Bool) × (Fin (coins.eval n) → Bool)), base z j) =
        (𝔼 z : ((Fin n → Bool) × (Fin (coins.eval n) → Bool)), base z r)

/-- Finite aggregation of per-coordinate advantages into the registered natural-sum bound. -/
def H4 : Prop :=
  ∀ {Z Seeds : Type} [Fintype Z] [Fintype Seeds] [Nonempty Z] [Nonempty Seeds]
    (n k r : ℕ) (hn : 2 ≤ n) (hr : 0 < r)
    (obs : Z → Seeds → ℕ → Bool) (base : Z → ℕ → ℚ),
    (∀ j, (𝔼 z : Z, base z j) = (𝔼 z : Z, base z r)) →
    ((𝔼 z : Z, base z r) < 1 / (n : ℚ)^(k+1)) →
    (∀ j < r, (𝔼 z : Z, ((𝔼 θ : Seeds, (obs z θ j).toNat : ℚ) - base z j)) <
      1 / (n : ℚ)^(k+1)) →
    (∑ θ : Seeds, ∑ z : Z, ∑ j ∈ range r, (obs z θ j).toNat) * n^k <
      Fintype.card Z * Fintype.card Seeds * r

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1.H1 := by
  intro unshifted shifted transport aggregate D coins hD k
  unfold H3 at transport
  obtain ⟨hcomp, hbase⟩ := transport D hD
  unfold H1 at unshifted
  obtain ⟨N₁, hN₁⟩ := unshifted D coins hD hcomp (k+1)
  unfold H2 at shifted
  obtain ⟨N₂, hN₂⟩ := shifted D coins hD (k+1)
  refine ⟨max 16 (max N₁ N₂), ?_⟩
  intro n hn
  dsimp only
  intro clean
  let d := n.sqrt / 2
  let r := 2*d
  let q : ℕ := 2^d
  let Z := (Fin n → Bool) × (Fin (coins.eval n) → Bool)
  let Seeds := Fin q × (Fin r → Fin (q / (8*r) + 1))
  let pack := fun (d : ℕ) (y : ℕ → ℕ) =>
    (List.range (2*d)).flatMap fun i => List.ofFn fun j : Fin d => (y i).testBit j.val
  let packZ := fun b : Fin (2*d) → ZMod (2^d) =>
    (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten
  let col := fun (d : ℕ) (x : List Bool) (i : ℕ) =>
    ∑ j ∈ range d, ((x.drop (2*d))[i*d+j]?.getD false).toNat * 2^j
  let obs := fun (z : Z) (θ : Seeds) (j : ℕ) =>
    let x := List.ofFn z.1
    let e := fun i => if hi : i < r then (θ.2 ⟨i,hi⟩).val else 0
    D (n, x, List.ofFn z.2, pack d (fun i =>
      θ.1.val * col d x i + e i + if i = j then q/2 else 0))
  let base := fun (z : Z) (j : ℕ) =>
    𝔼 b : (Fin (2*d) → ZMod (2^d)),
      ((D (n, List.ofFn z.1, List.ofFn z.2,
        packZ (b + fun i : Fin (2*d) =>
          if i.val = j then ((q/2 : ℕ) : ZMod (2^d)) else 0))).toNat : ℚ)
  letI : Nonempty Z := ⟨⟨fun _ => false, fun _ => false⟩⟩
  letI : Nonempty Seeds := ⟨⟨⟨0, by positivity⟩, fun _ => 0⟩⟩
  have hsqrt : 4 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hr : 0 < r := by dsimp [r]; omega
  have h₁ := hN₁ n (by omega) clean
  have h₂ := hN₂ n (by omega)
  change (𝔼 z : Z, base z r) < 1 / (n : ℚ)^(k+1) at h₁
  change ∀ j < r, (𝔼 z : Z, ((𝔼 θ : Seeds, (obs z θ j).toNat : ℚ) - base z j)) <
    1 / (n : ℚ)^(k+1) at h₂
  have hbase' : ∀ j, (𝔼 z : Z, base z j) = (𝔼 z : Z, base z r) := by
    intro j
    exact hbase n coins j
  unfold H4 at aggregate
  have h := aggregate (Z := Z) (Seeds := Seeds) n k r (by omega) hr obs base hbase' h₁ h₂
  have hcard : Fintype.card Z = 2^(n + coins.eval n) := by simp [Z, pow_add]
  rw [hcard] at h
  change (∑ θ : Seeds, ∑ z : Z, ∑ j ∈ range r, (obs z θ j).toNat) * n^k <
    2^(n + coins.eval n) * Fintype.card Seeds * r
  exact h

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R1
