import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R1.H3.R1 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R1.H3
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1_H3_R1

open Finset Turing
open scoped BigOperators

/-- Positions whose current bit has enough fresh offset entropy. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
  ∀ (test : ℕ × List Bool × List Bool × List Bool → Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) test) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      let d := n.sqrt / 2
      let L := 2 ^ d / (16 * d) + 1
      ∀ i < 2 * d * d, ∀ l : Fin (2 * d), ∀ j : Fin d,
        i = l.val * d + j.val → 2 ^ j.val * n ^ k ≤ L →
      (𝔼 z : ((Fin n → Bool) × (Fin (coins.eval n) → Bool)),
        let x := List.ofFn z.1
        let a := x.drop (2 * d)
        let wt := fun i : Fin (2 * d) =>
          ∑ j ∈ range d, (a[i.val * d + j]?.getD false).toNat * 2 ^ j
        𝔼 s : ZMod (2 ^ d), 𝔼 e : (Fin (2 * d) → Fin (2 ^ d / (16 * d) + 1)),
          let b := fun j => s * (wt j : ZMod (2 ^ d)) + (e j).val
          let xs := (List.ofFn fun l => List.ofFn fun j : Fin d =>
            (b l).val.testBit j.val).flatten
          𝔼 u : Fin (2 * d * d) → Bool,
            let trial := List.ofFn u
            let win := test (n, x, List.ofFn z.2, xs.take i ++ trial.drop i)
            if (win == (trial[i]?.getD false == xs[i]?.getD false)) then (1 : ℚ) else 0)
          ≤ 1 / 2 + 1 / (n : ℚ) ^ k

/-- High-entropy positions in coordinate zero. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
  ∀ (test : ℕ × List Bool × List Bool × List Bool → Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) test) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      let d := n.sqrt / 2
      let L := 2 ^ d / (16 * d) + 1
      ∀ i < 2 * d * d, ∀ l : Fin (2 * d), ∀ j : Fin d,
        i = l.val * d + j.val → l.val = 0 → ¬2 ^ j.val * n ^ k ≤ L →
      (𝔼 z : ((Fin n → Bool) × (Fin (coins.eval n) → Bool)),
        let x := List.ofFn z.1
        let a := x.drop (2 * d)
        let wt := fun i : Fin (2 * d) =>
          ∑ j ∈ range d, (a[i.val * d + j]?.getD false).toNat * 2 ^ j
        𝔼 s : ZMod (2 ^ d), 𝔼 e : (Fin (2 * d) → Fin (2 ^ d / (16 * d) + 1)),
          let b := fun j => s * (wt j : ZMod (2 ^ d)) + (e j).val
          let xs := (List.ofFn fun l => List.ofFn fun j : Fin d =>
            (b l).val.testBit j.val).flatten
          𝔼 u : Fin (2 * d * d) → Bool,
            let trial := List.ofFn u
            let win := test (n, x, List.ofFn z.2, xs.take i ++ trial.drop i)
            if (win == (trial[i]?.getD false == xs[i]?.getD false)) then (1 : ℚ) else 0)
          ≤ 1 / 2 + 1 / (n : ℚ) ^ k

/-- High-entropy positions in every positive coordinate. -/
def H3 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
  ∀ (test : ℕ × List Bool × List Bool × List Bool → Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) test) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      let d := n.sqrt / 2
      let L := 2 ^ d / (16 * d) + 1
      ∀ i < 2 * d * d, ∀ l : Fin (2 * d), ∀ j : Fin d,
        i = l.val * d + j.val → 0 < l.val → ¬2 ^ j.val * n ^ k ≤ L →
      (𝔼 z : ((Fin n → Bool) × (Fin (coins.eval n) → Bool)),
        let x := List.ofFn z.1
        let a := x.drop (2 * d)
        let wt := fun i : Fin (2 * d) =>
          ∑ j ∈ range d, (a[i.val * d + j]?.getD false).toNat * 2 ^ j
        𝔼 s : ZMod (2 ^ d), 𝔼 e : (Fin (2 * d) → Fin (2 ^ d / (16 * d) + 1)),
          let b := fun j => s * (wt j : ZMod (2 ^ d)) + (e j).val
          let xs := (List.ofFn fun l => List.ofFn fun j : Fin d =>
            (b l).val.testBit j.val).flatten
          𝔼 u : Fin (2 * d * d) → Bool,
            let trial := List.ofFn u
            let win := test (n, x, List.ofFn z.2, xs.take i ++ trial.drop i)
            if (win == (trial[i]?.getD false == xs[i]?.getD false)) then (1 : ℚ) else 0)
          ≤ 1 / 2 + 1 / (n : ℚ) ^ k

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1.H3 := by
  intro low first positive test coins timed k
  obtain ⟨Nl, hl⟩ := low test coins timed k
  obtain ⟨Nf, hf⟩ := first test coins timed k
  obtain ⟨Np, hp⟩ := positive test coins timed k
  refine ⟨max (max Nl Nf) Np, ?_⟩
  intro n hn d i hi
  have hlo := hl n (by omega)
  have hzero := hf n (by omega)
  have hpos := hp n (by omega)
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    rw [hd0] at hi
    omega
  let x : Fin (2 * d * d) := ⟨i, hi⟩
  let p : Fin (2 * d) × Fin d := (finProdFinEquiv (m := 2 * d) (n := d)).symm x
  let l := p.1
  let j := p.2
  have hij : i = l.val * d + j.val := by
    have h := congrArg Fin.val
      ((finProdFinEquiv (m := 2 * d) (n := d)).apply_symm_apply x)
    change p.2.val + d * p.1.val = i at h
    dsimp only [l, j]
    rw [Nat.mul_comm d p.1.val] at h
    omega
  by_cases hcond : 2 ^ j.val * n ^ k ≤ 2 ^ d / (16 * d) + 1
  · exact hlo i hi l j hij hcond
  · by_cases hl0 : l.val = 0
    · exact hzero i hi l j hij hl0 hcond
    · exact hpos i hi l j hij (Nat.pos_of_ne_zero hl0) hcond

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1_H3_R1
