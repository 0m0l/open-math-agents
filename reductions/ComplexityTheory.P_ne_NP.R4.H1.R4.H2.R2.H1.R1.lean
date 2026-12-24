import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R1 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1
open Finset Turing
open scoped BigOperators

/-- The fixed-width binary representation preserves the uniform measure. -/
def H1 : Prop :=
  ∀ (d : ℕ) (vote : List Bool → ℚ),
    (𝔼 b : Fin (2*d) → ZMod (2^d),
      vote (List.ofFn (fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val)).flatten) =
    𝔼 u : Fin (2*d*d) → Bool, vote (List.ofFn u)

/-- Compare a true next bit with a trial bit using the same uniform suffix. -/
def H2 : Prop :=
  ∀ (L : ℕ) (xs : List Bool) (test : List Bool → Bool) (i : ℕ), xs.length = L → i < L →
    let win := fun k (u : Fin L → Bool) => test (xs.take k ++ (List.ofFn u).drop k)
    (𝔼 u : Fin L → Bool, if win (i+1) u then (1:ℚ) else 0) -
    (𝔼 u : Fin L → Bool, if win i u then (1:ℚ) else 0) =
    (𝔼 u : Fin L → Bool, if (win i u == ((List.ofFn u)[i]?.getD false == xs[i]?.getD false))
      then (1:ℚ) else 0) - 1/2

/-- Open prediction bound. Only the prefix is revealed. Accepting the
random completion predicts its trial bit, rejecting predicts its complement. -/
def H3 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
  ∀ (test : ℕ × List Bool × List Bool × List Bool → Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) test) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      let d := n.sqrt / 2
      ∀ i < 2*d*d,
      (𝔼 z : ((Fin n → Bool) × (Fin (coins.eval n) → Bool)),
        let x := List.ofFn z.1
        let a := x.drop (2*d)
        let wt := fun i : Fin (2*d) =>
          ∑ j ∈ range d, (a[i.val*d+j]?.getD false).toNat * 2^j
        𝔼 s : ZMod (2^d), 𝔼 e : (Fin (2*d) → Fin (2^d / (16*d) + 1)),
          let b := fun j => s * (wt j : ZMod (2^d)) + (e j).val
          let xs := (List.ofFn fun l => List.ofFn fun j : Fin d => (b l).val.testBit j.val).flatten
          𝔼 u : Fin (2*d*d) → Bool,
            let trial := List.ofFn u
            let win := test (n, x, List.ofFn z.2, xs.take i ++ trial.drop i)
            if (win == (trial[i]?.getD false == xs[i]?.getD false)) then (1:ℚ) else 0)
          ≤ 1/2 + 1 / (n : ℚ)^k

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2.H1 := by
  intro pack_uniform flip predict test coins timed k
  obtain ⟨N, bound⟩ := predict test coins timed (k+2)
  refine ⟨max 2 N, ?_⟩
  intro n hn
  let d := n.sqrt / 2
  let L := 2*d*d
  let Z := (Fin n → Bool) × (Fin (coins.eval n) → Bool)
  let E := Fin (2*d) → Fin (2^d / (16*d) + 1)
  let B := Fin (2*d) → ZMod (2^d)
  let pack := fun b : B =>
    (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten
  let data := fun (z : Z) (s : ZMod (2^d)) (e : E) =>
    let a := (List.ofFn z.1).drop (2*d)
    let wt := fun i : Fin (2*d) => ∑ j ∈ range d, (a[i.val*d+j]?.getD false).toNat * 2^j
    pack (fun i => s * (wt i : ZMod (2^d)) + (e i).val)
  let f := fun (z : Z) (x : List Bool) => test (n,List.ofFn z.1,List.ofFn z.2,x)
  let vote := fun z x => if f z x then (1:ℚ) else 0
  have len (b : B) : (pack b).length = L := by
    simp [pack,List.length_flatten,Function.comp_def,L]
  have full (z : Z) (s : ZMod (2^d)) (e : E) : (data z s e).length = L := len _
  let H := fun i : ℕ =>
    𝔼 z : Z, 𝔼 s : ZMod (2^d), 𝔼 e : E, 𝔼 u : Fin L → Bool,
      vote z ((data z s e).take i ++ (List.ofFn u).drop i)
  have step (i : ℕ) (hi : i < L) : H (i+1) - H i ≤ 1/(n:ℚ)^(k+2) := by
    have h := bound n (by omega) i hi
    have eq : H (i+1) - H i =
        (𝔼 z : Z, 𝔼 s : ZMod (2^d), 𝔼 e : E, 𝔼 u : Fin L → Bool,
          if (f z ((data z s e).take i ++ (List.ofFn u).drop i) ==
            ((List.ofFn u)[i]?.getD false == (data z s e)[i]?.getD false))
            then (1:ℚ) else 0) - 1/2 := by
      unfold H
      have liftStep {α : Type} [Fintype α] [Nonempty α] (a b c : α → ℚ)
          (ok : ∀ x, a x - b x = c x - 1/2) :
          (𝔼 x, a x) - (𝔼 x, b x) = (𝔼 x, c x) - 1/2 := by
        rw [← expect_sub_distrib]
        simp_rw [ok, expect_sub_distrib, Fintype.expect_const]
      refine liftStep _ _ _ fun z => liftStep _ _ _ fun s => liftStep _ _ _ fun e => ?_
      exact flip L (data z s e) (f z) i (full z s e) hi
    rw [eq, sub_le_iff_le_add, add_comm (1/(n:ℚ)^(k+2))]
    exact h
  have total (i : ℕ) (hi : i ≤ L) : H i - H 0 ≤ i * (1/(n:ℚ)^(k+2)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith [ih (by omega), step i hi]
  have small : (L:ℚ) * (1/(n:ℚ)^(k+2)) < 1/(n:ℚ)^k := by
    have hl : L ≤ n := by
      have hd : 2*d ≤ n.sqrt := by unfold d; omega
      exact (Nat.mul_le_mul hd (by omega : d ≤ n.sqrt)).trans (Nat.sqrt_le n)
    have hn' : (2:ℚ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hl' : (L:ℚ) ≤ n := by exact_mod_cast hl
    rw [pow_add]
    have hnpos : 0 < (n : ℚ) := by linarith
    field_simp
    nlinarith
  have zero : H 0 = 𝔼 z : Z, 𝔼 b : B, vote z (pack b) := by
    unfold H
    simp only [List.take_zero,List.nil_append,List.drop_zero,Fintype.expect_const]
    exact Finset.expect_congr rfl (fun z _ => (pack_uniform d (vote z)).symm)
  have last : H L = 𝔼 z : Z, 𝔼 s : ZMod (2^d), 𝔼 e : E, vote z (data z s e) := by
    unfold H
    simp only [List.drop_eq_nil_of_le (by simp : (List.ofFn (_ : Fin L → Bool)).length ≤ L),
      List.append_nil, List.take_of_length_le (full _ _ _).le, Fintype.expect_const]
  have result := (total L le_rfl).trans_lt small
  rw [last,zero,← expect_sub_distrib] at result
  exact result

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1
