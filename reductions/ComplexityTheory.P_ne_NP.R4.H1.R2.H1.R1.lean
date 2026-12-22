import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2

/-! Separate efficient evaluation from inversion hardness on distinct prime operands. -/

-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1

open Turing BitstringEncoding

def H1 : Prop :=
  let value := fun (bs : List Bool) => bs.foldl (fun j b => 2*j + cond b 1 0) 0
  let f := fun (bs : List Bool) =>
    let n := bs.length / 2
    let m := (2^n + value (bs.take n)) * (2^n + value ((bs.drop n).take n))
    bitEncode (List.replicate bs.length false) ++ false :: bitEncode (bitEncode m) ++ [false]
  Nonempty (TM2ComputableInPolyTime id id f)

def H2 : Prop :=
  let value := fun (bs : List Bool) => bs.foldl (fun j b => 2*j + cond b 1 0) 0
  let operands : List Bool → ℕ × ℕ := fun bs =>
    let n := bs.length / 2
    (2^n + value (bs.take n), 2^n + value ((bs.drop n).take n))
  let f := fun (bs : List Bool) =>
    let (a,b) := operands bs
    bitEncode (List.replicate bs.length false) ++ false :: bitEncode (bitEncode (a*b)) ++ [false]
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ c : ℕ, ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id invert) →
    ∃ N : ℕ, ∀ n ≥ N,
      1 / (n : ℚ)^c ≤
        ((@Finset.filter ((Fin n → Bool) × (Fin (coins.eval n) → Bool)) (fun z =>
          let bs := List.ofFn z.1
          let a := (operands bs).1
          let b := (operands bs).2
          let y := f bs
          a.Prime ∧ b.Prime ∧ a ≠ b ∧ f (invert (n,y,List.ofFn z.2)) ≠ y)
          (fun _ => Classical.propDecidable _) Finset.univ).card : ℚ) /
          (2 : ℚ)^(n + coins.eval n)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2.H1 := by
  classical
  intro timed lower
  obtain ⟨c, lower⟩ := lower
  refine ⟨_, c, timed, ?_⟩
  intro invert coins time
  obtain ⟨N, bound⟩ := lower invert coins time
  refine ⟨N, fun n hn => (bound n hn).trans ?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact hz.2.2.2

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1
