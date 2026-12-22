import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @NotoriousPyro

/- Predict a bit on which the two factors agree. It suffices to rule out
accurate circuits at positions already hard for every decoder of a short
contiguous block. The block may be chosen after the position is known.
The unrestricted circuit lower bound in H3 is the open part. -/
namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1
open BitstringEncoding Turing

/-- Compile the predicted bit with random tape as extra wires. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  let run := fun (g : List (ℕ × ℕ) × ℕ) (x : List Bool) =>
    let w := g.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)])
      (false :: true :: x)
    w[g.2]?.getD false
  let value := fun (bs : List Bool) => bs.foldl (fun j b => 2*j + cond b 1 0) 0
  let operands : List Bool → ℕ × ℕ := fun bs =>
    let n := bs.length / 2
    (2^n + value (bs.take n), 2^n + value ((bs.drop n).take n))
  ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ), Nonempty (TM2ComputableInPolyTime enc id invert) →
    ∃ t N : ℕ, ∀ n ≥ N, ∀ i, (n/2)/4 ≤ i → i < (n/2)/4 + (n/2)/2 + 1 →
      ∃ g : List (ℕ × ℕ) × ℕ, g.1.length ≤ n^t ∧
        ∀ m < 2^(n+2), ∀ r : Fin (coins.eval n) → Bool,
          let y := bitEncode (List.replicate n false) ++ false :: bitEncode (bitEncode m) ++ [false]
          let out := operands (invert (n,y,List.ofFn r))
          run g (List.ofFn (fun j : Fin (n+2) => m.testBit j.val) ++ List.ofFn r) =
            out.1.testBit i

/-- A common middle position defeats all movable single-window readers. -/
def H2 : Prop :=
  let pairs := fun j : ℕ => ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  let errors := fun (j i : ℕ) (read : ℕ → Bool) =>
    ((pairs j).filter (fun z => z.1.testBit i = z.2.testBit i ∧
      read (z.1*z.2) ≠ z.1.testBit i)).card
  ∃ J : ℕ, ∀ j ≥ J, ∃ i, j/4 ≤ i ∧ i < j/4+j/2+1 ∧
    ∀ (r w : ℕ), r+w ≤ 2*j+2 → w ≤ j/2 →
      ∀ read : ℕ → Bool, (pairs j).card ≤
        9 * errors j i (fun m => read (m / 2^r % 2^w))

/-- Circuit hardness only on positions resisting all the local readers. -/
def H3 : Prop :=
  let run := fun (g : List (ℕ × ℕ) × ℕ) (x : List Bool) =>
    let w := g.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)])
      (false :: true :: x)
    w[g.2]?.getD false
  let pairs := fun j : ℕ => ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  let errors := fun (j i : ℕ) (read : ℕ → Bool) =>
    ((pairs j).filter (fun z => z.1.testBit i = z.2.testBit i ∧
      read (z.1*z.2) ≠ z.1.testBit i)).card
  ∃ d : ℕ, ∀ t : ℕ, ∃ N : ℕ, ∀ n ≥ N, let j := n/2
    ∀ i, j/4 ≤ i → i < j/4+j/2+1 →
    (∀ (r w : ℕ), r+w ≤ 2*j+2 → w ≤ j/2 →
      ∀ read : ℕ → Bool, (pairs j).card ≤
        9 * errors j i (fun m => read (m / 2^r % 2^w))) →
    ∀ g : List (ℕ × ℕ) × ℕ, g.1.length ≤ n^t →
      (pairs (n/2)).card ≤ n^d * errors (n/2) i
        (fun m => run g (List.ofFn (fun u : Fin (n+2) => m.testBit u.val)))

/-- Fix the tape and pull back prediction errors to full inversion errors. -/
def H4 : Prop :=
  let run := fun (g : List (ℕ × ℕ) × ℕ) (x : List Bool) =>
    let w := g.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)])
      (false :: true :: x)
    w[g.2]?.getD false
  let pairs := fun j : ℕ => ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  let errors := fun (j i : ℕ) (read : ℕ → Bool) =>
    ((pairs j).filter (fun z => z.1.testBit i = z.2.testBit i ∧
      read (z.1*z.2) ≠ z.1.testBit i)).card
  let value := fun (bs : List Bool) => bs.foldl (fun j b => 2*j + cond b 1 0) 0
  let operands : List Bool → ℕ × ℕ := fun bs =>
    let n := bs.length / 2
    (2^n + value (bs.take n), 2^n + value ((bs.drop n).take n))
  ∀ (n k i d t : ℕ), (∀ g : List (ℕ × ℕ) × ℕ, g.1.length ≤ n^t →
      (pairs (n/2)).card ≤ n^d * errors (n/2) i
        (fun m => run g (List.ofFn (fun u : Fin (n+2) => m.testBit u.val)))) →
    ∀ (g : List (ℕ × ℕ) × ℕ), g.1.length ≤ n^t →
    ∀ F : ℕ → (Fin k → Bool) → List Bool,
    (∀ m < 2^(n+2), ∀ r, run g (List.ofFn (fun u : Fin (n+2) => m.testBit u.val) ++ List.ofFn r)
      = (operands (F m r)).1.testBit i) →
    (@Finset.filter ((Fin n → Bool) × (Fin k → Bool)) (fun z =>
          let bs := List.ofFn z.1
          let a := (operands bs).1
          let b := (operands bs).2
          a.Prime ∧ b.Prime ∧ a ≠ b)
          (fun _ => Classical.propDecidable _) Finset.univ).card ≤
        n^d * (@Finset.filter ((Fin n → Bool) × (Fin k → Bool)) (fun z =>
          let bs := List.ofFn z.1
          let a := (operands bs).1
          let b := (operands bs).2
          let out := operands (F (a*b) z.2)
          a.Prime ∧ b.Prime ∧ a ≠ b ∧ out.1 * out.2 ≠ a*b)
          (fun _ => Classical.propDecidable _) Finset.univ).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1.H2 := by
  rintro sim ⟨J,select⟩ ⟨d,lower⟩ transfer
  refine ⟨d, ?_⟩
  intro invert coins timed
  obtain ⟨t,M,build⟩ := sim invert coins timed
  obtain ⟨N,hard⟩ := lower t
  refine ⟨max (2*J) (max M N), ?_⟩
  intro n hn
  obtain ⟨i,lo,hi,localHard⟩ := select (n/2) (by omega)
  obtain ⟨g,small,correct⟩ := build n (by omega) i lo hi
  let F := fun (m : ℕ) (r : Fin (coins.eval n) → Bool) =>
    invert (n, bitEncode (List.replicate n false) ++ false :: bitEncode (bitEncode m) ++ [false], List.ofFn r)
  have h := transfer n (coins.eval n) i d t (hard n (by omega) i lo hi localHard) g small F correct
  refine h.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro z hz
  simp only [Finset.mem_filter, F, List.length_ofFn] at hz ⊢
  exact hz

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1
