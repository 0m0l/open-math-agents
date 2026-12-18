import OMAReductions.R_oeis_a069869_R1

/-!
A decimal block ending in the adjacent parts `a, 1` may be read as the
single part `10*a+1`. Its decimal expansion stays fixed and the sum of the
parts increases by `9*a`. The two independent tasks are to find a prime
with enough of these blocks and to prove that their allowed increments
fill the whole arithmetic progression between the two extreme sums.
-/

namespace OMA.R_oeis_a069869_R1_H1_R1

open OMA.S_oeis_a069869

/-- Prime-distribution step. The list stores each adjustable part together
with the fixed digits or parts before it. The last condition is the
complete-sequence criterion on the weights read from right to left. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → n % 3 = 1 →
    ∃ (blocks : List (List ℕ × ℕ)) (tail : List ℕ),
      let parts := blocks.flatMap (fun b => b.1 ++ [b.2, 1]) ++ tail
      let total := (blocks.map Prod.snd).sum
      (∀ x ∈ parts, 0 < x) ∧ (concat10 parts).Prime ∧ 0 < total ∧
        parts.sum ≤ n ∧ n ≤ parts.sum + 9 * total ∧ n % 9 = parts.sum % 9 ∧
        ∀ u b v, blocks = u ++ b :: v → b.2 ≤ (v.map Prod.snd).sum + 1

/-- Regrouping step. Every nine-unit increment between the two
extremes can be realized without altering the concatenated decimal string. -/
def H2 : Prop :=
  ∀ (blocks : List (List ℕ × ℕ)) (tail : List ℕ),
    let parts := blocks.flatMap (fun b => b.1 ++ [b.2, 1]) ++ tail
    (∀ x ∈ parts, 0 < x) →
    (∀ u b v, blocks = u ++ b :: v → b.2 ≤ (v.map Prod.snd).sum + 1) →
    ∀ k ≤ (blocks.map Prod.snd).sum,
      ∃ L : List ℕ, (∀ x ∈ L, 0 < x) ∧ L.sum = parts.sum + 9*k ∧
        concat10 L = concat10 parts

theorem main : H1 → H2 → OMA.R_oeis_a069869_R1.H1 := by
  intro hp hr n hn hcomp hmod
  obtain ⟨blocks, tail, hpos, hprime, _, hlo, hhi, hmod9, hweights⟩ :=
    hp n hn hcomp hmod
  let parts := blocks.flatMap (fun b => b.1 ++ [b.2, 1]) ++ tail
  let k := (n - parts.sum) / 9
  change parts.sum ≤ n at hlo
  change n ≤ parts.sum + 9 * (blocks.map Prod.snd).sum at hhi
  change n % 9 = parts.sum % 9 at hmod9
  have heq : parts.sum + 9*k = n := by dsimp [k]; omega
  obtain ⟨L, hpos', hs, hc⟩ := hr blocks tail hpos hweights k (by omega)
  exact ⟨L, hpos', hs.trans heq, hc ▸ hprime⟩

end OMA.R_oeis_a069869_R1_H1_R1
