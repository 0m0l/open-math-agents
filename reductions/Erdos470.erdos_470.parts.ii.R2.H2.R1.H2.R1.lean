import OMAReductions.R_Erdos470_erdos_470_parts_ii_R2_H2_R1

-- Reduction Erdos470.erdos_470.parts.ii.R2.H2.R1.H2.R1 of step Erdos470.erdos_470.parts.ii.R2.H2.R1.H2
-- Credit: @Sovexe
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/181558
-- Reuse incidence_count and the q bounds from the parent reduction.

namespace OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R1_H2_R1

open Finset

/-- Single progression estimate. Among rough q values, at least four
out of seven are prime. No condition on the other linear form occurs. -/
def H1 : Prop :=
  ∃ J : ℕ, ∀ j ≥ J,
    let h := 2^(3*j)
    let z := 6*2^(2*j)
    let q := fun t : ℕ => 192*h^2-5-8*t
    let U := (range h).filter fun t => z < (q t).minFac
    let P := (U.filter fun t => (q t).Prime).card
    let C := (U.filter fun t => ¬ (q t).Prime).card
    4 * C ≤ 3 * P

/-- Relative sieve bias. The proportion of composites surviving the
p sieve is at most 4/3 times the corresponding proportion for primes.
Cross multiplication allows either class to be empty. -/
def H2 : Prop :=
  ∃ J : ℕ, ∀ j ≥ J,
    let h := 2^(3*j)
    let z := 6*2^(2*j)
    let q := fun t : ℕ => 192*h^2-5-8*t
    let U := (range h).filter fun t => z < (q t).minFac
    let P := (U.filter fun t => (q t).Prime).card
    let C := (U.filter fun t => ¬ (q t).Prime).card
    let p := fun t : ℕ => 96*h^2-1+2*t
    let T := (range h).filter fun t => z < (p t).minFac ∧ z < (q t).minFac
    3 * (T.filter fun t => ¬ (q t).Prime).card * P ≤
      4 * (T.filter fun t => (q t).Prime).card * C

lemma retention {P C p c : ℕ} (base : 4*C ≤ 3*P)
    (bias : 3*c*P ≤ 4*p*C) (sub : c ≤ C) : c ≤ p := by
  by_cases h : P = 0
  · omega
  have hmul := Nat.mul_le_mul_left p base
  by_contra! lt
  have hpos : 0 < (c - p) * P := Nat.mul_pos (by omega) (by omega)
  rw [Nat.sub_mul] at hpos
  have hlt : p * P < c * P := by omega
  nlinarith only [bias, hmul, hlt]

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R1.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  intro j hj
  have base := ha j ((le_max_left A B).trans hj)
  have bias := hb j ((le_max_right A B).trans hj)
  let h : ℕ := 2^(3*j)
  let z : ℕ := 6*2^(2*j)
  let p := fun t : ℕ => 96*h^2-1+2*t
  let q := fun t : ℕ => 192*h^2-5-8*t
  let U := (range h).filter fun t => z < (q t).minFac
  let T := (range h).filter fun t => z < (p t).minFac ∧ z < (q t).minFac
  have sub : T ⊆ U := by
    intro t ht
    obtain ⟨hr, _, hq⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hr, hq⟩
  have le : (T.filter fun t => ¬ (q t).Prime).card ≤
      (T.filter fun t => (q t).Prime).card :=
    retention base bias (card_le_card (filter_subset_filter _ sub))
  have hc : z^3=216*h^2 := by
    dsimp [z,h]
    rw [mul_pow,←pow_mul,←pow_mul,show 2*j*3=3*j*2 by omega]
    norm_num
  have hpos : 0<h := Nat.two_pow_pos _
  have hh : h≤h^2 := by
    simpa [pow_two] using Nat.mul_le_mul_left h (show 1≤h by omega)
  have count := OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R1.incidence_count T q z (14*h) (by
    intro t ht
    obtain ⟨hr,_,hq⟩ := mem_filter.mp ht
    have lt := mem_range.mp hr
    refine ⟨?_,hq,?_,?_⟩ <;> dsimp [q] <;> try rw [hc]
    all_goals nlinarith only [hh,lt,hpos,Nat.sub_add_cancel (show 5≤192*h^2 by omega),
      Nat.sub_add_cancel (show 8*t≤192*h^2-5 by omega)])
  change 2 * (_ : ℕ) ≤ T.card
  rw [count]
  have partition := card_filter_add_card_filter_not (s := T) (fun t => (q t).Prime)
  omega

end OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R1_H2_R1
