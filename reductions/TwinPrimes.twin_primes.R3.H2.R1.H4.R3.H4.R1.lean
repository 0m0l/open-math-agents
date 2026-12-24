import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R3
import Mathlib

-- Credit: @mattdax

/-
# Remove every repeated prime factor from the centered composite pair

H1 and H2 handle the product of the two squarefree indicators. H3
controls the two mixed sums. Expanding both centered products then
leaves H4, a lower bound restricted to squarefree composite pairs.
The weights can have either sign.
-/

namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R3_H4_R1
open Finset Filter
open scoped Classical ArithmeticFunction ArithmeticFunction.Moebius

/-- Uniform truncation of the two squarefree indicators. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ X : ℕ, 0 < X →
    let G := fun n : ℕ => ∑ d ∈ n.divisors,
      (μ d:ℝ)*max (Real.log n/2 - Real.log d) 0
    let O := (Ioc X (2*X)).filter Odd
    let U := fun n : ℕ => ∑ d ∈ Icc 1 K with d^2 ∣ n, (μ d:ℝ)
    let B := ∑ n ∈ O, U n * U (n+2) * G n * G (n+2)
    let A := ∑ n ∈ O, (μ n:ℝ)^2 * (μ (n+2):ℝ)^2 * G n * G (n+2)
    |A - B| ≤ ε*X

/-- Each fixed truncation has the unrestricted main term. -/
def H2 : Prop :=
  ∀ K : ℕ, 0 < K → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let G := fun n : ℕ => ∑ d ∈ n.divisors,
      (μ d:ℝ)*max (Real.log n/2 - Real.log d) 0
    let O := (Ioc X (2*X)).filter Odd
    let U := fun n : ℕ => ∑ d ∈ Icc 1 K with d^2 ∣ n, (μ d:ℝ)
    let B := ∑ n ∈ O, U n * U (n+2) * G n * G (n+2)
    let A := ∑ n ∈ O, G n * G (n+2)
    |B - A| ≤ ε*X

/-- The centered prime averages on nonsquarefree shifts, in both directions. -/
def H3 : Prop :=
  ∀ b : Bool, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let G := fun n : ℕ => ∑ d ∈ n.divisors,
      (μ d:ℝ)*max (Real.log n/2 - Real.log d) 0
    let θ := fun n : ℕ => if n.Prime then Real.log n else 0
    let P := fun i : ℕ => i + if b then 2 else 0
    let Q := fun i : ℕ => i + if !b then 2 else 0
    let M := ∑ i ∈ Ioc X (2*X), θ (P i)*G (Q i)
    let F := ∑ i ∈ Ioc X (2*X), (μ (Q i):ℝ)^2 * (θ (P i)*G (Q i))
    |M - F| ≤ ε*X

/-- Signed lower bound on two squarefree composites with even factor counts. -/
def H4 : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
    let X := N^5
    let G := fun n : ℕ => ∑ d ∈ n.divisors,
      (μ d:ℝ)*max (Real.log n/2 - Real.log d) 0
    let O := (Ioc X (2*X)).filter Odd
    let S := ∑ n ∈ O with μ n = 1 ∧ μ (n+2) = 1, G n * G (n+2)
    η ≤ S/X

open ArithmeticFunction

lemma plus_partition {X : ℕ} (hx : 2 ≤ X) :
    let G := fun n : ℕ => ∑ d ∈ n.divisors,
      (μ d:ℝ)*max (Real.log n/2 - Real.log d) 0
    let θ := fun n : ℕ => if n.Prime then Real.log n else 0
    let O := (Ioc X (2*X)).filter Odd
    let E := ∑ n ∈ O with μ n = 1 ∧ μ (n+2) = 1, G n * G (n+2)
    E = (∑ n ∈ O, (μ n:ℝ)^2 * (μ (n+2):ℝ)^2 * G n * G (n+2)) -
      (∑ n ∈ Ioc X (2*X), ((μ (n+2):ℝ)^2*(θ n * G (n+2)) + (μ n:ℝ)^2*(θ (n+2) * G n)))/2 +
      (∑ n ∈ Ioc X (2*X), θ n * θ (n+2))/4 := by
  intro G θ O E
  unfold E O
  rw [sum_filter,sum_filter,sum_filter,sum_div,sum_div,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have h1 : 2 < n := hx.trans_lt (mem_Ioc.mp hn).1
  by_cases ho : Odd n
  · rw [if_pos ho,if_pos ho]
    have e (m : ℕ) (hm : 1 < m) :
        (if μ m = 1 then G m else 0) = (μ m:ℝ)^2*G m - θ m/2 := by
      have h0 : (μ m:ℝ)^2 * (θ m/2) = θ m/2 := by
        by_cases hp : m.Prime
        · rw [moebius_apply_prime hp];norm_num
        simp [θ,hp]
      have h : (if 0 ≤ μ m then G m else 0) = G m - θ m/2 :=
        OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R3.center_mask hm
      rw [←h0,←mul_sub,←h]
      have := abs_le.mp (abs_moebius_le_one (n:=m))
      by_cases h' : 0 ≤ μ m
      · have hh : μ m = 1 ∨ μ m = 0 := by omega
        rcases hh with hm|hm <;> simp [hm]
      simp [h',show μ m ≠ 1 by omega]
    have he : (if μ n = 1 ∧ μ (n+2) = 1 then G n*G (n+2) else 0) =
        (if μ n = 1 then G n else 0)*(if μ (n+2) = 1 then G (n+2) else 0) := by
      by_cases ha : μ n = 1 <;> by_cases hb : μ (n+2) = 1 <;> simp [ha,hb]
    rw [he,e n (by omega),e (n+2) (by omega)]
    ring
  have hp : ¬n.Prime := fun hp => ho (hp.odd_of_ne_two (by omega))
  have hq : ¬(n+2).Prime := fun hq => ho (by
    have he := hq.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at *;omega)
  simp [ho,θ,hp,hq]

lemma account {X η E S A B W M N F H T : ℝ} (hx : 0 < X)
    (ha : |W - B| ≤ η/8*X) (hb : |B - A| ≤ η/8*X)
    (h0 : |M-F| ≤ η/8*X) (h1 : |N-H| ≤ η/8*X)
    (hs : η ≤ S/X)
    (hE : E = A - (M+N)/2 + T/4) (hS : S = W - (F+H)/2 + T/4) :
    η/2 ≤ E/X := by
  rw [le_div_iff₀ hx] at hs ⊢
  rw [abs_le] at ha hb h0 h1
  linarith only [ha,hb,h0,h1,hs,hE,hS]

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R3.H4 := by
  intro h1 h2 h3 h4
  obtain ⟨η,he,hh⟩ := h4
  have hd : 0 < η/8 := by positivity
  obtain ⟨K,hK,hk⟩ := ((h1 _ hd).and (eventually_gt_atTop 0)).exists
  have hp := tendsto_pow_atTop (α:=ℕ) (by decide : 5 ≠ 0)
  refine ⟨η/2,by positivity,?_⟩
  filter_upwards [hh,hp.eventually (h2 K hk _ hd),hp.eventually (h3 false _ hd),
    hp.eventually (h3 true _ hd),eventually_ge_atTop 2] with N hv hu h0 h1 hn
  have hx : 2 ≤ N^5 := hn.trans (Nat.le_self_pow (by decide : 5 ≠ 0) N)
  have hE := OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R3.centered_partition hx
  have hS := plus_partition hx
  dsimp only at hE hS
  rw [sum_add_distrib] at hE hS
  exact account (by positivity : 0 < (↑(N^5:ℕ):ℝ)) (hK (N^5) (by positivity))
    hu h0 h1 hv hE hS

end OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R3_H4_R1
