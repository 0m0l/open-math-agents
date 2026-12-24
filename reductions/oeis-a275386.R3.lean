import OMAStatements.S_oeis_a275386
import Mathlib

/-!
# A275386 from one decimal suffix

Credit: @pankajarm. Source: https://oeis.org/A275386 (Angelini and Falcoz).
This develops @wzwzwz9394's observation (desk note 2453387), the prime
weight method of @brendan-sherrin (PR 277264), and the idea of testing
a single class from @TheBeems (PR 272645). The bijection split is due to
@eltociear (PR 180544).

It suffices that the missing integers with one admissible decimal ending
have finite total log(x)/x. The ending may be arbitrarily long. For
each target m we translate into that same class. The concatenation
progression has modulus a power of ten, so being coprime to ten is
enough to avoid all local obstructions. This gives surjectivity before
we know that the sequence continues. An absorbing zero then rules out
a stall. Conversely a permutation leaves no holes at all in that class.

H4 is the remaining dynamical problem.
-/

namespace OMA.R_oeis_a275386_R3

open OMA.S_oeis_a275386 Filter

/-- Unbounded labels exclude an absorbing zero and force valid, distinct terms. -/
def H1 : Prop :=
  (∀ B : ℕ, ∃ j : ℕ, B < a (j+1)) →
    Set.MapsTo a {n : ℕ | 1 ≤ n} {n : ℕ | n % 2 = 1 ∧ n % 10 ≠ 5} ∧
    Set.InjOn a {n : ℕ | 1 ≤ n}

/-- A missing target eventually has only missing predecessors, even if selection stalls. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ j : ℕ, a (j+1) ≠ m) →
    ∃ B : ℕ, ∀ x : ℕ, B < x → (cat (x-m) m).Prime → ∀ j : ℕ, a (j+1) ≠ x

/-- Every decimal shift gives a divergent logarithmic weight of prime predecessors. -/
def H3 : Prop :=
  ∀ m d c : ℕ, m % 2 = 1 → m % 10 ≠ 5 → c < 10^d →
    ¬ Summable (fun k : ℕ => let x := m + c + 10^d * k
                             if (cat (x-m) m).Prime then Real.log (x : ℝ) / x else 0)

/-- In one decimal class, the permanent omissions have summable logarithmic weight. -/
def H4 : Prop :=
  ∃ d b : ℕ, 0 < d ∧ b < 10^d ∧ b % 2 = 1 ∧ b % 10 ≠ 5 ∧
    Summable ({x : ℕ | x % 10^d = b ∧ ∀ j : ℕ, a (j+1) ≠ x}.indicator
      (fun x => Real.log (x : ℝ) / x))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a275386.main := by
  rintro hl he hp ⟨d,b,_,hb,_,_,hs⟩
  have full (m : ℕ) (h2 : m % 2 = 1) (h5 : m % 10 ≠ 5) : ∃ j : ℕ, a (j+1) = m := by
    by_contra! missing
    obtain ⟨B,hB⟩ := he m (by omega) missing
    let M := 10^d
    have hM : 0 < M := by unfold M; positivity
    let c := (b + M - m % M) % M
    have hc : c < M := Nat.mod_lt _ hM
    have shift : (m + c) % M = b := by
      have small := Nat.mod_lt m hM
      have add : m % M + (b + M - m % M) = b + M := by omega
      unfold c
      change b < M at hb
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.mod_mod m M, ← Nat.add_mod (m % M),
        Nat.mod_mod, add, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    let X := fun k : ℕ => m + c + M * k
    have inj : Function.Injective X := by
      intro i j eq
      exact mul_left_cancel₀ hM.ne' (Nat.add_left_cancel eq)
    apply hp m d c h2 h5 hc
    refine Summable.of_norm_bounded_eventually (hs.comp_injective inj) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop B] with k hk
    have bound : B < X k := hk.trans_le ((Nat.le_mul_of_pos_left k hM).trans
      (Nat.le_add_left _ _))
    have pos : 1 ≤ (X k : ℝ) := by exact_mod_cast (show 1 ≤ X k by omega)
    have nn := div_nonneg (Real.log_nonneg pos) (Nat.cast_nonneg (α := ℝ) (X k))
    let S := {x : ℕ | x % 10^d = b ∧ ∀ j : ℕ, a (j+1) ≠ x}
    change ‖if (cat (X k - m) m).Prime then Real.log (X k : ℝ) / X k else 0‖ ≤
      S.indicator (fun x => Real.log (x : ℝ) / x) (X k)
    split
    · next h =>
        have mem : X k ∈ S := ⟨by change (m+c+M*k) % M = b; rw [Nat.add_mul_mod_self_left, shift],
          hB _ bound h⟩
        rw [Set.indicator_of_mem mem, Real.norm_of_nonneg nn]
    · rw [norm_zero]
      by_cases mem : X k ∈ S
      · rw [Set.indicator_of_mem mem]; exact nn
      · rw [Set.indicator_of_notMem mem]
  have unbounded : ∀ B : ℕ, ∃ j : ℕ, B < a (j+1) := by
    intro B
    obtain ⟨j,hj⟩ := full (10*B+1) (by omega) (by omega)
    exact ⟨j,by omega⟩
  obtain ⟨maps,inj⟩ := hl unbounded
  refine ⟨maps,inj,?_⟩
  rintro m ⟨h2,h5⟩
  obtain ⟨j,hj⟩ := full m h2 h5
  exact ⟨j+1, Nat.succ_pos j,hj⟩

end OMA.R_oeis_a275386_R3
