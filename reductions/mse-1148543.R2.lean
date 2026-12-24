-- Credit: @MBimrose
/-
Reduction mse-1148543.R2 of Math.StackExchange question 1148543.
Supersedes R1 (whose finite half was only assumed, not proved).

Target: every twin-prime sum p + (p+2) with p + (p+2) > 12 is q + r with primes q < r, q != p.

What is PROVED here outright, with no hypothesis: the whole range p < 1000
(`baseSmall`, a kernel `decide` certificate over the 33 twin pairs below 1000 together with
the divisibility certificate `nonTwinCert` that says every other odd p < 1000 or its shift
p+2 has a divisor in [2,100]).

What stays open, as two strictly weaker statements than the target:
  H2: the finite range 1000 <= p < 10000 (finite, machine-checkable, the same certificate
      method scales: see proofs/mse-1148543.base10000_lead.lean for a full-length version);
  H1: the analytic tail p >= 10000, which is the genuine Goldbach-strength content.

Credit: adapted from https://math.stackexchange.com/questions/1148543 (CC BY-SA 3.0).
-/
import OMAStatements.S_mse_1148543

namespace OMA.R_mse_1148543_R2

open OMA.S_mse_1148543

set_option maxRecDepth 100000 in
theorem nonTwinCert : ∀ p, p ∈ List.range 1000 → p % 2 = 1 → p ∈ [11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269, 281, 311, 347, 419, 431, 461, 521, 569, 599, 617, 641, 659, 809, 821, 827, 857, 881] ∨
    (∃ d ∈ List.range 101, 1 < d ∧ d ∣ p) ∨ (∃ d ∈ List.range 101, 1 < d ∧ d ∣ p + 2) := by
  decide

set_option maxRecDepth 100000 in
theorem witnessCert : ∀ p ∈ [11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269, 281, 311, 347, 419, 431, 461, 521, 569, 599, 617, 641, 659, 809, 821, 827, 857, 881],
    ∃ q ∈ List.range 100, q.Prime ∧ (p + (p + 2) - q).Prime ∧
      q < p + (p + 2) - q ∧ q ≠ p := by
  decide

set_option maxRecDepth 100000 in
/-- Small primes are on the list (used for the divisor certificate's boundary cases). -/
theorem smallCert : ∀ p, p ∈ List.range 101 → p.Prime → (p + 2).Prime → 12 < p + (p + 2) →
    p ∈ [11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269, 281, 311, 347, 419, 431, 461, 521, 569, 599, 617, 641, 659, 809, 821, 827, 857, 881] := by
  decide

/-- The range p < 1000, proved outright (no hypothesis). -/
theorem baseSmall (p : Nat) (hp : p.Prime) (hp2 : (p + 2).Prime) (h12 : 12 < p + (p + 2))
    (hB : p < 1000) :
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hmem : p ∈ [11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269, 281, 311, 347, 419, 431, 461, 521, 569, 599, 617, 641, 659, 809, 821, 827, 857, 881] := by
    rcases nonTwinCert p (List.mem_range.mpr hB) hodd with h | ⟨d, hd, hd1, hdiv⟩ | ⟨d, hd, hd1, hdiv⟩
    · exact h
    · rcases hp.eq_one_or_self_of_dvd d hdiv with rfl | hpd
      · omega
      · have hle : d < 101 := List.mem_range.mp hd
        exact smallCert p (List.mem_range.mpr (by omega)) hp hp2 h12
    · rcases hp2.eq_one_or_self_of_dvd d hdiv with h1 | hpd
      · omega
      · have hle : d < 101 := List.mem_range.mp hd
        exact smallCert p (List.mem_range.mpr (by omega)) hp hp2 h12
  obtain ⟨q, _hq, hqP, hrP, hlt, hne⟩ := witnessCert p hmem
  exact ⟨q, p + (p + 2) - q, hqP, hrP, hlt, by omega, hne⟩

/-- Tail: the open Goldbach-strength statement, restricted to large p. -/
def H1 : Prop :=
  ∀ p : Nat, p.Prime → (p + 2).Prime → 12 < p + (p + 2) → 10000 ≤ p →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p

/-- Middle finite range: finite and machine-checkable, strictly easier than the target. -/
def H2 : Prop :=
  ∀ p : Nat, p.Prime → (p + 2).Prime → 12 < p + (p + 2) → 1000 ≤ p → p < 10000 →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p

theorem main : H1 → H2 → type_of% @OMA.S_mse_1148543.main := by
  intro h1 h2 p hp hp2 h12
  by_cases hA : p < 1000
  · exact baseSmall p hp hp2 h12 hA
  · by_cases hB : p < 10000
    · exact h2 p hp hp2 h12 (by omega) hB
    · exact h1 p hp hp2 h12 (by omega)

end OMA.R_mse_1148543_R2
