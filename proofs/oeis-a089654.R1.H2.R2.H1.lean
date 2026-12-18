import OMAReductions.R_oeis_a089654_R1_H2_R2

/-!
Let N = 2n + 1. In the required interval the divisibility, parity, and
modulo-seven hypotheses leave three arithmetic progressions. For every
candidate one of 17 small divisors divides N - 2^k for some 1 ≤ k ≤ 28.
The bit at position r of each mask records a residue of a power of two.
The parent reduction's ap_elim lemma converts these checks to compositeness.
-/

namespace A089654Sieve
open OMA.S_oeis_a089654 OMA.R_oeis_a089654_R1_H2_R2

private def filters : List (Nat × Nat × Nat) := [
    (17, 28, 107286),
    (23, 28, 340830),
    (37, 28, 137149003644),
    (31, 28, 65814),
    (41, 28, 1870503675702),
    (47, 28, 4626135339998),
    (43, 28, 7185620863254),
    (53, 28, 7626278505282012),
    (59, 28, 82427136298798516),
    (67, 28, 20865222639261411252),
    (61, 28, 18455693671374716),
    (71, 28, 20052040264763150716),
    (103, 28, 1428588325802609676719903032212),
    (79, 28, 89932528012394633177876),
    (73, 28, 18482773012462502166),
    (83, 28, 19020107106085551328692),
    (101, 28, 357456584182678888703971118516)]

private def valid (t : Nat × Nat × Nat) : Bool :=
  decide (1 < t.1 ∧ 2 ^ t.2.1 + t.1 < 270000000) &&
    (List.range t.1).all fun r =>
      if (t.2.2 / 2 ^ r) % 2 == 1 then
        (List.range t.2.1).any fun j => decide (2 ^ (j + 1) % t.1 = r)
      else true

private def covered (base count : Nat) : Bool :=
  (List.range count).all fun i =>
    let N := base + 16546530 * i
    filters.any fun t => decide ((t.2.2 / 2 ^ (N % t.1)) % 2 = 1)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem valid_all : filters.all valid = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem covered3 : covered 284836695 4136 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem covered5 : covered 270653955 4137 = true := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem covered13 : covered 280109115 4137 = true := by decide

private theorem eliminate {base count : Nat} (hb : 270000000 ≤ base)
    (hc : covered base count = true) :
    ∀ n i : Nat, i < count → 2*n+1 = base + 16546530*i → RowAllPrime n → False := by
  apply ap_elim (N0 := base) (step := 16546530) (count := count) filters []
  · intro t ht
    have hv := List.all_eq_true.mp valid_all t ht
    change (decide (1 < t.1 ∧ 2 ^ t.2.1 + t.1 < 270000000) && _) = true at hv
    simp only [Bool.and_eq_true] at hv
    obtain ⟨hs, hm⟩ := hv
    obtain ⟨hp, hb'⟩ := of_decide_eq_true hs
    exact ⟨hp, Nat.lt_of_lt_of_le hb' hb, hm⟩
  · simpa only [covered, List.any_nil, Bool.or_false] using hc

private theorem uniqueResidues : ∀ a < 14, ∀ b < 14,
    (1181895 % 14 * a) % 7 = (1181895 % 14 * b) % 7 →
    (1181895 % 14 * a) % 2 = (1181895 % 14 * b) % 2 → a = b := by
  have finite : ∀ a b : Fin 14,
      (1181895 % 14 * a.val) % 7 = (1181895 % 14 * b.val) % 7 →
      (1181895 % 14 * a.val) % 2 = (1181895 % 14 * b.val) % 2 → a.val = b.val := by decide
  intro a ha b hb
  exact finite ⟨a, ha⟩ ⟨b, hb⟩

end A089654Sieve

open A089654Sieve OMA.R_oeis_a089654_R1_H2_R2 in
theorem OMA.solution : OMA.R_oeis_a089654_R1_H2_R2.H1 := by
  intro n _ hrow hd h7 hlo hhi
  change 268435485 < 2*n+1 at hlo
  change 2*n+1 ≤ 68719476773 at hhi
  have ho := two_mul_add_one_mod_two n
  rcases h7 with h | h | h
  · obtain ⟨m, hm⟩ := crt_ap (d := 1181895) (base := 3545685)
        (by decide) hd h ho (by decide) (by decide) (by decide) (by decide) uniqueResidues
    change 2*n+1 = 3545685 + 16546530*m at hm
    clear hd ho h
    exact eliminate (base := 284836695) (count := 4136) (by decide) covered3 n (m-17) (by omega) (by omega) hrow
  · obtain ⟨m, hm⟩ := crt_ap (d := 1181895) (base := 5909475)
        (by decide) hd h ho (by decide) (by decide) (by decide) (by decide) uniqueResidues
    change 2*n+1 = 5909475 + 16546530*m at hm
    clear hd ho h
    exact eliminate (base := 270653955) (count := 4137) (by decide) covered5 n (m-16) (by omega) (by omega) hrow
  · obtain ⟨m, hm⟩ := crt_ap (d := 1181895) (base := 15364635)
        (by decide) hd h ho (by decide) (by decide) (by decide) (by decide) uniqueResidues
    change 2*n+1 = 15364635 + 16546530*m at hm
    clear hd ho h
    exact eliminate (base := 280109115) (count := 4137) (by decide) covered13 n (m-16) (by omega) (by omega) hrow
