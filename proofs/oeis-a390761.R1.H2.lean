import OMAReductions.R_oeis_a390761_R1

/-!
Lower bounds for decimal prefixes indexed by their remainder modulo 63 and the
digits among 0, 7, and 9 that have already occurred. The table comes from a
breadth-first search starting at 7 and 9. The proof checks its transition
inequalities independently, so it does not rely on the search implementation.
-/
namespace OMA.DigitBound

private abbrev cap : ℕ := 707777779779

private def bounds : Array (Array ℕ) := #[
  #[],
  #[],
  #[777777777, cap, cap, cap, cap, cap, cap, 7, cap, cap, cap, cap, cap, cap, 77, cap, cap,
    cap, cap, cap, cap, 777, cap, cap, cap, cap, cap, cap, 7777, cap, cap, cap, cap, cap, cap,
    77777, cap, cap, cap, cap, cap, cap, 777777, cap, cap, cap, cap, cap, cap, 7777777, cap,
    cap, cap, cap, cap, cap, 77777777],
  #[7077777777, cap, cap, cap, cap, cap, cap, 70, cap, cap, cap, cap, cap, cap, 707, cap, cap,
    cap, cap, cap, cap, 7077, cap, cap, cap, cap, cap, cap, 70777, cap, cap, cap, cap, cap,
    cap, 707777, cap, cap, cap, cap, cap, cap, 7077777, cap, cap, cap, cap, cap, cap,
    70777777, cap, cap, cap, cap, cap, cap, 707777777],
  #[999999, cap, cap, cap, cap, cap, cap, cap, cap, 9, cap, cap, cap, cap, cap, cap, cap, cap,
    99999, cap, cap, cap, cap, cap, cap, cap, cap, cap, cap, cap, cap, cap, cap, cap, cap,
    cap, 99, cap, cap, cap, cap, cap, cap, cap, cap, 9999, cap, cap, cap, cap, cap, cap, cap,
    cap, 999],
  #[9009, cap, cap, cap, cap, cap, cap, cap, cap, 9900, cap, cap, cap, cap, cap, cap, cap,
    cap, 900, cap, cap, cap, cap, cap, cap, cap, cap, 90, cap, cap, cap, cap, cap, cap, cap,
    cap, 9990, cap, cap, cap, cap, cap, cap, cap, cap, 990, cap, cap, cap, cap, cap, cap, cap,
    cap, 9000],
  #[77777779779, 97777, 777777779, 77997, 77777977, 77999, 7777797, 99799, 797777, 7777777779,
    777997, 777777977, 9777, 77777797, 9779, 7797777, 79, 977777, 7777777977, 79777,
    777777797, 79779, 77797777, 779, 7977777, 9979, 779777, 7777777797, 779779, 777797777,
    7779, 77977777, 977, 7779777, 97, 7779779, 7777797777, 77779, 777977777, 7977, 77779777,
    797, 77779779, 799, 777779, 7777977777, 77977, 777779777, 7797, 777779779, 7799, 7777779,
    997, 777977, 7777779777, 77797, 7777779779, 77799, 77777779, 7997, 7777977, 7999, 777797],
  #[cap, 790777, 7077777779, 707997, 707777977, 9077, 70777797, 9079, 7097777, 70777777779,
    907777, 7077777977, 79077, 707777797, 79079, 70797777, 709, 7907777, 70777777977, 709777,
    7077777797, 709779, 707797777, 7079, 70977777, 907, 7079777, 70777777797, 7079779,
    7077797777, 70779, 707977777, 7907, 70779777, 790, 70779779, 70777797777, 707779,
    7077977777, 70977, 707779777, 7097, 707779779, 7099, 7077779, 70777977777, 707977,
    7077779777, 70797, 7077779779, 70799, 70777779, 7990, 7077977, 70777779777, 707797,
    70777779779, 90777, 707777779, 70997, 70777977, 9007, 7077797]]

private def weight (z s n : Bool) (r : ℕ) : ℕ :=
  let mask := (if z then 1 else 0) + (if s then 2 else 0) + (if n then 4 else 0)
  ((bounds[mask]?).getD #[])[r]?.getD cap

private def lower (l : List ℕ) (k : ℕ) : ℕ :=
  weight (l.contains 0) (l.contains 7) (l.contains 9) (k % 63)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem transitions : ∀ z s n : Bool, ∀ r : Fin 63,
    weight true s n (r.val * 10 % 63) ≤ weight z s n r.val * 10 ∧
    weight z true n ((r.val * 10 + 7) % 63) ≤ weight z s n r.val * 10 + 7 ∧
    weight z s true ((r.val * 10 + 9) % 63) ≤ weight z s n r.val * 10 + 9 := by
  decide +kernel

private lemma appendDigit (l : List ℕ) (p d : ℕ) (hd : d = 0 ∨ d = 7 ∨ d = 9) :
    lower (d :: l) (p * 10 + d) ≤ lower l p * 10 + d := by
  have t := transitions (l.contains 0) (l.contains 7) (l.contains 9)
    ⟨p % 63, Nat.mod_lt _ (by decide)⟩
  have hm : (p * 10 + d) % 63 = (p % 63 * 10 + d) % 63 := by omega
  unfold lower
  rw [hm]
  rcases hd with rfl | rfl | rfl
  · simpa [List.contains_cons] using t.1
  · simpa [List.contains_cons] using t.2.1
  · simpa [List.contains_cons] using t.2.2

private lemma lower_le (k : ℕ) (hk : 0 < k)
    (allowed : ∀ d ∈ Nat.digits 10 k, d = 0 ∨ d = 7 ∨ d = 9) :
    lower (Nat.digits 10 k) k ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have digits := Nat.digits_def' (by decide : 1 < 10) hk
    rw [digits] at allowed
    have hd := allowed (k % 10) (by simp)
    by_cases small : k < 10
    · rw [Nat.mod_eq_of_lt small] at hd
      rcases hd with rfl | rfl | rfl
      · omega
      · decide +kernel
      · decide +kernel
    · have hp := ih (k / 10) (Nat.div_lt_self hk (by decide))
          (by omega) (fun d h => allowed d (by simp [h]))
      have t := appendDigit (Nat.digits 10 (k / 10)) (k / 10) (k % 10) hd
      have eqn : k / 10 * 10 + k % 10 = k := by omega
      rw [eqn, ← digits] at t
      omega

end OMA.DigitBound

open OMA.DigitBound in
theorem OMA.solution : OMA.R_oeis_a390761_R1.H2 := by
  rintro k ⟨hk, hset, hdiv⟩
  have paperDigits : Nat.digits 10 709 = [9, 0, 7] := by decide
  rw [paperDigits] at hset hdiv
  have mem (d : ℕ) : d ∈ Nat.digits 10 k ↔ d = 0 ∨ d = 7 ∨ d = 9 := by
    have eq := Finset.ext_iff.mp hset d
    simpa [or_comm, or_left_comm, or_assoc] using eq
  have h := lower_le k hk fun d hd => (mem d).1 hd
  have h7 : 7 ∣ k := hdiv 7 (by simp) (by decide)
  have h9 : 9 ∣ k := hdiv 9 (by simp) (by decide)
  have zero : k % 63 = 0 := by omega
  have hz := (mem 0).2 (by simp)
  have hs := (mem 7).2 (by simp)
  have hn := (mem 9).2 (by simp)
  simpa [lower, hz, hs, hn, zero, weight, bounds, cap] using h
