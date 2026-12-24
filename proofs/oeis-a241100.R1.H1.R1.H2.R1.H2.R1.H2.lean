import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases

/- The digit comparison and Lucas certificate construction follow the earlier
   Interne52105110 certificate for oeis-a241100.R1.H1.R1.H1 (1 to 30 digits). -/
namespace A241100Finite
open OMA.S_oeis_a241100
private theorem heavy_of_small {k q : ℕ} (hq : IsCandidate (k + 2) q)
    (hsmall : q < 12 * 10 ^ k) : k + 1 ≤ (Nat.digits 10 q).count 1 := by
  obtain ⟨hprime, hlen, d, hcount⟩ := hq
  by_cases hd : d = 1
  · subst d
    simpa using hcount
  let B : ℕ := 10 ^ k
  let r := q % B
  let m := q / B
  have hB : 0 < B := Nat.pow_pos (by decide)
  have hmin : 10 ^ (k + 1) ≤ q :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) q).mp (by rw [hlen]; omega)
  have hmlo : 10 ≤ m := (Nat.le_div_iff_mul_le hB).2 (by simpa [B, pow_succ, Nat.mul_comm] using hmin)
  have hmhi : m < 12 := (Nat.div_lt_iff_lt_mul hB).2 (by simpa [B, Nat.mul_comm] using hsmall)
  have hr : r < B := Nat.mod_lt q hB
  have hrLen : (Nat.digits 10 r).length ≤ k :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) r).2 hr
  let l := Nat.digitsAppend 10 k r
  have hl : l.length = k := Nat.length_digitsAppend (by decide : 1 < 10) k hr
  have hsplit : l ++ Nat.digits 10 m = Nat.digits 10 q := by
    unfold l Nat.digitsAppend
    rw [Nat.digits_append_zeroes_append_digits (by decide : 1 < 10) (by omega : 0 < m)]
    rw [show (Nat.digits 10 r).length + (k - (Nat.digits 10 r).length) = k by omega]
    change Nat.digits 10 (r + B * m) = Nat.digits 10 q
    rw [show r + B * m = q from Nat.mod_add_div q B]
  have hc : l.count d ≤ l.length := List.count_le_length
  rcases (show m = 10 ∨ m = 11 by omega) with h10 | h11
  · have hsplit10 : l ++ [0, 1] = Nat.digits 10 q := by
      simpa only [h10, show Nat.digits 10 10 = [0, 1] by decide] using hsplit
    rw [← hsplit10, List.count_append] at hcount
    have hd0 : d = 0 := by
      by_contra hz
      have hzero : ([0, 1] : List ℕ).count d = 0 := by
        simp [Ne.symm hd, Ne.symm hz]
      rw [hzero] at hcount
      omega
    subst d
    rw [show ([0, 1] : List ℕ).count 0 = 1 by decide] at hcount
    have heq : l.count 0 = l.length := by omega
    have hzeros : l = List.replicate k 0 := by
      rw [← hl]
      exact List.eq_replicate_of_mem fun a ha => (List.count_eq_length.mp heq a ha).symm
    have hqmul : q = B * 10 := by
      calc
        q = Nat.ofDigits 10 (Nat.digits 10 q) := (Nat.ofDigits_digits _ _).symm
        _ = Nat.ofDigits 10 (List.replicate k 0 ++ [0, 1]) := by rw [← hsplit10, hzeros]
        _ = B * 10 := by
          simp only [Nat.ofDigits_append, Nat.ofDigits_replicate_zero, zero_add,
            List.length_replicate, show Nat.ofDigits 10 [0, 1] = 10 by decide, B]
    have hdvd : 2 ∣ q := ⟨5 * B, by omega⟩
    have hlt : 2 < q := by omega
    exact False.elim ((Nat.not_prime_of_dvd_of_lt hdvd (by decide) hlt) hprime)
  · have hsplit11 : l ++ [1, 1] = Nat.digits 10 q := by
      simpa only [h11, show Nat.digits 10 11 = [1, 1] by decide] using hsplit
    rw [← hsplit11, List.count_append] at hcount
    have hzero : ([1, 1] : List ℕ).count d = 0 := by
      simp [Ne.symm hd]
    rw [hzero] at hcount
    omega

private theorem least_of_witness {n w : ℕ} (hn : 1 ≤ n) (hw : IsCandidate n w)
    (hsmall : w < 12 * 10 ^ (n - 2)) :
    ∃ p : ℕ, IsLeast {q : ℕ | IsCandidate n q} p ∧ n - 1 ≤ (Nat.digits 10 p).count 1 := by
  classical
  let existsCandidate : ∃ q, IsCandidate n q := ⟨w, hw⟩
  let p := Nat.find existsCandidate
  have hp : IsCandidate n p := Nat.find_spec existsCandidate
  refine ⟨p, ⟨hp, fun q hq => Nat.find_min' existsCandidate hq⟩, ?_⟩
  by_cases hn1 : n = 1
  · subst n
    simp
  have hpw : p ≤ w := Nat.find_min' existsCandidate hw
  have hnp : n - 2 + 2 = n := by omega
  have hcp : IsCandidate (n - 2 + 2) p := by simpa only [hnp] using hp
  have hcnt := heavy_of_small hcp (hpw.trans_lt hsmall)
  omega


/- The modular-residue argument follows the checked Lucas helper from
   proofs/oeis-a113889.R1.H1.R1.H2.lean. -/
private def bitExponent (e : ℕ) (bit : Bool) : ℕ :=
  if bit then e + e + 1 else e + e

private def bitRemainder (a m r : ℕ) (bit : Bool) : ℕ :=
  if bit then ((r * r) % m * (a % m)) % m else (r * r) % m

private theorem checkedBit {a m e r : ℕ} (h : a ^ e % m = r) (bit : Bool) :
    a ^ bitExponent e bit % m = bitRemainder a m r bit := by
  have hdouble : a ^ (e + e) % m = (r * r) % m := by
    rw [pow_add, Nat.mul_mod (a ^ e) (a ^ e) m, h]
  cases bit
  · exact hdouble
  · change a ^ (e + e + 1) % m = ((r * r) % m * (a % m)) % m
    rw [pow_succ, Nat.mul_mod (a ^ (e + e)) a m, hdouble]

private def chunkExponent (e : ℕ) (bits : List Bool) : ℕ := bits.foldl bitExponent e

private def chunkRemainder (a m r : ℕ) (bits : List Bool) : ℕ :=
  bits.foldl (bitRemainder a m) r

private theorem checkedChunk {a m e r e' r' : ℕ} (bits : List Bool)
    (h : a ^ e % m = r) (he : chunkExponent e bits = e')
    (hr : chunkRemainder a m r bits = r') : a ^ e' % m = r' := by
  rw [← he, ← hr]
  clear he hr
  induction bits generalizing e r with
  | nil => exact h
  | cons bit rest ih => exact ih (checkedBit h bit)

private def powerBits (e : ℕ) : List Bool :=
  (Nat.digits 2 e).reverse.map (fun bit => bit != 0)

private theorem certifyPower (a e m r : ℕ)
    (he : chunkExponent 0 (powerBits e) = e)
    (hr : chunkRemainder a m (1 % m) (powerBits e) = r) : a ^ e % m = r :=
  checkedChunk (powerBits e) (by simp) he hr

private theorem remainderAtExponent (a m e e' r : ℕ) (he : e = e')
    (h : a ^ e' % m = r) : a ^ e % m = r := he.symm ▸ h

private theorem remainderNotOneAtExponent (a m e e' r : ℕ) (he : e = e')
    (h : a ^ e' % m = r) (hr : r ≠ 1) : a ^ e % m ≠ 1 :=
  fun ho => hr ((remainderAtExponent a m e e' r he h).symm.trans ho)

private theorem primeFromFactors (p a : ℕ) (factors : List (ℕ × ℕ))
    (hprod : (factors.map (fun qk => qk.1 ^ qk.2)).prod = p - 1)
    (hpow : a ^ (p - 1) % p = 1)
    (hall : ∀ qk ∈ factors, a ^ ((p - 1) / qk.1) % p ≠ 1)
    (hp : 1 < p) (hL : ∀ qk ∈ factors, qk.1.Prime) : p.Prime := by
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

private def residue (a e m : ℕ) := chunkRemainder a m (1 % m) (powerBits e)

private theorem residue_eq (a e m : ℕ) (h : chunkExponent 0 (powerBits e) = e) :
    a ^ e % m = residue a e m := by
  exact certifyPower a e m _ h rfl

private theorem primeFromData (p a : ℕ) (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun qk => qk.1 ^ qk.2)).prod = p - 1)
    (hbits : chunkExponent 0 (powerBits (p - 1)) = p - 1)
    (hpow : residue a (p - 1) p = 1)
    (hall : fs.all (fun qk =>
      let e := (p - 1) / qk.1
      decide (chunkExponent 0 (powerBits e) = e ∧ residue a e p ≠ 1)) = true)
    (hp : 1 < p) (hprime : ∀ qk ∈ fs, qk.1.Prime) : p.Prime := by
  refine primeFromFactors p a fs hprod ((residue_eq a _ p hbits).trans hpow) ?_ hp hprime
  intro q hq
  have entry := of_decide_eq_true (List.all_eq_true.mp hall q hq)
  rw [residue_eq a _ p entry.1]
  exact entry.2

private theorem prime_2 : Nat.Prime 2 := by decide +kernel

private theorem prime_3 : Nat.Prime 3 := by decide +kernel

private theorem prime_5 : Nat.Prime 5 := by decide +kernel

private theorem prime_13 : Nat.Prime 13 := by decide +kernel

private theorem prime_79 : Nat.Prime 79 := by decide +kernel

private theorem prime_43 : Nat.Prime 43 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_2237 : Nat.Prime 2237 := by
  refine primeFromData 2237 2 [(2, 2), (13, 1), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_43

private theorem prime_11 : Nat.Prime 11 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_331 : Nat.Prime 331 := by
  refine primeFromData 331 3 [(2, 1), (3, 1), (5, 1), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_2753 : Nat.Prime 2753 := by
  refine primeFromData 2753 3 [(2, 6), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_1822487 : Nat.Prime 1822487 := by
  refine primeFromData 1822487 5 [(2, 1), (331, 1), (2753, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_331
  · exact prime_2753

private theorem prime_19 : Nat.Prime 19 := by decide +kernel

private theorem prime_29 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_7019 : Nat.Prime 7019 := by
  refine primeFromData 7019 2 [(2, 1), (11, 2), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_29

private theorem prime_7 : Nat.Prime 7 := by decide +kernel

private theorem prime_47 : Nat.Prime 47 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_337 : Nat.Prime 337 := by
  refine primeFromData 337 10 [(2, 4), (3, 1), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_27939997 : Nat.Prime 27939997 := by
  refine primeFromData 27939997 5 [(2, 2), (3, 2), (7, 2), (47, 1), (337, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_47
  · exact prime_337

set_option maxRecDepth 10000 in
private theorem prime_223566356395021 : Nat.Prime 223566356395021 := by
  refine primeFromData 223566356395021 6 [(2, 2), (3, 1), (5, 1), (19, 1), (7019, 1), (27939997, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_7019
  · exact prime_27939997

private theorem prime_37 : Nat.Prime 37 := by decide +kernel

private theorem prime_71 : Nat.Prime 71 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_1279 : Nat.Prime 1279 := by
  refine primeFromData 1279 3 [(2, 1), (3, 2), (71, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_71

set_option maxRecDepth 10000 in
private theorem prime_1873 : Nat.Prime 1873 := by
  refine primeFromData 1873 10 [(2, 4), (3, 2), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_349 : Nat.Prime 349 := by
  refine primeFromData 349 2 [(2, 2), (3, 1), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_150769 : Nat.Prime 150769 := by
  refine primeFromData 150769 13 [(2, 4), (3, 3), (349, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_349

set_option maxRecDepth 10000 in
private theorem prime_603077 : Nat.Prime 603077 := by
  refine primeFromData 603077 2 [(2, 2), (150769, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_150769

set_option maxRecDepth 10000 in
private theorem prime_256910803 : Nat.Prime 256910803 := by
  refine primeFromData 256910803 2 [(2, 1), (3, 1), (71, 1), (603077, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_71
  · exact prime_603077

set_option maxRecDepth 10000 in
private theorem prime_136629243237486823 : Nat.Prime 136629243237486823 := by
  refine primeFromData 136629243237486823 3 [(2, 1), (3, 1), (37, 1), (1279, 1), (1873, 1), (256910803, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_1279
  · exact prime_1873
  · exact prime_256910803

set_option maxRecDepth 10000 in
private theorem prime_491 : Nat.Prime 491 := by
  refine primeFromData 491 2 [(2, 1), (5, 1), (7, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_983 : Nat.Prime 983 := by
  refine primeFromData 983 5 [(2, 1), (491, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_491

set_option maxRecDepth 10000 in
private theorem prime_127 : Nat.Prime 127 := by
  refine primeFromData 127 3 [(2, 1), (3, 2), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_509 : Nat.Prime 509 := by
  refine primeFromData 509 2 [(2, 2), (127, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_127

set_option maxRecDepth 10000 in
private theorem prime_1019 : Nat.Prime 1019 := by
  refine primeFromData 1019 2 [(2, 1), (509, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_509

set_option maxRecDepth 10000 in
private theorem prime_2039 : Nat.Prime 2039 := by
  refine primeFromData 2039 7 [(2, 1), (1019, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1019

set_option maxRecDepth 10000 in
private theorem prime_4079 : Nat.Prime 4079 := by
  refine primeFromData 4079 11 [(2, 1), (2039, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_2039

private theorem prime_17 : Nat.Prime 17 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_193 : Nat.Prime 193 := by
  refine primeFromData 193 5 [(2, 6), (3, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_6949 : Nat.Prime 6949 := by
  refine primeFromData 6949 2 [(2, 2), (3, 2), (193, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_193

set_option maxRecDepth 10000 in
private theorem prime_1417597 : Nat.Prime 1417597 := by
  refine primeFromData 1417597 5 [(2, 2), (3, 1), (17, 1), (6949, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_6949

private theorem prime_89 : Nat.Prime 89 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_9613 : Nat.Prime 9613 := by
  refine primeFromData 9613 2 [(2, 2), (3, 3), (89, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_89

set_option maxRecDepth 10000 in
private theorem prime_57679 : Nat.Prime 57679 := by
  refine primeFromData 57679 3 [(2, 1), (3, 1), (9613, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_9613

private theorem prime_41 : Nat.Prime 41 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_821 : Nat.Prime 821 := by
  refine primeFromData 821 2 [(2, 2), (5, 1), (41, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_41

private theorem prime_23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_1381 : Nat.Prime 1381 := by
  refine primeFromData 1381 2 [(2, 2), (3, 1), (5, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_136056121 : Nat.Prime 136056121 := by
  refine primeFromData 136056121 7 [(2, 3), (3, 1), (5, 1), (821, 1), (1381, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_821
  · exact prime_1381

set_option maxRecDepth 10000 in
private theorem prime_13703006483180068897 : Nat.Prime 13703006483180068897 := by
  refine primeFromData 13703006483180068897 5 [(2, 5), (3, 3), (43, 1), (47, 1), (57679, 1), (136056121, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_47
  · exact prime_57679
  · exact prime_136056121

set_option maxRecDepth 10000 in
private theorem prime_1713556988946868199522781253859087 : Nat.Prime 1713556988946868199522781253859087 := by
  refine primeFromData 1713556988946868199522781253859087 5 [(2, 1), (11, 1), (983, 1), (4079, 1), (1417597, 1), (13703006483180068897, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_983
  · exact prime_4079
  · exact prime_1417597
  · exact prime_13703006483180068897

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111171111111111111111111111111111111111111111111111111111111 : Nat.Prime 1111111111111111111111111171111111111111111111111111111111111111111111111111111111 := by
  refine primeFromData 1111111111111111111111111171111111111111111111111111111111111111111111111111111111 3 [(2, 1), (3, 1), (5, 1), (13, 3), (79, 1), (2237, 1), (1822487, 1), (223566356395021, 1), (136629243237486823, 1), (1713556988946868199522781253859087, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_79
  · exact prime_2237
  · exact prime_1822487
  · exact prime_223566356395021
  · exact prime_136629243237486823
  · exact prime_1713556988946868199522781253859087

set_option maxRecDepth 10000 in
private theorem prime_181 : Nat.Prime 181 := by
  refine primeFromData 181 2 [(2, 2), (3, 2), (5, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_179 : Nat.Prime 179 := by
  refine primeFromData 179 2 [(2, 1), (89, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_89

set_option maxRecDepth 10000 in
private theorem prime_359 : Nat.Prime 359 := by
  refine primeFromData 359 7 [(2, 1), (179, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_179

set_option maxRecDepth 10000 in
private theorem prime_1013 : Nat.Prime 1013 := by
  refine primeFromData 1013 3 [(2, 2), (11, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_23

private theorem prime_53 : Nat.Prime 53 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_107 : Nat.Prime 107 := by
  refine primeFromData 107 2 [(2, 1), (53, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_53

set_option maxRecDepth 10000 in
private theorem prime_131 : Nat.Prime 131 := by
  refine primeFromData 131 2 [(2, 1), (5, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_41659 : Nat.Prime 41659 := by
  refine primeFromData 41659 3 [(2, 1), (3, 1), (53, 1), (131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_131

private theorem prime_59 : Nat.Prime 59 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_79769 : Nat.Prime 79769 := by
  refine primeFromData 79769 3 [(2, 3), (13, 2), (59, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_59

set_option maxRecDepth 10000 in
private theorem prime_6400284380947 : Nat.Prime 6400284380947 := by
  refine primeFromData 6400284380947 2 [(2, 1), (3, 2), (107, 1), (41659, 1), (79769, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_107
  · exact prime_41659
  · exact prime_79769

set_option maxRecDepth 10000 in
private theorem prime_740576905719377371 : Nat.Prime 740576905719377371 := by
  refine primeFromData 740576905719377371 3 [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (29, 1), (6400284380947, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_19
  · exact prime_29
  · exact prime_6400284380947

set_option maxRecDepth 10000 in
private theorem prime_773 : Nat.Prime 773 := by
  refine primeFromData 773 2 [(2, 2), (193, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_193

set_option maxRecDepth 10000 in
private theorem prime_4639 : Nat.Prime 4639 := by
  refine primeFromData 4639 3 [(2, 1), (3, 1), (773, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_773

set_option maxRecDepth 10000 in
private theorem prime_461 : Nat.Prime 461 := by
  refine primeFromData 461 2 [(2, 2), (5, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_2767 : Nat.Prime 2767 := by
  refine primeFromData 2767 3 [(2, 1), (3, 1), (461, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_461

set_option maxRecDepth 10000 in
private theorem prime_13469 : Nat.Prime 13469 := by
  refine primeFromData 13469 2 [(2, 2), (7, 1), (13, 1), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_1639823813 : Nat.Prime 1639823813 := by
  refine primeFromData 1639823813 2 [(2, 2), (11, 1), (2767, 1), (13469, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_2767
  · exact prime_13469

set_option maxRecDepth 10000 in
private theorem prime_239 : Nat.Prime 239 := by
  refine primeFromData 239 7 [(2, 1), (7, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_479 : Nat.Prime 479 := by
  refine primeFromData 479 13 [(2, 1), (239, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_239

set_option maxRecDepth 10000 in
private theorem prime_449 : Nat.Prime 449 := by
  refine primeFromData 449 3 [(2, 6), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_99679 : Nat.Prime 99679 := by
  refine primeFromData 99679 6 [(2, 1), (3, 1), (37, 1), (449, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_449

set_option maxRecDepth 10000 in
private theorem prime_318175369 : Nat.Prime 318175369 := by
  refine primeFromData 318175369 11 [(2, 3), (3, 1), (7, 1), (19, 1), (99679, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_99679

set_option maxRecDepth 10000 in
private theorem prime_3048120035021 : Nat.Prime 3048120035021 := by
  refine primeFromData 3048120035021 2 [(2, 2), (5, 1), (479, 1), (318175369, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_479
  · exact prime_318175369

set_option maxRecDepth 10000 in
private theorem prime_18288720210127 : Nat.Prime 18288720210127 := by
  refine primeFromData 18288720210127 3 [(2, 1), (3, 1), (3048120035021, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3048120035021

private theorem prime_97 : Nat.Prime 97 := by decide +kernel

private theorem prime_67 : Nat.Prime 67 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_421 : Nat.Prime 421 := by
  refine primeFromData 421 2 [(2, 2), (3, 1), (5, 1), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_8067203 : Nat.Prime 8067203 := by
  refine primeFromData 8067203 2 [(2, 1), (11, 1), (13, 1), (67, 1), (421, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_13
  · exact prime_67
  · exact prime_421

set_option maxRecDepth 10000 in
private theorem prime_422083 : Nat.Prime 422083 := by
  refine primeFromData 422083 2 [(2, 1), (3, 2), (131, 1), (179, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_131
  · exact prime_179

set_option maxRecDepth 10000 in
private theorem prime_13059248021 : Nat.Prime 13059248021 := by
  refine primeFromData 13059248021 11 [(2, 2), (5, 1), (7, 1), (13, 1), (17, 1), (422083, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_17
  · exact prime_422083

set_option maxRecDepth 10000 in
private theorem prime_4292024380071649414621 : Nat.Prime 4292024380071649414621 := by
  refine primeFromData 4292024380071649414621 2 [(2, 2), (3, 1), (5, 1), (7, 1), (97, 1), (8067203, 1), (13059248021, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_97
  · exact prime_8067203
  · exact prime_13059248021

set_option maxRecDepth 10000 in
private theorem prime_29856373962722415176000283880647397874573852878451 : Nat.Prime 29856373962722415176000283880647397874573852878451 := by
  refine primeFromData 29856373962722415176000283880647397874573852878451 2 [(2, 1), (5, 2), (4639, 1), (1639823813, 1), (18288720210127, 1), (4292024380071649414621, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_4639
  · exact prime_1639823813
  · exact prime_18288720210127
  · exact prime_4292024380071649414621

set_option maxRecDepth 10000 in
private theorem prime_394680297658846892741032110323460941022111737600761582137046153341929851 : Nat.Prime 394680297658846892741032110323460941022111737600761582137046153341929851 := by
  refine primeFromData 394680297658846892741032110323460941022111737600761582137046153341929851 2 [(2, 1), (3, 1), (5, 2), (7, 1), (17, 1), (740576905719377371, 1), (29856373962722415176000283880647397874573852878451, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_17
  · exact prime_740576905719377371
  · exact prime_29856373962722415176000283880647397874573852878451

set_option maxRecDepth 10000 in
private theorem prime_11171111111111111111111111111111111111111111111111111111111111111111111111111111111 : Nat.Prime 11171111111111111111111111111111111111111111111111111111111111111111111111111111111 := by
  refine primeFromData 11171111111111111111111111111111111111111111111111111111111111111111111111111111111 19 [(2, 1), (5, 1), (43, 1), (181, 1), (359, 1), (1013, 1), (394680297658846892741032110323460941022111737600761582137046153341929851, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_43
  · exact prime_181
  · exact prime_359
  · exact prime_1013
  · exact prime_394680297658846892741032110323460941022111737600761582137046153341929851

private theorem prime_61 : Nat.Prime 61 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_101 : Nat.Prime 101 := by
  refine primeFromData 101 2 [(2, 2), (5, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_157 : Nat.Prime 157 := by
  refine primeFromData 157 5 [(2, 2), (3, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_9901 : Nat.Prime 9901 := by
  refine primeFromData 9901 2 [(2, 2), (3, 2), (5, 2), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_631 : Nat.Prime 631 := by
  refine primeFromData 631 3 [(2, 1), (3, 2), (5, 1), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_1009 : Nat.Prime 1009 := by
  refine primeFromData 1009 11 [(2, 4), (3, 2), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_10337 : Nat.Prime 10337 := by
  refine primeFromData 10337 3 [(2, 5), (17, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_20860067 : Nat.Prime 20860067 := by
  refine primeFromData 20860067 2 [(2, 1), (1009, 1), (10337, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_1009
  · exact prime_10337

set_option maxRecDepth 10000 in
private theorem prime_109 : Nat.Prime 109 := by
  refine primeFromData 109 6 [(2, 2), (3, 3)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_419 : Nat.Prime 419 := by
  refine primeFromData 419 2 [(2, 1), (11, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_38911693 : Nat.Prime 38911693 := by
  refine primeFromData 38911693 5 [(2, 2), (3, 1), (71, 1), (109, 1), (419, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_71
  · exact prime_109
  · exact prime_419

set_option maxRecDepth 10000 in
private theorem prime_224029344365506957 : Nat.Prime 224029344365506957 := by
  refine primeFromData 224029344365506957 2 [(2, 2), (3, 1), (23, 1), (20860067, 1), (38911693, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_20860067
  · exact prime_38911693

set_option maxRecDepth 10000 in
private theorem prime_11026276270981521409627 : Nat.Prime 11026276270981521409627 := by
  refine primeFromData 11026276270981521409627 3 [(2, 1), (3, 1), (13, 1), (631, 1), (224029344365506957, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_631
  · exact prime_224029344365506957

set_option maxRecDepth 10000 in
private theorem prime_443 : Nat.Prime 443 := by
  refine primeFromData 443 2 [(2, 1), (13, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_211 : Nat.Prime 211 := by
  refine primeFromData 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_4643 : Nat.Prime 4643 := by
  refine primeFromData 4643 5 [(2, 1), (11, 1), (211, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_211

set_option maxRecDepth 10000 in
private theorem prime_2069 : Nat.Prime 2069 := by
  refine primeFromData 2069 2 [(2, 2), (11, 1), (47, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_47

set_option maxRecDepth 10000 in
private theorem prime_1559 : Nat.Prime 1559 := by
  refine primeFromData 1559 19 [(2, 1), (19, 1), (41, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_65479 : Nat.Prime 65479 := by
  refine primeFromData 65479 7 [(2, 1), (3, 1), (7, 1), (1559, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_1559

set_option maxRecDepth 10000 in
private theorem prime_21443982529993651 : Nat.Prime 21443982529993651 := by
  refine primeFromData 21443982529993651 2 [(2, 1), (3, 4), (5, 2), (11, 2), (17, 1), (19, 1), (2069, 1), (65479, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_17
  · exact prime_19
  · exact prime_2069
  · exact prime_65479

set_option maxRecDepth 10000 in
private theorem prime_149 : Nat.Prime 149 := by
  refine primeFromData 149 2 [(2, 2), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_229 : Nat.Prime 229 := by
  refine primeFromData 229 6 [(2, 2), (3, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_199 : Nat.Prime 199 := by
  refine primeFromData 199 3 [(2, 1), (3, 2), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_797 : Nat.Prime 797 := by
  refine primeFromData 797 2 [(2, 2), (199, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_199

set_option maxRecDepth 10000 in
private theorem prime_35069 : Nat.Prime 35069 := by
  refine primeFromData 35069 2 [(2, 2), (11, 1), (797, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_797

set_option maxRecDepth 10000 in
private theorem prime_70139 : Nat.Prime 70139 := by
  refine primeFromData 70139 2 [(2, 1), (35069, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_35069

set_option maxRecDepth 10000 in
private theorem prime_28336157 : Nat.Prime 28336157 := by
  refine primeFromData 28336157 2 [(2, 2), (101, 1), (70139, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_101
  · exact prime_70139

set_option maxRecDepth 10000 in
private theorem prime_566723141 : Nat.Prime 566723141 := by
  refine primeFromData 566723141 2 [(2, 2), (5, 1), (28336157, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_28336157

set_option maxRecDepth 10000 in
private theorem prime_23619887070599 : Nat.Prime 23619887070599 := by
  refine primeFromData 23619887070599 7 [(2, 1), (7, 1), (13, 1), (229, 1), (566723141, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_229
  · exact prime_566723141

set_option maxRecDepth 10000 in
private theorem prime_3223736666943633917 : Nat.Prime 3223736666943633917 := by
  refine primeFromData 3223736666943633917 2 [(2, 2), (149, 1), (229, 1), (23619887070599, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_149
  · exact prime_229
  · exact prime_23619887070599

set_option maxRecDepth 10000 in
private theorem prime_3209694420982918224595101033697656697811 : Nat.Prime 3209694420982918224595101033697656697811 := by
  refine primeFromData 3209694420982918224595101033697656697811 2 [(2, 1), (5, 1), (4643, 1), (21443982529993651, 1), (3223736666943633917, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_4643
  · exact prime_21443982529993651
  · exact prime_3223736666943633917

set_option maxRecDepth 10000 in
private theorem prime_946981822577958227148089418780089236808761819 : Nat.Prime 946981822577958227148089418780089236808761819 := by
  refine primeFromData 946981822577958227148089418780089236808761819 2 [(2, 1), (3, 2), (37, 1), (443, 1), (3209694420982918224595101033697656697811, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_443
  · exact prime_3209694420982918224595101033697656697811

set_option maxRecDepth 10000 in
private theorem prime_111111111111111111111111111111111111111111111112111111111111111111111111111111111111 : Nat.Prime 111111111111111111111111111111111111111111111112111111111111111111111111111111111111 := by
  refine primeFromData 111111111111111111111111111111111111111111111112111111111111111111111111111111111111 11 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (37, 1), (61, 1), (101, 1), (157, 1), (9901, 1), (11026276270981521409627, 1), (946981822577958227148089418780089236808761819, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_37
  · exact prime_61
  · exact prime_101
  · exact prime_157
  · exact prime_9901
  · exact prime_11026276270981521409627
  · exact prime_946981822577958227148089418780089236808761819

set_option maxRecDepth 10000 in
private theorem prime_947 : Nat.Prime 947 := by
  refine primeFromData 947 2 [(2, 1), (11, 1), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_5683 : Nat.Prime 5683 := by
  refine primeFromData 5683 2 [(2, 1), (3, 1), (947, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_947

set_option maxRecDepth 10000 in
private theorem prime_761 : Nat.Prime 761 := by
  refine primeFromData 761 6 [(2, 3), (5, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_4567 : Nat.Prime 4567 := by
  refine primeFromData 4567 3 [(2, 1), (3, 1), (761, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_761

set_option maxRecDepth 10000 in
private theorem prime_18269 : Nat.Prime 18269 := by
  refine primeFromData 18269 2 [(2, 2), (4567, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_4567

set_option maxRecDepth 10000 in
private theorem prime_2833 : Nat.Prime 2833 := by
  refine primeFromData 2833 5 [(2, 4), (3, 1), (59, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_59

set_option maxRecDepth 10000 in
private theorem prime_203977 : Nat.Prime 203977 := by
  refine primeFromData 203977 5 [(2, 3), (3, 2), (2833, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2833

set_option maxRecDepth 10000 in
private theorem prime_463 : Nat.Prime 463 := by
  refine primeFromData 463 3 [(2, 1), (3, 1), (7, 1), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_9934129 : Nat.Prime 9934129 := by
  refine primeFromData 9934129 11 [(2, 4), (3, 2), (149, 1), (463, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_149
  · exact prime_463

private theorem prime_83 : Nat.Prime 83 := by decide +kernel

private theorem prime_31 : Nat.Prime 31 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_373 : Nat.Prime 373 := by
  refine primeFromData 373 2 [(2, 2), (3, 1), (31, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31

set_option maxRecDepth 10000 in
private theorem prime_233 : Nat.Prime 233 := by
  refine primeFromData 233 3 [(2, 3), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_467 : Nat.Prime 467 := by
  refine primeFromData 467 2 [(2, 1), (233, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_233

set_option maxRecDepth 10000 in
private theorem prime_13935281 : Nat.Prime 13935281 := by
  refine primeFromData 13935281 6 [(2, 4), (5, 1), (373, 1), (467, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_373
  · exact prime_467

set_option maxRecDepth 10000 in
private theorem prime_4626513293 : Nat.Prime 4626513293 := by
  refine primeFromData 4626513293 2 [(2, 2), (83, 1), (13935281, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_83
  · exact prime_13935281

set_option maxRecDepth 10000 in
private theorem prime_1165881349837 : Nat.Prime 1165881349837 := by
  refine primeFromData 1165881349837 2 [(2, 2), (3, 2), (7, 1), (4626513293, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_4626513293

set_option maxRecDepth 10000 in
private theorem prime_641 : Nat.Prime 641 := by
  refine primeFromData 641 3 [(2, 7), (5, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_1283 : Nat.Prime 1283 := by
  refine primeFromData 1283 2 [(2, 1), (641, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_641

set_option maxRecDepth 10000 in
private theorem prime_1200889 : Nat.Prime 1200889 := by
  refine primeFromData 1200889 22 [(2, 3), (3, 2), (13, 1), (1283, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_1283

set_option maxRecDepth 10000 in
private theorem prime_557757699607 : Nat.Prime 557757699607 := by
  refine primeFromData 557757699607 3 [(2, 1), (3, 4), (47, 1), (61, 1), (1200889, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47
  · exact prime_61
  · exact prime_1200889

set_option maxRecDepth 10000 in
private theorem prime_173 : Nat.Prime 173 := by
  refine primeFromData 173 2 [(2, 2), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_2749 : Nat.Prime 2749 := by
  refine primeFromData 2749 6 [(2, 2), (3, 1), (229, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_229

set_option maxRecDepth 10000 in
private theorem prime_757 : Nat.Prime 757 := by
  refine primeFromData 757 2 [(2, 2), (3, 3), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_585919 : Nat.Prime 585919 := by
  refine primeFromData 585919 15 [(2, 1), (3, 2), (43, 1), (757, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_757

set_option maxRecDepth 10000 in
private theorem prime_1201 : Nat.Prime 1201 := by
  refine primeFromData 1201 11 [(2, 4), (3, 1), (5, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

private theorem prime_73 : Nat.Prime 73 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_293 : Nat.Prime 293 := by
  refine primeFromData 293 2 [(2, 2), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_73

set_option maxRecDepth 10000 in
private theorem prime_946391 : Nat.Prime 946391 := by
  refine primeFromData 946391 19 [(2, 1), (5, 1), (17, 1), (19, 1), (293, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_19
  · exact prime_293

set_option maxRecDepth 10000 in
private theorem prime_38593 : Nat.Prime 38593 := by
  refine primeFromData 38593 5 [(2, 6), (3, 2), (67, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_67

set_option maxRecDepth 10000 in
private theorem prime_231559 : Nat.Prime 231559 := by
  refine primeFromData 231559 3 [(2, 1), (3, 1), (38593, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_38593

set_option maxRecDepth 10000 in
private theorem prime_4168063 : Nat.Prime 4168063 := by
  refine primeFromData 4168063 3 [(2, 1), (3, 2), (231559, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_231559

set_option maxRecDepth 10000 in
private theorem prime_6168205977871443367 : Nat.Prime 6168205977871443367 := by
  refine primeFromData 6168205977871443367 5 [(2, 1), (3, 1), (7, 1), (31, 1), (1201, 1), (946391, 1), (4168063, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_31
  · exact prime_1201
  · exact prime_946391
  · exact prime_4168063

set_option maxRecDepth 10000 in
private theorem prime_1579060730335089501953 : Nat.Prime 1579060730335089501953 := by
  refine primeFromData 1579060730335089501953 3 [(2, 8), (6168205977871443367, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_6168205977871443367

set_option maxRecDepth 10000 in
private theorem prime_339683583082730363431902092432129309 : Nat.Prime 339683583082730363431902092432129309 := by
  refine primeFromData 339683583082730363431902092432129309 2 [(2, 2), (173, 1), (193, 1), (2749, 1), (585919, 1), (1579060730335089501953, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_173
  · exact prime_193
  · exact prime_2749
  · exact prime_585919
  · exact prime_1579060730335089501953

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111111111111111111111111111111111111111111111111111141111111111 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111141111111111 := by
  refine primeFromData 1111111111111111111111111111111111111111111111111111111111111111111111111141111111111 3 [(2, 1), (3, 1), (5, 1), (797, 1), (5683, 1), (18269, 1), (203977, 1), (9934129, 1), (1165881349837, 1), (557757699607, 1), (339683583082730363431902092432129309, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_797
  · exact prime_5683
  · exact prime_18269
  · exact prime_203977
  · exact prime_9934129
  · exact prime_1165881349837
  · exact prime_557757699607
  · exact prime_339683583082730363431902092432129309

set_option maxRecDepth 10000 in
private theorem prime_281 : Nat.Prime 281 := by
  refine primeFromData 281 3 [(2, 3), (5, 1), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_1933 : Nat.Prime 1933 := by
  refine primeFromData 1933 5 [(2, 2), (3, 1), (7, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_2689 : Nat.Prime 2689 := by
  refine primeFromData 2689 19 [(2, 7), (3, 1), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_4649 : Nat.Prime 4649 := by
  refine primeFromData 4649 3 [(2, 3), (7, 1), (83, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_83

set_option maxRecDepth 10000 in
private theorem prime_9907 : Nat.Prime 9907 := by
  refine primeFromData 9907 2 [(2, 1), (3, 1), (13, 1), (127, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_127

set_option maxRecDepth 10000 in
private theorem prime_121499449 : Nat.Prime 121499449 := by
  refine primeFromData 121499449 23 [(2, 3), (3, 1), (7, 1), (73, 1), (9907, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_73
  · exact prime_9907

set_option maxRecDepth 10000 in
private theorem prime_226549 : Nat.Prime 226549 := by
  refine primeFromData 226549 18 [(2, 2), (3, 2), (7, 1), (29, 1), (31, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_29
  · exact prime_31

set_option maxRecDepth 10000 in
private theorem prime_459691 : Nat.Prime 459691 := by
  refine primeFromData 459691 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (199, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_199

set_option maxRecDepth 10000 in
private theorem prime_909091 : Nat.Prime 909091 := by
  refine primeFromData 909091 7 [(2, 1), (3, 3), (5, 1), (7, 1), (13, 1), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_10838689 : Nat.Prime 10838689 := by
  refine primeFromData 10838689 29 [(2, 5), (3, 1), (7, 1), (127, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_127

set_option maxRecDepth 10000 in
private theorem prime_1811 : Nat.Prime 1811 := by
  refine primeFromData 1811 6 [(2, 1), (5, 1), (181, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_181

set_option maxRecDepth 10000 in
private theorem prime_3623 : Nat.Prime 3623 := by
  refine primeFromData 3623 5 [(2, 1), (1811, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1811

set_option maxRecDepth 10000 in
private theorem prime_7247 : Nat.Prime 7247 := by
  refine primeFromData 7247 5 [(2, 1), (3623, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3623

set_option maxRecDepth 10000 in
private theorem prime_260893 : Nat.Prime 260893 := by
  refine primeFromData 260893 2 [(2, 2), (3, 2), (7247, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7247

set_option maxRecDepth 10000 in
private theorem prime_137 : Nat.Prime 137 := by
  refine primeFromData 137 3 [(2, 3), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_397 : Nat.Prime 397 := by
  refine primeFromData 397 5 [(2, 2), (3, 2), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_92899 : Nat.Prime 92899 := by
  refine primeFromData 92899 7 [(2, 1), (3, 2), (13, 1), (397, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_397

set_option maxRecDepth 10000 in
private theorem prime_16952581117 : Nat.Prime 16952581117 := by
  refine primeFromData 16952581117 6 [(2, 2), (3, 2), (37, 1), (137, 1), (92899, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_137
  · exact prime_92899

set_option maxRecDepth 10000 in
private theorem prime_4458192223320340849 : Nat.Prime 4458192223320340849 := by
  refine primeFromData 4458192223320340849 17 [(2, 4), (3, 2), (7, 1), (260893, 1), (16952581117, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_260893
  · exact prime_16952581117

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111111111111111111111111111111111111111111111111111111111111101 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111101 := by
  refine primeFromData 11111111111111111111111111111111111111111111111111111111111111111111111111111111111101 2 [(2, 2), (3, 1), (5, 2), (7, 2), (11, 1), (13, 1), (29, 1), (37, 1), (43, 1), (101, 1), (127, 1), (239, 1), (281, 1), (1933, 1), (2689, 1), (4649, 1), (9901, 1), (121499449, 1), (226549, 1), (459691, 1), (909091, 1), (10838689, 1), (4458192223320340849, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_29
  · exact prime_37
  · exact prime_43
  · exact prime_101
  · exact prime_127
  · exact prime_239
  · exact prime_281
  · exact prime_1933
  · exact prime_2689
  · exact prime_4649
  · exact prime_9901
  · exact prime_121499449
  · exact prime_226549
  · exact prime_459691
  · exact prime_909091
  · exact prime_10838689
  · exact prime_4458192223320340849

set_option maxRecDepth 10000 in
private theorem prime_457 : Nat.Prime 457 := by
  refine primeFromData 457 13 [(2, 3), (3, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_103 : Nat.Prime 103 := by
  refine primeFromData 103 5 [(2, 1), (3, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_619 : Nat.Prime 619 := by
  refine primeFromData 619 2 [(2, 1), (3, 1), (103, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_103

set_option maxRecDepth 10000 in
private theorem prime_1483 : Nat.Prime 1483 := by
  refine primeFromData 1483 2 [(2, 1), (3, 1), (13, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_149111 : Nat.Prime 149111 := by
  refine primeFromData 149111 7 [(2, 1), (5, 1), (13, 1), (31, 1), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_31
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_298223 : Nat.Prime 298223 := by
  refine primeFromData 298223 5 [(2, 1), (149111, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_149111

set_option maxRecDepth 10000 in
private theorem prime_431 : Nat.Prime 431 := by
  refine primeFromData 431 7 [(2, 1), (5, 1), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_521 : Nat.Prime 521 := by
  refine primeFromData 521 3 [(2, 3), (5, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_5857 : Nat.Prime 5857 := by
  refine primeFromData 5857 7 [(2, 5), (3, 1), (61, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61

set_option maxRecDepth 10000 in
private theorem prime_3137 : Nat.Prime 3137 := by
  refine primeFromData 3137 3 [(2, 6), (7, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_175673 : Nat.Prime 175673 := by
  refine primeFromData 175673 5 [(2, 3), (7, 1), (3137, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_3137

set_option maxRecDepth 10000 in
private theorem prime_271 : Nat.Prime 271 := by
  refine primeFromData 271 6 [(2, 1), (3, 3), (5, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_4337 : Nat.Prime 4337 := by
  refine primeFromData 4337 3 [(2, 4), (271, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_271

set_option maxRecDepth 10000 in
private theorem prime_607 : Nat.Prime 607 := by
  refine primeFromData 607 3 [(2, 1), (3, 1), (101, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_101

set_option maxRecDepth 10000 in
private theorem prime_105619 : Nat.Prime 105619 := by
  refine primeFromData 105619 3 [(2, 1), (3, 1), (29, 1), (607, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_607

set_option maxRecDepth 10000 in
private theorem prime_1267429 : Nat.Prime 1267429 := by
  refine primeFromData 1267429 13 [(2, 2), (3, 1), (105619, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_105619

set_option maxRecDepth 10000 in
private theorem prime_307823016089 : Nat.Prime 307823016089 := by
  refine primeFromData 307823016089 3 [(2, 3), (7, 1), (4337, 1), (1267429, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_4337
  · exact prime_1267429

set_option maxRecDepth 10000 in
private theorem prime_466044046358747 : Nat.Prime 466044046358747 := by
  refine primeFromData 466044046358747 2 [(2, 1), (757, 1), (307823016089, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_757
  · exact prime_307823016089

set_option maxRecDepth 10000 in
private theorem prime_3014950811063995168279488652877 : Nat.Prime 3014950811063995168279488652877 := by
  refine primeFromData 3014950811063995168279488652877 2 [(2, 2), (7, 1), (431, 1), (521, 1), (5857, 1), (175673, 1), (466044046358747, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_431
  · exact prime_521
  · exact prime_5857
  · exact prime_175673
  · exact prime_466044046358747

set_option maxRecDepth 10000 in
private theorem prime_409 : Nat.Prime 409 := by
  refine primeFromData 409 21 [(2, 3), (3, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_487 : Nat.Prime 487 := by
  refine primeFromData 487 3 [(2, 1), (3, 5)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_2029 : Nat.Prime 2029 := by
  refine primeFromData 2029 2 [(2, 2), (3, 1), (13, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_36523 : Nat.Prime 36523 := by
  refine primeFromData 36523 2 [(2, 1), (3, 2), (2029, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2029

set_option maxRecDepth 10000 in
private theorem prime_1612855681 : Nat.Prime 1612855681 := by
  refine primeFromData 1612855681 11 [(2, 7), (3, 1), (5, 1), (23, 1), (36523, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_36523

set_option maxRecDepth 10000 in
private theorem prime_251 : Nat.Prime 251 := by
  refine primeFromData 251 6 [(2, 1), (5, 3)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_557497607 : Nat.Prime 557497607 := by
  refine primeFromData 557497607 5 [(2, 1), (97, 1), (107, 2), (251, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_97
  · exact prime_107
  · exact prime_251

set_option maxRecDepth 10000 in
private theorem prime_1103845261861 : Nat.Prime 1103845261861 := by
  refine primeFromData 1103845261861 2 [(2, 2), (3, 2), (5, 1), (11, 1), (557497607, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_557497607

set_option maxRecDepth 10000 in
private theorem prime_43754833679538253341296290831 : Nat.Prime 43754833679538253341296290831 := by
  refine primeFromData 43754833679538253341296290831 11 [(2, 1), (3, 1), (5, 1), (13, 1), (29, 1), (41, 1), (53, 1), (1612855681, 1), (1103845261861, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_29
  · exact prime_41
  · exact prime_53
  · exact prime_1612855681
  · exact prime_1103845261861

set_option maxRecDepth 10000 in
private theorem prime_6013501135386112861542799176647840371 : Nat.Prime 6013501135386112861542799176647840371 := by
  refine primeFromData 6013501135386112861542799176647840371 3 [(2, 1), (3, 1), (5, 1), (23, 1), (409, 1), (487, 1), (43754833679538253341296290831, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_409
  · exact prime_487
  · exact prime_43754833679538253341296290831

set_option maxRecDepth 10000 in
private theorem prime_32441431793082185148692427091934866416273068335289613882393276908942873047 : Nat.Prime 32441431793082185148692427091934866416273068335289613882393276908942873047 := by
  refine primeFromData 32441431793082185148692427091934866416273068335289613882393276908942873047 3 [(2, 1), (3, 1), (298223, 1), (3014950811063995168279488652877, 1), (6013501135386112861542799176647840371, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_298223
  · exact prime_3014950811063995168279488652877
  · exact prime_6013501135386112861542799176647840371

set_option maxRecDepth 10000 in
private theorem prime_111191111111111111111111111111111111111111111111111111111111111111111111111111111111111 : Nat.Prime 111191111111111111111111111111111111111111111111111111111111111111111111111111111111111 := by
  refine primeFromData 111191111111111111111111111111111111111111111111111111111111111111111111111111111111111 11 [(2, 1), (5, 1), (19, 1), (43, 1), (457, 1), (619, 1), (1483, 1), (32441431793082185148692427091934866416273068335289613882393276908942873047, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_43
  · exact prime_457
  · exact prime_619
  · exact prime_1483
  · exact prime_32441431793082185148692427091934866416273068335289613882393276908942873047

set_option maxRecDepth 10000 in
private theorem prime_11941 : Nat.Prime 11941 := by
  refine primeFromData 11941 10 [(2, 2), (3, 1), (5, 1), (199, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_199

set_option maxRecDepth 10000 in
private theorem prime_811 : Nat.Prime 811 := by
  refine primeFromData 811 3 [(2, 1), (3, 4), (5, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_265377043 : Nat.Prime 265377043 := by
  refine primeFromData 265377043 2 [(2, 1), (3, 2), (7, 3), (53, 1), (811, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_53
  · exact prime_811

set_option maxRecDepth 10000 in
private theorem prime_277 : Nat.Prime 277 := by
  refine primeFromData 277 5 [(2, 2), (3, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_3011 : Nat.Prime 3011 := by
  refine primeFromData 3011 2 [(2, 1), (5, 1), (7, 1), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_523 : Nat.Prime 523 := by
  refine primeFromData 523 2 [(2, 1), (3, 2), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_3548033 : Nat.Prime 3548033 := by
  refine primeFromData 3548033 3 [(2, 7), (53, 1), (523, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_523

set_option maxRecDepth 10000 in
private theorem prime_70960661 : Nat.Prime 70960661 := by
  refine primeFromData 70960661 2 [(2, 2), (5, 1), (3548033, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_3548033

set_option maxRecDepth 10000 in
private theorem prime_567685289 : Nat.Prime 567685289 := by
  refine primeFromData 567685289 3 [(2, 3), (70960661, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_70960661

set_option maxRecDepth 10000 in
private theorem prime_4734762122345831 : Nat.Prime 4734762122345831 := by
  refine primeFromData 4734762122345831 7 [(2, 1), (5, 1), (277, 1), (3011, 1), (567685289, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_277
  · exact prime_3011
  · exact prime_567685289

set_option maxRecDepth 10000 in
private theorem prime_7759 : Nat.Prime 7759 := by
  refine primeFromData 7759 3 [(2, 1), (3, 2), (431, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_431

set_option maxRecDepth 10000 in
private theorem prime_1024189 : Nat.Prime 1024189 := by
  refine primeFromData 1024189 2 [(2, 2), (3, 1), (11, 1), (7759, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_7759

set_option maxRecDepth 10000 in
private theorem prime_88047479953 : Nat.Prime 88047479953 := by
  refine primeFromData 88047479953 5 [(2, 4), (3, 3), (199, 1), (1024189, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_199
  · exact prime_1024189

set_option maxRecDepth 10000 in
private theorem prime_32577567582611 : Nat.Prime 32577567582611 := by
  refine primeFromData 32577567582611 2 [(2, 1), (5, 1), (37, 1), (88047479953, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_37
  · exact prime_88047479953

set_option maxRecDepth 10000 in
private theorem prime_269 : Nat.Prime 269 := by
  refine primeFromData 269 2 [(2, 2), (67, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_67

set_option maxRecDepth 10000 in
private theorem prime_26317 : Nat.Prime 26317 := by
  refine primeFromData 26317 6 [(2, 2), (3, 2), (17, 1), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_1039 : Nat.Prime 1039 := by
  refine primeFromData 1039 3 [(2, 1), (3, 1), (173, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_173

set_option maxRecDepth 10000 in
private theorem prime_222347 : Nat.Prime 222347 := by
  refine primeFromData 222347 2 [(2, 1), (107, 1), (1039, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_107
  · exact prime_1039

set_option maxRecDepth 10000 in
private theorem prime_32017969 : Nat.Prime 32017969 := by
  refine primeFromData 32017969 23 [(2, 4), (3, 2), (222347, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_222347

set_option maxRecDepth 10000 in
private theorem prime_1126519798978988891 : Nat.Prime 1126519798978988891 := by
  refine primeFromData 1126519798978988891 2 [(2, 1), (5, 1), (7, 1), (71, 1), (269, 1), (26317, 1), (32017969, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_71
  · exact prime_269
  · exact prime_26317
  · exact prime_32017969

set_option maxRecDepth 10000 in
private theorem prime_643 : Nat.Prime 643 := by
  refine primeFromData 643 11 [(2, 1), (3, 1), (107, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_107

set_option maxRecDepth 10000 in
private theorem prime_911 : Nat.Prime 911 := by
  refine primeFromData 911 17 [(2, 1), (5, 1), (7, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_3659 : Nat.Prime 3659 := by
  refine primeFromData 3659 2 [(2, 1), (31, 1), (59, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_59

set_option maxRecDepth 10000 in
private theorem prime_1999 : Nat.Prime 1999 := by
  refine primeFromData 1999 3 [(2, 1), (3, 3), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_595703 : Nat.Prime 595703 := by
  refine primeFromData 595703 5 [(2, 1), (149, 1), (1999, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_149
  · exact prime_1999

set_option maxRecDepth 10000 in
private theorem prime_754831638520586894233 : Nat.Prime 754831638520586894233 := by
  refine primeFromData 754831638520586894233 5 [(2, 3), (3, 3), (7, 1), (17, 1), (23, 1), (643, 1), (911, 1), (3659, 1), (595703, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17
  · exact prime_23
  · exact prime_643
  · exact prime_911
  · exact prime_3659
  · exact prime_595703

set_option maxRecDepth 10000 in
private theorem prime_9305008886283486400729512696684625333817193801282230224529864426020526849603141371 : Nat.Prime 9305008886283486400729512696684625333817193801282230224529864426020526849603141371 := by
  refine primeFromData 9305008886283486400729512696684625333817193801282230224529864426020526849603141371 2 [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (67, 1), (265377043, 1), (4734762122345831, 1), (32577567582611, 1), (1126519798978988891, 1), (754831638520586894233, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_19
  · exact prime_67
  · exact prime_265377043
  · exact prime_4734762122345831
  · exact prime_32577567582611
  · exact prime_1126519798978988891
  · exact prime_754831638520586894233

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111111111111111111111111811111111111111111111111111111111111111111 : Nat.Prime 1111111111111111111111111111111111111111111111811111111111111111111111111111111111111111 := by
  refine primeFromData 1111111111111111111111111111111111111111111111811111111111111111111111111111111111111111 11 [(2, 1), (5, 1), (11941, 1), (9305008886283486400729512696684625333817193801282230224529864426020526849603141371, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11941
  · exact prime_9305008886283486400729512696684625333817193801282230224529864426020526849603141371

set_option maxRecDepth 10000 in
private theorem prime_283 : Nat.Prime 283 := by
  refine primeFromData 283 3 [(2, 1), (3, 1), (47, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47

set_option maxRecDepth 10000 in
private theorem prime_1699 : Nat.Prime 1699 := by
  refine primeFromData 1699 3 [(2, 1), (3, 1), (283, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_283

set_option maxRecDepth 10000 in
private theorem prime_3359 : Nat.Prime 3359 := by
  refine primeFromData 3359 11 [(2, 1), (23, 1), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_73

set_option maxRecDepth 10000 in
private theorem prime_6719 : Nat.Prime 6719 := by
  refine primeFromData 6719 11 [(2, 1), (3359, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3359

set_option maxRecDepth 10000 in
private theorem prime_8647 : Nat.Prime 8647 := by
  refine primeFromData 8647 3 [(2, 1), (3, 1), (11, 1), (131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_131

set_option maxRecDepth 10000 in
private theorem prime_15607 : Nat.Prime 15607 := by
  refine primeFromData 15607 3 [(2, 1), (3, 3), (17, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_1167799 : Nat.Prime 1167799 := by
  refine primeFromData 1167799 3 [(2, 1), (3, 1), (17, 1), (107, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_107

set_option maxRecDepth 10000 in
private theorem prime_1621 : Nat.Prime 1621 := by
  refine primeFromData 1621 2 [(2, 2), (3, 4), (5, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_20921 : Nat.Prime 20921 := by
  refine primeFromData 20921 3 [(2, 3), (5, 1), (523, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_523

set_option maxRecDepth 10000 in
private theorem prime_41843 : Nat.Prime 41843 := by
  refine primeFromData 41843 2 [(2, 1), (20921, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_20921

set_option maxRecDepth 10000 in
private theorem prime_2557 : Nat.Prime 2557 := by
  refine primeFromData 2557 2 [(2, 2), (3, 2), (71, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_71

set_option maxRecDepth 10000 in
private theorem prime_163 : Nat.Prime 163 := by
  refine primeFromData 163 2 [(2, 1), (3, 4)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_653 : Nat.Prime 653 := by
  refine primeFromData 653 2 [(2, 2), (163, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_163

set_option maxRecDepth 10000 in
private theorem prime_16979 : Nat.Prime 16979 := by
  refine primeFromData 16979 2 [(2, 1), (13, 1), (653, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_653

set_option maxRecDepth 10000 in
private theorem prime_10419672721 : Nat.Prime 10419672721 := by
  refine primeFromData 10419672721 7 [(2, 4), (3, 1), (5, 1), (2557, 1), (16979, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_2557
  · exact prime_16979

set_option maxRecDepth 10000 in
private theorem prime_1354557453731 : Nat.Prime 1354557453731 := by
  refine primeFromData 1354557453731 10 [(2, 1), (5, 1), (13, 1), (10419672721, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_10419672721

set_option maxRecDepth 10000 in
private theorem prime_175667389534641692181017 : Nat.Prime 175667389534641692181017 := by
  refine primeFromData 175667389534641692181017 3 [(2, 3), (239, 1), (1621, 1), (41843, 1), (1354557453731, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_239
  · exact prime_1621
  · exact prime_41843
  · exact prime_1354557453731

set_option maxRecDepth 10000 in
private theorem prime_2551 : Nat.Prime 2551 := by
  refine primeFromData 2551 6 [(2, 1), (3, 1), (5, 2), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_1553 : Nat.Prime 1553 := by
  refine primeFromData 1553 3 [(2, 4), (97, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_97

set_option maxRecDepth 10000 in
private theorem prime_46591 : Nat.Prime 46591 := by
  refine primeFromData 46591 6 [(2, 1), (3, 1), (5, 1), (1553, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1553

set_option maxRecDepth 10000 in
private theorem prime_113 : Nat.Prime 113 := by
  refine primeFromData 113 3 [(2, 4), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_227 : Nat.Prime 227 := by
  refine primeFromData 227 2 [(2, 1), (113, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_113

set_option maxRecDepth 10000 in
private theorem prime_110323 : Nat.Prime 110323 := by
  refine primeFromData 110323 3 [(2, 1), (3, 5), (227, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_227

set_option maxRecDepth 10000 in
private theorem prime_197 : Nat.Prime 197 := by
  refine primeFromData 197 2 [(2, 2), (7, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_4729 : Nat.Prime 4729 := by
  refine primeFromData 4729 17 [(2, 3), (3, 1), (197, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_197

set_option maxRecDepth 10000 in
private theorem prime_307 : Nat.Prime 307 := by
  refine primeFromData 307 5 [(2, 1), (3, 2), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_1229 : Nat.Prime 1229 := by
  refine primeFromData 1229 2 [(2, 2), (307, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_307

set_option maxRecDepth 10000 in
private theorem prime_2459 : Nat.Prime 2459 := by
  refine primeFromData 2459 2 [(2, 1), (1229, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1229

set_option maxRecDepth 10000 in
private theorem prime_4919 : Nat.Prime 4919 := by
  refine primeFromData 4919 13 [(2, 1), (2459, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_2459

set_option maxRecDepth 10000 in
private theorem prime_418715119 : Nat.Prime 418715119 := by
  refine primeFromData 418715119 6 [(2, 1), (3, 2), (4729, 1), (4919, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_4729
  · exact prime_4919

set_option maxRecDepth 10000 in
private theorem prime_4231 : Nat.Prime 4231 := by
  refine primeFromData 4231 3 [(2, 1), (3, 2), (5, 1), (47, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_47

set_option maxRecDepth 10000 in
private theorem prime_541 : Nat.Prime 541 := by
  refine primeFromData 541 2 [(2, 2), (3, 3), (5, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_15149 : Nat.Prime 15149 := by
  refine primeFromData 15149 2 [(2, 2), (7, 1), (541, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_541

set_option maxRecDepth 10000 in
private theorem prime_897335867 : Nat.Prime 897335867 := by
  refine primeFromData 897335867 5 [(2, 1), (7, 1), (4231, 1), (15149, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_4231
  · exact prime_15149

set_option maxRecDepth 10000 in
private theorem prime_236479479491572245045436577973073 : Nat.Prime 236479479491572245045436577973073 := by
  refine primeFromData 236479479491572245045436577973073 5 [(2, 4), (3, 1), (2551, 1), (46591, 1), (110323, 1), (418715119, 1), (897335867, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2551
  · exact prime_46591
  · exact prime_110323
  · exact prime_418715119
  · exact prime_897335867

set_option maxRecDepth 10000 in
private theorem prime_15134686687460623682907940990276673 : Nat.Prime 15134686687460623682907940990276673 := by
  refine primeFromData 15134686687460623682907940990276673 3 [(2, 6), (236479479491572245045436577973073, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_236479479491572245045436577973073

set_option maxRecDepth 10000 in
private theorem prime_690303949153187471281893133735132878718467125541308805169559038384313056915391 : Nat.Prime 690303949153187471281893133735132878718467125541308805169559038384313056915391 := by
  refine primeFromData 690303949153187471281893133735132878718467125541308805169559038384313056915391 17 [(2, 1), (5, 1), (13, 1), (19, 1), (23, 1), (29, 1), (8647, 1), (15607, 1), (1167799, 1), (175667389534641692181017, 1), (15134686687460623682907940990276673, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_19
  · exact prime_23
  · exact prime_29
  · exact prime_8647
  · exact prime_15607
  · exact prime_1167799
  · exact prime_175667389534641692181017
  · exact prime_15134686687460623682907940990276673

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111111111111111111111111110111111111111111111111111111111111111111 : Nat.Prime 11111111111111111111111111111111111111111111111110111111111111111111111111111111111111111 := by
  refine primeFromData 11111111111111111111111111111111111111111111111110111111111111111111111111111111111111111 3 [(2, 1), (3, 1), (5, 1), (47, 1), (1699, 1), (6719, 1), (690303949153187471281893133735132878718467125541308805169559038384313056915391, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_47
  · exact prime_1699
  · exact prime_6719
  · exact prime_690303949153187471281893133735132878718467125541308805169559038384313056915391

set_option maxRecDepth 10000 in
private theorem prime_257 : Nat.Prime 257 := by
  refine primeFromData 257 3 [(2, 8)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact prime_2

set_option maxRecDepth 10000 in
private theorem prime_17477 : Nat.Prime 17477 := by
  refine primeFromData 17477 2 [(2, 2), (17, 1), (257, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_257

set_option maxRecDepth 10000 in
private theorem prime_325889 : Nat.Prime 325889 := by
  refine primeFromData 325889 3 [(2, 8), (19, 1), (67, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_67

set_option maxRecDepth 10000 in
private theorem prime_401 : Nat.Prime 401 := by
  refine primeFromData 401 3 [(2, 4), (5, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_3209 : Nat.Prime 3209 := by
  refine primeFromData 3209 3 [(2, 3), (401, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_401

set_option maxRecDepth 10000 in
private theorem prime_11867 : Nat.Prime 11867 := by
  refine primeFromData 11867 2 [(2, 1), (17, 1), (349, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_349

set_option maxRecDepth 10000 in
private theorem prime_3808120301 : Nat.Prime 3808120301 := by
  refine primeFromData 3808120301 2 [(2, 2), (5, 2), (3209, 1), (11867, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_3209
  · exact prime_11867

set_option maxRecDepth 10000 in
private theorem prime_26987 : Nat.Prime 26987 := by
  refine primeFromData 26987 2 [(2, 1), (103, 1), (131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_103
  · exact prime_131

set_option maxRecDepth 10000 in
private theorem prime_2721007 : Nat.Prime 2721007 := by
  refine primeFromData 2721007 3 [(2, 1), (3, 3), (41, 1), (1229, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_1229

set_option maxRecDepth 10000 in
private theorem prime_2796371889023576686091 : Nat.Prime 2796371889023576686091 := by
  refine primeFromData 2796371889023576686091 2 [(2, 1), (5, 1), (3808120301, 1), (26987, 1), (2721007, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_3808120301
  · exact prime_26987
  · exact prime_2721007

set_option maxRecDepth 10000 in
private theorem prime_167 : Nat.Prime 167 := by
  refine primeFromData 167 5 [(2, 1), (83, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_83

set_option maxRecDepth 10000 in
private theorem prime_2339 : Nat.Prime 2339 := by
  refine primeFromData 2339 2 [(2, 1), (7, 1), (167, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_167

set_option maxRecDepth 10000 in
private theorem prime_18713 : Nat.Prime 18713 := by
  refine primeFromData 18713 3 [(2, 3), (2339, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_2339

set_option maxRecDepth 10000 in
private theorem prime_11115523 : Nat.Prime 11115523 := by
  refine primeFromData 11115523 2 [(2, 1), (3, 3), (11, 1), (18713, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_18713

set_option maxRecDepth 10000 in
private theorem prime_1511711129 : Nat.Prime 1511711129 := by
  refine primeFromData 1511711129 3 [(2, 3), (17, 1), (11115523, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_11115523

set_option maxRecDepth 10000 in
private theorem prime_547 : Nat.Prime 547 := by
  refine primeFromData 547 2 [(2, 1), (3, 1), (7, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_683 : Nat.Prime 683 := by
  refine primeFromData 683 5 [(2, 1), (11, 1), (31, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_31

set_option maxRecDepth 10000 in
private theorem prime_1367 : Nat.Prime 1367 := by
  refine primeFromData 1367 5 [(2, 1), (683, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_683

set_option maxRecDepth 10000 in
private theorem prime_4921201 : Nat.Prime 4921201 := by
  refine primeFromData 4921201 11 [(2, 4), (3, 2), (5, 2), (1367, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1367

set_option maxRecDepth 10000 in
private theorem prime_17681 : Nat.Prime 17681 := by
  refine primeFromData 17681 3 [(2, 4), (5, 1), (13, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_1021 : Nat.Prime 1021 := by
  refine primeFromData 1021 10 [(2, 2), (3, 1), (5, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_61261 : Nat.Prime 61261 := by
  refine primeFromData 61261 2 [(2, 2), (3, 1), (5, 1), (1021, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1021

set_option maxRecDepth 10000 in
private theorem prime_16073 : Nat.Prime 16073 := by
  refine primeFromData 16073 3 [(2, 3), (7, 2), (41, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_1864469 : Nat.Prime 1864469 := by
  refine primeFromData 1864469 2 [(2, 2), (29, 1), (16073, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_16073

set_option maxRecDepth 10000 in
private theorem prime_3997421537 : Nat.Prime 3997421537 := by
  refine primeFromData 3997421537 3 [(2, 5), (67, 1), (1864469, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_67
  · exact prime_1864469

set_option maxRecDepth 10000 in
private theorem prime_16652250772914677 : Nat.Prime 16652250772914677 := by
  refine primeFromData 16652250772914677 2 [(2, 2), (17, 1), (61261, 1), (3997421537, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_61261
  · exact prime_3997421537

set_option maxRecDepth 10000 in
private theorem prime_61779850367513451671 : Nat.Prime 61779850367513451671 := by
  refine primeFromData 61779850367513451671 7 [(2, 1), (5, 1), (7, 1), (53, 1), (16652250772914677, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_53
  · exact prime_16652250772914677

set_option maxRecDepth 10000 in
private theorem prime_3563178941043193415801530163 : Nat.Prime 3563178941043193415801530163 := by
  refine primeFromData 3563178941043193415801530163 2 [(2, 1), (7, 1), (233, 1), (17681, 1), (61779850367513451671, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_233
  · exact prime_17681
  · exact prime_61779850367513451671

set_option maxRecDepth 10000 in
private theorem prime_1745691313367613493905048589874876449703 : Nat.Prime 1745691313367613493905048589874876449703 := by
  refine primeFromData 1745691313367613493905048589874876449703 5 [(2, 1), (7, 1), (13, 1), (547, 1), (4921201, 1), (3563178941043193415801530163, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_547
  · exact prime_4921201
  · exact prime_3563178941043193415801530163

set_option maxRecDepth 10000 in
private theorem prime_960589078982786994434088166626257110531836319466069 : Nat.Prime 960589078982786994434088166626257110531836319466069 := by
  refine primeFromData 960589078982786994434088166626257110531836319466069 2 [(2, 2), (7, 1), (13, 1), (1511711129, 1), (1745691313367613493905048589874876449703, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_1511711129
  · exact prime_1745691313367613493905048589874876449703

set_option maxRecDepth 10000 in
private theorem prime_111111011111111111111111111111111111111111111111111111111111111111111111111111111111111111 : Nat.Prime 111111011111111111111111111111111111111111111111111111111111111111111111111111111111111111 := by
  refine primeFromData 111111011111111111111111111111111111111111111111111111111111111111111111111111111111111111 7 [(2, 1), (5, 1), (11, 1), (103, 1), (641, 1), (17477, 1), (325889, 1), (2796371889023576686091, 1), (960589078982786994434088166626257110531836319466069, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_103
  · exact prime_641
  · exact prime_17477
  · exact prime_325889
  · exact prime_2796371889023576686091
  · exact prime_960589078982786994434088166626257110531836319466069

set_option maxRecDepth 10000 in
private theorem prime_263 : Nat.Prime 263 := by
  refine primeFromData 263 5 [(2, 1), (131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_131

set_option maxRecDepth 10000 in
private theorem prime_19463 : Nat.Prime 19463 := by
  refine primeFromData 19463 5 [(2, 1), (37, 1), (263, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_37
  · exact prime_263

set_option maxRecDepth 10000 in
private theorem prime_26339 : Nat.Prime 26339 := by
  refine primeFromData 26339 2 [(2, 1), (13, 1), (1013, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_1013

set_option maxRecDepth 10000 in
private theorem prime_99191 : Nat.Prime 99191 := by
  refine primeFromData 99191 11 [(2, 1), (5, 1), (7, 1), (13, 1), (109, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_109

set_option maxRecDepth 10000 in
private theorem prime_1123 : Nat.Prime 1123 := by
  refine primeFromData 1123 2 [(2, 1), (3, 1), (11, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_13477 : Nat.Prime 13477 := by
  refine primeFromData 13477 2 [(2, 2), (3, 1), (1123, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1123

set_option maxRecDepth 10000 in
private theorem prime_27397 : Nat.Prime 27397 := by
  refine primeFromData 27397 2 [(2, 2), (3, 2), (761, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_761

set_option maxRecDepth 10000 in
private theorem prime_22751 : Nat.Prime 22751 := by
  refine primeFromData 22751 21 [(2, 1), (5, 3), (7, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_45503 : Nat.Prime 45503 := by
  refine primeFromData 45503 5 [(2, 1), (22751, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_22751

set_option maxRecDepth 10000 in
private theorem prime_1990904637667357201 : Nat.Prime 1990904637667357201 := by
  refine primeFromData 1990904637667357201 14 [(2, 4), (3, 1), (5, 2), (821, 1), (1621, 1), (27397, 1), (45503, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_821
  · exact prime_1621
  · exact prime_27397
  · exact prime_45503

set_option maxRecDepth 10000 in
private theorem prime_2897793554599041083770717 : Nat.Prime 2897793554599041083770717 := by
  refine primeFromData 2897793554599041083770717 2 [(2, 2), (3, 3), (13477, 1), (1990904637667357201, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13477
  · exact prime_1990904637667357201

set_option maxRecDepth 10000 in
private theorem prime_5987 : Nat.Prime 5987 := by
  refine primeFromData 5987 2 [(2, 1), (41, 1), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_73

set_option maxRecDepth 10000 in
private theorem prime_2622307 : Nat.Prime 2622307 := by
  refine primeFromData 2622307 2 [(2, 1), (3, 1), (73, 1), (5987, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73
  · exact prime_5987

set_option maxRecDepth 10000 in
private theorem prime_971 : Nat.Prime 971 := by
  refine primeFromData 971 6 [(2, 1), (5, 1), (97, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_97

set_option maxRecDepth 10000 in
private theorem prime_29131 : Nat.Prime 29131 := by
  refine primeFromData 29131 2 [(2, 1), (3, 1), (5, 1), (971, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_971

set_option maxRecDepth 10000 in
private theorem prime_3787031 : Nat.Prime 3787031 := by
  refine primeFromData 3787031 23 [(2, 1), (5, 1), (13, 1), (29131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_29131

set_option maxRecDepth 10000 in
private theorem prime_1289 : Nat.Prime 1289 := by
  refine primeFromData 1289 6 [(2, 3), (7, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_18778153 : Nat.Prime 18778153 := by
  refine primeFromData 18778153 10 [(2, 3), (3, 1), (607, 1), (1289, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_607
  · exact prime_1289

set_option maxRecDepth 10000 in
private theorem prime_225337837 : Nat.Prime 225337837 := by
  refine primeFromData 225337837 2 [(2, 2), (3, 1), (18778153, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_18778153

set_option maxRecDepth 10000 in
private theorem prime_31328857071024267464207 : Nat.Prime 31328857071024267464207 := by
  refine primeFromData 31328857071024267464207 5 [(2, 1), (7, 1), (2622307, 1), (3787031, 1), (225337837, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_2622307
  · exact prime_3787031
  · exact prime_225337837

set_option maxRecDepth 10000 in
private theorem prime_317 : Nat.Prime 317 := by
  refine primeFromData 317 2 [(2, 2), (79, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_79

set_option maxRecDepth 10000 in
private theorem prime_2081 : Nat.Prime 2081 := by
  refine primeFromData 2081 3 [(2, 5), (5, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_116537 : Nat.Prime 116537 := by
  refine primeFromData 116537 3 [(2, 3), (7, 1), (2081, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_2081

set_option maxRecDepth 10000 in
private theorem prime_1291 : Nat.Prime 1291 := by
  refine primeFromData 1291 2 [(2, 1), (3, 1), (5, 1), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_1673137 : Nat.Prime 1673137 := by
  refine primeFromData 1673137 10 [(2, 4), (3, 4), (1291, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1291

set_option maxRecDepth 10000 in
private theorem prime_91939 : Nat.Prime 91939 := by
  refine primeFromData 91939 2 [(2, 1), (3, 1), (7, 1), (11, 1), (199, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_199

set_option maxRecDepth 10000 in
private theorem prime_14459695008443 : Nat.Prime 14459695008443 := by
  refine primeFromData 14459695008443 2 [(2, 1), (47, 1), (1673137, 1), (91939, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_1673137
  · exact prime_91939

set_option maxRecDepth 10000 in
private theorem prime_38116723974239613174421 : Nat.Prime 38116723974239613174421 := by
  refine primeFromData 38116723974239613174421 2 [(2, 2), (3, 1), (5, 1), (13, 1), (29, 1), (116537, 1), (14459695008443, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_29
  · exact prime_116537
  · exact prime_14459695008443

set_option maxRecDepth 10000 in
private theorem prime_72498008999003744257748743 : Nat.Prime 72498008999003744257748743 := by
  refine primeFromData 72498008999003744257748743 3 [(2, 1), (3, 1), (317, 1), (38116723974239613174421, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_317
  · exact prime_38116723974239613174421

set_option maxRecDepth 10000 in
private theorem prime_1338688085676037483266398929049531459170013391700133868808567603748326639892904953145917 : Nat.Prime 1338688085676037483266398929049531459170013391700133868808567603748326639892904953145917 := by
  refine primeFromData 1338688085676037483266398929049531459170013391700133868808567603748326639892904953145917 2 [(2, 2), (19463, 1), (26339, 1), (99191, 1), (2897793554599041083770717, 1), (31328857071024267464207, 1), (72498008999003744257748743, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19463
  · exact prime_26339
  · exact prime_99191
  · exact prime_2897793554599041083770717
  · exact prime_31328857071024267464207
  · exact prime_72498008999003744257748743

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111 : Nat.Prime 1111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111 := by
  refine primeFromData 1111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111 14 [(2, 1), (5, 1), (83, 1), (1338688085676037483266398929049531459170013391700133868808567603748326639892904953145917, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_83
  · exact prime_1338688085676037483266398929049531459170013391700133868808567603748326639892904953145917

set_option maxRecDepth 10000 in
private theorem prime_5431 : Nat.Prime 5431 := by
  refine primeFromData 5431 3 [(2, 1), (3, 1), (5, 1), (181, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_181

set_option maxRecDepth 10000 in
private theorem prime_3929 : Nat.Prime 3929 := by
  refine primeFromData 3929 3 [(2, 3), (491, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_491

set_option maxRecDepth 10000 in
private theorem prime_8243 : Nat.Prime 8243 := by
  refine primeFromData 8243 2 [(2, 1), (13, 1), (317, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_317

set_option maxRecDepth 10000 in
private theorem prime_154461464732161 : Nat.Prime 154461464732161 := by
  refine primeFromData 154461464732161 14 [(2, 9), (3, 4), (5, 1), (23, 1), (3929, 1), (8243, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_3929
  · exact prime_8243

set_option maxRecDepth 10000 in
private theorem prime_18191 : Nat.Prime 18191 := by
  refine primeFromData 18191 29 [(2, 1), (5, 1), (17, 1), (107, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_107

set_option maxRecDepth 10000 in
private theorem prime_353 : Nat.Prime 353 := by
  refine primeFromData 353 3 [(2, 5), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_31771 : Nat.Prime 31771 := by
  refine primeFromData 31771 10 [(2, 1), (3, 2), (5, 1), (353, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_353

set_option maxRecDepth 10000 in
private theorem prime_381253 : Nat.Prime 381253 := by
  refine primeFromData 381253 2 [(2, 2), (3, 1), (31771, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31771

set_option maxRecDepth 10000 in
private theorem prime_6100049 : Nat.Prime 6100049 := by
  refine primeFromData 6100049 3 [(2, 4), (381253, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_381253

set_option maxRecDepth 10000 in
private theorem prime_347 : Nat.Prime 347 := by
  refine primeFromData 347 2 [(2, 1), (173, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_173

set_option maxRecDepth 10000 in
private theorem prime_389 : Nat.Prime 389 := by
  refine primeFromData 389 2 [(2, 2), (97, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_97

set_option maxRecDepth 10000 in
private theorem prime_2281 : Nat.Prime 2281 := by
  refine primeFromData 2281 7 [(2, 3), (3, 1), (5, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_367 : Nat.Prime 367 := by
  refine primeFromData 367 6 [(2, 1), (3, 1), (61, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61

set_option maxRecDepth 10000 in
private theorem prime_2203 : Nat.Prime 2203 := by
  refine primeFromData 2203 5 [(2, 1), (3, 1), (367, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_367

set_option maxRecDepth 10000 in
private theorem prime_180647 : Nat.Prime 180647 := by
  refine primeFromData 180647 5 [(2, 1), (41, 1), (2203, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_2203

set_option maxRecDepth 10000 in
private theorem prime_8671057 : Nat.Prime 8671057 := by
  refine primeFromData 8671057 11 [(2, 4), (3, 1), (180647, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_180647

set_option maxRecDepth 10000 in
private theorem prime_43275754065197 : Nat.Prime 43275754065197 := by
  refine primeFromData 43275754065197 2 [(2, 2), (547, 1), (2281, 1), (8671057, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_547
  · exact prime_2281
  · exact prime_8671057

set_option maxRecDepth 10000 in
private theorem prime_11682982221964973303 : Nat.Prime 11682982221964973303 := by
  refine primeFromData 11682982221964973303 5 [(2, 1), (347, 1), (389, 1), (43275754065197, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_347
  · exact prime_389
  · exact prime_43275754065197

set_option maxRecDepth 10000 in
private theorem prime_11933 : Nat.Prime 11933 := by
  refine primeFromData 11933 2 [(2, 2), (19, 1), (157, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_157

set_option maxRecDepth 10000 in
private theorem prime_318743 : Nat.Prime 318743 := by
  refine primeFromData 318743 5 [(2, 1), (31, 1), (53, 1), (97, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_53
  · exact prime_97

set_option maxRecDepth 10000 in
private theorem prime_38035602191 : Nat.Prime 38035602191 := by
  refine primeFromData 38035602191 11 [(2, 1), (5, 1), (11933, 1), (318743, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11933
  · exact prime_318743

set_option maxRecDepth 10000 in
private theorem prime_17623 : Nat.Prime 17623 := by
  refine primeFromData 17623 3 [(2, 1), (3, 2), (11, 1), (89, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_89

set_option maxRecDepth 10000 in
private theorem prime_877 : Nat.Prime 877 := by
  refine primeFromData 877 2 [(2, 2), (3, 1), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73

set_option maxRecDepth 10000 in
private theorem prime_50867 : Nat.Prime 50867 := by
  refine primeFromData 50867 2 [(2, 1), (29, 1), (877, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_877

set_option maxRecDepth 10000 in
private theorem prime_13123687 : Nat.Prime 13123687 := by
  refine primeFromData 13123687 3 [(2, 1), (3, 1), (43, 1), (50867, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_50867

set_option maxRecDepth 10000 in
private theorem prime_472452733 : Nat.Prime 472452733 := by
  refine primeFromData 472452733 2 [(2, 2), (3, 2), (13123687, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13123687

set_option maxRecDepth 10000 in
private theorem prime_186686345865262099 : Nat.Prime 186686345865262099 := by
  refine primeFromData 186686345865262099 2 [(2, 1), (3, 1), (37, 1), (101, 1), (17623, 1), (472452733, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_101
  · exact prime_17623
  · exact prime_472452733

set_option maxRecDepth 10000 in
private theorem prime_14201455171645093767027317819 : Nat.Prime 14201455171645093767027317819 := by
  refine primeFromData 14201455171645093767027317819 2 [(2, 1), (38035602191, 1), (186686345865262099, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_38035602191
  · exact prime_186686345865262099

set_option maxRecDepth 10000 in
private theorem prime_2024183508919751382150224623550121351308398342171643387 : Nat.Prime 2024183508919751382150224623550121351308398342171643387 := by
  refine primeFromData 2024183508919751382150224623550121351308398342171643387 2 [(2, 1), (6100049, 1), (11682982221964973303, 1), (14201455171645093767027317819, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_6100049
  · exact prime_11682982221964973303
  · exact prime_14201455171645093767027317819

set_option maxRecDepth 10000 in
private theorem prime_2506689176419643121705086856581669529682398530128642581727177693 : Nat.Prime 2506689176419643121705086856581669529682398530128642581727177693 := by
  refine primeFromData 2506689176419643121705086856581669529682398530128642581727177693 2 [(2, 2), (3, 2), (31, 1), (61, 1), (18191, 1), (2024183508919751382150224623550121351308398342171643387, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_61
  · exact prime_18191
  · exact prime_2024183508919751382150224623550121351308398342171643387

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111111111111111011111111111111111111111111111111111111111111111111111 : Nat.Prime 11111111111111111111111111111111111111011111111111111111111111111111111111111111111111111111 := by
  refine primeFromData 11111111111111111111111111111111111111011111111111111111111111111111111111111111111111111111 11 [(2, 1), (3, 3), (5, 1), (11, 1), (17, 1), (229, 1), (457, 1), (5431, 1), (154461464732161, 1), (2506689176419643121705086856581669529682398530128642581727177693, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_17
  · exact prime_229
  · exact prime_457
  · exact prime_5431
  · exact prime_154461464732161
  · exact prime_2506689176419643121705086856581669529682398530128642581727177693

set_option maxRecDepth 10000 in
private theorem prime_18917 : Nat.Prime 18917 := by
  refine primeFromData 18917 2 [(2, 2), (4729, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_4729

set_option maxRecDepth 10000 in
private theorem prime_29153 : Nat.Prime 29153 := by
  refine primeFromData 29153 3 [(2, 5), (911, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_911

set_option maxRecDepth 10000 in
private theorem prime_2099017 : Nat.Prime 2099017 := by
  refine primeFromData 2099017 5 [(2, 3), (3, 2), (29153, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29153

set_option maxRecDepth 10000 in
private theorem prime_499 : Nat.Prime 499 := by
  refine primeFromData 499 7 [(2, 1), (3, 1), (83, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83

set_option maxRecDepth 10000 in
private theorem prime_19751 : Nat.Prime 19751 := by
  refine primeFromData 19751 7 [(2, 1), (5, 3), (79, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_79

set_option maxRecDepth 10000 in
private theorem prime_2483648749 : Nat.Prime 2483648749 := by
  refine primeFromData 2483648749 2 [(2, 2), (3, 2), (7, 1), (499, 1), (19751, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_499
  · exact prime_19751

set_option maxRecDepth 10000 in
private theorem prime_69542164973 : Nat.Prime 69542164973 := by
  refine primeFromData 69542164973 2 [(2, 2), (7, 1), (2483648749, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_2483648749

set_option maxRecDepth 10000 in
private theorem prime_139084329947 : Nat.Prime 139084329947 := by
  refine primeFromData 139084329947 2 [(2, 1), (69542164973, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_69542164973

set_option maxRecDepth 10000 in
private theorem prime_1254839 : Nat.Prime 1254839 := by
  refine primeFromData 1254839 11 [(2, 1), (13, 1), (17, 2), (167, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_17
  · exact prime_167

set_option maxRecDepth 10000 in
private theorem prime_4637 : Nat.Prime 4637 := by
  refine primeFromData 4637 2 [(2, 2), (19, 1), (61, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_61

set_option maxRecDepth 10000 in
private theorem prime_417331 : Nat.Prime 417331 := by
  refine primeFromData 417331 3 [(2, 1), (3, 2), (5, 1), (4637, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_4637

set_option maxRecDepth 10000 in
private theorem prime_6361 : Nat.Prime 6361 := by
  refine primeFromData 6361 19 [(2, 3), (3, 1), (5, 1), (53, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_53

set_option maxRecDepth 10000 in
private theorem prime_76333 : Nat.Prime 76333 := by
  refine primeFromData 76333 5 [(2, 2), (3, 1), (6361, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_6361

set_option maxRecDepth 10000 in
private theorem prime_12203176258789 : Nat.Prime 12203176258789 := by
  refine primeFromData 12203176258789 6 [(2, 2), (3, 1), (43, 1), (491, 1), (631, 1), (76333, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_491
  · exact prime_631
  · exact prime_76333

set_option maxRecDepth 10000 in
private theorem prime_8515596050555622403 : Nat.Prime 8515596050555622403 := by
  refine primeFromData 8515596050555622403 3 [(2, 1), (3, 1), (11, 1), (97, 1), (109, 1), (12203176258789, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_97
  · exact prime_109
  · exact prime_12203176258789

set_option maxRecDepth 10000 in
private theorem prime_997 : Nat.Prime 997 := by
  refine primeFromData 997 7 [(2, 2), (3, 1), (83, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83

set_option maxRecDepth 10000 in
private theorem prime_3989 : Nat.Prime 3989 := by
  refine primeFromData 3989 2 [(2, 2), (997, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_997

set_option maxRecDepth 10000 in
private theorem prime_953 : Nat.Prime 953 := by
  refine primeFromData 953 3 [(2, 3), (7, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_30497 : Nat.Prime 30497 := by
  refine primeFromData 30497 3 [(2, 5), (953, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_953

set_option maxRecDepth 10000 in
private theorem prime_6959 : Nat.Prime 6959 := by
  refine primeFromData 6959 7 [(2, 1), (7, 2), (71, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_71

set_option maxRecDepth 10000 in
private theorem prime_1976357 : Nat.Prime 1976357 := by
  refine primeFromData 1976357 2 [(2, 2), (71, 1), (6959, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_71
  · exact prime_6959

set_option maxRecDepth 10000 in
private theorem prime_571 : Nat.Prime 571 := by
  refine primeFromData 571 3 [(2, 1), (3, 1), (5, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_26267 : Nat.Prime 26267 := by
  refine primeFromData 26267 2 [(2, 1), (23, 1), (571, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_571

set_option maxRecDepth 10000 in
private theorem prime_5881 : Nat.Prime 5881 := by
  refine primeFromData 5881 31 [(2, 3), (3, 1), (5, 1), (7, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_70573 : Nat.Prime 70573 := by
  refine primeFromData 70573 2 [(2, 2), (3, 1), (5881, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5881

set_option maxRecDepth 10000 in
private theorem prime_25841149414541 : Nat.Prime 25841149414541 := by
  refine primeFromData 25841149414541 7 [(2, 2), (5, 1), (17, 1), (41, 1), (26267, 1), (70573, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_41
  · exact prime_26267
  · exact prime_70573

set_option maxRecDepth 10000 in
private theorem prime_37277744717955313547256768127 : Nat.Prime 37277744717955313547256768127 := by
  refine primeFromData 37277744717955313547256768127 3 [(2, 1), (3, 1), (3989, 1), (30497, 1), (1976357, 1), (25841149414541, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3989
  · exact prime_30497
  · exact prime_1976357
  · exact prime_25841149414541

set_option maxRecDepth 10000 in
private theorem prime_132991327999118733199877413185595204665522303586510456082663201 : Nat.Prime 132991327999118733199877413185595204665522303586510456082663201 := by
  refine primeFromData 132991327999118733199877413185595204665522303586510456082663201 6 [(2, 5), (5, 2), (1254839, 1), (417331, 1), (8515596050555622403, 1), (37277744717955313547256768127, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1254839
  · exact prime_417331
  · exact prime_8515596050555622403
  · exact prime_37277744717955313547256768127

set_option maxRecDepth 10000 in
private theorem prime_111111111111111111111111111111111111111111111111111111111111111111111111111111111111118111111 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111118111111 := by
  refine primeFromData 111111111111111111111111111111111111111111111111111111111111111111111111111111111111118111111 29 [(2, 1), (3, 2), (5, 1), (13, 1), (31, 1), (43, 1), (97, 1), (18917, 1), (2099017, 1), (139084329947, 1), (132991327999118733199877413185595204665522303586510456082663201, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_31
  · exact prime_43
  · exact prime_97
  · exact prime_18917
  · exact prime_2099017
  · exact prime_139084329947
  · exact prime_132991327999118733199877413185595204665522303586510456082663201

private theorem boundedWitness (n : ℕ) (hn : 81 < n) (hcap : n ≤ 93) :
    ∃ p : ℕ, IsCandidate n p ∧ p < 12 * 10 ^ (n - 2) := by
  interval_cases n
  · exact ⟨1111111111111111111111111171111111111111111111111111111111111111111111111111111111, ⟨prime_1111111111111111111111111171111111111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11171111111111111111111111111111111111111111111111111111111111111111111111111111111, ⟨prime_11171111111111111111111111111111111111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111111111111111111111111111111111111112111111111111111111111111111111111111, ⟨prime_111111111111111111111111111111111111111111111112111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111111111111111111111111111111111111111111111111111141111111111, ⟨prime_1111111111111111111111111111111111111111111111111111111111111111111111111141111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111111111111111111111111111111111111111111111111111111111111111101, ⟨prime_11111111111111111111111111111111111111111111111111111111111111111111111111111111111101, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111191111111111111111111111111111111111111111111111111111111111111111111111111111111111, ⟨prime_111191111111111111111111111111111111111111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111111111111111111111111811111111111111111111111111111111111111111, ⟨prime_1111111111111111111111111111111111111111111111811111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111111111111111111111111111110111111111111111111111111111111111111111, ⟨prime_11111111111111111111111111111111111111111111111110111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111011111111111111111111111111111111111111111111111111111111111111111111111111111111111, ⟨prime_111111011111111111111111111111111111111111111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111, ⟨prime_1111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111111111111111111011111111111111111111111111111111111111111111111111111, ⟨prime_11111111111111111111111111111111111111011111111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111111111111111111111111111111111111111111111111111111111111111111111111111118111111, ⟨prime_111111111111111111111111111111111111111111111111111111111111111111111111111111111111118111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩

theorem computed : OMA.R_oeis_a241100_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro n hn hcap
  obtain ⟨w, hw, hsmall⟩ := boundedWitness n hn hcap
  exact least_of_witness (by omega) hw hsmall

end A241100Finite

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R1_H2_R1.H2 := A241100Finite.computed
