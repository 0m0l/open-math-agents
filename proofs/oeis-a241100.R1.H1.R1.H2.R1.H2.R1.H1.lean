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

private theorem prime_7 : Nat.Prime 7 := by decide +kernel

private theorem prime_13 : Nat.Prime 13 := by decide +kernel

private theorem prime_23 : Nat.Prime 23 := by decide +kernel

private theorem prime_29 : Nat.Prime 29 := by decide +kernel

private theorem prime_19 : Nat.Prime 19 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_191 : Nat.Prime 191 := by
  refine primeFromData 191 19 [(2, 1), (5, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19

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

private theorem prime_67 : Nat.Prime 67 := by decide +kernel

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
private theorem prime_2153 : Nat.Prime 2153 := by
  refine primeFromData 2153 3 [(2, 3), (269, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_269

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

private theorem prime_89 : Nat.Prime 89 := by decide +kernel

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

private theorem prime_43 : Nat.Prime 43 := by decide +kernel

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
private theorem prime_863 : Nat.Prime 863 := by
  refine primeFromData 863 5 [(2, 1), (431, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_431

set_option maxRecDepth 10000 in
private theorem prime_1217580811 : Nat.Prime 1217580811 := by
  refine primeFromData 1217580811 10 [(2, 1), (3, 1), (5, 1), (131, 1), (359, 1), (863, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_131
  · exact prime_359
  · exact prime_863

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
private theorem prime_1451 : Nat.Prime 1451 := by
  refine primeFromData 1451 2 [(2, 1), (5, 2), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_29

private theorem prime_11 : Nat.Prime 11 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_139 : Nat.Prime 139 := by
  refine primeFromData 139 2 [(2, 1), (3, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23

private theorem prime_61 : Nat.Prime 61 := by decide +kernel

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
private theorem prime_3671 : Nat.Prime 3671 := by
  refine primeFromData 3671 13 [(2, 1), (5, 1), (367, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_367

set_option maxRecDepth 10000 in
private theorem prime_168388771 : Nat.Prime 168388771 := by
  refine primeFromData 168388771 3 [(2, 1), (3, 1), (5, 1), (11, 1), (139, 1), (3671, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_139
  · exact prime_3671

set_option maxRecDepth 10000 in
private theorem prime_3704552963 : Nat.Prime 3704552963 := by
  refine primeFromData 3704552963 2 [(2, 1), (11, 1), (168388771, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_168388771

set_option maxRecDepth 10000 in
private theorem prime_1859855996862299 : Nat.Prime 1859855996862299 := by
  refine primeFromData 1859855996862299 2 [(2, 1), (173, 1), (1451, 1), (3704552963, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_173
  · exact prime_1451
  · exact prime_3704552963

set_option maxRecDepth 10000 in
private theorem prime_313 : Nat.Prime 313 := by
  refine primeFromData 313 10 [(2, 3), (3, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13

private theorem prime_17 : Nat.Prime 17 := by decide +kernel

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
private theorem prime_823 : Nat.Prime 823 := by
  refine primeFromData 823 3 [(2, 1), (3, 1), (137, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_137

set_option maxRecDepth 10000 in
private theorem prime_3313 : Nat.Prime 3313 := by
  refine primeFromData 3313 10 [(2, 4), (3, 2), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_79867 : Nat.Prime 79867 := by
  refine primeFromData 79867 2 [(2, 1), (3, 4), (17, 1), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_2044816001106871 : Nat.Prime 2044816001106871 := by
  refine primeFromData 2044816001106871 3 [(2, 1), (3, 1), (5, 1), (313, 1), (823, 1), (3313, 1), (79867, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_313
  · exact prime_823
  · exact prime_3313
  · exact prime_79867

set_option maxRecDepth 10000 in
private theorem prime_401 : Nat.Prime 401 := by
  refine primeFromData 401 3 [(2, 4), (5, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5

private theorem prime_31 : Nat.Prime 31 := by decide +kernel

private theorem prime_59 : Nat.Prime 59 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_245087 : Nat.Prime 245087 := by
  refine primeFromData 245087 5 [(2, 1), (31, 1), (59, 1), (67, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_59
  · exact prime_67

set_option maxRecDepth 10000 in
private theorem prime_25489049 : Nat.Prime 25489049 := by
  refine primeFromData 25489049 3 [(2, 3), (13, 1), (245087, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_245087

set_option maxRecDepth 10000 in
private theorem prime_327893165459921 : Nat.Prime 327893165459921 := by
  refine primeFromData 327893165459921 3 [(2, 4), (5, 1), (401, 2), (25489049, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_401
  · exact prime_25489049

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111111111111111111111111111111111111119111111111 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111119111111111 := by
  refine primeFromData 11111111111111111111111111111111111111111111111111111111111119111111111 12 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (23, 1), (29, 2), (191, 1), (337, 1), (2153, 1), (1217580811, 1), (1859855996862299, 1), (2044816001106871, 1), (327893165459921, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_23
  · exact prime_29
  · exact prime_191
  · exact prime_337
  · exact prime_2153
  · exact prime_1217580811
  · exact prime_1859855996862299
  · exact prime_2044816001106871
  · exact prime_327893165459921

private theorem prime_47 : Nat.Prime 47 := by decide +kernel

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
private theorem prime_11789 : Nat.Prime 11789 := by
  refine primeFromData 11789 2 [(2, 2), (7, 1), (421, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_421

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
private theorem prime_2711 : Nat.Prime 2711 := by
  refine primeFromData 2711 7 [(2, 1), (5, 1), (271, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_271

set_option maxRecDepth 10000 in
private theorem prime_16267 : Nat.Prime 16267 := by
  refine primeFromData 16267 3 [(2, 1), (3, 1), (2711, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2711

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
private theorem prime_479327 : Nat.Prime 479327 := by
  refine primeFromData 479327 5 [(2, 1), (443, 1), (541, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_443
  · exact prime_541

private theorem prime_37 : Nat.Prime 37 := by decide +kernel

private theorem prime_41 : Nat.Prime 41 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_3527 : Nat.Prime 3527 := by
  refine primeFromData 3527 5 [(2, 1), (41, 1), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_39149701 : Nat.Prime 39149701 := by
  refine primeFromData 39149701 6 [(2, 2), (3, 1), (5, 2), (37, 1), (3527, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_37
  · exact prime_3527

set_option maxRecDepth 10000 in
private theorem prime_1356772037857 : Nat.Prime 1356772037857 := by
  refine primeFromData 1356772037857 5 [(2, 5), (3, 1), (19, 2), (39149701, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_39149701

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

private theorem prime_53 : Nat.Prime 53 := by decide +kernel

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
private theorem prime_4027 : Nat.Prime 4027 := by
  refine primeFromData 4027 3 [(2, 1), (3, 1), (11, 1), (61, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_61

set_option maxRecDepth 10000 in
private theorem prime_30806551 : Nat.Prime 30806551 := by
  refine primeFromData 30806551 6 [(2, 1), (3, 2), (5, 2), (17, 1), (4027, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_4027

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
private theorem prime_379 : Nat.Prime 379 := by
  refine primeFromData 379 2 [(2, 1), (3, 3), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_2707 : Nat.Prime 2707 := by
  refine primeFromData 2707 2 [(2, 1), (3, 1), (11, 1), (41, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_41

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
private theorem prime_2797 : Nat.Prime 2797 := by
  refine primeFromData 2797 2 [(2, 2), (3, 1), (233, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_233

set_option maxRecDepth 10000 in
private theorem prime_1612709884043 : Nat.Prime 1612709884043 := by
  refine primeFromData 1612709884043 2 [(2, 1), (281, 1), (379, 1), (2707, 1), (2797, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_281
  · exact prime_379
  · exact prime_2707
  · exact prime_2797

set_option maxRecDepth 10000 in
private theorem prime_2395453322864559100476323171 : Nat.Prime 2395453322864559100476323171 := by
  refine primeFromData 2395453322864559100476323171 2 [(2, 1), (5, 1), (29, 1), (53, 1), (3137, 1), (30806551, 1), (1612709884043, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_29
  · exact prime_53
  · exact prime_3137
  · exact prime_30806551
  · exact prime_1612709884043

set_option maxRecDepth 10000 in
private theorem prime_17896472229536837576332699254686711849 : Nat.Prime 17896472229536837576332699254686711849 := by
  refine primeFromData 17896472229536837576332699254686711849 3 [(2, 3), (29, 1), (271, 1), (331, 1), (359, 1), (2395453322864559100476323171, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_271
  · exact prime_331
  · exact prime_359
  · exact prime_2395453322864559100476323171

set_option maxRecDepth 10000 in
private theorem prime_69832478893434343980921907164421847230595465154215699467 : Nat.Prime 69832478893434343980921907164421847230595465154215699467 := by
  refine primeFromData 69832478893434343980921907164421847230595465154215699467 2 [(2, 1), (3, 1), (479327, 1), (1356772037857, 1), (17896472229536837576332699254686711849, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_479327
  · exact prime_1356772037857
  · exact prime_17896472229536837576332699254686711849

set_option maxRecDepth 10000 in
private theorem prime_111111311111111111111111111111111111111111111111111111111111111111111111 : Nat.Prime 111111311111111111111111111111111111111111111111111111111111111111111111 := by
  refine primeFromData 111111311111111111111111111111111111111111111111111111111111111111111111 11 [(2, 1), (5, 1), (47, 1), (127, 1), (139, 1), (11789, 1), (16267, 1), (69832478893434343980921907164421847230595465154215699467, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_47
  · exact prime_127
  · exact prime_139
  · exact prime_11789
  · exact prime_16267
  · exact prime_69832478893434343980921907164421847230595465154215699467

private theorem prime_73 : Nat.Prime 73 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_1607 : Nat.Prime 1607 := by
  refine primeFromData 1607 5 [(2, 1), (11, 1), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_73

private theorem prime_97 : Nat.Prime 97 := by decide +kernel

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
private theorem prime_39679 : Nat.Prime 39679 := by
  refine primeFromData 39679 6 [(2, 1), (3, 1), (17, 1), (389, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_389

set_option maxRecDepth 10000 in
private theorem prime_5281 : Nat.Prime 5281 := by
  refine primeFromData 5281 7 [(2, 5), (3, 1), (5, 1), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_31687 : Nat.Prime 31687 := by
  refine primeFromData 31687 3 [(2, 1), (3, 1), (5281, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5281

private theorem prime_71 : Nat.Prime 71 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_372751 : Nat.Prime 372751 := by
  refine primeFromData 372751 11 [(2, 1), (3, 1), (5, 3), (7, 1), (71, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_71

set_option maxRecDepth 10000 in
private theorem prime_73804699 : Nat.Prime 73804699 := by
  refine primeFromData 73804699 11 [(2, 1), (3, 2), (11, 1), (372751, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_372751

set_option maxRecDepth 10000 in
private theorem prime_330591492926029681 : Nat.Prime 330591492926029681 := by
  refine primeFromData 330591492926029681 13 [(2, 4), (3, 1), (5, 1), (19, 1), (31, 1), (31687, 1), (73804699, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_31
  · exact prime_31687
  · exact prime_73804699

set_option maxRecDepth 10000 in
private theorem prime_3305914929260296811 : Nat.Prime 3305914929260296811 := by
  refine primeFromData 3305914929260296811 2 [(2, 1), (5, 1), (330591492926029681, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_330591492926029681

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
private theorem prime_5231 : Nat.Prime 5231 := by
  refine primeFromData 5231 7 [(2, 1), (5, 1), (523, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_523

set_option maxRecDepth 10000 in
private theorem prime_2353951 : Nat.Prime 2353951 := by
  refine primeFromData 2353951 3 [(2, 1), (3, 2), (5, 2), (5231, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5231

set_option maxRecDepth 10000 in
private theorem prime_1701059150641 : Nat.Prime 1701059150641 := by
  refine primeFromData 1701059150641 13 [(2, 4), (3, 1), (5, 1), (3011, 1), (2353951, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_3011
  · exact prime_2353951

set_option maxRecDepth 10000 in
private theorem prime_10318624807788307 : Nat.Prime 10318624807788307 := by
  refine primeFromData 10318624807788307 3 [(2, 1), (3, 2), (337, 1), (1701059150641, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_337
  · exact prime_1701059150641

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
private theorem prime_13463 : Nat.Prime 13463 := by
  refine primeFromData 13463 5 [(2, 1), (53, 1), (127, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_127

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
private theorem prime_758491 : Nat.Prime 758491 := by
  refine primeFromData 758491 2 [(2, 1), (3, 1), (5, 1), (131, 1), (193, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_131
  · exact prime_193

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

private theorem prime_79 : Nat.Prime 79 := by decide +kernel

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
private theorem prime_3254323 : Nat.Prime 3254323 := by
  refine primeFromData 3254323 2 [(2, 1), (3, 1), (29, 1), (59, 1), (317, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_59
  · exact prime_317

set_option maxRecDepth 10000 in
private theorem prime_71692735691 : Nat.Prime 71692735691 := by
  refine primeFromData 71692735691 2 [(2, 1), (5, 1), (2203, 1), (3254323, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_2203
  · exact prime_3254323

set_option maxRecDepth 10000 in
private theorem prime_429007659872403261534359 : Nat.Prime 429007659872403261534359 := by
  refine primeFromData 429007659872403261534359 13 [(2, 1), (293, 1), (13463, 1), (758491, 1), (71692735691, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_293
  · exact prime_13463
  · exact prime_758491
  · exact prime_71692735691

set_option maxRecDepth 10000 in
private theorem prime_75299342082958910223527136190860682773023131 : Nat.Prime 75299342082958910223527136190860682773023131 := by
  refine primeFromData 75299342082958910223527136190860682773023131 3 [(2, 1), (3, 5), (5, 1), (7, 1), (10318624807788307, 1), (429007659872403261534359, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_10318624807788307
  · exact prime_429007659872403261534359

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111111111111111111111111111118111111111111111111111 : Nat.Prime 1111111111111111111111111111111111111111111111111118111111111111111111111 := by
  refine primeFromData 1111111111111111111111111111111111111111111111111118111111111111111111111 7 [(2, 1), (5, 1), (7, 1), (1607, 1), (39679, 1), (3305914929260296811, 1), (75299342082958910223527136190860682773023131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_1607
  · exact prime_39679
  · exact prime_3305914929260296811
  · exact prime_75299342082958910223527136190860682773023131

set_option maxRecDepth 10000 in
private theorem prime_661 : Nat.Prime 661 := by
  refine primeFromData 661 2 [(2, 2), (3, 1), (5, 1), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_10111 : Nat.Prime 10111 := by
  refine primeFromData 10111 12 [(2, 1), (3, 1), (5, 1), (337, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_337

set_option maxRecDepth 10000 in
private theorem prime_47143 : Nat.Prime 47143 := by
  refine primeFromData 47143 6 [(2, 1), (3, 5), (97, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_97

set_option maxRecDepth 10000 in
private theorem prime_44111 : Nat.Prime 44111 := by
  refine primeFromData 44111 7 [(2, 1), (5, 1), (11, 1), (401, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_401

set_option maxRecDepth 10000 in
private theorem prime_439 : Nat.Prime 439 := by
  refine primeFromData 439 15 [(2, 1), (3, 1), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73

set_option maxRecDepth 10000 in
private theorem prime_18439 : Nat.Prime 18439 := by
  refine primeFromData 18439 3 [(2, 1), (3, 1), (7, 1), (439, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_439

set_option maxRecDepth 10000 in
private theorem prime_405659 : Nat.Prime 405659 := by
  refine primeFromData 405659 2 [(2, 1), (11, 1), (18439, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_18439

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
private theorem prime_94541 : Nat.Prime 94541 := by
  refine primeFromData 94541 2 [(2, 2), (5, 1), (29, 1), (163, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_29
  · exact prime_163

set_option maxRecDepth 10000 in
private theorem prime_3125525461 : Nat.Prime 3125525461 := by
  refine primeFromData 3125525461 6 [(2, 2), (3, 1), (5, 1), (19, 1), (29, 1), (94541, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_29
  · exact prime_94541

set_option maxRecDepth 10000 in
private theorem prime_116646573034509509 : Nat.Prime 116646573034509509 := by
  refine primeFromData 116646573034509509 2 [(2, 2), (23, 1), (405659, 1), (3125525461, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_405659
  · exact prime_3125525461

set_option maxRecDepth 10000 in
private theorem prime_2521244521731371986234511 : Nat.Prime 2521244521731371986234511 := by
  refine primeFromData 2521244521731371986234511 7 [(2, 1), (5, 1), (7, 2), (44111, 1), (116646573034509509, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_44111
  · exact prime_116646573034509509

set_option maxRecDepth 10000 in
private theorem prime_13159 : Nat.Prime 13159 := by
  refine primeFromData 13159 3 [(2, 1), (3, 2), (17, 1), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_6071581 : Nat.Prime 6071581 := by
  refine primeFromData 6071581 7 [(2, 2), (3, 2), (5, 1), (89, 1), (379, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_89
  · exact prime_379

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
private theorem prime_1087 : Nat.Prime 1087 := by
  refine primeFromData 1087 3 [(2, 1), (3, 1), (181, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_181

set_option maxRecDepth 10000 in
private theorem prime_76091 : Nat.Prime 76091 := by
  refine primeFromData 76091 2 [(2, 1), (5, 1), (7, 1), (1087, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_1087

set_option maxRecDepth 10000 in
private theorem prime_152183 : Nat.Prime 152183 := by
  refine primeFromData 152183 5 [(2, 1), (76091, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_76091

set_option maxRecDepth 10000 in
private theorem prime_9435347 : Nat.Prime 9435347 := by
  refine primeFromData 9435347 2 [(2, 1), (31, 1), (152183, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_152183

set_option maxRecDepth 10000 in
private theorem prime_811439843 : Nat.Prime 811439843 := by
  refine primeFromData 811439843 2 [(2, 1), (43, 1), (9435347, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_43
  · exact prime_9435347

set_option maxRecDepth 10000 in
private theorem prime_6053 : Nat.Prime 6053 := by
  refine primeFromData 6053 2 [(2, 2), (17, 1), (89, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_89

set_option maxRecDepth 10000 in
private theorem prime_12107 : Nat.Prime 12107 := by
  refine primeFromData 12107 2 [(2, 1), (6053, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_6053

set_option maxRecDepth 10000 in
private theorem prime_257 : Nat.Prime 257 := by
  refine primeFromData 257 3 [(2, 8)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact prime_2

set_option maxRecDepth 10000 in
private theorem prime_21589 : Nat.Prime 21589 := by
  refine primeFromData 21589 2 [(2, 2), (3, 1), (7, 1), (257, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_257

set_option maxRecDepth 10000 in
private theorem prime_66390017843 : Nat.Prime 66390017843 := by
  refine primeFromData 66390017843 2 [(2, 1), (127, 1), (12107, 1), (21589, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_127
  · exact prime_12107
  · exact prime_21589

set_option maxRecDepth 10000 in
private theorem prime_13712908098415550218574314728831607 : Nat.Prime 13712908098415550218574314728831607 := by
  refine primeFromData 13712908098415550218574314728831607 5 [(2, 1), (3, 3), (59, 1), (13159, 1), (6071581, 1), (811439843, 1), (66390017843, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_59
  · exact prime_13159
  · exact prime_6071581
  · exact prime_811439843
  · exact prime_66390017843

set_option maxRecDepth 10000 in
private theorem prime_466238875346128707431526700780274639 : Nat.Prime 466238875346128707431526700780274639 := by
  refine primeFromData 466238875346128707431526700780274639 13 [(2, 1), (17, 1), (13712908098415550218574314728831607, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_13712908098415550218574314728831607

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111111131111111111111111111111111111111111111111111 : Nat.Prime 11111111111111111111111111111131111111111111111111111111111111111111111111 := by
  refine primeFromData 11111111111111111111111111111131111111111111111111111111111111111111111111 11 [(2, 1), (3, 1), (5, 1), (661, 1), (10111, 1), (47143, 1), (2521244521731371986234511, 1), (466238875346128707431526700780274639, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_661
  · exact prime_10111
  · exact prime_47143
  · exact prime_2521244521731371986234511
  · exact prime_466238875346128707431526700780274639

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
private theorem prime_7537 : Nat.Prime 7537 := by
  refine primeFromData 7537 7 [(2, 4), (3, 1), (157, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_157

set_option maxRecDepth 10000 in
private theorem prime_60589 : Nat.Prime 60589 := by
  refine primeFromData 60589 2 [(2, 2), (3, 4), (11, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_8581 : Nat.Prime 8581 := by
  refine primeFromData 8581 6 [(2, 2), (3, 1), (5, 1), (11, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_223 : Nat.Prime 223 := by
  refine primeFromData 223 3 [(2, 1), (3, 1), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37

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
private theorem prime_260453 : Nat.Prime 260453 := by
  refine primeFromData 260453 2 [(2, 2), (19, 1), (23, 1), (149, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_23
  · exact prime_149

set_option maxRecDepth 10000 in
private theorem prime_1562719 : Nat.Prime 1562719 := by
  refine primeFromData 1562719 3 [(2, 1), (3, 1), (260453, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_260453

set_option maxRecDepth 10000 in
private theorem prime_11848535459 : Nat.Prime 11848535459 := by
  refine primeFromData 11848535459 2 [(2, 1), (17, 1), (223, 1), (1562719, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_223
  · exact prime_1562719

set_option maxRecDepth 10000 in
private theorem prime_94788283673 : Nat.Prime 94788283673 := by
  refine primeFromData 94788283673 3 [(2, 3), (11848535459, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_11848535459

set_option maxRecDepth 10000 in
private theorem prime_1626756524396027 : Nat.Prime 1626756524396027 := by
  refine primeFromData 1626756524396027 2 [(2, 1), (8581, 1), (94788283673, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_8581
  · exact prime_94788283673

set_option maxRecDepth 10000 in
private theorem prime_26861 : Nat.Prime 26861 := by
  refine primeFromData 26861 2 [(2, 2), (5, 1), (17, 1), (79, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_79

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
private theorem prime_3539 : Nat.Prime 3539 := by
  refine primeFromData 3539 2 [(2, 1), (29, 1), (61, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_61

set_option maxRecDepth 10000 in
private theorem prime_30619429 : Nat.Prime 30619429 := by
  refine primeFromData 30619429 22 [(2, 2), (3, 1), (7, 1), (103, 1), (3539, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_103
  · exact prime_3539

set_option maxRecDepth 10000 in
private theorem prime_1775926883 : Nat.Prime 1775926883 := by
  refine primeFromData 1775926883 2 [(2, 1), (29, 1), (30619429, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_30619429

set_option maxRecDepth 10000 in
private theorem prime_1864723227151 : Nat.Prime 1864723227151 := by
  refine primeFromData 1864723227151 12 [(2, 1), (3, 1), (5, 2), (7, 1), (1775926883, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_1775926883

set_option maxRecDepth 10000 in
private theorem prime_16929855744322017719 : Nat.Prime 16929855744322017719 := by
  refine primeFromData 16929855744322017719 17 [(2, 1), (13, 2), (26861, 1), (1864723227151, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_26861
  · exact prime_1864723227151

set_option maxRecDepth 10000 in
private theorem prime_557 : Nat.Prime 557 := by
  refine primeFromData 557 2 [(2, 2), (139, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_139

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
private theorem prime_27109 : Nat.Prime 27109 := by
  refine primeFromData 27109 7 [(2, 2), (3, 3), (251, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_251

set_option maxRecDepth 10000 in
private theorem prime_7427867 : Nat.Prime 7427867 := by
  refine primeFromData 7427867 2 [(2, 1), (137, 1), (27109, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_137
  · exact prime_27109

private theorem prime_83 : Nat.Prime 83 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_11927 : Nat.Prime 11927 := by
  refine primeFromData 11927 5 [(2, 1), (67, 1), (89, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_67
  · exact prime_89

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
private theorem prime_37811 : Nat.Prime 37811 := by
  refine primeFromData 37811 6 [(2, 1), (5, 1), (19, 1), (199, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_199

set_option maxRecDepth 10000 in
private theorem prime_7935299740013 : Nat.Prime 7935299740013 := by
  refine primeFromData 7935299740013 2 [(2, 2), (53, 1), (83, 1), (11927, 1), (37811, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_83
  · exact prime_11927
  · exact prime_37811

set_option maxRecDepth 10000 in
private theorem prime_571341581280937 : Nat.Prime 571341581280937 := by
  refine primeFromData 571341581280937 7 [(2, 3), (3, 2), (7935299740013, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7935299740013

set_option maxRecDepth 10000 in
private theorem prime_222199460462155630214061683 : Nat.Prime 222199460462155630214061683 := by
  refine primeFromData 222199460462155630214061683 2 [(2, 1), (47, 1), (557, 1), (7427867, 1), (571341581280937, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_557
  · exact prime_7427867
  · exact prime_571341581280937

set_option maxRecDepth 10000 in
private theorem prime_12443169785880715291987454249 : Nat.Prime 12443169785880715291987454249 := by
  refine primeFromData 12443169785880715291987454249 3 [(2, 3), (7, 1), (222199460462155630214061683, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_222199460462155630214061683

set_option maxRecDepth 10000 in
private theorem prime_111111111111111111111111111111111111111119111111111111111111111111111111111 : Nat.Prime 111111111111111111111111111111111111111119111111111111111111111111111111111 := by
  refine primeFromData 111111111111111111111111111111111111111119111111111111111111111111111111111 22 [(2, 1), (5, 1), (71, 1), (7537, 1), (60589, 1), (1626756524396027, 1), (16929855744322017719, 1), (12443169785880715291987454249, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_71
  · exact prime_7537
  · exact prime_60589
  · exact prime_1626756524396027
  · exact prime_16929855744322017719
  · exact prime_12443169785880715291987454249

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
private theorem prime_25703 : Nat.Prime 25703 := by
  refine primeFromData 25703 5 [(2, 1), (71, 1), (181, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_71
  · exact prime_181

set_option maxRecDepth 10000 in
private theorem prime_51407 : Nat.Prime 51407 := by
  refine primeFromData 51407 5 [(2, 1), (25703, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_25703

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
private theorem prime_19391 : Nat.Prime 19391 := by
  refine primeFromData 19391 11 [(2, 1), (5, 1), (7, 1), (277, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_277

set_option maxRecDepth 10000 in
private theorem prime_38783 : Nat.Prime 38783 := by
  refine primeFromData 38783 5 [(2, 1), (19391, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_19391

set_option maxRecDepth 10000 in
private theorem prime_232699 : Nat.Prime 232699 := by
  refine primeFromData 232699 3 [(2, 1), (3, 1), (38783, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_38783

set_option maxRecDepth 10000 in
private theorem prime_157616022327769 : Nat.Prime 157616022327769 := by
  refine primeFromData 157616022327769 7 [(2, 3), (3, 3), (61, 1), (51407, 1), (232699, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_51407
  · exact prime_232699

set_option maxRecDepth 10000 in
private theorem prime_4728480669833071 : Nat.Prime 4728480669833071 := by
  refine primeFromData 4728480669833071 3 [(2, 1), (3, 1), (5, 1), (157616022327769, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_157616022327769

set_option maxRecDepth 10000 in
private theorem prime_13249 : Nat.Prime 13249 := by
  refine primeFromData 13249 7 [(2, 6), (3, 2), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23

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
private theorem prime_5011 : Nat.Prime 5011 := by
  refine primeFromData 5011 2 [(2, 1), (3, 1), (5, 1), (167, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_167

set_option maxRecDepth 10000 in
private theorem prime_587 : Nat.Prime 587 := by
  refine primeFromData 587 2 [(2, 1), (293, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_293

set_option maxRecDepth 10000 in
private theorem prime_2282257 : Nat.Prime 2282257 := by
  refine primeFromData 2282257 5 [(2, 4), (3, 5), (587, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_587

set_option maxRecDepth 10000 in
private theorem prime_12076827657313 : Nat.Prime 12076827657313 := by
  refine primeFromData 12076827657313 5 [(2, 5), (3, 1), (11, 1), (5011, 1), (2282257, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_5011
  · exact prime_2282257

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
private theorem prime_15131 : Nat.Prime 15131 := by
  refine primeFromData 15131 2 [(2, 1), (5, 1), (17, 1), (89, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_89

set_option maxRecDepth 10000 in
private theorem prime_453931 : Nat.Prime 453931 := by
  refine primeFromData 453931 7 [(2, 1), (3, 1), (5, 1), (15131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_15131

set_option maxRecDepth 10000 in
private theorem prime_1097 : Nat.Prime 1097 := by
  refine primeFromData 1097 3 [(2, 3), (137, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_137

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
private theorem prime_21313373 : Nat.Prime 21313373 := by
  refine primeFromData 21313373 2 [(2, 2), (47, 1), (73, 1), (1553, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_73
  · exact prime_1553

set_option maxRecDepth 10000 in
private theorem prime_233807701811 : Nat.Prime 233807701811 := by
  refine primeFromData 233807701811 2 [(2, 1), (5, 1), (1097, 1), (21313373, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1097
  · exact prime_21313373

set_option maxRecDepth 10000 in
private theorem prime_207819022415025985334429 : Nat.Prime 207819022415025985334429 := by
  refine primeFromData 207819022415025985334429 2 [(2, 2), (491, 1), (997, 1), (453931, 1), (233807701811, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_491
  · exact prime_997
  · exact prime_453931
  · exact prime_233807701811

set_option maxRecDepth 10000 in
private theorem prime_7049480723549924004314152195554213282886277 : Nat.Prime 7049480723549924004314152195554213282886277 := by
  refine primeFromData 7049480723549924004314152195554213282886277 2 [(2, 2), (53, 1), (13249, 1), (12076827657313, 1), (207819022415025985334429, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_13249
  · exact prime_12076827657313
  · exact prime_207819022415025985334429

set_option maxRecDepth 10000 in
private theorem prime_100010001001000100010001000100010001000100010001000100010001000100010001 : Nat.Prime 100010001001000100010001000100010001000100010001000100010001000100010001 := by
  refine primeFromData 100010001001000100010001000100010001000100010001000100010001000100010001 19 [(2, 4), (3, 2), (5, 4), (7, 1), (13, 1), (37, 1), (9901, 1), (4728480669833071, 1), (7049480723549924004314152195554213282886277, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_37
  · exact prime_9901
  · exact prime_4728480669833071
  · exact prime_7049480723549924004314152195554213282886277

set_option maxRecDepth 10000 in
private theorem prime_1111111111121111111111111111111111111111111111111111111111111111111111111111 : Nat.Prime 1111111111121111111111111111111111111111111111111111111111111111111111111111 := by
  refine primeFromData 1111111111121111111111111111111111111111111111111111111111111111111111111111 11 [(2, 1), (5, 1), (11, 1), (101, 1), (100010001001000100010001000100010001000100010001000100010001000100010001, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_101
  · exact prime_100010001001000100010001000100010001000100010001000100010001000100010001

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
private theorem prime_11731 : Nat.Prime 11731 := by
  refine primeFromData 11731 3 [(2, 1), (3, 1), (5, 1), (17, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_647 : Nat.Prime 647 := by
  refine primeFromData 647 5 [(2, 1), (17, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_16823 : Nat.Prime 16823 := by
  refine primeFromData 16823 5 [(2, 1), (13, 1), (647, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_647

set_option maxRecDepth 10000 in
private theorem prime_33647 : Nat.Prime 33647 := by
  refine primeFromData 33647 5 [(2, 1), (16823, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_16823

set_option maxRecDepth 10000 in
private theorem prime_2823361 : Nat.Prime 2823361 := by
  refine primeFromData 2823361 13 [(2, 6), (3, 1), (5, 1), (17, 1), (173, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_173

set_option maxRecDepth 10000 in
private theorem prime_1471 : Nat.Prime 1471 := by
  refine primeFromData 1471 6 [(2, 1), (3, 1), (5, 1), (7, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_23537 : Nat.Prime 23537 := by
  refine primeFromData 23537 3 [(2, 4), (1471, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1471

set_option maxRecDepth 10000 in
private theorem prime_5216175793 : Nat.Prime 5216175793 := by
  refine primeFromData 5216175793 5 [(2, 4), (3, 6), (19, 1), (23537, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_23537

set_option maxRecDepth 10000 in
private theorem prime_20864703173 : Nat.Prime 20864703173 := by
  refine primeFromData 20864703173 2 [(2, 2), (5216175793, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5216175793

set_option maxRecDepth 10000 in
private theorem prime_56097317822090447227915483 : Nat.Prime 56097317822090447227915483 := by
  refine primeFromData 56097317822090447227915483 2 [(2, 1), (3, 1), (53, 1), (89, 1), (33647, 1), (2823361, 1), (20864703173, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_89
  · exact prime_33647
  · exact prime_2823361
  · exact prime_20864703173

set_option maxRecDepth 10000 in
private theorem prime_937 : Nat.Prime 937 := by
  refine primeFromData 937 5 [(2, 3), (3, 2), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_1847 : Nat.Prime 1847 := by
  refine primeFromData 1847 5 [(2, 1), (13, 1), (71, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_71

set_option maxRecDepth 10000 in
private theorem prime_3461279 : Nat.Prime 3461279 := by
  refine primeFromData 3461279 17 [(2, 1), (937, 1), (1847, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_937
  · exact prime_1847

set_option maxRecDepth 10000 in
private theorem prime_27690233 : Nat.Prime 27690233 := by
  refine primeFromData 27690233 3 [(2, 3), (3461279, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3461279

set_option maxRecDepth 10000 in
private theorem prime_1597 : Nat.Prime 1597 := by
  refine primeFromData 1597 11 [(2, 2), (3, 1), (7, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_811277 : Nat.Prime 811277 := by
  refine primeFromData 811277 2 [(2, 2), (127, 1), (1597, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_127
  · exact prime_1597

set_option maxRecDepth 10000 in
private theorem prime_2137 : Nat.Prime 2137 := by
  refine primeFromData 2137 10 [(2, 3), (3, 1), (89, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_89

set_option maxRecDepth 10000 in
private theorem prime_617 : Nat.Prime 617 := by
  refine primeFromData 617 3 [(2, 3), (7, 1), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_4937 : Nat.Prime 4937 := by
  refine primeFromData 4937 3 [(2, 3), (617, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_617

set_option maxRecDepth 10000 in
private theorem prime_3495397 : Nat.Prime 3495397 := by
  refine primeFromData 3495397 5 [(2, 2), (3, 1), (59, 1), (4937, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_59
  · exact prime_4937

set_option maxRecDepth 10000 in
private theorem prime_1071115475093 : Nat.Prime 1071115475093 := by
  refine primeFromData 1071115475093 2 [(2, 2), (13, 1), (71, 1), (83, 1), (3495397, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_71
  · exact prime_83
  · exact prime_3495397

set_option maxRecDepth 10000 in
private theorem prime_4577947540547483 : Nat.Prime 4577947540547483 := by
  refine primeFromData 4577947540547483 2 [(2, 1), (2137, 1), (1071115475093, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2137
  · exact prime_1071115475093

set_option maxRecDepth 10000 in
private theorem prime_2510652877672452487274717 : Nat.Prime 2510652877672452487274717 := by
  refine primeFromData 2510652877672452487274717 2 [(2, 2), (13, 2), (811277, 1), (4577947540547483, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_811277
  · exact prime_4577947540547483

set_option maxRecDepth 10000 in
private theorem prime_954048093515531945164392461 : Nat.Prime 954048093515531945164392461 := by
  refine primeFromData 954048093515531945164392461 2 [(2, 2), (5, 1), (19, 1), (2510652877672452487274717, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_2510652877672452487274717

set_option maxRecDepth 10000 in
private theorem prime_202254784004295050618254438199571809929 : Nat.Prime 202254784004295050618254438199571809929 := by
  refine primeFromData 202254784004295050618254438199571809929 7 [(2, 3), (3, 1), (11, 1), (29, 1), (27690233, 1), (954048093515531945164392461, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_29
  · exact prime_27690233
  · exact prime_954048093515531945164392461

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111111111111111111111111111111111131111111111111111111 : Nat.Prime 11111111111111111111111111111111111111111111111111111111131111111111111111111 := by
  refine primeFromData 11111111111111111111111111111111111111111111111111111111131111111111111111111 3 [(2, 1), (3, 1), (5, 1), (7, 2), (109, 1), (521, 1), (11731, 1), (56097317822090447227915483, 1), (202254784004295050618254438199571809929, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_109
  · exact prime_521
  · exact prime_11731
  · exact prime_56097317822090447227915483
  · exact prime_202254784004295050618254438199571809929

set_option maxRecDepth 10000 in
private theorem prime_3169 : Nat.Prime 3169 := by
  refine primeFromData 3169 7 [(2, 5), (3, 2), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_52579 : Nat.Prime 52579 := by
  refine primeFromData 52579 2 [(2, 1), (3, 2), (23, 1), (127, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_127

set_option maxRecDepth 10000 in
private theorem prime_98641 : Nat.Prime 98641 := by
  refine primeFromData 98641 17 [(2, 4), (3, 2), (5, 1), (137, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_137

set_option maxRecDepth 10000 in
private theorem prime_333667 : Nat.Prime 333667 := by
  refine primeFromData 333667 2 [(2, 1), (3, 3), (37, 1), (167, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_167

set_option maxRecDepth 10000 in
private theorem prime_99990001 : Nat.Prime 99990001 := by
  refine primeFromData 99990001 13 [(2, 4), (3, 2), (5, 4), (11, 1), (101, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_101

set_option maxRecDepth 10000 in
private theorem prime_999999000001 : Nat.Prime 999999000001 := by
  refine primeFromData 999999000001 31 [(2, 6), (3, 3), (5, 6), (7, 1), (11, 1), (13, 1), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_37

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
private theorem prime_887 : Nat.Prime 887 := by
  refine primeFromData 887 5 [(2, 1), (443, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_443

set_option maxRecDepth 10000 in
private theorem prime_3319 : Nat.Prime 3319 := by
  refine primeFromData 3319 6 [(2, 1), (3, 1), (7, 1), (79, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_79

set_option maxRecDepth 10000 in
private theorem prime_21037488139 : Nat.Prime 21037488139 := by
  refine primeFromData 21037488139 2 [(2, 1), (3, 2), (397, 1), (887, 1), (3319, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_397
  · exact prime_887
  · exact prime_3319

set_option maxRecDepth 10000 in
private theorem prime_1851298956233 : Nat.Prime 1851298956233 := by
  refine primeFromData 1851298956233 3 [(2, 3), (11, 1), (21037488139, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_21037488139

set_option maxRecDepth 10000 in
private theorem prime_22215587474797 : Nat.Prime 22215587474797 := by
  refine primeFromData 22215587474797 2 [(2, 2), (3, 1), (1851298956233, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1851298956233

set_option maxRecDepth 10000 in
private theorem prime_3199044596370769 : Nat.Prime 3199044596370769 := by
  refine primeFromData 3199044596370769 14 [(2, 4), (3, 2), (22215587474797, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_22215587474797

set_option maxRecDepth 10000 in
private theorem prime_991090100000991090100000991090100000991090100000991090100000991090100001 : Nat.Prime 991090100000991090100000991090100000991090100000991090100000991090100001 := by
  refine primeFromData 991090100000991090100000991090100000991090100000991090100000991090100001 23 [(2, 5), (3, 1), (5, 5), (7, 1), (11, 1), (13, 1), (19, 1), (73, 1), (137, 1), (3169, 1), (9901, 1), (52579, 1), (98641, 1), (333667, 1), (99990001, 1), (999999000001, 1), (3199044596370769, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_19
  · exact prime_73
  · exact prime_137
  · exact prime_3169
  · exact prime_9901
  · exact prime_52579
  · exact prime_98641
  · exact prime_333667
  · exact prime_99990001
  · exact prime_999999000001
  · exact prime_3199044596370769

set_option maxRecDepth 10000 in
private theorem prime_111111111111111111111111111111111111111111111111111111111111111111111111112111 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111112111 := by
  refine primeFromData 111111111111111111111111111111111111111111111111111111111111111111111111112111 3 [(2, 1), (3, 1), (5, 1), (37, 1), (101, 1), (991090100000991090100000991090100000991090100000991090100000991090100001, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_37
  · exact prime_101
  · exact prime_991090100000991090100000991090100000991090100000991090100000991090100001

set_option maxRecDepth 10000 in
private theorem prime_5233 : Nat.Prime 5233 := by
  refine primeFromData 5233 10 [(2, 4), (3, 1), (109, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_109

set_option maxRecDepth 10000 in
private theorem prime_7867 : Nat.Prime 7867 := by
  refine primeFromData 7867 3 [(2, 1), (3, 2), (19, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_1777 : Nat.Prime 1777 := by
  refine primeFromData 1777 5 [(2, 4), (3, 1), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37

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
private theorem prime_31468963 : Nat.Prime 31468963 := by
  refine primeFromData 31468963 3 [(2, 1), (3, 1), (7, 1), (53, 1), (67, 1), (211, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_53
  · exact prime_67
  · exact prime_211

set_option maxRecDepth 10000 in
private theorem prime_151 : Nat.Prime 151 := by
  refine primeFromData 151 6 [(2, 1), (3, 1), (5, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_6277 : Nat.Prime 6277 := by
  refine primeFromData 6277 2 [(2, 2), (3, 1), (523, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_523

set_option maxRecDepth 10000 in
private theorem prime_150649 : Nat.Prime 150649 := by
  refine primeFromData 150649 17 [(2, 3), (3, 1), (6277, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_6277

set_option maxRecDepth 10000 in
private theorem prime_919 : Nat.Prime 919 := by
  refine primeFromData 919 7 [(2, 1), (3, 3), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_46619 : Nat.Prime 46619 := by
  refine primeFromData 46619 6 [(2, 1), (11, 1), (13, 1), (163, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_13
  · exact prime_163

set_option maxRecDepth 10000 in
private theorem prime_85685723 : Nat.Prime 85685723 := by
  refine primeFromData 85685723 2 [(2, 1), (919, 1), (46619, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_919
  · exact prime_46619

set_option maxRecDepth 10000 in
private theorem prime_2056457353 : Nat.Prime 2056457353 := by
  refine primeFromData 2056457353 5 [(2, 3), (3, 1), (85685723, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_85685723

set_option maxRecDepth 10000 in
private theorem prime_6491 : Nat.Prime 6491 := by
  refine primeFromData 6491 2 [(2, 1), (5, 1), (11, 1), (59, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_59

set_option maxRecDepth 10000 in
private theorem prime_241 : Nat.Prime 241 := by
  refine primeFromData 241 7 [(2, 4), (3, 1), (5, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_5303 : Nat.Prime 5303 := by
  refine primeFromData 5303 5 [(2, 1), (11, 1), (241, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_241

set_option maxRecDepth 10000 in
private theorem prime_381817 : Nat.Prime 381817 := by
  refine primeFromData 381817 5 [(2, 3), (3, 2), (5303, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5303

set_option maxRecDepth 10000 in
private theorem prime_190002075605609 : Nat.Prime 190002075605609 := by
  refine primeFromData 190002075605609 3 [(2, 3), (7, 1), (37, 2), (6491, 1), (381817, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_37
  · exact prime_6491
  · exact prime_381817

set_option maxRecDepth 10000 in
private theorem prime_673 : Nat.Prime 673 := by
  refine primeFromData 673 5 [(2, 5), (3, 1), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_2693 : Nat.Prime 2693 := by
  refine primeFromData 2693 2 [(2, 2), (673, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_673

set_option maxRecDepth 10000 in
private theorem prime_5503 : Nat.Prime 5503 := by
  refine primeFromData 5503 3 [(2, 1), (3, 1), (7, 1), (131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_131

set_option maxRecDepth 10000 in
private theorem prime_22013 : Nat.Prime 22013 := by
  refine primeFromData 22013 2 [(2, 2), (5503, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5503

set_option maxRecDepth 10000 in
private theorem prime_2593 : Nat.Prime 2593 := by
  refine primeFromData 2593 7 [(2, 5), (3, 4)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_25931 : Nat.Prime 25931 := by
  refine primeFromData 25931 2 [(2, 1), (5, 1), (2593, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_2593

set_option maxRecDepth 10000 in
private theorem prime_841387357823 : Nat.Prime 841387357823 := by
  refine primeFromData 841387357823 5 [(2, 1), (11, 1), (67, 1), (22013, 1), (25931, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_67
  · exact prime_22013
  · exact prime_25931

set_option maxRecDepth 10000 in
private theorem prime_267371026244846003 : Nat.Prime 267371026244846003 := by
  refine primeFromData 267371026244846003 2 [(2, 1), (59, 1), (2693, 1), (841387357823, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_59
  · exact prime_2693
  · exact prime_841387357823

set_option maxRecDepth 10000 in
private theorem prime_480050543473942180729179097525963557802672360547939 : Nat.Prime 480050543473942180729179097525963557802672360547939 := by
  refine primeFromData 480050543473942180729179097525963557802672360547939 2 [(2, 1), (101, 1), (151, 1), (150649, 1), (2056457353, 1), (190002075605609, 1), (267371026244846003, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_101
  · exact prime_151
  · exact prime_150649
  · exact prime_2056457353
  · exact prime_190002075605609
  · exact prime_267371026244846003

set_option maxRecDepth 10000 in
private theorem prime_91540062433810944481487163729415329049776254877286319357166999491 : Nat.Prime 91540062433810944481487163729415329049776254877286319357166999491 := by
  refine primeFromData 91540062433810944481487163729415329049776254877286319357166999491 2 [(2, 1), (5, 1), (11, 1), (31, 1), (1777, 1), (31468963, 1), (480050543473942180729179097525963557802672360547939, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_31
  · exact prime_1777
  · exact prime_31468963
  · exact prime_480050543473942180729179097525963557802672360547939

set_option maxRecDepth 10000 in
private theorem prime_4115226348559670781893004115226337448559670781893004115226337448559670781893 : Nat.Prime 4115226348559670781893004115226337448559670781893004115226337448559670781893 := by
  refine primeFromData 4115226348559670781893004115226337448559670781893004115226337448559670781893 14 [(2, 2), (3, 1), (7, 1), (13, 1), (5233, 1), (7867, 1), (91540062433810944481487163729415329049776254877286319357166999491, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_5233
  · exact prime_7867
  · exact prime_91540062433810944481487163729415329049776254877286319357166999491

set_option maxRecDepth 10000 in
private theorem prime_1111111114111111111111111111111111111111111111111111111111111111111111111111111 : Nat.Prime 1111111114111111111111111111111111111111111111111111111111111111111111111111111 := by
  refine primeFromData 1111111114111111111111111111111111111111111111111111111111111111111111111111111 3 [(2, 1), (3, 3), (5, 1), (4115226348559670781893004115226337448559670781893004115226337448559670781893, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_4115226348559670781893004115226337448559670781893004115226337448559670781893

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
private theorem prime_12503 : Nat.Prime 12503 := by
  refine primeFromData 12503 5 [(2, 1), (7, 1), (19, 1), (47, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_47

set_option maxRecDepth 10000 in
private theorem prime_55921 : Nat.Prime 55921 := by
  refine primeFromData 55921 21 [(2, 4), (3, 1), (5, 1), (233, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_233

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
private theorem prime_25463 : Nat.Prime 25463 := by
  refine primeFromData 25463 5 [(2, 1), (29, 1), (439, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_439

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
private theorem prime_1579 : Nat.Prime 1579 := by
  refine primeFromData 1579 3 [(2, 1), (3, 1), (263, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_263

set_option maxRecDepth 10000 in
private theorem prime_33301 : Nat.Prime 33301 := by
  refine primeFromData 33301 2 [(2, 2), (3, 2), (5, 2), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_1598449 : Nat.Prime 1598449 := by
  refine primeFromData 1598449 7 [(2, 4), (3, 1), (33301, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_33301

set_option maxRecDepth 10000 in
private theorem prime_12675700571 : Nat.Prime 12675700571 := by
  refine primeFromData 12675700571 2 [(2, 1), (5, 1), (13, 1), (61, 1), (1598449, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_61
  · exact prime_1598449

set_option maxRecDepth 10000 in
private theorem prime_87905577837466729 : Nat.Prime 87905577837466729 := by
  refine primeFromData 87905577837466729 11 [(2, 3), (3, 2), (61, 1), (1579, 1), (12675700571, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_1579
  · exact prime_12675700571

set_option maxRecDepth 10000 in
private theorem prime_38320376151499110287422241 : Nat.Prime 38320376151499110287422241 := by
  refine primeFromData 38320376151499110287422241 3 [(2, 5), (5, 1), (107, 1), (25463, 1), (87905577837466729, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_107
  · exact prime_25463
  · exact prime_87905577837466729

set_option maxRecDepth 10000 in
private theorem prime_739 : Nat.Prime 739 := by
  refine primeFromData 739 3 [(2, 1), (3, 2), (41, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_73039 : Nat.Prime 73039 := by
  refine primeFromData 73039 3 [(2, 1), (3, 1), (7, 1), (37, 1), (47, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_37
  · exact prime_47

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
private theorem prime_2713 : Nat.Prime 2713 := by
  refine primeFromData 2713 5 [(2, 3), (3, 1), (113, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_113

set_option maxRecDepth 10000 in
private theorem prime_4427617 : Nat.Prime 4427617 := by
  refine primeFromData 4427617 5 [(2, 5), (3, 1), (17, 1), (2713, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_2713

set_option maxRecDepth 10000 in
private theorem prime_174271005121 : Nat.Prime 174271005121 := by
  refine primeFromData 174271005121 13 [(2, 6), (3, 1), (5, 1), (41, 1), (4427617, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_41
  · exact prime_4427617

set_option maxRecDepth 10000 in
private theorem prime_11597 : Nat.Prime 11597 := by
  refine primeFromData 11597 3 [(2, 2), (13, 1), (223, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_223

set_option maxRecDepth 10000 in
private theorem prime_282907 : Nat.Prime 282907 := by
  refine primeFromData 282907 3 [(2, 1), (3, 3), (13, 2), (31, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_31

set_option maxRecDepth 10000 in
private theorem prime_98451637 : Nat.Prime 98451637 := by
  refine primeFromData 98451637 2 [(2, 2), (3, 1), (29, 1), (282907, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_282907

set_option maxRecDepth 10000 in
private theorem prime_3948149487371363 : Nat.Prime 3948149487371363 := by
  refine primeFromData 3948149487371363 5 [(2, 1), (7, 1), (13, 1), (19, 1), (11597, 1), (98451637, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_19
  · exact prime_11597
  · exact prime_98451637

set_option maxRecDepth 10000 in
private theorem prime_14558078196394872676238623382399818937 : Nat.Prime 14558078196394872676238623382399818937 := by
  refine primeFromData 14558078196394872676238623382399818937 5 [(2, 3), (7, 2), (739, 1), (73039, 1), (174271005121, 1), (3948149487371363, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_739
  · exact prime_73039
  · exact prime_174271005121
  · exact prime_3948149487371363

set_option maxRecDepth 10000 in
private theorem prime_451104368905213453790830753354671472434884099333362474675564610122448221 : Nat.Prime 451104368905213453790830753354671472434884099333362474675564610122448221 := by
  refine primeFromData 451104368905213453790830753354671472434884099333362474675564610122448221 6 [(2, 2), (3, 1), (5, 1), (241, 1), (55921, 1), (38320376151499110287422241, 1), (14558078196394872676238623382399818937, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_241
  · exact prime_55921
  · exact prime_38320376151499110287422241
  · exact prime_14558078196394872676238623382399818937

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111111111111117111111111111111111111111111111111111111111 : Nat.Prime 11111111111111111111111111111111111117111111111111111111111111111111111111111111 := by
  refine primeFromData 11111111111111111111111111111111111117111111111111111111111111111111111111111111 17 [(2, 1), (5, 1), (197, 1), (12503, 1), (451104368905213453790830753354671472434884099333362474675564610122448221, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_197
  · exact prime_12503
  · exact prime_451104368905213453790830753354671472434884099333362474675564610122448221

set_option maxRecDepth 10000 in
private theorem prime_3557 : Nat.Prime 3557 := by
  refine primeFromData 3557 2 [(2, 2), (7, 1), (127, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_127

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
private theorem prime_563 : Nat.Prime 563 := by
  refine primeFromData 563 2 [(2, 1), (281, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_281

set_option maxRecDepth 10000 in
private theorem prime_225499 : Nat.Prime 225499 := by
  refine primeFromData 225499 10 [(2, 1), (3, 1), (7, 2), (13, 1), (59, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_59

set_option maxRecDepth 10000 in
private theorem prime_57773 : Nat.Prime 57773 := by
  refine primeFromData 57773 3 [(2, 2), (11, 1), (13, 1), (101, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_13
  · exact prime_101

set_option maxRecDepth 10000 in
private theorem prime_115547 : Nat.Prime 115547 := by
  refine primeFromData 115547 2 [(2, 1), (57773, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_57773

set_option maxRecDepth 10000 in
private theorem prime_32122067 : Nat.Prime 32122067 := by
  refine primeFromData 32122067 2 [(2, 1), (139, 1), (115547, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_139
  · exact prime_115547

set_option maxRecDepth 10000 in
private theorem prime_192732403 : Nat.Prime 192732403 := by
  refine primeFromData 192732403 5 [(2, 1), (3, 1), (32122067, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_32122067

set_option maxRecDepth 10000 in
private theorem prime_173843856576389 : Nat.Prime 173843856576389 := by
  refine primeFromData 173843856576389 2 [(2, 2), (225499, 1), (192732403, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_225499
  · exact prime_192732403

set_option maxRecDepth 10000 in
private theorem prime_1565985460040112113 : Nat.Prime 1565985460040112113 := by
  refine primeFromData 1565985460040112113 3 [(2, 4), (563, 1), (173843856576389, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_563
  · exact prime_173843856576389

set_option maxRecDepth 10000 in
private theorem prime_659 : Nat.Prime 659 := by
  refine primeFromData 659 2 [(2, 1), (7, 1), (47, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_47

set_option maxRecDepth 10000 in
private theorem prime_1319 : Nat.Prime 1319 := by
  refine primeFromData 1319 13 [(2, 1), (659, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_659

set_option maxRecDepth 10000 in
private theorem prime_242393 : Nat.Prime 242393 := by
  refine primeFromData 242393 3 [(2, 3), (41, 1), (739, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_739

set_option maxRecDepth 10000 in
private theorem prime_7271791 : Nat.Prime 7271791 := by
  refine primeFromData 7271791 3 [(2, 1), (3, 1), (5, 1), (242393, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_242393

set_option maxRecDepth 10000 in
private theorem prime_6551 : Nat.Prime 6551 := by
  refine primeFromData 6551 17 [(2, 1), (5, 2), (131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_131

set_option maxRecDepth 10000 in
private theorem prime_21649 : Nat.Prime 21649 := by
  refine primeFromData 21649 14 [(2, 4), (3, 1), (11, 1), (41, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_476279 : Nat.Prime 476279 := by
  refine primeFromData 476279 11 [(2, 1), (11, 1), (21649, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_21649

set_option maxRecDepth 10000 in
private theorem prime_224647468489 : Nat.Prime 224647468489 := by
  refine primeFromData 224647468489 7 [(2, 3), (3, 2), (6551, 1), (476279, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_6551
  · exact prime_476279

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
private theorem prime_3847 : Nat.Prime 3847 := by
  refine primeFromData 3847 5 [(2, 1), (3, 1), (641, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_641

set_option maxRecDepth 10000 in
private theorem prime_1038691 : Nat.Prime 1038691 := by
  refine primeFromData 1038691 2 [(2, 1), (3, 3), (5, 1), (3847, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_3847

set_option maxRecDepth 10000 in
private theorem prime_654375331 : Nat.Prime 654375331 := by
  refine primeFromData 654375331 3 [(2, 1), (3, 2), (5, 1), (7, 1), (1038691, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_1038691

set_option maxRecDepth 10000 in
private theorem prime_30185025268369 : Nat.Prime 30185025268369 := by
  refine primeFromData 30185025268369 7 [(2, 4), (3, 1), (31, 2), (654375331, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_654375331

set_option maxRecDepth 10000 in
private theorem prime_4918310348655040192211147402470851790181 : Nat.Prime 4918310348655040192211147402470851790181 := by
  refine primeFromData 4918310348655040192211147402470851790181 3 [(2, 2), (5, 1), (19, 1), (199, 1), (1319, 1), (7271791, 1), (224647468489, 1), (30185025268369, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_199
  · exact prime_1319
  · exact prime_7271791
  · exact prime_224647468489
  · exact prime_30185025268369

set_option maxRecDepth 10000 in
private theorem prime_1113801984656342121353853733605837892797585766085593012441453237 : Nat.Prime 1113801984656342121353853733605837892797585766085593012441453237 := by
  refine primeFromData 1113801984656342121353853733605837892797585766085593012441453237 2 [(2, 2), (3, 3), (13, 1), (103, 1), (1565985460040112113, 1), (4918310348655040192211147402470851790181, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_103
  · exact prime_1565985460040112113
  · exact prime_4918310348655040192211147402470851790181

set_option maxRecDepth 10000 in
private theorem prime_4381109376848965065866255508314053166251841325506393812927243048044691171 : Nat.Prime 4381109376848965065866255508314053166251841325506393812927243048044691171 := by
  refine primeFromData 4381109376848965065866255508314053166251841325506393812927243048044691171 13 [(2, 1), (3, 2), (5, 1), (7, 1), (17, 1), (79, 1), (4649, 1), (1113801984656342121353853733605837892797585766085593012441453237, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_17
  · exact prime_79
  · exact prime_4649
  · exact prime_1113801984656342121353853733605837892797585766085593012441453237

set_option maxRecDepth 10000 in
private theorem prime_111111111161111111111111111111111111111111111111111111111111111111111111111111111 : Nat.Prime 111111111161111111111111111111111111111111111111111111111111111111111111111111111 := by
  refine primeFromData 111111111161111111111111111111111111111111111111111111111111111111111111111111111 19 [(2, 1), (5, 1), (23, 1), (31, 1), (3557, 1), (4381109376848965065866255508314053166251841325506393812927243048044691171, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_23
  · exact prime_31
  · exact prime_3557
  · exact prime_4381109376848965065866255508314053166251841325506393812927243048044691171

private theorem boundedWitness (n : ℕ) (hn : 70 < n) (hcap : n ≤ 81) :
    ∃ p : ℕ, IsCandidate n p ∧ p < 12 * 10 ^ (n - 2) := by
  interval_cases n
  · exact ⟨11111111111111111111111111111111111111111111111111111111111119111111111, ⟨prime_11111111111111111111111111111111111111111111111111111111111119111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111311111111111111111111111111111111111111111111111111111111111111111, ⟨prime_111111311111111111111111111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111111111111111111111111111118111111111111111111111, ⟨prime_1111111111111111111111111111111111111111111111111118111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111111111131111111111111111111111111111111111111111111, ⟨prime_11111111111111111111111111111131111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111111111111111111111111111111119111111111111111111111111111111111, ⟨prime_111111111111111111111111111111111111111119111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111121111111111111111111111111111111111111111111111111111111111111111, ⟨prime_1111111111121111111111111111111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111111111111111111111111111111111111131111111111111111111, ⟨prime_11111111111111111111111111111111111111111111111111111111131111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111111111111111111111111111111111111111111111111111111111111111112111, ⟨prime_111111111111111111111111111111111111111111111111111111111111111111111111112111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111114111111111111111111111111111111111111111111111111111111111111111111111, ⟨prime_1111111114111111111111111111111111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111111111111111117111111111111111111111111111111111111111111, ⟨prime_11111111111111111111111111111111111117111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111161111111111111111111111111111111111111111111111111111111111111111111111, ⟨prime_111111111161111111111111111111111111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩

theorem computed : OMA.R_oeis_a241100_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn hcap
  obtain ⟨w, hw, hsmall⟩ := boundedWitness n hn hcap
  exact least_of_witness (by omega) hw hsmall

end A241100Finite

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R1_H2_R1.H1 := A241100Finite.computed
