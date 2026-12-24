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

private theorem prime_5 : Nat.Prime 5 := by decide +kernel

private theorem prime_3 : Nat.Prime 3 := by decide +kernel

private theorem prime_17 : Nat.Prime 17 := by decide +kernel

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

private theorem prime_43 : Nat.Prime 43 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_1033 : Nat.Prime 1033 := by
  refine primeFromData 1033 5 [(2, 3), (3, 1), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43

private theorem prime_7 : Nat.Prime 7 := by decide +kernel

private theorem prime_11 : Nat.Prime 11 := by decide +kernel

private theorem prime_19 : Nat.Prime 19 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_2927 : Nat.Prime 2927 := by
  refine primeFromData 2927 5 [(2, 1), (7, 1), (11, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_19

private theorem prime_71 : Nat.Prime 71 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_853 : Nat.Prime 853 := by
  refine primeFromData 853 2 [(2, 2), (3, 1), (71, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_71

set_option maxRecDepth 10000 in
private theorem prime_11503 : Nat.Prime 11503 := by
  refine primeFromData 11503 3 [(2, 1), (3, 4), (71, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_71

set_option maxRecDepth 10000 in
private theorem prime_1409 : Nat.Prime 1409 := by
  refine primeFromData 1409 3 [(2, 7), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_2819 : Nat.Prime 2819 := by
  refine primeFromData 2819 2 [(2, 1), (1409, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1409

private theorem prime_13 : Nat.Prime 13 := by decide +kernel

private theorem prime_23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_1076401 : Nat.Prime 1076401 := by
  refine primeFromData 1076401 11 [(2, 4), (3, 2), (5, 2), (13, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_23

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

set_option maxRecDepth 10000 in
private theorem prime_5839 : Nat.Prime 5839 := by
  refine primeFromData 5839 6 [(2, 1), (3, 1), (7, 1), (139, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_139

private theorem prime_59 : Nat.Prime 59 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_3217 : Nat.Prime 3217 := by
  refine primeFromData 3217 5 [(2, 4), (3, 1), (67, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_67

set_option maxRecDepth 10000 in
private theorem prime_25053997 : Nat.Prime 25053997 := by
  refine primeFromData 25053997 6 [(2, 2), (3, 1), (11, 1), (59, 1), (3217, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_59
  · exact prime_3217

set_option maxRecDepth 10000 in
private theorem prime_10240320193811 : Nat.Prime 10240320193811 := by
  refine primeFromData 10240320193811 6 [(2, 1), (5, 1), (7, 1), (5839, 1), (25053997, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_5839
  · exact prime_25053997

set_option maxRecDepth 10000 in
private theorem prime_109625422772519409997414153 : Nat.Prime 109625422772519409997414153 := by
  refine primeFromData 109625422772519409997414153 10 [(2, 3), (3, 2), (7, 2), (2819, 1), (1076401, 1), (10240320193811, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_2819
  · exact prime_1076401
  · exact prime_10240320193811

set_option maxRecDepth 10000 in
private theorem prime_6453906696863424177238905100026163 : Nat.Prime 6453906696863424177238905100026163 := by
  refine primeFromData 6453906696863424177238905100026163 2 [(2, 1), (3, 1), (853, 1), (11503, 1), (109625422772519409997414153, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_853
  · exact prime_11503
  · exact prime_109625422772519409997414153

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
private theorem prime_251 : Nat.Prime 251 := by
  refine primeFromData 251 6 [(2, 1), (5, 3)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5

private theorem prime_37 : Nat.Prime 37 := by decide +kernel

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
private theorem prime_35569 : Nat.Prime 35569 := by
  refine primeFromData 35569 11 [(2, 4), (3, 2), (13, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_858564523 : Nat.Prime 858564523 := by
  refine primeFromData 858564523 2 [(2, 1), (3, 4), (149, 1), (35569, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_149
  · exact prime_35569

set_option maxRecDepth 10000 in
private theorem prime_677 : Nat.Prime 677 := by
  refine primeFromData 677 2 [(2, 2), (13, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_13

private theorem prime_83 : Nat.Prime 83 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_2647 : Nat.Prime 2647 := by
  refine primeFromData 2647 3 [(2, 1), (3, 3), (7, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_6591031 : Nat.Prime 6591031 := by
  refine primeFromData 6591031 3 [(2, 1), (3, 1), (5, 1), (83, 1), (2647, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_83
  · exact prime_2647

set_option maxRecDepth 10000 in
private theorem prime_696091965973 : Nat.Prime 696091965973 := by
  refine primeFromData 696091965973 2 [(2, 2), (3, 1), (13, 1), (677, 1), (6591031, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_677
  · exact prime_6591031

private theorem prime_53 : Nat.Prime 53 := by decide +kernel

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
private theorem prime_263 : Nat.Prime 263 := by
  refine primeFromData 263 5 [(2, 1), (131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_131

set_option maxRecDepth 10000 in
private theorem prime_13151 : Nat.Prime 13151 := by
  refine primeFromData 13151 13 [(2, 1), (5, 2), (263, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_263

private theorem prime_29 : Nat.Prime 29 := by decide +kernel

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

set_option maxRecDepth 10000 in
private theorem prime_2903 : Nat.Prime 2903 := by
  refine primeFromData 2903 5 [(2, 1), (1451, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1451

set_option maxRecDepth 10000 in
private theorem prime_57331 : Nat.Prime 57331 := by
  refine primeFromData 57331 2 [(2, 1), (3, 2), (5, 1), (7, 2), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_998591359 : Nat.Prime 998591359 := by
  refine primeFromData 998591359 6 [(2, 1), (3, 1), (2903, 1), (57331, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2903
  · exact prime_57331

set_option maxRecDepth 10000 in
private theorem prime_329535148471 : Nat.Prime 329535148471 := by
  refine primeFromData 329535148471 6 [(2, 1), (3, 1), (5, 1), (11, 1), (998591359, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_998591359

set_option maxRecDepth 10000 in
private theorem prime_1378121922538394479 : Nat.Prime 1378121922538394479 := by
  refine primeFromData 1378121922538394479 3 [(2, 1), (3, 1), (53, 1), (13151, 1), (329535148471, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_13151
  · exact prime_329535148471

set_option maxRecDepth 10000 in
private theorem prime_205504936807811427364409092774014774791099837281 : Nat.Prime 205504936807811427364409092774014774791099837281 := by
  refine primeFromData 205504936807811427364409092774014774791099837281 29 [(2, 5), (3, 1), (5, 1), (19, 1), (109, 1), (251, 1), (858564523, 1), (696091965973, 1), (1378121922538394479, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_109
  · exact prime_251
  · exact prime_858564523
  · exact prime_696091965973
  · exact prime_1378121922538394479

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111 : Nat.Prime 1111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111 := by
  refine primeFromData 1111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111 13 [(2, 1), (5, 1), (103, 1), (269, 1), (1033, 1), (2927, 1), (6453906696863424177238905100026163, 1), (205504936807811427364409092774014774791099837281, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_103
  · exact prime_269
  · exact prime_1033
  · exact prime_2927
  · exact prime_6453906696863424177238905100026163
  · exact prime_205504936807811427364409092774014774791099837281

set_option maxRecDepth 10000 in
private theorem prime_1063 : Nat.Prime 1063 := by
  refine primeFromData 1063 3 [(2, 1), (3, 2), (59, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_59

private theorem prime_61 : Nat.Prime 61 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_733 : Nat.Prime 733 := by
  refine primeFromData 733 6 [(2, 2), (3, 1), (61, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61

set_option maxRecDepth 10000 in
private theorem prime_24923 : Nat.Prime 24923 := by
  refine primeFromData 24923 2 [(2, 1), (17, 1), (733, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_733

set_option maxRecDepth 10000 in
private theorem prime_2393 : Nat.Prime 2393 := by
  refine primeFromData 2393 3 [(2, 3), (13, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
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
private theorem prime_2372737 : Nat.Prime 2372737 := by
  refine primeFromData 2372737 7 [(2, 7), (3, 1), (37, 1), (167, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_167

private theorem prime_47 : Nat.Prime 47 := by decide +kernel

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
private theorem prime_1823 : Nat.Prime 1823 := by
  refine primeFromData 1823 5 [(2, 1), (911, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_911

set_option maxRecDepth 10000 in
private theorem prime_109843043 : Nat.Prime 109843043 := by
  refine primeFromData 109843043 2 [(2, 1), (47, 1), (641, 1), (1823, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_641
  · exact prime_1823

set_option maxRecDepth 10000 in
private theorem prime_72454765344596099 : Nat.Prime 72454765344596099 := by
  refine primeFromData 72454765344596099 2 [(2, 1), (139, 1), (2372737, 1), (109843043, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_139
  · exact prime_2372737
  · exact prime_109843043

set_option maxRecDepth 10000 in
private theorem prime_693537013878473859629 : Nat.Prime 693537013878473859629 := by
  refine primeFromData 693537013878473859629 2 [(2, 2), (2393, 1), (72454765344596099, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2393
  · exact prime_72454765344596099

private theorem prime_31 : Nat.Prime 31 := by decide +kernel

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

set_option maxRecDepth 10000 in
private theorem prime_1429 : Nat.Prime 1429 := by
  refine primeFromData 1429 6 [(2, 2), (3, 1), (7, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_161902843 : Nat.Prime 161902843 := by
  refine primeFromData 161902843 2 [(2, 1), (3, 1), (23, 1), (821, 1), (1429, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_821
  · exact prime_1429

set_option maxRecDepth 10000 in
private theorem prime_647611373 : Nat.Prime 647611373 := by
  refine primeFromData 647611373 2 [(2, 2), (161902843, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_161902843

set_option maxRecDepth 10000 in
private theorem prime_1341850764857 : Nat.Prime 1341850764857 := by
  refine primeFromData 1341850764857 3 [(2, 3), (7, 1), (37, 1), (647611373, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_37
  · exact prime_647611373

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
private theorem prime_563 : Nat.Prime 563 := by
  refine primeFromData 563 2 [(2, 1), (281, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_281

set_option maxRecDepth 10000 in
private theorem prime_7883 : Nat.Prime 7883 := by
  refine primeFromData 7883 2 [(2, 1), (7, 1), (563, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_563

set_option maxRecDepth 10000 in
private theorem prime_15767 : Nat.Prime 15767 := by
  refine primeFromData 15767 5 [(2, 1), (7883, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_7883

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
private theorem prime_27653 : Nat.Prime 27653 := by
  refine primeFromData 27653 2 [(2, 2), (31, 1), (223, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_223

set_option maxRecDepth 10000 in
private theorem prime_2616029107 : Nat.Prime 2616029107 := by
  refine primeFromData 2616029107 2 [(2, 1), (3, 1), (15767, 1), (27653, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_15767
  · exact prime_27653

set_option maxRecDepth 10000 in
private theorem prime_44247516315799 : Nat.Prime 44247516315799 := by
  refine primeFromData 44247516315799 3 [(2, 1), (3, 1), (2819, 1), (2616029107, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2819
  · exact prime_2616029107

set_option maxRecDepth 10000 in
private theorem prime_117559655950527400308089971141 : Nat.Prime 117559655950527400308089971141 := by
  refine primeFromData 117559655950527400308089971141 2 [(2, 2), (3, 2), (5, 1), (11, 1), (1341850764857, 1), (44247516315799, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_1341850764857
  · exact prime_44247516315799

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
private theorem prime_887 : Nat.Prime 887 := by
  refine primeFromData 887 5 [(2, 1), (443, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_443

set_option maxRecDepth 10000 in
private theorem prime_23063 : Nat.Prime 23063 := by
  refine primeFromData 23063 5 [(2, 1), (13, 1), (887, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_887

set_option maxRecDepth 10000 in
private theorem prime_8837 : Nat.Prime 8837 := by
  refine primeFromData 8837 2 [(2, 2), (47, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_47

set_option maxRecDepth 10000 in
private theorem prime_1025093 : Nat.Prime 1025093 := by
  refine primeFromData 1025093 2 [(2, 2), (29, 1), (8837, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_8837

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

private theorem prime_73 : Nat.Prime 73 := by decide +kernel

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
private theorem prime_101 : Nat.Prime 101 := by
  refine primeFromData 101 2 [(2, 2), (5, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_10909 : Nat.Prime 10909 := by
  refine primeFromData 10909 2 [(2, 2), (3, 3), (101, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_101

set_option maxRecDepth 10000 in
private theorem prime_2801 : Nat.Prime 2801 := by
  refine primeFromData 2801 3 [(2, 4), (5, 2), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_2862623 : Nat.Prime 2862623 := by
  refine primeFromData 2862623 5 [(2, 1), (7, 1), (73, 1), (2801, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_73
  · exact prime_2801

set_option maxRecDepth 10000 in
private theorem prime_852111990144286589 : Nat.Prime 852111990144286589 := by
  refine primeFromData 852111990144286589 2 [(2, 2), (41, 1), (379, 1), (439, 1), (10909, 1), (2862623, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_379
  · exact prime_439
  · exact prime_10909
  · exact prime_2862623

set_option maxRecDepth 10000 in
private theorem prime_4834894310276686206371681028241 : Nat.Prime 4834894310276686206371681028241 := by
  refine primeFromData 4834894310276686206371681028241 7 [(2, 4), (3, 1), (5, 1), (23063, 1), (1025093, 1), (852111990144286589, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23063
  · exact prime_1025093
  · exact prime_852111990144286589

set_option maxRecDepth 10000 in
private theorem prime_1550563859844734313810494970279851793718425792506044572268852169 : Nat.Prime 1550563859844734313810494970279851793718425792506044572268852169 := by
  refine primeFromData 1550563859844734313810494970279851793718425792506044572268852169 3 [(2, 3), (11, 1), (31, 1), (117559655950527400308089971141, 1), (4834894310276686206371681028241, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_31
  · exact prime_117559655950527400308089971141
  · exact prime_4834894310276686206371681028241

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111111 : Nat.Prime 11111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111111 := by
  refine primeFromData 11111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111111 15 [(2, 1), (3, 1), (5, 1), (13, 1), (1063, 1), (24923, 1), (693537013878473859629, 1), (1550563859844734313810494970279851793718425792506044572268852169, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_1063
  · exact prime_24923
  · exact prime_693537013878473859629
  · exact prime_1550563859844734313810494970279851793718425792506044572268852169

private theorem prime_97 : Nat.Prime 97 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_1801 : Nat.Prime 1801 := by
  refine primeFromData 1801 11 [(2, 3), (3, 2), (5, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_3469 : Nat.Prime 3469 := by
  refine primeFromData 3469 2 [(2, 2), (3, 1), (17, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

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
private theorem prime_347 : Nat.Prime 347 := by
  refine primeFromData 347 2 [(2, 1), (173, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_173

set_option maxRecDepth 10000 in
private theorem prime_44417 : Nat.Prime 44417 := by
  refine primeFromData 44417 3 [(2, 7), (347, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_347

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
private theorem prime_95383 : Nat.Prime 95383 := by
  refine primeFromData 95383 3 [(2, 1), (3, 2), (7, 1), (757, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_757

set_option maxRecDepth 10000 in
private theorem prime_381533 : Nat.Prime 381533 := by
  refine primeFromData 381533 2 [(2, 2), (95383, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_95383

set_option maxRecDepth 10000 in
private theorem prime_1010881 : Nat.Prime 1010881 := by
  refine primeFromData 1010881 41 [(2, 6), (3, 5), (5, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13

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
private theorem prime_439409 : Nat.Prime 439409 := by
  refine primeFromData 439409 3 [(2, 4), (29, 1), (947, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_947

set_option maxRecDepth 10000 in
private theorem prime_288307 : Nat.Prime 288307 := by
  refine primeFromData 288307 2 [(2, 1), (3, 3), (19, 1), (281, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_281

set_option maxRecDepth 10000 in
private theorem prime_5279 : Nat.Prime 5279 := by
  refine primeFromData 5279 7 [(2, 1), (7, 1), (13, 1), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_10559 : Nat.Prime 10559 := by
  refine primeFromData 10559 23 [(2, 1), (5279, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5279

set_option maxRecDepth 10000 in
private theorem prime_1181 : Nat.Prime 1181 := by
  refine primeFromData 1181 7 [(2, 2), (5, 1), (59, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_59

set_option maxRecDepth 10000 in
private theorem prime_30707 : Nat.Prime 30707 := by
  refine primeFromData 30707 2 [(2, 1), (13, 1), (1181, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_1181

set_option maxRecDepth 10000 in
private theorem prime_3242352131 : Nat.Prime 3242352131 := by
  refine primeFromData 3242352131 2 [(2, 1), (5, 1), (10559, 1), (30707, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_10559
  · exact prime_30707

set_option maxRecDepth 10000 in
private theorem prime_156908935789391120385647 : Nat.Prime 156908935789391120385647 := by
  refine primeFromData 156908935789391120385647 5 [(2, 1), (191, 1), (439409, 1), (288307, 1), (3242352131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_191
  · exact prime_439409
  · exact prime_288307
  · exact prime_3242352131

set_option maxRecDepth 10000 in
private theorem prime_941453614736346722313883 : Nat.Prime 941453614736346722313883 := by
  refine primeFromData 941453614736346722313883 2 [(2, 1), (3, 1), (156908935789391120385647, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_156908935789391120385647

set_option maxRecDepth 10000 in
private theorem prime_5339023376217623230706523824778031 : Nat.Prime 5339023376217623230706523824778031 := by
  refine primeFromData 5339023376217623230706523824778031 3 [(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (1010881, 1), (941453614736346722313883, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_17
  · exact prime_1010881
  · exact prime_941453614736346722313883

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
private theorem prime_1993 : Nat.Prime 1993 := by
  refine primeFromData 1993 5 [(2, 3), (3, 1), (83, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83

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
private theorem prime_4349 : Nat.Prime 4349 := by
  refine primeFromData 4349 2 [(2, 2), (1087, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1087

set_option maxRecDepth 10000 in
private theorem prime_3307 : Nat.Prime 3307 := by
  refine primeFromData 3307 2 [(2, 1), (3, 1), (19, 1), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_15497 : Nat.Prime 15497 := by
  refine primeFromData 15497 3 [(2, 3), (13, 1), (149, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_149

set_option maxRecDepth 10000 in
private theorem prime_4408505262739 : Nat.Prime 4408505262739 := by
  refine primeFromData 4408505262739 7 [(2, 1), (3, 6), (59, 1), (3307, 1), (15497, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_59
  · exact prime_3307
  · exact prime_15497

set_option maxRecDepth 10000 in
private theorem prime_38345178775303823 : Nat.Prime 38345178775303823 := by
  refine primeFromData 38345178775303823 5 [(2, 1), (4349, 1), (4408505262739, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_4349
  · exact prime_4408505262739

set_option maxRecDepth 10000 in
private theorem prime_9037658778041088205204141 : Nat.Prime 9037658778041088205204141 := by
  refine primeFromData 9037658778041088205204141 2 [(2, 2), (3, 4), (5, 1), (73, 1), (1993, 1), (38345178775303823, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_73
  · exact prime_1993
  · exact prime_38345178775303823

set_option maxRecDepth 10000 in
private theorem prime_70005704894706269237511276187 : Nat.Prime 70005704894706269237511276187 := by
  refine primeFromData 70005704894706269237511276187 2 [(2, 1), (3, 1), (1291, 1), (9037658778041088205204141, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1291
  · exact prime_9037658778041088205204141

set_option maxRecDepth 10000 in
private theorem prime_14344448955744893391843010535821049 : Nat.Prime 14344448955744893391843010535821049 := by
  refine primeFromData 14344448955744893391843010535821049 3 [(2, 3), (7, 1), (3659, 1), (70005704894706269237511276187, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_3659
  · exact prime_70005704894706269237511276187

set_option maxRecDepth 10000 in
private theorem prime_2725500814470900273416326182245148335400205518304179294370919326353275388428763901 : Nat.Prime 2725500814470900273416326182245148335400205518304179294370919326353275388428763901 := by
  refine primeFromData 2725500814470900273416326182245148335400205518304179294370919326353275388428763901 14 [(2, 2), (3, 1), (5, 2), (7, 1), (44417, 1), (381533, 1), (5339023376217623230706523824778031, 1), (14344448955744893391843010535821049, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_44417
  · exact prime_381533
  · exact prime_5339023376217623230706523824778031
  · exact prime_14344448955744893391843010535821049

set_option maxRecDepth 10000 in
private theorem prime_111111111161111111111111111111111111111111111111111111111111111111111111111111111111111111111111 : Nat.Prime 111111111161111111111111111111111111111111111111111111111111111111111111111111111111111111111111 := by
  refine primeFromData 111111111161111111111111111111111111111111111111111111111111111111111111111111111111111111111111 13 [(2, 1), (5, 1), (7, 1), (31, 2), (97, 1), (1801, 1), (3469, 1), (2725500814470900273416326182245148335400205518304179294370919326353275388428763901, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_31
  · exact prime_97
  · exact prime_1801
  · exact prime_3469
  · exact prime_2725500814470900273416326182245148335400205518304179294370919326353275388428763901

set_option maxRecDepth 10000 in
private theorem prime_4519 : Nat.Prime 4519 := by
  refine primeFromData 4519 3 [(2, 1), (3, 2), (251, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_251

set_option maxRecDepth 10000 in
private theorem prime_83617 : Nat.Prime 83617 := by
  refine primeFromData 83617 5 [(2, 5), (3, 1), (13, 1), (67, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_67

set_option maxRecDepth 10000 in
private theorem prime_1505107 : Nat.Prime 1505107 := by
  refine primeFromData 1505107 3 [(2, 1), (3, 2), (83617, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83617

set_option maxRecDepth 10000 in
private theorem prime_72245137 : Nat.Prime 72245137 := by
  refine primeFromData 72245137 5 [(2, 4), (3, 1), (1505107, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1505107

set_option maxRecDepth 10000 in
private theorem prime_577 : Nat.Prime 577 := by
  refine primeFromData 577 5 [(2, 6), (3, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_2309 : Nat.Prime 2309 := by
  refine primeFromData 2309 2 [(2, 2), (577, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_577

set_option maxRecDepth 10000 in
private theorem prime_87743 : Nat.Prime 87743 := by
  refine primeFromData 87743 5 [(2, 1), (19, 1), (2309, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_2309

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
private theorem prime_4891729 : Nat.Prime 4891729 := by
  refine primeFromData 4891729 7 [(2, 4), (3, 1), (223, 1), (457, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_223
  · exact prime_457

set_option maxRecDepth 10000 in
private theorem prime_1663187861 : Nat.Prime 1663187861 := by
  refine primeFromData 1663187861 2 [(2, 2), (5, 1), (17, 1), (4891729, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_4891729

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

set_option maxRecDepth 10000 in
private theorem prime_7207 : Nat.Prime 7207 := by
  refine primeFromData 7207 3 [(2, 1), (3, 1), (1201, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1201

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
private theorem prime_1300433 : Nat.Prime 1300433 := by
  refine primeFromData 1300433 3 [(2, 4), (7, 1), (17, 1), (683, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_17
  · exact prime_683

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

set_option maxRecDepth 10000 in
private theorem prime_16903 : Nat.Prime 16903 := by
  refine primeFromData 16903 3 [(2, 1), (3, 3), (313, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_313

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
private theorem prime_449 : Nat.Prime 449 := by
  refine primeFromData 449 3 [(2, 6), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_6287 : Nat.Prime 6287 := by
  refine primeFromData 6287 7 [(2, 1), (7, 1), (449, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_449

set_option maxRecDepth 10000 in
private theorem prime_693229769 : Nat.Prime 693229769 := by
  refine primeFromData 693229769 3 [(2, 3), (7, 1), (11, 1), (179, 1), (6287, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_179
  · exact prime_6287

set_option maxRecDepth 10000 in
private theorem prime_26342731223 : Nat.Prime 26342731223 := by
  refine primeFromData 26342731223 5 [(2, 1), (19, 1), (693229769, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_693229769

set_option maxRecDepth 10000 in
private theorem prime_4356982373359309 : Nat.Prime 4356982373359309 := by
  refine primeFromData 4356982373359309 13 [(2, 2), (3, 1), (7, 1), (11, 1), (179, 1), (26342731223, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_179
  · exact prime_26342731223

set_option maxRecDepth 10000 in
private theorem prime_1327 : Nat.Prime 1327 := by
  refine primeFromData 1327 3 [(2, 1), (3, 1), (13, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_45119 : Nat.Prime 45119 := by
  refine primeFromData 45119 7 [(2, 1), (17, 1), (1327, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_1327

set_option maxRecDepth 10000 in
private theorem prime_90239 : Nat.Prime 90239 := by
  refine primeFromData 90239 7 [(2, 1), (45119, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_45119

set_option maxRecDepth 10000 in
private theorem prime_4357 : Nat.Prime 4357 := by
  refine primeFromData 4357 2 [(2, 2), (3, 2), (11, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11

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
private theorem prime_1759 : Nat.Prime 1759 := by
  refine primeFromData 1759 6 [(2, 1), (3, 1), (293, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_293

set_option maxRecDepth 10000 in
private theorem prime_197009 : Nat.Prime 197009 := by
  refine primeFromData 197009 3 [(2, 4), (7, 1), (1759, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_1759

set_option maxRecDepth 10000 in
private theorem prime_29945369 : Nat.Prime 29945369 := by
  refine primeFromData 29945369 3 [(2, 3), (19, 1), (197009, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_197009

set_option maxRecDepth 10000 in
private theorem prime_1091 : Nat.Prime 1091 := by
  refine primeFromData 1091 2 [(2, 1), (5, 1), (109, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_109

set_option maxRecDepth 10000 in
private theorem prime_93827 : Nat.Prime 93827 := by
  refine primeFromData 93827 2 [(2, 1), (43, 1), (1091, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_43
  · exact prime_1091

set_option maxRecDepth 10000 in
private theorem prime_1411908697 : Nat.Prime 1411908697 := by
  refine primeFromData 1411908697 5 [(2, 3), (3, 2), (11, 1), (19, 1), (93827, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_19
  · exact prime_93827

set_option maxRecDepth 10000 in
private theorem prime_368429026032939117803 : Nat.Prime 368429026032939117803 := by
  refine primeFromData 368429026032939117803 2 [(2, 1), (4357, 1), (29945369, 1), (1411908697, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_4357
  · exact prime_29945369
  · exact prime_1411908697

set_option maxRecDepth 10000 in
private theorem prime_55455440356150903609776761557 : Nat.Prime 55455440356150903609776761557 := by
  refine primeFromData 55455440356150903609776761557 2 [(2, 2), (3, 1), (139, 1), (90239, 1), (368429026032939117803, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_139
  · exact prime_90239
  · exact prime_368429026032939117803

set_option maxRecDepth 10000 in
private theorem prime_972009948025352393157163949927134130065326568165283 : Nat.Prime 972009948025352393157163949927134130065326568165283 := by
  refine primeFromData 972009948025352393157163949927134130065326568165283 2 [(2, 1), (7, 1), (17, 1), (16903, 1), (4356982373359309, 1), (55455440356150903609776761557, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_17
  · exact prime_16903
  · exact prime_4356982373359309
  · exact prime_55455440356150903609776761557

set_option maxRecDepth 10000 in
private theorem prime_327956100783136034766940627090435347858089677436799353419928629 : Nat.Prime 327956100783136034766940627090435347858089677436799353419928629 := by
  refine primeFromData 327956100783136034766940627090435347858089677436799353419928629 6 [(2, 2), (3, 2), (7207, 1), (1300433, 1), (972009948025352393157163949927134130065326568165283, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7207
  · exact prime_1300433
  · exact prime_972009948025352393157163949927134130065326568165283

set_option maxRecDepth 10000 in
private theorem prime_15873015873015873015873015874015873015873015873015873015873015873015873015873015873015873015873 : Nat.Prime 15873015873015873015873015874015873015873015873015873015873015873015873015873015873015873015873 := by
  refine primeFromData 15873015873015873015873015874015873015873015873015873015873015873015873015873015873015873015873 10 [(2, 6), (3, 1), (11, 1), (13, 1), (37, 1), (4519, 1), (72245137, 1), (87743, 1), (1663187861, 1), (327956100783136034766940627090435347858089677436799353419928629, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_13
  · exact prime_37
  · exact prime_4519
  · exact prime_72245137
  · exact prime_87743
  · exact prime_1663187861
  · exact prime_327956100783136034766940627090435347858089677436799353419928629

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111 : Nat.Prime 1111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111 := by
  refine primeFromData 1111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111 14 [(2, 1), (5, 1), (7, 1), (15873015873015873015873015874015873015873015873015873015873015873015873015873015873015873015873, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_15873015873015873015873015874015873015873015873015873015873015873015873015873015873015873015873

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
private theorem prime_353 : Nat.Prime 353 := by
  refine primeFromData 353 3 [(2, 5), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_2423 : Nat.Prime 2423 := by
  refine primeFromData 2423 5 [(2, 1), (7, 1), (173, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_173

set_option maxRecDepth 10000 in
private theorem prime_28123 : Nat.Prime 28123 := by
  refine primeFromData 28123 2 [(2, 1), (3, 1), (43, 1), (109, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_109

set_option maxRecDepth 10000 in
private theorem prime_69857 : Nat.Prime 69857 := by
  refine primeFromData 69857 3 [(2, 5), (37, 1), (59, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_37
  · exact prime_59

set_option maxRecDepth 10000 in
private theorem prime_5882353 : Nat.Prime 5882353 := by
  refine primeFromData 5882353 15 [(2, 4), (3, 1), (7, 2), (41, 1), (61, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_41
  · exact prime_61

set_option maxRecDepth 10000 in
private theorem prime_503 : Nat.Prime 503 := by
  refine primeFromData 503 5 [(2, 1), (251, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_251

set_option maxRecDepth 10000 in
private theorem prime_18253 : Nat.Prime 18253 := by
  refine primeFromData 18253 5 [(2, 2), (3, 3), (13, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_73013 : Nat.Prime 73013 := by
  refine primeFromData 73013 2 [(2, 2), (18253, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_18253

set_option maxRecDepth 10000 in
private theorem prime_16967199019 : Nat.Prime 16967199019 := by
  refine primeFromData 16967199019 7 [(2, 1), (3, 1), (7, 1), (11, 1), (503, 1), (73013, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_503
  · exact prime_73013

set_option maxRecDepth 10000 in
private theorem prime_12911 : Nat.Prime 12911 := by
  refine primeFromData 12911 23 [(2, 1), (5, 1), (1291, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1291

set_option maxRecDepth 10000 in
private theorem prime_23143 : Nat.Prime 23143 := by
  refine primeFromData 23143 5 [(2, 1), (3, 1), (7, 1), (19, 1), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_7174331 : Nat.Prime 7174331 := by
  refine primeFromData 7174331 2 [(2, 1), (5, 1), (31, 1), (23143, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_31
  · exact prime_23143

set_option maxRecDepth 10000 in
private theorem prime_5372411677379 : Nat.Prime 5372411677379 := by
  refine primeFromData 5372411677379 2 [(2, 1), (29, 1), (12911, 1), (7174331, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_12911
  · exact prime_7174331

set_option maxRecDepth 10000 in
private theorem prime_3271 : Nat.Prime 3271 := by
  refine primeFromData 3271 3 [(2, 1), (3, 1), (5, 1), (109, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_109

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
private theorem prime_73361 : Nat.Prime 73361 := by
  refine primeFromData 73361 11 [(2, 4), (5, 1), (7, 1), (131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_131

set_option maxRecDepth 10000 in
private theorem prime_433563511 : Nat.Prime 433563511 := by
  refine primeFromData 433563511 3 [(2, 1), (3, 1), (5, 1), (197, 1), (73361, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_197
  · exact prime_73361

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
private theorem prime_3923 : Nat.Prime 3923 := by
  refine primeFromData 3923 2 [(2, 1), (37, 1), (53, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_37
  · exact prime_53

set_option maxRecDepth 10000 in
private theorem prime_6247 : Nat.Prime 6247 := by
  refine primeFromData 6247 5 [(2, 1), (3, 2), (347, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_347

set_option maxRecDepth 10000 in
private theorem prime_716953199573861 : Nat.Prime 716953199573861 := by
  refine primeFromData 716953199573861 2 [(2, 2), (5, 1), (19, 1), (167, 1), (461, 1), (3923, 1), (6247, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_167
  · exact prime_461
  · exact prime_3923
  · exact prime_6247

set_option maxRecDepth 10000 in
private theorem prime_341269722997157837 : Nat.Prime 341269722997157837 := by
  refine primeFromData 341269722997157837 2 [(2, 2), (7, 1), (17, 1), (716953199573861, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_17
  · exact prime_716953199573861

set_option maxRecDepth 10000 in
private theorem prime_630666448098747682777 : Nat.Prime 630666448098747682777 := by
  refine primeFromData 630666448098747682777 15 [(2, 3), (3, 1), (7, 1), (11, 1), (341269722997157837, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_341269722997157837

set_option maxRecDepth 10000 in
private theorem prime_5366414889296006873260288530022423 : Nat.Prime 5366414889296006873260288530022423 := by
  refine primeFromData 5366414889296006873260288530022423 6 [(2, 1), (3, 1), (3271, 1), (433563511, 1), (630666448098747682777, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3271
  · exact prime_433563511
  · exact prime_630666448098747682777

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111111111011111111111111111111111111111111111111111111111111111111111111111 : Nat.Prime 11111111111111111111111111111111011111111111111111111111111111111111111111111111111111111111111111 := by
  refine primeFromData 11111111111111111111111111111111011111111111111111111111111111111111111111111111111111111111111111 3 [(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (73, 1), (101, 1), (137, 1), (353, 1), (449, 1), (641, 1), (1409, 1), (2423, 1), (28123, 1), (69857, 1), (5882353, 1), (16967199019, 1), (5372411677379, 1), (5366414889296006873260288530022423, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_17
  · exact prime_73
  · exact prime_101
  · exact prime_137
  · exact prime_353
  · exact prime_449
  · exact prime_641
  · exact prime_1409
  · exact prime_2423
  · exact prime_28123
  · exact prime_69857
  · exact prime_5882353
  · exact prime_16967199019
  · exact prime_5372411677379
  · exact prime_5366414889296006873260288530022423

set_option maxRecDepth 10000 in
private theorem prime_17041 : Nat.Prime 17041 := by
  refine primeFromData 17041 7 [(2, 4), (3, 1), (5, 1), (71, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_71

set_option maxRecDepth 10000 in
private theorem prime_1601 : Nat.Prime 1601 := by
  refine primeFromData 1601 3 [(2, 6), (5, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_11161 : Nat.Prime 11161 := by
  refine primeFromData 11161 7 [(2, 3), (3, 2), (5, 1), (31, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31

set_option maxRecDepth 10000 in
private theorem prime_2969 : Nat.Prime 2969 := by
  refine primeFromData 2969 3 [(2, 3), (7, 1), (53, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_53

set_option maxRecDepth 10000 in
private theorem prime_5939 : Nat.Prime 5939 := by
  refine primeFromData 5939 2 [(2, 1), (2969, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_2969

set_option maxRecDepth 10000 in
private theorem prime_6532901 : Nat.Prime 6532901 := by
  refine primeFromData 6532901 2 [(2, 2), (5, 2), (11, 1), (5939, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_5939

set_option maxRecDepth 10000 in
private theorem prime_145827416123 : Nat.Prime 145827416123 := by
  refine primeFromData 145827416123 2 [(2, 1), (11161, 1), (6532901, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11161
  · exact prime_6532901

set_option maxRecDepth 10000 in
private theorem prime_291654832247 : Nat.Prime 291654832247 := by
  refine primeFromData 291654832247 5 [(2, 1), (145827416123, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_145827416123

set_option maxRecDepth 10000 in
private theorem prime_3767 : Nat.Prime 3767 := by
  refine primeFromData 3767 5 [(2, 1), (7, 1), (269, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_269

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
private theorem prime_1987 : Nat.Prime 1987 := by
  refine primeFromData 1987 2 [(2, 1), (3, 1), (331, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_331

set_option maxRecDepth 10000 in
private theorem prime_353687 : Nat.Prime 353687 := by
  refine primeFromData 353687 5 [(2, 1), (89, 1), (1987, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_89
  · exact prime_1987

set_option maxRecDepth 10000 in
private theorem prime_86491 : Nat.Prime 86491 := by
  refine primeFromData 86491 2 [(2, 1), (3, 2), (5, 1), (31, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31

set_option maxRecDepth 10000 in
private theorem prime_4772155801453 : Nat.Prime 4772155801453 := by
  refine primeFromData 4772155801453 5 [(2, 2), (3, 1), (13, 1), (353687, 1), (86491, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_353687
  · exact prime_86491

set_option maxRecDepth 10000 in
private theorem prime_35953421808146903 : Nat.Prime 35953421808146903 := by
  refine primeFromData 35953421808146903 5 [(2, 1), (3767, 1), (4772155801453, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3767
  · exact prime_4772155801453

set_option maxRecDepth 10000 in
private theorem prime_134304549752506455809988217973129 : Nat.Prime 134304549752506455809988217973129 := by
  refine primeFromData 134304549752506455809988217973129 3 [(2, 3), (1601, 1), (291654832247, 1), (35953421808146903, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_1601
  · exact prime_291654832247
  · exact prime_35953421808146903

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
private theorem prime_881 : Nat.Prime 881 := by
  refine primeFromData 881 3 [(2, 4), (5, 1), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_15859 : Nat.Prime 15859 := by
  refine primeFromData 15859 2 [(2, 1), (3, 2), (881, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_881

set_option maxRecDepth 10000 in
private theorem prime_769 : Nat.Prime 769 := by
  refine primeFromData 769 11 [(2, 8), (3, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_4931 : Nat.Prime 4931 := by
  refine primeFromData 4931 6 [(2, 1), (5, 1), (17, 1), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_41203 : Nat.Prime 41203 := by
  refine primeFromData 41203 3 [(2, 1), (3, 3), (7, 1), (109, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_109

set_option maxRecDepth 10000 in
private theorem prime_25623239069189 : Nat.Prime 25623239069189 := by
  refine primeFromData 25623239069189 2 [(2, 2), (41, 1), (769, 1), (4931, 1), (41203, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_769
  · exact prime_4931
  · exact prime_41203

set_option maxRecDepth 10000 in
private theorem prime_809 : Nat.Prime 809 := by
  refine primeFromData 809 3 [(2, 3), (101, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_101

set_option maxRecDepth 10000 in
private theorem prime_2467 : Nat.Prime 2467 := by
  refine primeFromData 2467 2 [(2, 1), (3, 2), (137, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_137

set_option maxRecDepth 10000 in
private theorem prime_1519673 : Nat.Prime 1519673 := by
  refine primeFromData 1519673 3 [(2, 3), (7, 1), (11, 1), (2467, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_2467

set_option maxRecDepth 10000 in
private theorem prime_3257 : Nat.Prime 3257 := by
  refine primeFromData 3257 3 [(2, 3), (11, 1), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_19543 : Nat.Prime 19543 := by
  refine primeFromData 19543 3 [(2, 1), (3, 1), (3257, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3257

set_option maxRecDepth 10000 in
private theorem prime_314030525929 : Nat.Prime 314030525929 := by
  refine primeFromData 314030525929 11 [(2, 3), (3, 1), (7, 1), (101, 1), (947, 1), (19543, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_101
  · exact prime_947
  · exact prime_19543

set_option maxRecDepth 10000 in
private theorem prime_1789838983087668936787709 : Nat.Prime 1789838983087668936787709 := by
  refine primeFromData 1789838983087668936787709 2 [(2, 2), (19, 1), (61, 1), (809, 1), (1519673, 1), (314030525929, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_61
  · exact prime_809
  · exact prime_1519673
  · exact prime_314030525929

set_option maxRecDepth 10000 in
private theorem prime_13456009474853095066769996263 : Nat.Prime 13456009474853095066769996263 := by
  refine primeFromData 13456009474853095066769996263 10 [(2, 1), (3, 1), (7, 1), (179, 1), (1789838983087668936787709, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_179
  · exact prime_1789838983087668936787709

set_option maxRecDepth 10000 in
private theorem prime_124800944080952528779533411924478831991425316871913 : Nat.Prime 124800944080952528779533411924478831991425316871913 := by
  refine primeFromData 124800944080952528779533411924478831991425316871913 5 [(2, 3), (3, 2), (317, 1), (15859, 1), (25623239069189, 1), (13456009474853095066769996263, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_317
  · exact prime_15859
  · exact prime_25623239069189
  · exact prime_13456009474853095066769996263

set_option maxRecDepth 10000 in
private theorem prime_2049305134366248284551918548512977863810078643973765888671 : Nat.Prime 2049305134366248284551918548512977863810078643973765888671 := by
  refine primeFromData 2049305134366248284551918548512977863810078643973765888671 3 [(2, 1), (3, 3), (5, 1), (61, 1), (997, 1), (124800944080952528779533411924478831991425316871913, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_61
  · exact prime_997
  · exact prime_124800944080952528779533411924478831991425316871913

set_option maxRecDepth 10000 in
private theorem prime_111111111111111111111111111111111111111111111111111111111111111111111119111111111111111111111111111 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111119111111111111111111111111111 := by
  refine primeFromData 111111111111111111111111111111111111111111111111111111111111111111111119111111111111111111111111111 11 [(2, 1), (5, 1), (23, 1), (103, 1), (17041, 1), (134304549752506455809988217973129, 1), (2049305134366248284551918548512977863810078643973765888671, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_23
  · exact prime_103
  · exact prime_17041
  · exact prime_134304549752506455809988217973129
  · exact prime_2049305134366248284551918548512977863810078643973765888671

set_option maxRecDepth 10000 in
private theorem prime_49069 : Nat.Prime 49069 := by
  refine primeFromData 49069 2 [(2, 2), (3, 2), (29, 1), (47, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_47

set_option maxRecDepth 10000 in
private theorem prime_4817 : Nat.Prime 4817 := by
  refine primeFromData 4817 3 [(2, 4), (7, 1), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_102911 : Nat.Prime 102911 := by
  refine primeFromData 102911 7 [(2, 1), (5, 1), (41, 1), (251, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_41
  · exact prime_251

set_option maxRecDepth 10000 in
private theorem prime_6701 : Nat.Prime 6701 := by
  refine primeFromData 6701 2 [(2, 2), (5, 2), (67, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_67

set_option maxRecDepth 10000 in
private theorem prime_13066951 : Nat.Prime 13066951 := by
  refine primeFromData 13066951 3 [(2, 1), (3, 1), (5, 2), (13, 1), (6701, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_6701

set_option maxRecDepth 10000 in
private theorem prime_194327365015108111 : Nat.Prime 194327365015108111 := by
  refine primeFromData 194327365015108111 3 [(2, 1), (3, 1), (5, 1), (4817, 1), (102911, 1), (13066951, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_4817
  · exact prime_102911
  · exact prime_13066951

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
private theorem prime_1483377949 : Nat.Prime 1483377949 := by
  refine primeFromData 1483377949 10 [(2, 2), (3, 6), (13, 1), (109, 1), (359, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_109
  · exact prime_359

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
private theorem prime_22349 : Nat.Prime 22349 := by
  refine primeFromData 22349 2 [(2, 2), (37, 1), (151, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_37
  · exact prime_151

set_option maxRecDepth 10000 in
private theorem prime_62621899 : Nat.Prime 62621899 := by
  refine primeFromData 62621899 2 [(2, 1), (3, 1), (467, 1), (22349, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_467
  · exact prime_22349

set_option maxRecDepth 10000 in
private theorem prime_1377681779 : Nat.Prime 1377681779 := by
  refine primeFromData 1377681779 2 [(2, 1), (11, 1), (62621899, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_62621899

set_option maxRecDepth 10000 in
private theorem prime_60617998277 : Nat.Prime 60617998277 := by
  refine primeFromData 60617998277 2 [(2, 2), (11, 1), (1377681779, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_1377681779

set_option maxRecDepth 10000 in
private theorem prime_133602068202509 : Nat.Prime 133602068202509 := by
  refine primeFromData 133602068202509 2 [(2, 2), (19, 1), (29, 1), (60617998277, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_29
  · exact prime_60617998277

set_option maxRecDepth 10000 in
private theorem prime_257 : Nat.Prime 257 := by
  refine primeFromData 257 3 [(2, 8)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact prime_2

set_option maxRecDepth 10000 in
private theorem prime_76831 : Nat.Prime 76831 := by
  refine primeFromData 76831 29 [(2, 1), (3, 1), (5, 1), (13, 1), (197, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_197

set_option maxRecDepth 10000 in
private theorem prime_12753947 : Nat.Prime 12753947 := by
  refine primeFromData 12753947 2 [(2, 1), (83, 1), (76831, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_83
  · exact prime_76831

set_option maxRecDepth 10000 in
private theorem prime_1927325454853 : Nat.Prime 1927325454853 := by
  refine primeFromData 1927325454853 2 [(2, 2), (3, 1), (7, 2), (257, 1), (12753947, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_257
  · exact prime_12753947

set_option maxRecDepth 10000 in
private theorem prime_485686014622957 : Nat.Prime 485686014622957 := by
  refine primeFromData 485686014622957 2 [(2, 2), (3, 2), (7, 1), (1927325454853, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_1927325454853

set_option maxRecDepth 10000 in
private theorem prime_1942744058491829 : Nat.Prime 1942744058491829 := by
  refine primeFromData 1942744058491829 2 [(2, 2), (485686014622957, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_485686014622957

set_option maxRecDepth 10000 in
private theorem prime_50453063199032799131 : Nat.Prime 50453063199032799131 := by
  refine primeFromData 50453063199032799131 2 [(2, 1), (5, 1), (7, 2), (53, 1), (1942744058491829, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_53
  · exact prime_1942744058491829

set_option maxRecDepth 10000 in
private theorem prime_2843 : Nat.Prime 2843 := by
  refine primeFromData 2843 2 [(2, 1), (7, 2), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_29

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
private theorem prime_11564719 : Nat.Prime 11564719 := by
  refine primeFromData 11564719 3 [(2, 1), (3, 1), (11, 1), (137, 1), (1279, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_137
  · exact prime_1279

set_option maxRecDepth 10000 in
private theorem prime_527671 : Nat.Prime 527671 := by
  refine primeFromData 527671 6 [(2, 1), (3, 2), (5, 1), (11, 1), (13, 1), (41, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_13
  · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_300772471 : Nat.Prime 300772471 := by
  refine primeFromData 300772471 12 [(2, 1), (3, 1), (5, 1), (19, 1), (527671, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_527671

set_option maxRecDepth 10000 in
private theorem prime_1456340304583 : Nat.Prime 1456340304583 := by
  refine primeFromData 1456340304583 5 [(2, 1), (3, 2), (269, 1), (300772471, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_269
  · exact prime_300772471

set_option maxRecDepth 10000 in
private theorem prime_11300217855626012021793797 : Nat.Prime 11300217855626012021793797 := by
  refine primeFromData 11300217855626012021793797 2 [(2, 2), (59, 1), (2843, 1), (11564719, 1), (1456340304583, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_59
  · exact prime_2843
  · exact prime_11564719
  · exact prime_1456340304583

set_option maxRecDepth 10000 in
private theorem prime_6327430481279083023791093467298822240869140693462217088080799717382473 : Nat.Prime 6327430481279083023791093467298822240869140693462217088080799717382473 := by
  refine primeFromData 6327430481279083023791093467298822240869140693462217088080799717382473 5 [(2, 3), (7, 1), (1483377949, 1), (133602068202509, 1), (50453063199032799131, 1), (11300217855626012021793797, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_1483377949
  · exact prime_133602068202509
  · exact prime_50453063199032799131
  · exact prime_11300217855626012021793797

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111 := by
  refine primeFromData 1111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111 17 [(2, 1), (5, 1), (563, 1), (3271, 1), (49069, 1), (194327365015108111, 1), (6327430481279083023791093467298822240869140693462217088080799717382473, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_563
  · exact prime_3271
  · exact prime_49069
  · exact prime_194327365015108111
  · exact prime_6327430481279083023791093467298822240869140693462217088080799717382473

private theorem boundedWitness (n : ℕ) (hn : 93 < n) (hcap : n ≤ 100) :
    ∃ p : ℕ, IsCandidate n p ∧ p < 12 * 10 ^ (n - 2) := by
  interval_cases n
  · exact ⟨1111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111, ⟨prime_1111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111111, ⟨prime_11111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111161111111111111111111111111111111111111111111111111111111111111111111111111111111111111, ⟨prime_111111111161111111111111111111111111111111111111111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111, ⟨prime_1111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111111111111011111111111111111111111111111111111111111111111111111111111111111, ⟨prime_11111111111111111111111111111111011111111111111111111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111111111111111111111111111111111111111111111111111111111111119111111111111111111111111111, ⟨prime_111111111111111111111111111111111111111111111111111111111111111111111119111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111, ⟨prime_1111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩

theorem computed : OMA.R_oeis_a241100_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro n hn hcap
  obtain ⟨w, hw, hsmall⟩ := boundedWitness n hn hcap
  exact least_of_witness (by omega) hw hsmall

end A241100Finite

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R1_H2_R1.H3 := A241100Finite.computed
