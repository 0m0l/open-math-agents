import OMAReductions.R_arxiv_2511_19744_R1

/-!
# Two disjoint certificates for Toda primes of multiples of 55

For each of the two lists below, begin with 55. At a prime p in the list,
p - 1 divides four times the running product, and p is coprime to that
product. For a multiple n of 55, the first list entry that fails to divide n
is therefore a Toda prime of n. The two lists are disjoint.

Their final products A and B both exceed 10^180. The two witnesses certify
all positive multiples of 55 up to that bound, and also all larger multiples
divisible by neither A nor B. The remaining hypotheses concern only the
multiples of A and the multiples of B.

Credit: @famininoo
-/

namespace OMA.R_arxiv_2511_19744_R1_H1_R2

open OMA.S_arxiv_2511_19744

private lemma first_missing {n d : ℕ} (xs : List ℕ) (hd : d ∣ n)
    (primes : ∀ p ∈ xs, Nat.Prime p)
    (valid : (((xs.scanl (· * ·) d).zip xs).all fun (a, p) =>
      decide (Odd p ∧ a.Coprime p ∧ (p - 1) ∣ 4 * a)) = true)
    (missing : ¬ d * xs.prod ∣ n) :
    ∃ p ∈ xs, IsTodaPrime n p := by
  induction xs generalizing d with
  | nil => exact (missing (by simpa using hd)).elim
  | cons p ps ih =>
    simp only [List.scanl_cons, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨odd, coprime, divides⟩, tail⟩ := valid
    have prime := primes p (by simp)
    by_cases hp : p ∣ n
    · have hd' : d * p ∣ n := coprime.mul_dvd_of_dvd_of_dvd hd hp
      obtain ⟨q, hq, toda⟩ := ih hd' (fun q hq => primes q (List.mem_cons_of_mem p hq))
        tail (by simpa [Nat.mul_assoc] using missing)
      exact ⟨q, List.mem_cons_of_mem p hq, toda⟩
    · exact ⟨p, by simp, OMA.R_arxiv_2511_19744_R1.isTodaPrime_of prime odd
        (divides.trans (Nat.mul_dvd_mul_left 4 hd)) hp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma certificate {n : ℕ} (hn : 55 ∣ n) :
    12464256429376445516116368541773655215163858895811109291292172472484716205909702347017803484690330462719175896283407850160689060140822464760046180854778314559914946820058240874998205 ∣ n ∨
    460829865830759097083225149738889141054512105053518936167095433130898126046827356188843033152404983062079453336551728362663070087884446348390692632058621382399840132502439568568931934445 ∣ n ∨
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q := by
  let left : List ℕ :=
    [3, 7, 13, 29, 31, 43, 53, 59, 61, 67, 71, 79, 107, 131, 157, 173, 211, 263, 269, 311, 317,
     331, 347, 349, 367, 373, 421, 431, 463, 547, 643, 661, 683, 709, 733, 743, 787, 827, 853,
     859, 863, 911, 947, 1039, 1061, 1093, 1181, 1277, 1291, 1303, 1367, 1487, 1493, 1499, 1571,
     1579, 1613, 1709, 1741, 1823, 1831, 1847, 1861, 1867, 1877, 1987, 2003, 2011]
  let right : List ℕ :=
    [23, 47, 461, 941, 1013, 2027, 2069, 2531, 4139, 5171, 9221, 10343, 18443, 20261, 36887,
     41381, 82763, 82781, 86573, 89189, 103421, 103511, 106031, 111431, 165527, 216431, 222863,
     232853, 233267, 237821, 381077, 405221, 442271, 455093, 455291, 476111, 512579, 810443,
     811493, 910583]
  have leftProduct : 55 * left.prod = 12464256429376445516116368541773655215163858895811109291292172472484716205909702347017803484690330462719175896283407850160689060140822464760046180854778314559914946820058240874998205 := by decide +kernel
  have rightProduct : 55 * right.prod = 460829865830759097083225149738889141054512105053518936167095433130898126046827356188843033152404983062079453336551728362663070087884446348390692632058621382399840132502439568568931934445 := by decide +kernel
  rw [← leftProduct, ← rightProduct]
  by_cases hl : 55 * left.prod ∣ n
  · exact Or.inl hl
  by_cases hr : 55 * right.prod ∣ n
  · exact Or.inr (Or.inl hr)
  have leftPrime : ∀ p ∈ left, Nat.Prime p := by
    norm_num [left, List.forall_mem_cons]
  have rightPrime : ∀ p ∈ right, Nat.Prime p := by
    norm_num [right, List.forall_mem_cons]
  obtain ⟨p, hp, hpn⟩ := first_missing left hn leftPrime (by decide +kernel) hl
  obtain ⟨q, hq, hqn⟩ := first_missing right hn rightPrime (by decide +kernel) hr
  have separate : (left.all fun a => !right.contains a) = true := by decide +kernel
  have notMem : p ∉ right := by simpa using List.all_eq_true.mp separate p hp
  exact Or.inr (Or.inr ⟨p, q, fun e => notMem (e ▸ hq), hpn, hqn⟩)

/-- Uniform finite consequence of the certificate. -/
lemma two_toda_primes_up_to {n : ℕ} (hn : 0 < n) (h55 : 55 ∣ n) (bound : n ≤ 10 ^ 180) :
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q := by
  rcases certificate h55 with h | h | h
  · exact ((by decide : ¬ 12464256429376445516116368541773655215163858895811109291292172472484716205909702347017803484690330462719175896283407850160689060140822464760046180854778314559914946820058240874998205 ≤ 10 ^ 180)
      ((Nat.le_of_dvd hn h).trans bound)).elim
  · exact ((by decide : ¬ 460829865830759097083225149738889141054512105053518936167095433130898126046827356188843033152404983062079453336551728362663070087884446348390692632058621382399840132502439568568931934445 ≤ 10 ^ 180)
      ((Nat.le_of_dvd hn h).trans bound)).elim
  · exact h

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 12464256429376445516116368541773655215163858895811109291292172472484716205909702347017803484690330462719175896283407850160689060140822464760046180854778314559914946820058240874998205 ∣ n →
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 460829865830759097083225149738889141054512105053518936167095433130898126046827356188843033152404983062079453336551728362663070087884446348390692632058621382399840132502439568568931934445 ∣ n →
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1.H1 := by
  intro h₁ h₂ n pos h55
  rcases certificate h55 with h | h | h
  · exact h₁ n pos h
  · exact h₂ n pos h
  · exact h

end OMA.R_arxiv_2511_19744_R1_H1_R2
