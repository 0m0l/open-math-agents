import OMAStatements.S_oeis_a329254

-- Reduction oeis-a329254.R2 of OEIS A329254
-- Credit: @Cameron-Lyons (Codex)

/-!
# Simultaneous palindromes near powers of ten and an interval criterion

Chai Wah Wu's conjecture in https://oeis.org/A329254.

This file proves all bases within ten of a power of ten (lemma near)
and the infinite family 2·10^d−1 for d positive (lemma twice_pow).
The construction near powers of ten uses decimal words of length 3d.
At each of the 21 offsets and for d ≥ 4 put j = (10^(d−4)−1)/9.
The base, both base-n digits a,b of the pattern a,b,a and the three
d-digit decimal blocks are affine in j. The proof checks all coefficient
identities in ℕ. Each call to blocks in wide specifies the outside digits
and the two repeated digits. The small bases use direct witnesses.

Away from these families it suffices to find a one-sided approximation
using a decimal half-word. In [n²,n³), (K(n²−1)−1) mod n³ must hit the
top n² residues. This forces the outside digits to agree. In [n,n²)
one can instead hit zero modulo n+1. The short interval is unavailable
for bases ending in 9. Neither of the two remaining existence estimates
is claimed here.
-/

namespace OMA.R_oeis_a329254_R2
open Nat OMA.S_oeis_a329254

/-- Bases ending in 9. A two-digit palindrome would be a multiple of
n+1 and would end in zero in decimal. Look only at the long interval.
A half-word a::s and an optional central digit give the weighted sum K. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → 10 ∣ n+1 →
    (∀ d : ℕ, 10^d+10 < n ∨ n+10 < 10^d) →
    (∀ d : ℕ, n ≠ 2*10^(d+1)-1) →
    ∃ (a : ℕ) (s : List ℕ) (r v : ℕ), 0<a ∧ a<10 ∧ (∀ z ∈ s, z<10) ∧ r≤1 ∧ v<10^r ∧
      let K := ofDigits 10 (a::s) + 10^(s.length+1) *
        (v+10^r * ofDigits 10 (a::s).reverse)
      n^2 ≤ K ∧ K < n^3 ∧ n^3 ≤ (K*(n^2-1)-1) % (n^3) + n^2

/-- Other bases also allow a short multiple. The two alternatives
test an exact multiple of n+1 or a residue interval of length n². -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ¬ 10 ∣ n+1 →
    (∀ d : ℕ, 10^d+10 < n ∨ n+10 < 10^d) →
    ∃ (a : ℕ) (s : List ℕ) (r v : ℕ), 0<a ∧ a<10 ∧ (∀ z ∈ s, z<10) ∧ r≤1 ∧ v<10^r ∧
      let K := ofDigits 10 (a::s) + 10^(s.length+1) *
        (v+10^r * ofDigits 10 (a::s).reverse)
      (n ≤ K ∧ K < n^2 ∧ n+1 ∣ K) ∨
      (n^2 ≤ K ∧ K < n^3 ∧ n^3 ≤ (K*(n^2-1)-1) % (n^3) + n^2)

lemma triple {n a b k : ℕ} (hn : 2 ≤ n) (ha : 0 < a) (han : a < n) (hb : b < n)
    (hk : k = a*(n^2+1) + b*n) (hp : IsPalindromeIn 10 k) :
    ∃ k : ℕ, n ≤ k ∧ k < n^3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k := by
  have he : k = Nat.ofDigits n [a,b,a] := by
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, hk]
    ring
  have hd : Nat.digits n k = [a,b,a] := by
    rw [he]
    apply Nat.digits_ofDigits _ hn
    · simp [han,hb]
    · simp [ha.ne']
  refine ⟨k,?_,?_,hp,by unfold IsPalindromeIn; rw [hd]; rfl⟩
  · rw [hk]
    nlinarith [Nat.mul_le_mul_right (n^2+1) ha]
  · rw [hk]
    have h1 := Nat.mul_le_mul_right (n^2+1) (show a+1 ≤ n by omega)
    have h2 := Nat.mul_le_mul_right n (show b+1 ≤ n by omega)
    nlinarith

lemma rep (q l : ℕ) :
    3 * Nat.ofDigits 10 (List.replicate l (3*q)) + q = q*10^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ, ← mul_assoc, ← ih]
    ring

lemma rep_pal {q k l : ℕ} (hq : 1 ≤ q) (hq' : q ≤ 2)
    (hk : 3*k+q = q*10^l) : IsPalindromeIn 10 k := by
  have h : k = Nat.ofDigits 10 (List.replicate l (3*q)) := by
    have := rep q l
    omega
  unfold IsPalindromeIn
  rw [h, Nat.digits_ofDigits 10 (by norm_num) _]
  · simp
  · intro i hi
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hi
    omega
  · intro hl
    rw [List.getLast_replicate]
    omega

lemma above {q n t l : ℕ} (hq : 1 ≤ q) (hq' : q ≤ 2)
    (hn : n % 3 = 1) (ht : t % 3 = q) (hi : q < t)
    (hu : q*n + 2*t < 3*n) (he : t*(n+1)^2 = q*10^l) :
    ∃ k : ℕ, n ≤ k ∧ k < n^3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k := by
  let a := t/3
  let b := (q*n+2*t)/3
  have ha : t = 3*a+q := by dsimp [a]; omega
  have hqv : q = 1 ∨ q = 2 := by omega
  have hb : q*n+2*t = 3*b := by dsimp [b]; rcases hqv with rfl|rfl <;> omega
  apply triple (a:=a) (b:=b) (k:=a*(n^2+1)+b*n) (by omega) (by omega)
    (by omega) (by omega) rfl
  apply rep_pal (l:=l) hq hq'
  rw [← he]
  nlinarith only [congrArg (fun u : ℕ => u*(n^2+1)) ha,
    congrArg (fun u : ℕ => u*n) hb]

theorem twice_pow (d : ℕ) :
    ∃ k : ℕ, (2*10^(d+1)-1) ≤ k ∧ k < (2*10^(d+1)-1)^3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn (2*10^(d+1)-1) k := by
  have hm : (10:ℕ)^d % 3 = 1 := by
    induction d with
    | zero => decide
    | succ d ih => rw [pow_succ]; omega
  have hp : 1 ≤ (10:ℕ)^d := Nat.one_le_pow d 10 (by decide)
  rw [pow_succ]
  apply above (q:=2) (t:=5*10^d) (l:=3*(d+1)) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega),mul_comm 3 (d+1), pow_mul, pow_succ 10 d]
  ring

/-- One rational interval of width 1/n detects a three-digit palindrome.
The value q need not be supplied with any digit or size restrictions. -/
theorem band {n k q : ℕ} (hn : 2 ≤ n) (hl : n^2 ≤ k) (hk : k < n^3)
    (hp : IsPalindromeIn 10 k) (ha : k*n^2 ≤ k+q*n^3) (hb : k+q*n^3 < k*n^2+n^2) :
    ∃ k : ℕ, n ≤ k ∧ k < n^3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k := by
  have hq : q*n ≤ k := by
    by_contra! h
    have hv := Nat.mul_le_mul_right (n^2) (show k+1 ≤ q*n by omega)
    nlinarith only [hv,hb,Nat.zero_le k]
  let a := k-q*n
  have he : k = q*n+a := by dsimp [a]; omega
  have hv : k*n^2 = q*n^3+a*n^2 := by
    calc
      _ = (q*n+a)*n^2 := congrArg (· * n^2) he
      _ = _ := by ring
  have hlo : a*n^2 ≤ k := by omega
  have hhi : k < a*n^2+n^2 := by omega
  have hap : 0 < a := by
    by_contra! ha'
    rw [show a=0 by omega,zero_mul] at hhi
    omega
  have han : a < n := by
    by_contra! hx
    have := Nat.mul_le_mul_right (n^2) hx
    nlinarith only [this,hlo,hk]
  have hq' : a*n ≤ q := by
    by_contra! hx
    have hv' := Nat.mul_le_mul_right n (show q+1 ≤ a*n by omega)
    nlinarith only [he,hv',hlo,han]
  let b := q-a*n
  have he' : q = a*n+b := by dsimp [b]; omega
  have hr : k = a*(n^2+1)+b*n := by rw [he,he']; ring
  have hbn : b < n := by
    by_contra! hx
    have hv' := Nat.mul_le_mul_right n hx
    nlinarith only [hr,hhi,hv',hap]
  exact triple hn hap han hbn hr hp

lemma fill (x k : ℕ) :
    Nat.ofDigits 10 (List.replicate k x) =
      x * Nat.ofDigits 10 (List.replicate k 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, Nat.ofDigits_cons, Nat.ofDigits_cons, ih]
    ring

lemma unit_word (k : ℕ) :
    10^k = 9 * Nat.ofDigits 10 (List.replicate k 1) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ, ih]
    ring

lemma box (k j a b x c d : ℕ) (hj : 10^k = 9*j+1) :
    Nat.ofDigits 10 ([a,b] ++ (List.replicate k x ++ [c,d])) =
      a+10*b+100*(x*j+(9*j+1)*(c+10*d)) := by
  have hu : Nat.ofDigits 10 (List.replicate k 1) = j := by
    have := unit_word k
    omega
  rw [ofDigits_append, ofDigits_append, List.length_replicate, fill, hu, hj]
  simp only [List.length_cons, List.length_nil, ofDigits_cons, ofDigits_nil]
  ring

/-- A decimal palindrome built from three blocks of width k+4.
The first and last blocks are reversals and the middle block is symmetric. -/
lemma blocks (k j a b x c d e f y : ℕ) (hj : 10^k = 9*j+1)
    (hd : 0<a ∧ a<10 ∧ b<10 ∧ x<10 ∧ c<10 ∧ d<10 ∧ e<10 ∧ f<10 ∧ y<10) :
    IsPalindromeIn 10 (a+10*b+100*(x*j+(9*j+1)*(c+10*d)) +
      (90000*j+10000) * (e+10*f+100*(y*j+(9*j+1)*(f+10*e)) +
      (90000*j+10000) * (d+10*c+100*(x*j+(9*j+1)*(b+10*a))))) := by
  let R := [a,b] ++ (List.replicate k x ++ [c,d])
  let U := [e,f] ++ (List.replicate k y ++ [f,e])
  let w := R ++ (U ++ R.reverse)
  have r0 : R ≠ [] := by simp [R]
  have dd : ∀ z ∈ w, z < 10 := by
    intro z hz
    simp only [w, List.mem_append, List.mem_reverse, R, U, List.mem_replicate,
      List.mem_cons, List.not_mem_nil, or_false] at hz
    omega
  have lt : ∀ h : w ≠ [], w.getLast h ≠ 0 := by
    intro h
    have ne : R.reverse ≠ [] := by simpa using r0
    simp only [w, ← List.append_assoc] at *
    rw [List.getLast_append_of_ne_nil _ ne, List.getLast_reverse]
    exact hd.1.ne'
  have ub : U.reverse = U := by simp [U, List.reverse_append]
  have rb : R.reverse = [d,c] ++ (List.replicate k x ++ [b,a]) := by
    simp [R, List.reverse_append]
  have lp : (10:ℕ)^R.length = 90000*j+10000 := by
    have he : R.length = k+4 := by simp [R]
    rw [he,pow_add,hj]
    ring
  have lu : (10:ℕ)^U.length = 90000*j+10000 := by
    have he : U.length = k+4 := by simp [U]
    rw [he,pow_add,hj]
    ring
  have h : IsPalindromeIn 10 (Nat.ofDigits 10 w) := by
    unfold IsPalindromeIn
    rw [digits_ofDigits 10 (by decide) w dd lt]
    simp [w, List.reverse_append, ub]
  rw [show w = R ++ (U ++ R.reverse) from rfl, ofDigits_append (l1:=R), ofDigits_append (l1:=U),
    lp,lu,rb] at h
  unfold R U at h
  rw [box k j a b x c d hj, box k j e f y f e hj, box k j d c x b a hj] at h
  exact h

/- All 21 shifts around a decimal power, once the exponent is at least four.
Write j for the k-digit repunit. The base at offset c is 90000 j + 10000 + c. -/
set_option maxHeartbeats 6000000 in
lemma wide {n k j : ℕ} (hj : 10^k = 9*j+1)
    (hl : 90000*j+9990 ≤ n) (hu : n ≤ 90000*j+10010) :
    ∃ k : ℕ, n ≤ k ∧ k < n^3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hs : s ≤ 20 := by omega
  interval_cases s
  · refine triple (a:=55000*j+6126) (b:=20800*j+2461) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 6 1 1 1 4 0 0 8 hj (by decide))
    ring
  · refine triple (a:=20000*j+2224) (b:=52000*j+5794) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 2 2 2 2 0 5 7 7 hj (by decide))
    ring
  · refine triple (a:=11400*j+1269) (b:=61500*j+6858) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 1 2 6 6 7 6 5 6 hj (by decide))
    ring
  · refine triple (a:=47700*j+5307) (b:=45000*j+5045) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 5 3 0 0 0 0 7 9 hj (by decide))
    ring
  · refine triple (a:=31000*j+3447) (b:=36000*j+4016) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 3 4 4 4 3 2 6 6 hj (by decide))
    ring
  · refine triple (a:=42000*j+4669) (b:=30000*j+3346) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 4 6 6 6 4 6 6 6 hj (by decide))
    ring
  · refine triple (a:=86000*j+9559) (b:=47000*j+5236) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 9 5 5 5 1 8 7 7 hj (by decide))
    ring
  · refine triple (a:=18000*j+2001) (b:=30000*j+3336) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 2 0 0 0 0 1 3 3 hj (by decide))
    ring
  · refine triple (a:=86000*j+9557) (b:=64000*j+7113) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 9 5 5 5 3 8 8 8 hj (by decide))
    ring
  · refine triple (a:=9000*j+1001) (b:=18000*j+2001) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 1 0 0 0 0 9 9 9 hj (by decide))
    ring
  · refine triple (a:=9000*j+1001) (b:=0*j+0) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 1 0 0 0 1 0 0 0 hj (by decide))
    ring
  · refine triple (a:=9000*j+1001) (b:=90000*j+9999) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 1 0 0 0 2 2 0 0 hj (by decide))
    ring
  · refine triple (a:=9000*j+1005) (b:=45000*j+4988) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 1 0 0 0 5 9 0 0 hj (by decide))
    ring
  · refine triple (a:=45000*j+4997) (b:=30000*j+3345) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 5 0 0 0 0 3 3 3 hj (by decide))
    ring
  · refine triple (a:=66000*j+7329) (b:=24000*j+2686) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 7 3 3 3 5 1 3 3 hj (by decide))
    ring
  · refine triple (a:=45000*j+4995) (b:=18000*j+2027) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 5 0 0 0 0 1 9 9 hj (by decide))
    ring
  · refine triple (a:=28000*j+3109) (b:=42000*j+4680) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 3 1 1 1 3 2 0 0 hj (by decide))
    ring
  · refine triple (a:=34200*j+3799) (b:=18000*j+2019) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 3 8 0 0 4 5 2 0 hj (by decide))
    ring
  · refine triple (a:=14400*j+1605) (b:=72000*j+7967) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 1 6 0 0 8 3 6 0 hj (by decide))
    ring
  · refine triple (a:=82000*j+9102) (b:=82000*j+9195) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 9 1 1 1 9 3 1 1 hj (by decide))
    ring
  · refine triple (a:=9000*j+1001) (b:=1800*j+190) (by omega) (by omega) (by omega) (by omega)
      ?_ (blocks k j 1 0 0 0 3 0 2 0 hj (by decide))
    ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma short1 {n : ℕ} (hl : 2 ≤ n) (hu : n ≤ 20) :
    ∃ k : ℕ, n ≤ k ∧ k < n^3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k := by
  interval_cases n
  · exact ⟨3, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨4, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨5, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨6, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨7, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨8, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨9, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨191, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨11, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨232, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨181, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨222, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨323, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨828, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨353, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨252, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨171, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨666, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨252, by unfold IsPalindromeIn; decide +kernel⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma short2 {n : ℕ} (hl : 90 ≤ n) (hu : n ≤ 110) :
    ∃ k : ℕ, n ≤ k ∧ k < n^3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k := by
  interval_cases n
  · exact ⟨1001, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨828, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨5115, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨282, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨5225, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨2112, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨5335, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨686, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨99, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨109901, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨101, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨11111, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨515, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨8008, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨525, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨212, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨535, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨32423, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨545, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨20602, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨111, by unfold IsPalindromeIn; decide +kernel⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma short3 {n : ℕ} (hl : 990 ≤ n) (hu : n ≤ 1010) :
    ∃ k : ℕ, n ≤ k ∧ k < n^3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k := by
  interval_cases n
  · exact ⟨10901, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨88288, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨23832, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨68586, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨514415, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨21912, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨38883, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨66866, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨999, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨1098901, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨1001, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨1111111, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨1998991, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨82328, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨59295, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨49294, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨97679, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨48384, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨91819, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨1836381, by unfold IsPalindromeIn; decide +kernel⟩
  · exact ⟨9601069, by unfold IsPalindromeIn; decide +kernel⟩

/-- Near any power of ten the conclusion is unconditional. -/
lemma near {n d : ℕ} (hn : 2 ≤ n) (hl : 10^d ≤ n+10) (hu : n ≤ 10^d+10) :
    ∃ k : ℕ, n ≤ k ∧ k < n^3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k := by
  by_cases hd : d < 4
  · interval_cases d
    · apply short1 hn; norm_num at hu; omega
    · apply short1 hn; norm_num at hu; omega
    · norm_num at hl hu
      exact short2 (by omega) hu
    · norm_num at hl hu
      exact short3 (by omega) hu
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 4 ≤ d by omega)
  have t := unit_word k
  rw [hk,pow_add,t] at hl hu
  exact wide t (by omega) (by omega)

/-- The decimal word is given by just one side and an optional middle digit. -/
lemma reflect10 {a r v : ℕ} {s : List ℕ}
    (ha : 0<a) (had : a<10) (hd : ∀ z ∈ s, z<10) (hr : r≤1) (hv : v<10^r) :
    IsPalindromeIn 10 (Nat.ofDigits 10 (a::s) + 10^(s.length+1) *
        (v+10^r * Nat.ofDigits 10 (a::s).reverse)) := by
  let mid := List.replicate r v
  have hmid : Nat.ofDigits 10 mid = v := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with hr|hr
    · subst r; simp at hv; simp [mid,hv]
    · subst r; simp [mid, Nat.ofDigits_cons]
  have hlen : mid.length = r := List.length_replicate
  have hv' : v < 10 := by
    interval_cases r <;> norm_num at hv <;> omega
  let w := (a::s) ++ (mid ++ (a::s).reverse)
  have dw : ∀ z ∈ w, z < 10 := by
    intro z hz
    simp only [w, mid, List.mem_append, List.mem_reverse, List.mem_replicate,
      List.mem_cons] at hz
    by_cases e:z=a
    · exact e.symm ▸ had
    by_cases h:z=v
    · exact h.symm ▸ hv'
    exact hd z (by tauto)
  have lw : ∀ h : w ≠ [], w.getLast h ≠ 0 := by
    intro h
    have ne : (a::s).reverse ≠ [] := by simp
    simp only [w, ← List.append_assoc] at *
    rw [List.getLast_append_of_ne_nil _ ne, List.getLast_reverse]
    exact ha.ne'
  have E : Nat.ofDigits 10 w = Nat.ofDigits 10 (a::s) + 10^(s.length+1) *
        (v+10^r * Nat.ofDigits 10 (a::s).reverse) := by
    unfold w
    rw [Nat.ofDigits_append, Nat.ofDigits_append (l1:=mid), hmid, hlen, List.length_cons]
  unfold IsPalindromeIn
  rw [← E,Nat.digits_ofDigits 10 (by decide) w dw lw]
  simp [w,mid,List.reverse_append]

/-- Multiples of n+1 in the two-digit interval. -/
lemma double_pal {n k : ℕ} (hn : 2 ≤ n) (hl : n ≤ k) (hu : k<n^2)
    (hdiv : n+1 ∣ k) (hp : IsPalindromeIn 10 k) :
    ∃ k : ℕ, n ≤ k ∧ k < n^3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k := by
  obtain ⟨a,rfl⟩ := hdiv
  have ha : a ≠ 0 := by intro h; rw [h,mul_zero] at hl; omega
  have han : a < n := by
    by_contra! h
    have h' := Nat.mul_le_mul_left (n+1) h
    nlinarith
  have val : (n+1)*a = Nat.ofDigits n [a,a] := by
    simp only [Nat.ofDigits_cons,Nat.ofDigits_nil]
    ring
  have eq : Nat.digits n ((n+1)*a) = [a,a] := by
    rw [val]
    apply Nat.digits_ofDigits _ hn
    · simp [han]
    · simp [ha]
  refine ⟨_,hl,lt_trans hu ?_,hp,by unfold IsPalindromeIn; rw [eq]; rfl⟩
  nlinarith [Nat.mul_le_mul_left (n^2) hn]

/-- A single residue window detects the three-digit case. -/
lemma window {n k : ℕ} (hn : 2≤n) (hl : n^2≤k) (hu : k<n^3)
    (hp : IsPalindromeIn 10 k) (hw : n^3 ≤ (k*(n^2-1)-1) % (n^3) + n^2) :
    ∃ k : ℕ, n ≤ k ∧ k < n^3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k := by
  let x := k*(n^2-1)-1
  have hx : x+1+k = k*n^2 := by
    have h1 : 1 ≤ n^2 := by nlinarith
    have h2 : 1 ≤ k*(n^2-1) := by
      apply Nat.one_le_iff_ne_zero.mpr
      have h3 : 4 ≤ n^2 := by nlinarith
      exact Nat.mul_ne_zero (by omega) (by omega)
    dsimp [x]
    rw [Nat.sub_add_cancel h2, Nat.mul_sub, mul_one, Nat.sub_add_cancel]
    simpa using Nat.mul_le_mul_left k h1
  have hd := Nat.mod_add_div x (n^3)
  have hm : x % (n^3) < n^3 := Nat.mod_lt _ (by positivity)
  change n^3 ≤ x % (n^3) + n^2 at hw
  apply band (q:=x/(n^3)+1) hn hl hu hp
  · rw [add_mul, one_mul, mul_comm (x / n^3)]
    omega
  · rw [add_mul, one_mul, mul_comm (x / n^3)]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329254.main := by
  intro h₁ h₂ n hn
  by_cases far : ∀ d : ℕ, 10^d+10 < n ∨ n+10 < 10^d
  · by_cases h : 10 ∣ n+1
    · by_cases e : ∀ d : ℕ, n ≠ 2*10^(d+1)-1
      · obtain ⟨a,s,r,v,ha,had,hs,hr,hv,hk⟩ := h₁ n hn h far e
        obtain ⟨hl,hu,hw⟩ := hk
        exact window hn hl hu (reflect10 ha had hs hr hv) hw
      · push Not at e
        obtain ⟨d,rfl⟩ := e
        exact twice_pow d
    · obtain ⟨a,s,r,v,ha,had,hs,hr,hv,hk⟩ := h₂ n hn h far
      rcases hk with ⟨hl,hu,hm⟩|⟨hl,hu,hw⟩
      · exact double_pal hn hl hu hm (reflect10 ha had hs hr hv)
      · exact window hn hl hu (reflect10 ha had hs hr hv) hw
  · push Not at far
    obtain ⟨d,hu,hl⟩ := far
    exact near hn hl hu

end OMA.R_oeis_a329254_R2
