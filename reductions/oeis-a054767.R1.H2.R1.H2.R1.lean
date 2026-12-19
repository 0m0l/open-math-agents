import OMAReductions.R_oeis_a054767_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
Bell period prime-factor tests at 181, reduced to primality of two explicit integers.
Credit @parton69 (Codex, gpt-6), @brentglasgow for the parent reduction, Montgomery,
Nahm and Wagstaff for the finite criterion, and FactorDB for the factor list.
All eight polynomial quotient residues and the six smaller prime factors are
verified in Lean. The two large primality claims are separate arithmetic obligations.
-/

namespace EllipticPrimeCertificate

private theorem primeDvdMem {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hpr : ∀ r ∈ fs, r.Prime) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil =>
    simp only [List.prod_nil, Nat.dvd_one] at hd
    exact (hq.ne_one hd).elim
  | cons r rs ih =>
    simp only [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hr := hpr r (by simp)
      have he := (Nat.prime_dvd_prime_iff_eq hq hr).mp h
      simp [he]
    · exact List.mem_cons_of_mem _ (ih (fun u hu => hpr u (List.mem_cons_of_mem _ hu)) h)

private def modPower (n a : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1
  | t+1,k =>
    let c := modPower n a t (k/2)
    if k%2=0 then c*c%n else c*c*a%n

private theorem modPowerSound (n a t k : ℕ) (h : k < 2^t) :
    (modPower n a t k : ZMod n) = (a : ZMod n)^k := by
  induction t generalizing k with
  | zero =>
    have hz : k=0 := by simpa using h
    simp [modPower,hz]
  | succ t ih =>
    rw [pow_succ] at h
    have hhalf : k/2 < 2^t := by omega
    have hc := ih (k/2) hhalf
    rw [modPower]
    split
    · rename_i even
      rw [ZMod.natCast_mod,Nat.cast_mul,hc,← pow_add]
      congr 1
      omega
    · rename_i odd
      rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,hc,← pow_add,← pow_succ]
      congr 1
      omega

private theorem lucasFromFactors {n a : ℕ} (fs : List ℕ) (hn : 1 < n) (hf : fs.prod=n-1)
    (hpr : ∀ r ∈ fs, r.Prime)
    (hPow : modPower n a (n.log2+1) (n-1) = 1)
    (hRem : ∀ r ∈ fs, modPower n a (n.log2+1) ((n-1)/r) % n ≠ 1 % n) : n.Prime := by
  have hLt : n-1 < 2^(n.log2+1) := by
    rw [Nat.log2_eq_log_two]
    exact lt_trans (by omega : n-1 < n) (Nat.lt_pow_succ_log_self Nat.one_lt_two n)
  apply lucas_primality n (a:ZMod n)
  · rw [← modPowerSound n a _ _ hLt,hPow,Nat.cast_one]
  · intro q hq hqd heq
    rw [← hf] at hqd
    have hm := primeDvdMem hq fs hpr hqd
    have hh : (n-1)/q < 2^(n.log2+1) := (Nat.div_le_self _ _).trans_lt hLt
    rw [← modPowerSound n a _ _ hh] at heq
    apply hRem q hm
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_one] using heq


private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_181 : Nat.Prime 181 := by norm_num

set_option maxRecDepth 10000 in
private theorem prime_1087 : Nat.Prime 1087 := by
  apply lucasFromFactors (a:=3) [2, 3, 181] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_181
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_2897 : Nat.Prime 2897 := by
  apply lucasFromFactors (a:=3) [2, 2, 2, 2, 181] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_181
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_233 : Nat.Prime 233 := by norm_num

set_option maxRecDepth 10000 in
private theorem prime_8389 : Nat.Prime 8389 := by
  apply lucasFromFactors (a:=6) [2, 2, 3, 3, 233] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_233
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_906013 : Nat.Prime 906013 := by
  apply lucasFromFactors (a:=5) [2, 2, 3, 3, 3, 8389] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_8389
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_3607743767 : Nat.Prime 3607743767 := by
  apply lucasFromFactors (a:=5) [2, 11, 181, 906013] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_181
    · exact prime_906013
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_113 : Nat.Prime 113 := by norm_num

private theorem prime_29 : Nat.Prime 29 := by norm_num

private theorem prime_59 : Nat.Prime 59 := by norm_num

set_option maxRecDepth 10000 in
private theorem prime_10267 : Nat.Prime 10267 := by
  apply lucasFromFactors (a:=2) [2, 3, 29, 59] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_59
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_6961027 : Nat.Prime 6961027 := by
  apply lucasFromFactors (a:=5) [2, 3, 113, 10267] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_113
    · exact prime_10267
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_7559675323 : Nat.Prime 7559675323 := by
  apply lucasFromFactors (a:=7) [2, 3, 181, 6961027] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_181
    · exact prime_6961027
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_223 : Nat.Prime 223 := by norm_num

private theorem prime_37 : Nat.Prime 37 := by norm_num

private theorem prime_41 : Nat.Prime 41 := by norm_num

set_option maxRecDepth 10000 in
private theorem prime_9103 : Nat.Prime 9103 := by
  apply lucasFromFactors (a:=6) [2, 3, 37, 41] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_41
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

set_option maxRecDepth 10000 in
private theorem prime_18131 : Nat.Prime 18131 := by
  apply lucasFromFactors (a:=7) [2, 5, 7, 7, 37] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_37
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_119911888745263 : Nat.Prime 119911888745263 := by
  apply lucasFromFactors (a:=3) [2, 3, 3, 181, 223, 9103, 18131] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_181
    · exact prime_223
    · exact prime_9103
    · exact prime_18131
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_13 : Nat.Prime 13 := by norm_num

private theorem prime_19 : Nat.Prime 19 := by norm_num

private theorem prime_83 : Nat.Prime 83 := by norm_num

set_option maxRecDepth 10000 in
private theorem prime_56773 : Nat.Prime 56773 := by
  apply lucasFromFactors (a:=2) [2, 2, 3, 3, 19, 83] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_19
    · exact prime_83
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prime_17 : Nat.Prime 17 := by norm_num

set_option maxRecDepth 10000 in
private theorem prime_1973 : Nat.Prime 1973 := by
  apply lucasFromFactors (a:=2) [2, 2, 17, 29] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_29
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_3957839 : Nat.Prime 3957839 := by
  apply lucasFromFactors (a:=7) [2, 17, 59, 1973] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_59
    · exact prime_1973
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_1057430640032183 : Nat.Prime 1057430640032183 := by
  apply lucasFromFactors (a:=5) [2, 13, 181, 56773, 3957839] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_181
    · exact prime_56773
    · exact prime_3957839
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end EllipticPrimeCertificate

namespace PackedBellPolynomial

open Polynomial Finset

private noncomputable def fromList {R : Type*} [Semiring R] : List ℕ → R[X]
  | [] => 0
  | a::as => C (a:R) + fromList as * X

private theorem coeffFromList {R : Type*} [Semiring R] (l : List ℕ) (i : ℕ) :
    (fromList l : R[X]).coeff i = (l[i]?.getD 0 : ℕ) := by
  induction l generalizing i with
  | nil => simp [fromList]
  | cons a as ih =>
    cases i with
    | zero => simp [fromList]
    | succ i => simp [fromList,coeff_mul_X,ih]

private theorem degreeFromList {R : Type*} [Semiring R] (l : List ℕ) :
    (fromList l : R[X]).natDegree ≤ l.length-1 := by
  induction l with
  | nil => simp [fromList]
  | cons a as ih =>
    cases as with
    | nil => simp [fromList]
    | cons b bs =>
      apply (Polynomial.natDegree_add_le _ _).trans
      rw [Polynomial.natDegree_C]
      apply max_le (Nat.zero_le _)
      have h := (Polynomial.natDegree_mul_le (p:= (fromList (b::bs) : R[X])) (q:=X)).trans
        (add_le_add ih Polynomial.natDegree_X_le)
      simpa using h

private theorem evalFromList (B : ℕ) (l : List ℕ) :
    (fromList l : ℕ[X]).eval B = Nat.ofDigits B l := by
  induction l with
  | nil => simp [fromList,Nat.ofDigits]
  | cons a as ih => simp [fromList,Nat.ofDigits,ih,Nat.mul_comm]

-- Fixed-width little-endian digit decoding, including trailing zeroes.
private def unpack (B : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,n => n%B :: unpack B k (n/B)

private theorem lengthUnpack (B k n : ℕ) : (unpack B k n).length=k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [unpack,ih]

private theorem unpackPack {B : ℕ} (hB : 1 < B) (l : List ℕ) (hl : ∀ i ∈ l, i < B) :
    unpack B l.length (Nat.ofDigits B l) = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha := hl a (by simp)
    have hs := ih (fun i hi => hl i (by simp [hi]))
    simp only [List.length_cons,Nat.ofDigits,unpack]
    change (a+B*Nat.ofDigits B as)%B :: unpack B as.length ((a+B*Nat.ofDigits B as)/B) = a :: as
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt ha,zero_add,hs]

private theorem fromListCoeffs (f : ℕ[X]) (M : ℕ) (h : f.natDegree < M) :
    (fromList (List.ofFn (fun i : Fin M => f.coeff i.val)) : ℕ[X]) = f := by
  ext i
  rw [coeffFromList]
  by_cases hi : i < M
  · simp [hi]
  · simpa [List.getElem?_ofFn,hi] using (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i)).symm

private def radix (p : ℕ) : ℕ := 6*p^3+1

private theorem productCoeffBound {p : ℕ} (hp : 1 < p) (l r : List ℕ)
    (hl : l.length=p) (hr : r.length=p) (hlB : ∀ a ∈ l, a < p) (hrB : ∀ a ∈ r, a < p)
    {i : ℕ} (hi : i < 2*p-1) :
    ((fromList l : ℕ[X])*fromList r).coeff i ≤ 2*p^3 := by
  have digit (xs : List ℕ) (hs : ∀ a ∈ xs, a < p) (j : ℕ) : xs[j]?.getD 0 ≤ p := by
    cases hj : xs[j]? with
    | none => simp
    | some a => simpa [hj] using Nat.le_of_lt (hs a (List.mem_of_getElem? hj))
  rw [Polynomial.coeff_mul]
  have bound : ∀ ab ∈ Finset.HasAntidiagonal.antidiagonal i,
      (fromList l : ℕ[X]).coeff ab.1 * (fromList r : ℕ[X]).coeff ab.2 ≤ p*p := by
    intro ab hab
    rw [coeffFromList,coeffFromList]
    exact Nat.mul_le_mul (digit l hlB _) (digit r hrB _)
  refine le_trans (Finset.sum_le_sum bound) ?_
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.Nat.card_antidiagonal]
  have hle : i + 1 ≤ 2*p := by omega
  have hh := Nat.mul_le_mul_right (p*p) hle
  simpa only [show 2*p*(p*p) = 2*p^3 by ring] using hh

private def packedProduct (p : ℕ) (l r : List ℕ) : List ℕ :=
  let B := radix p
  unpack B (2*p-1) (Nat.ofDigits B l * Nat.ofDigits B r)

private theorem packedProductSound {p : ℕ} (hp : 1 < p) (l r : List ℕ)
    (hl : l.length=p) (hr : r.length=p) (hlB : ∀ a ∈ l, a < p) (hrB : ∀ a ∈ r, a < p) :
    (fromList (packedProduct p l r) : ℕ[X]) = fromList l * fromList r ∧
      Nat.ofDigits (radix p) (packedProduct p l r) = Nat.ofDigits (radix p) l * Nat.ofDigits (radix p) r ∧
      (∀ a ∈ packedProduct p l r, a ≤ 2*p^3) := by
  let f := (fromList l : ℕ[X])*fromList r
  have hdegree : f.natDegree < 2*p-1 := by
    have h := (Polynomial.natDegree_mul_le (p:=(fromList l : ℕ[X])) (q:=fromList r)).trans
      (add_le_add (degreeFromList l) (degreeFromList r))
    rw [hl,hr] at h
    dsimp [f]
    omega
  let cs := List.ofFn (fun i : Fin (2*p-1) => f.coeff i.val)
  have hcs : cs.length=2*p-1 := by simp [cs]
  have hle : ∀ a ∈ cs, a ≤ 2*p^3 := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact productCoeffBound hp l r hl hr hlB hrB i.isLt
  have hbound : ∀ a ∈ cs, a < radix p := by
    intro a ha
    have := hle a ha
    unfold radix
    omega
  have hfrom : (fromList cs : ℕ[X])=f := fromListCoeffs f _ hdegree
  have heval : Nat.ofDigits (radix p) cs = Nat.ofDigits (radix p) l * Nat.ofDigits (radix p) r := by
    rw [← evalFromList, hfrom]
    simp [f,evalFromList]
  have hB : 1 < radix p := by
    unfold radix
    have hpos : 0 < 2*p^3 := by positivity
    omega
  have he : packedProduct p l r = cs := by
    rw [packedProduct,← heval,← hcs,unpackPack hB cs hbound]
  rw [he]
  exact ⟨hfrom,heval,hle⟩

private theorem fromListAppend {R : Type*} [CommSemiring R] (l r : List ℕ) :
    (fromList (l++r) : R[X]) = fromList l + fromList r * X^l.length := by
  induction l with
  | nil => simp [fromList]
  | cons a as ih =>
    simp only [List.cons_append,fromList,ih,List.length_cons,pow_succ]
    ring

private theorem fromListZip {R : Type*} [CommSemiring R] (l r : List ℕ) (h : l.length=r.length) :
    (fromList (List.zipWith (·+·) l r) : R[X]) = fromList l + fromList r := by
  induction l generalizing r with
  | nil =>
    have : r=[] := List.length_eq_zero_iff.mp h.symm
    simp [this,fromList]
  | cons a as ih =>
    cases r with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.zipWith,fromList,Nat.cast_add,Polynomial.C_add,ih bs h]
      ring

private theorem fromListMap (p : ℕ) (l : List ℕ) :
    (fromList l : ℕ[X]).map (Nat.castRingHom (ZMod p)) = fromList l := by
  induction l with
  | nil => simp [fromList]
  | cons a as ih => simp [fromList,ih]

private theorem fromListMod (p : ℕ) (l : List ℕ) :
    (fromList (l.map (·%p)) : (ZMod p)[X]) = fromList l := by
  induction l with
  | nil => simp [fromList]
  | cons a as ih => simp [fromList,ih,ZMod.natCast_mod]

private def trim (p : ℕ) (l : List ℕ) : List ℕ :=
  let hi := l.drop p
  let lo := l.take p
  (List.zipWith (·+·) lo (List.zipWith (·+·) (hi++[0]) (0::hi))).map (·%p)

private theorem lengthTrim {p : ℕ} (hp : 1 < p) {l : List ℕ} (hl : l.length=2*p-1) :
    (trim p l).length=p := by
  have hs : p ≤ 2*p-1 := by omega
  simp [trim,hl,Nat.min_eq_left hs]
  omega

private theorem radixTrim {p : ℕ} (hp : 0 < p) (l : List ℕ) :
    ∀ a ∈ trim p l, a < p := by
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact Nat.mod_lt _ hp

private noncomputable abbrev modulus (p : ℕ) : (ZMod p)[X] := X^p-X-1

private noncomputable abbrev quotientIdeal (p : ℕ) : Ideal ((ZMod p)[X]) := Ideal.span ({modulus p} : Set ((ZMod p)[X]))

private abbrev QRing (p : ℕ) := (ZMod p)[X] ⧸ quotientIdeal p

private noncomputable abbrev into (p : ℕ) : ((ZMod p)[X]) →+* QRing p := Ideal.Quotient.mk _

private noncomputable abbrev root (p : ℕ) : QRing p := into p X

private theorem rootRel (p : ℕ) : root p ^ p = root p + 1 := by
  have hz : into p (modulus p)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [map_sub,map_sub,map_pow,map_one,sub_eq_zero,sub_eq_iff_eq_add] at hz
  simpa [add_comm] using hz

private theorem trimSound {p : ℕ} (hp : 1 < p) {l : List ℕ} (hl : l.length=2*p-1) :
    into p (fromList (trim p l)) = into p (fromList l) := by
  let a := l.take p
  let b := l.drop p
  have ha : a.length=p := by simp [a,hl]; omega
  have hb : b.length+1=p := by simp [b,hl]; omega
  have hsp : a++b=l := List.take_append_drop _ _
  have heq : trim p l = (List.zipWith (·+·) a (List.zipWith (·+·) (b++[0]) (0::b))).map (·%p) := rfl
  rw [heq,fromListMod,fromListZip,fromListZip,fromListAppend,show (fromList [0] : (ZMod p)[X]) = 0 by simp [fromList]]
  · have hB : (fromList (0::b) : (ZMod p)[X]) = fromList b * X := by simp [fromList]
    rw [hB,← hsp,fromListAppend,ha]
    simp only [zero_mul,add_zero,map_add,map_mul,map_pow]
    change _ = into p (fromList a) + into p (fromList b) * root p ^ p
    rw [rootRel]
    ring
  · simp
  · simp [ha,hb]

-- Fold the high coefficients into the low coefficients before decoding. The
-- radix has enough room for all three summands at every coefficient.
private def multiply (p : ℕ) (l r : List ℕ) : List ℕ :=
  let B := radix p
  let w := Nat.ofDigits B l * Nat.ofDigits B r
  let q := B^p
  (unpack B p (w%q + (B+1)*(w/q))).map (·%p)

private theorem zipBound (l r : List ℕ) (a b : ℕ)
    (hl : ∀ x ∈ l, x ≤ a) (hr : ∀ x ∈ r, x ≤ b) :
    ∀ x ∈ List.zipWith (·+·) l r, x ≤ a+b := by
  induction l generalizing r with
  | nil => simp
  | cons x xs ih =>
    cases r with
    | nil => simp
    | cons y ys =>
      intro z hz
      simp only [List.zipWith,List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Nat.add_le_add (hl x (by simp)) (hr y (by simp))
      · exact ih ys (fun j hj => hl j (by simp [hj])) (fun j hj => hr j (by simp [hj])) z hz

private theorem multiplyEq {p : ℕ} (hp : 1 < p) (l r : List ℕ)
    (hl : l.length=p) (hr : r.length=p) (hlB : ∀ a ∈ l, a < p) (hrB : ∀ a ∈ r, a < p) :
    multiply p l r = trim p (packedProduct p l r) := by
  let B := radix p
  have hB : 1 < B := by
    have h : 0 < 6*p^3 := by positivity
    change 1 < 6*p^3+1
    omega
  let raw := packedProduct p l r
  have hlen : raw.length=2*p-1 := lengthUnpack _ _ _
  obtain ⟨_,hpack,hbound⟩ := packedProductSound hp l r hl hr hlB hrB
  change Nat.ofDigits B raw=Nat.ofDigits B l*Nat.ofDigits B r at hpack
  change ∀ a ∈ raw, a ≤ 2*p^3 at hbound
  let lo := raw.take p
  let hi := raw.drop p
  have hLo : lo.length=p := by simp [lo,hlen]; omega
  have hHi : hi.length+1=p := by simp [hi,hlen]; omega
  let summed := List.zipWith (·+·) lo (List.zipWith (·+·) (hi++[0]) (0::hi))
  have hS : summed.length=p := by simp [summed,hLo,hHi]
  have hLoB : ∀ a ∈ lo, a ≤ 2*p^3 := fun a ha => hbound a (List.mem_of_mem_take ha)
  have hHiB : ∀ a ∈ hi, a ≤ 2*p^3 := fun a ha => hbound a (List.mem_of_mem_drop ha)
  have hSummed : ∀ a ∈ summed, a < B := by
    have hLeft : ∀ a ∈ hi++[0], a ≤ 2*p^3 := by
      intro a ha
      simp only [List.mem_append,List.mem_singleton] at ha
      rcases ha with h | rfl
      · exact hHiB a h
      · exact Nat.zero_le _
    have hRight : ∀ a ∈ 0::hi, a ≤ 2*p^3 := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact Nat.zero_le _
      · exact hHiB a h
    intro a ha
    have hh := zipBound _ _ _ _ hLoB (zipBound _ _ _ _ hLeft hRight) a ha
    change a < 6*p^3+1
    omega
  have hs : lo++hi=raw := List.take_append_drop _ _
  have hLoSmall : Nat.ofDigits B lo < B^p := by
    rw [← hLo]
    exact Nat.ofDigits_lt_base_pow_length hB (fun a ha => by
      have := hLoB a ha
      change a < 6*p^3+1
      omega)
  let w := Nat.ofDigits B l * Nat.ofDigits B r
  have hsplit : w = Nat.ofDigits B lo + B^p*Nat.ofDigits B hi := by
    change Nat.ofDigits B l * Nat.ofDigits B r = _
    rw [← hpack,← hs,Nat.ofDigits_append,hLo]
  have hPow : 0 < B^p := by positivity
  have hMod : w % B^p = Nat.ofDigits B lo := by
    rw [hsplit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hLoSmall]
  have hDiv : w / B^p = Nat.ofDigits B hi := by
    rw [hsplit,Nat.add_mul_div_left _ _ hPow, Nat.div_eq_of_lt hLoSmall,zero_add]
  have hEval : Nat.ofDigits B summed = Nat.ofDigits B lo+(B+1)*Nat.ofDigits B hi := by
    rw [← evalFromList]
    unfold summed
    rw [fromListZip,fromListZip]
    · simp only [Polynomial.eval_add,evalFromList,Nat.ofDigits_append,Nat.ofDigits, Nat.cast_id,
        mul_zero,add_zero]
      ring
    · simp
    · simp [hLo,hHi]
  change (unpack B p (w%B^p+(B+1)*(w/B^p))).map (·%p) = summed.map (·%p)
  rw [hMod,hDiv,← hEval,← hS,unpackPack hB summed hSummed]

private theorem multiplySound {p : ℕ} (hp : 1 < p) (l r : List ℕ)
    (hl : l.length=p) (hr : r.length=p) (hlB : ∀ a ∈ l, a < p) (hrB : ∀ a ∈ r, a < p) :
    (multiply p l r).length=p ∧ (∀ a ∈ multiply p l r, a < p) ∧
      into p (fromList (multiply p l r)) = into p (fromList l)*into p (fromList r) := by
  have hpL : (packedProduct p l r).length=2*p-1 := lengthUnpack _ _ _
  have hh := (packedProductSound hp l r hl hr hlB hrB).1
  rw [multiplyEq hp l r hl hr hlB hrB]
  have hc := congrArg (fun f : ℕ[X] => f.map (Nat.castRingHom (ZMod p))) hh
  simp only [fromListMap,Polynomial.map_mul] at hc
  refine ⟨lengthTrim hp hpL,radixTrim (by omega) _,?_⟩
  rw [trimSound hp hpL,hc,map_mul]

private theorem modulusDegree {p : ℕ} (hp : p.Prime) : (modulus p).natDegree=p := by
  let : Fact p.Prime := ⟨hp⟩
  have h : (X^p-X-1 : (ZMod p)[X]) = X^p + -(X+1) := by ring
  have hX : (X+1 : (ZMod p)[X]).natDegree ≤ 1 := by compute_degree!
  show (X^p-X-1 : (ZMod p)[X]).natDegree=p
  rw [h, Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
  rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
  have := hp.two_le
  omega

private theorem rootFrobenius {p : ℕ} (hp : p.Prime) (i : ℕ) : root p ^ (p^i) = root p + (i:QRing p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hnt : Nontrivial (QRing p) := by
    apply nontrivial_of_ne (1 : QRing p) 0
    intro h
    have hh : modulus p ∣ (1 : (ZMod p)[X]) := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [map_one] using h
    have hk := Polynomial.natDegree_le_of_dvd hh one_ne_zero
    rw [modulusDegree hp,Polynomial.natDegree_one] at hk
    exact hp.ne_zero (by omega)
  let : CharP (QRing p) p := CharP.of_ringHom_of_ne_zero ((into p).comp (Polynomial.C : ZMod p →+* (ZMod p)[X])) p hp.ne_zero
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_mul,ih,add_pow_char,rootRel]
    have h1 : ((i:ZMod p)^p) = (i:ZMod p) := ZMod.pow_card _
    have h2 := congrArg (fun a : ZMod p => into p (Polynomial.C a)) h1
    simp only [map_pow,map_natCast] at h2
    rw [h2,Nat.cast_succ]
    ring

-- The list contains the coefficients of (X + a)^d, reduced modulo p.
private def binom (p a d : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ => []
  | fuel+1,k,c => c*a^(d-k)%p :: binom p a d fuel (k+1) (c*(d-k)/(k+1))

private theorem binomLength (p a d f k c : ℕ) : (binom p a d f k c).length=f := by
  induction f generalizing k c with
  | zero => rfl
  | succ f ih => simp [binom,ih]

private theorem binomBound {p : ℕ} (hp : 0 < p) (a d f k c : ℕ) :
    ∀ x ∈ binom p a d f k c, x < p := by
  induction f generalizing k c with
  | zero => simp [binom]
  | succ f ih =>
    intro x hx
    simp only [binom,List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ hp
    · exact ih _ _ _ hx

private theorem binomCoeff (p a d f k j : ℕ) (hj : j < f) :
    ((binom p a d f k (d.choose k))[j]?.getD 0 : ℕ) = d.choose (k+j)*a^(d-(k+j))%p := by
  induction f generalizing k j with
  | zero => omega
  | succ f ih =>
    cases j with
    | zero => simp [binom]
    | succ j =>
      simp only [binom,List.getElem?_cons_succ]
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega : 0 < k+1),ih _ _ (by omega : j < f)]
      rw [show k+1+j=k+(j+1) by omega]

private theorem binomPoly (p a d : ℕ) (hd : d < p) :
    (fromList (binom p a d p 0 1) : (ZMod p)[X]) = (X + (a:(ZMod p)[X]))^d := by
  ext i
  rw [coeffFromList,← C_eq_natCast,Polynomial.coeff_X_add_C_pow]
  by_cases hi : i < p
  · have he := binomCoeff p a d p 0 i hi
    simp only [Nat.choose_zero_right,zero_add] at he
    rw [he,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,mul_comm]
  · have hz : d.choose i=0 := Nat.choose_eq_zero_of_lt (by omega)
    have hn : (binom p a d p 0 1).length ≤ i := by rw [binomLength]; omega
    simp [List.getElem?_eq_none hn,hz]

private theorem unpackBound {p : ℕ} (hp : 0 < p) (f n : ℕ) : ∀ x ∈ unpack p f n, x < p := by
  induction f generalizing n with
  | zero => simp [unpack]
  | succ f ih =>
    intro x hx
    simp only [unpack,List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ hp
    · exact ih _ _ hx

private theorem packUnpack {p : ℕ} (hp : 1 < p) (f n : ℕ) (hn : n < p^f) :
    Nat.ofDigits p (unpack p f n)=n := by
  induction f generalizing n with
  | zero =>
    have : n=0 := by simpa using hn
    simp [this,unpack]
  | succ f ih =>
    rw [pow_succ] at hn
    have h : n/p < p^f := (Nat.div_lt_iff_lt_mul (by omega)).mpr hn
    simp only [unpack,Nat.ofDigits]
    rw [ih _ h]
    exact Nat.mod_add_div n p

private def digitProduct (p : ℕ) : List ℕ → ℕ → List ℕ
  | [],_ => 1::List.replicate (p-1) 0
  | d::ds,i => if d=0 then digitProduct p ds (i+1)
    else multiply p (binom p i d p 0 1) (digitProduct p ds (i+1))

private theorem zerosPoly (p k : ℕ) : (fromList (List.replicate k 0) : (ZMod p)[X])=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,fromList,ih]

private theorem digitProductSound {p : ℕ} (hp : p.Prime) (ds : List ℕ) (i : ℕ)
    (hb : ∀ x ∈ ds, x < p) :
    (digitProduct p ds i).length=p ∧ (∀ x ∈ digitProduct p ds i, x < p) ∧
      into p (fromList (digitProduct p ds i))= root p ^ (p^i * Nat.ofDigits p ds) := by
  have hp' := hp.one_lt
  induction ds generalizing i with
  | nil =>
    refine ⟨?_,?_,?_⟩
    · simp [digitProduct]; omega
    · simp [digitProduct]; omega
    · simp [digitProduct,fromList,Nat.ofDigits,zerosPoly]
  | cons d ds ih =>
    have hd := hb d (by simp)
    obtain ⟨hl,hr,hpow⟩ := ih (i+1) (fun x hx => hb x (List.mem_cons_of_mem d hx))
    by_cases hz : d=0
    · subst d
      rw [digitProduct,if_pos rfl]
      refine ⟨hl,hr,?_⟩
      rw [hpow]
      congr 1
      simp [Nat.ofDigits,pow_succ,Nat.mul_assoc]
    · obtain ⟨hmLen,hmBound,hm⟩ := multiplySound hp' (binom p i d p 0 1) (digitProduct p ds (i+1))
        (binomLength ..) hl (binomBound hp.pos i d p 0 1) hr
      rw [digitProduct,if_neg hz]
      refine ⟨hmLen,hmBound,?_⟩
      rw [hm,binomPoly p i d hd,hpow,map_pow,map_add,map_natCast]
      change (root p + (i:QRing p))^d * root p ^ (p^(i+1) * Nat.ofDigits p ds) = _
      rw [← rootFrobenius hp i,← pow_mul,← pow_add]
      congr 1
      simp only [Nat.ofDigits,Nat.cast_id,pow_succ,Nat.mul_add]
      ring

private def residue (p n : ℕ) : List ℕ := digitProduct p (unpack p p n) 0

private theorem testNonperiod {p n j : ℕ} (hp : p.Prime) (hn : n < p^p) (hj : 0 < j)
    (hw : (residue p n)[j]?.getD 0 ≠ 0) : ¬ modulus p ∣ X^n-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hLen,hB,hpow⟩ := digitProductSound hp (unpack p p n) 0 (unpackBound hp.pos _ _)
  rw [packUnpack hp.one_lt p n hn,pow_zero,one_mul] at hpow
  let l := residue p n
  change into p (fromList l) = root p ^ n at hpow
  have hCoeff : (fromList l : (ZMod p)[X]) ≠ 1 := by
    intro he
    have ht := congrArg (fun f : (ZMod p)[X] => f.coeff j) he
    simp only [coeffFromList,Polynomial.coeff_one,if_neg (Nat.ne_of_gt hj)] at ht
    have hx : l[j]?.getD 0 < p := by
      cases hh : l[j]? with
      | none => simpa [hh] using hp.pos
      | some a =>
        have ha := hB a (List.mem_of_getElem? hh)
        simpa [hh] using ha
    exact hw ((Nat.mod_eq_of_lt hx).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mp ht |> Nat.mod_eq_zero_of_dvd))
  intro h
  have he : root p ^ n = 1 := by
    have hh := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
    rw [map_sub,map_pow,map_one,sub_eq_zero] at hh
    exact hh
  have hd : modulus p ∣ fromList l - (1 : (ZMod p)[X]) := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change into p (fromList l-1)=0
    rw [map_sub,map_one,hpow,he,sub_self]
  have hdg := Polynomial.natDegree_le_of_dvd hd (sub_ne_zero.mpr hCoeff)
  rw [modulusDegree hp] at hdg
  have hle := (Polynomial.natDegree_sub_le (fromList l : (ZMod p)[X]) 1).trans
    (max_le_max (degreeFromList l) (by simp : (1 : (ZMod p)[X]).natDegree ≤ 0))
  change l.length=p at hLen
  have := hp.pos
  omega

end PackedBellPolynomial

namespace OMA.R_oeis_a054767_R1_H2_R1_H2_R1
open Polynomial EllipticPrimeCertificate PackedBellPolynomial

private def factors : List ℕ := [1087, 2897, 3607743767, 7559675323, 119911888745263, 1057430640032183, 38365037847942565047810456349154716321803926694057262206374221556797397218778242866609302970439995466570367810318334113014603361545400456535426784304363904648485449091988246583, 58020693215481517722331262777241669410515356066802640754783629075516545317138201496059436956494785420255856965280024547853305278652844916424762135374579066565480258302670183617]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked181 (ha : Nat.Prime 38365037847942565047810456349154716321803926694057262206374221556797397218778242866609302970439995466570367810318334113014603361545400456535426784304363904648485449091988246583)
    (hb : Nat.Prime 58020693215481517722331262777241669410515356066802640754783629075516545317138201496059436956494785420255856965280024547853305278652844916424762135374579066565480258302670183617)
    (q : ℕ) (hq : q.Prime) (hd : q ∣ (181^181-1)/(181-1)) :
    ¬ (X^181-X-1 : (ZMod 181)[X]) ∣ X^(((181^181-1)/(181-1))/q)-1 := by
  have hProd : factors.prod=(181^181-1)/(181-1) := by decide +kernel
  have hPrimes : ∀ r ∈ factors, Nat.Prime r := by
    intro r hr
    simp only [factors,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_1087
    · exact prime_2897
    · exact prime_3607743767
    · exact prime_7559675323
    · exact prime_119911888745263
    · exact prime_1057430640032183
    · exact ha
    · exact hb
  rw [← hProd] at hd
  have hm := primeDvdMem hq factors hPrimes hd
  simp only [factors,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : ((181^181-1)/(181-1))/1087 = 22300777369931533880808637420253831627838405578553556717228396187071837696678067057340601336803469159451378603007923039916902325126917662295141626150743561570049090631490829344164721624508435370432483222080857783963954733051820371689323483704582155319301169285337196535709394123927371876868108838630712844510735241551472201741915810448073703141553977912659658239687463080925341559679646944300509645933763 := by decide +kernel
    rw [h]
    exact testNonperiod (n:=22300777369931533880808637420253831627838405578553556717228396187071837696678067057340601336803469159451378603007923039916902325126917662295141626150743561570049090631490829344164721624508435370432483222080857783963954733051820371689323483704582155319301169285337196535709394123927371876868108838630712844510735241551472201741915810448073703141553977912659658239687463080925341559679646944300509645933763) (j:=180) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have h : ((181^181-1)/(181-1))/2897 = 8367602692825535839985843588476325502057420387948814688169577720175038859609616462315924629998402131972263907997795079181799388130120641668905401320627632525593152059520376768072852055864918621905457115085223476413123505290758972739487271931957474225778519507477229076394929724787384615172811290159332020014901348832050494750936308580274806805270684843307231103396711207789384285596056689145548493313773 := by decide +kernel
    rw [h]
    exact testNonperiod (n:=8367602692825535839985843588476325502057420387948814688169577720175038859609616462315924629998402131972263907997795079181799388130120641668905401320627632525593152059520376768072852055864918621905457115085223476413123505290758972739487271931957474225778519507477229076394929724787384615172811290159332020014901348832050494750936308580274806805270684843307231103396711207789384285596056689145548493313773) (j:=180) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have h : ((181^181-1)/(181-1))/3607743767 = 6719142646117854779579469196770124994151322960039838148413400517239972706822518333056892411257922624060803634525304231338354032117979818524850062508848414961905292515312529815010848691971607319434143523087373519442302121459760738054181946782053938153773649361601553183229742217086076454208349632938769861918292161120224667910419949166266861244879859559899018878005665297838721558900492787811295243 := by decide +kernel
    rw [h]
    exact testNonperiod (n:=6719142646117854779579469196770124994151322960039838148413400517239972706822518333056892411257922624060803634525304231338354032117979818524850062508848414961905292515312529815010848691971607319434143523087373519442302121459760738054181946782053938153773649361601553183229742217086076454208349632938769861918292161120224667910419949166266861244879859559899018878005665297838721558900492787811295243) (j:=180) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have h : ((181^181-1)/(181-1))/7559675323 = 3206611919874852716401374593242688523259525555141055910613380539140263759220318950638250003730401078274409979110899488611499569214099632955204754582005512332059629317552707216591007079926767014628851575931879794458312716458355858945966881809016654620694795547261300369250806700644999807772251637425458895198529838708848248150281372336267478522618182816772943107855780642891221993208315492685697447 := by decide +kernel
    rw [h]
    exact testNonperiod (n:=3206611919874852716401374593242688523259525555141055910613380539140263759220318950638250003730401078274409979110899488611499569214099632955204754582005512332059629317552707216591007079926767014628851575931879794458312716458355858945966881809016654620694795547261300369250806700644999807772251637425458895198529838708848248150281372336267478522618182816772943107855780642891221993208315492685697447) (j:=180) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have h : ((181^181-1)/(181-1))/119911888745263 = 202156310393978276576643981616539064983895455609829420895107272022910328179294775022168542086160604823145956213760787242826726608309134008685851138551123257742531658591332996277687243160933646110327421091734854396415024361820393012767366892870827370764848204165032123034138002263113922862598600843002019965901586018883603784990953343536240990976804604500220349652843043599139070127447208637587 := by decide +kernel
    rw [h]
    exact testNonperiod (n:=202156310393978276576643981616539064983895455609829420895107272022910328179294775022168542086160604823145956213760787242826726608309134008685851138551123257742531658591332996277687243160933646110327421091734854396415024361820393012767366892870827370764848204165032123034138002263113922862598600843002019965901586018883603784990953343536240990976804604500220349652843043599139070127447208637587) (j:=180) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have h : ((181^181-1)/(181-1))/1057430640032183 = 22924383012372141883416406615172343375036168175577858374930997308028338662406058962086647553099592799885432056698205269055712710612338126261578792258546490723388306400389273411089472894081806388275144445793658331547723535553242865632855703559165457627022940332380621527667389957684726838582497234755259553928795452099212728750278621307668840053021792248836905432015809794812907510175147209707 := by decide +kernel
    rw [h]
    exact testNonperiod (n:=22924383012372141883416406615172343375036168175577858374930997308028338662406058962086647553099592799885432056698205269055712710612338126261578792258546490723388306400389273411089472894081806388275144445793658331547723535553242865632855703559165457627022940332380621527667389957684726838582497234755259553928795452099212728750278621307668840053021792248836905432015809794812907510175147209707) (j:=180) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have h : ((181^181-1)/(181-1))/38365037847942565047810456349154716321803926694057262206374221556797397218778242866609302970439995466570367810318334113014603361545400456535426784304363904648485449091988246583 = 631849891486958806160057738898137048955643612115596103958037592001607303694770799802870111919049082016380048823996872320548476894003476184947105742580966571416637625023225516461242134370749818950882013567906546569543669166029152107 := by decide +kernel
    rw [h]
    exact testNonperiod (n:=631849891486958806160057738898137048955643612115596103958037592001607303694770799802870111919049082016380048823996872320548476894003476184947105742580966571416637625023225516461242134370749818950882013567906546569543669166029152107) (j:=180) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have h : ((181^181-1)/(181-1))/58020693215481517722331262777241669410515356066802640754783629075516545317138201496059436956494785420255856965280024547853305278652844916424762135374579066565480258302670183617 = 417798265716815428764729835529845345367982089569320573235993186908035935749635753488048237514021659929963472399965395391739430679437126692799158855871056770836579740458514839917852798156835988530652405711988620323367416746622572093 := by decide +kernel
    rw [h]
    exact testNonperiod (n:=417798265716815428764729835529845345367982089569320573235993186908035935749635753488048237514021659929963472399965395391739430679437126692799158855871056770836579740458514839917852798156835988530652405711988620323367416746622572093) (j:=180) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem checkedAt (ha : Nat.Prime 38365037847942565047810456349154716321803926694057262206374221556797397218778242866609302970439995466570367810318334113014603361545400456535426784304363904648485449091988246583)
    (hb : Nat.Prime 58020693215481517722331262777241669410515356066802640754783629075516545317138201496059436956494785420255856965280024547853305278652844916424762135374579066565480258302670183617)
    (p q : ℕ) (hp : p=181) (hq : q.Prime) (hd : q ∣ (p^p-1)/(p-1)) :
    ¬ (X^p-X-1 : (ZMod p)[X]) ∣ X^(((p^p-1)/(p-1))/q)-1 := by
  subst p
  exact checked181 ha hb q hq hd

/-- The polynomial quotient tests at primes other than 181. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 181 → ∀ q : ℕ, q.Prime → q ∣ (p^p-1)/(p-1) →
    ¬ (X^p-X-1 : (ZMod p)[X]) ∣ X^(((p^p-1)/(p-1))/q)-1

/-- The two 176-digit factors in the period factorization at 181. -/
def H2 : Prop :=
  Nat.Prime 38365037847942565047810456349154716321803926694057262206374221556797397218778242866609302970439995466570367810318334113014603361545400456535426784304363904648485449091988246583 ∧
  Nat.Prime 58020693215481517722331262777241669410515356066802640754783629075516545317138201496059436956494785420255856965280024547853305278652844916424762135374579066565480258302670183617

theorem main : H1 → H2 → OMA.R_oeis_a054767_R1_H2_R1.H2 := by
  rintro hOther ⟨ha,hb⟩ p hp q hq hd
  by_cases he : p=181
  · exact checkedAt ha hb p q he hq hd
  · exact hOther p hp he q hq hd

end OMA.R_oeis_a054767_R1_H2_R1_H2_R1
