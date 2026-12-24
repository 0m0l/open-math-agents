import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1

/-! Removing the first two residual primes from the two-one-one profile in
Erdős 1052 leaves two balance equations. Each has a prime at least 662177.
The five exact successor valuations track the former primes and 127. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R2
open Finset
open scoped Classical

private theorem erase_balance {R : Finset ℕ} {p x y L D L' D' c : ℕ} (pm : p ∈ R)
    (pos : 0 < c) (left : L*(p+1) = c*L') (right : D*p=c*D')
    (bal : x*L*(∏ r ∈ R, (r+1)) = y*D*(∏ r ∈ R, r)) :
    x*L'*(∏ r ∈ R.erase p, (r+1)) = y*D'*(∏ r ∈ R.erase p, r) := by
  rw [← prod_erase_mul R (fun r => r+1) pm, ← prod_erase_mul R (fun r => r) pm] at bal
  apply Nat.eq_of_mul_eq_mul_left pos
  calc
    _ = x*(c*L')*(∏ r ∈ R.erase p, (r+1)) := by ring
    _ = x*L*((∏ r ∈ R.erase p, (r+1))*(p+1)) := by rw [← left]; ring
    _ = y*D*((∏ r ∈ R.erase p, r)*p) := bal
    _ = y*(c*D')*(∏ r ∈ R.erase p, r) := by rw [← right]; ring
    _ = _ := by ring

private theorem no_seed {a q : ℕ} (ha : a % 16 = 8) (hq : 2 < q)
    (ord : 2 ^ 27720 ≡ 1 [MOD q]) : ¬ q ∣ 2 ^ a + 1 := by
  obtain ⟨w, hw⟩ : 8 ∣ a := by omega
  have cyc : 2^(a*3465) ≡ 1 [MOD q] := by
    rw [show a*3465 = 27720*w by rw [hw]; ring, pow_mul]
    simpa only [one_pow] using ord.pow w
  intro d
  have od : Odd (3465 : ℕ) := by decide
  have dd : q ∣ 2^(a*3465)+1 := by
    rw [pow_mul]
    exact d.trans (by simpa only [one_pow] using od.nat_add_dvd_pow_add_pow (2^a) 1)
  have bad := cyc.add_right 1
  change (2^(a*3465)+1)%q = 2%q at bad
  rw [Nat.mod_eq_zero_of_dvd dd,Nat.mod_eq_of_lt hq] at bad
  omega

private theorem ledger {a z D q : ℕ} {S : Finset ℕ} (pos : 0 < D) (ha : a % 16 = 8)
    (qp : q.Prime) (qt : 2 < q) (ord : 2^27720 ≡ 1 [MOD q])
    (pr : ∀ r ∈ S, r.Prime ∧ q < r)
    (bal : (2^a+1)*2^z*(∏ r ∈ S,(r+1)) = 2^(a+1)*D*(∏ r ∈ S,r)) :
    (∑ r ∈ S, (r+1).factorization q) = D.factorization q := by
  have rn (r : ℕ) (hr : r ∈ S) : r ≠ 0 := (pr r hr).1.ne_zero
  have sn (r : ℕ) (_ : r ∈ S) : r+1 ≠ 0 := by omega
  have r0 : (∑ r ∈ S, r.factorization q) = 0 := by
    apply sum_eq_zero
    intro r hr
    apply Nat.factorization_eq_zero_of_not_dvd
    intro d
    have eq := (Nat.prime_dvd_prime_iff_eq qp (pr r hr).1).mp d
    exact (pr r hr).2.ne eq
  have zero2 (k : ℕ) : (2^k).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun d => (Nat.le_of_dvd (by decide : 0 < 2) (qp.dvd_of_dvd_pow d)).not_gt qt)
  have seed := Nat.factorization_eq_zero_of_not_dvd (no_seed ha qt ord)
  have eq := congrArg (fun n : ℕ => n.factorization q) bal
  simp only [Nat.factorization_mul (by positivity : (2^a+1)*2^z ≠ 0) (prod_ne_zero_iff.mpr sn),
    Nat.factorization_mul (by positivity : 2^(a+1)*D ≠ 0) (prod_ne_zero_iff.mpr rn),
    Nat.factorization_mul (by positivity : 2^a+1 ≠ 0) (by positivity : 2^z ≠ 0),
    Nat.factorization_mul (by positivity : 2^(a+1) ≠ 0) pos.ne',
    Finsupp.add_apply, Nat.factorization_prod_apply rn, Nat.factorization_prod_apply sn,
    r0, seed, zero2, Nat.zero_add, Nat.add_zero] at eq
  exact eq


/-- Classify the first two primes and locate a larger prime in the same residual set. -/
def H1 : Prop := ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ R, 31 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^30*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^4*257*37*23*31)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R,(r+1).factorization 3 = 4) →
    (∀ r ∈ R, (r+1).factorization 3 ≤ 2) →
    (R.filter (fun r => (r+1).factorization 3 = 2)).card = 1 →
    ∃ p ∈ ([71,73] : List ℕ), p ∈ R ∧ 127 ∈ R ∧
      (∀ r ∈ R, r=p ∨ 127≤r) ∧ ∃ r ∈ R, 662177 ≤ r

/-- Uniform exponent bound after removing 71 and 127. -/
def H2 : Prop := ∃ A : ℕ, ∀ (a : ℕ) (S : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ S, 127 < r ∧ r.Prime ∧ r ≠ 2 ∧ r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^40*(∏ r ∈ S,(r+1)) = 2^(a+1)*550210604301*(∏ r ∈ S,r) →
    (∀ r ∈ S, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ S,(r+1).factorization 3 = 2) →
    (∀ r ∈ S, (r+1).factorization 3 ≤ 2) →
    (S.filter (fun r => (r+1).factorization 3 = 2)).card = 0 →
    (∀ q ∈ ([23,31,37,71,127] : List ℕ), (∑ r ∈ S, (r+1).factorization q) = 1) →
    (∃ r ∈ S, 662177 ≤ r) → a ≤ A

/-- Uniform exponent bound after removing 73 and 127. -/
def H3 : Prop := ∃ A : ℕ, ∀ (a : ℕ) (S : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ S, 127 < r ∧ r.Prime ∧ r ≠ 2 ∧ r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^38*(∏ r ∈ S,(r+1)) = 2^(a+1)*137605012191*(∏ r ∈ S,r) →
    (∀ r ∈ S, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ S,(r+1).factorization 3 = 4) →
    (∀ r ∈ S, (r+1).factorization 3 ≤ 2) →
    (S.filter (fun r => (r+1).factorization 3 = 2)).card = 1 →
    (∀ q ∈ ([23,31,37,73,127] : List ℕ), (∑ r ∈ S, (r+1).factorization q) = (if q = 37 then 0 else 1)) →
    (∃ r ∈ S, 662177 ≤ r) → a ≤ A

private theorem count_erase (S : Finset ℕ) {x : ℕ} (hx : x ∈ S) :
    ((S.erase x).filter (fun r => (r+1).factorization 3 = 2)).card +
      (if (x+1).factorization 3 = 2 then 1 else 0) =
      (S.filter (fun r => (r+1).factorization 3 = 2)).card := by
  rw [filter_erase]
  split_ifs with h
  · exact card_erase_add_one (mem_filter.mpr ⟨hx,h⟩)
  · have no : x ∉ S.filter (fun r => (r+1).factorization 3 = 2) := fun m => h (mem_filter.mp m).2
    rw [erase_eq_of_notMem no,Nat.add_zero]

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1.H3 := by
  rintro select ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro a R ha lo sieve pr bal lock total small two
  obtain ⟨p,ps,pm,m127,least,y,ym,large⟩ := select a R ha lo sieve pr bal lock total small two
  have pbound : p<127 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ps
    rcases ps with rfl|rfl <;> decide
  have m2 : 127 ∈ R.erase p := mem_erase.mpr ⟨by omega,m127⟩
  let S := (R.erase p).erase 127
  have sub {x : ℕ} (m : x ∈ S) : x ∈ R := mem_of_mem_erase (mem_of_mem_erase m)
  have spec (r : ℕ) (m : r ∈ S) : 127 < r ∧ r.Prime ∧ r ≠ 2 ∧ r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ) := by
    have nep := ne_of_mem_erase (mem_of_mem_erase m : r ∈ R.erase p)
    have ne127 := ne_of_mem_erase (show r ∈ (R.erase p).erase 127 from m)
    exact ⟨lt_of_le_of_ne ((least r (sub m)).resolve_left nep) ne127.symm,(pr r (sub m)).2⟩
  have big : ∃ y ∈ S, 662177≤y := ⟨y,mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,ym⟩⟩,large⟩
  have vs := sum_erase_add R (fun r : ℕ => (r+1).factorization 3) pm
  have vs2 := sum_erase_add (R.erase p) (fun r : ℕ => (r+1).factorization 3) m2
  have n := count_erase R pm
  have n2 := count_erase (R.erase p) m2
  change (∑ r ∈ S, (r+1).factorization 3) + (127+1 : ℕ).factorization 3 = _ at vs2
  change (S.filter (fun r => (r+1).factorization 3 = 2)).card + _ = _ at n2
  rw [show (127+1 : ℕ).factorization 3 = 0 by decide +kernel] at vs2 n2
  simp only [total] at vs
  rw [two] at n
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ps
  rcases ps with rfl | rfl
  · have one := erase_balance pm (c:=9) (L':=2^33) (D':=4332366963) (by decide) (by decide) (by decide) bal
    have eq := erase_balance m2 (c:=1) (L':=2^40) (D':=550210604301) (by decide) (by decide) (by decide) one
    have v : (71+1 : ℕ).factorization 3 = 2 := by decide +kernel
    rw [v] at vs n
    have f1 : ((R.erase 71).filter (fun r => (r+1).factorization 3 = 2)).card + 1 = 1 := n
    have f2 : (S.filter (fun r => (r+1).factorization 3 = 2)).card + 0 = ((R.erase 71).filter (fun r => (r+1).factorization 3 = 2)).card := n2
    have count : (S.filter (fun r => (r+1).factorization 3 = 2)).card = 0 := by omega
    apply Nat.le_trans (m:=A) _ (le_max_left _ _)
    apply hA a S ha lo sieve spec eq (fun r m => lock r (sub m)) (by omega)
      (fun r m => small r (sub m)) count _ big
    intro q hq
    have prop : q.Prime ∧ 2<q ∧ q≤127 ∧ 2^27720 ≡ 1 [MOD q] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    rw [ledger (by decide : 0<550210604301) ha prop.1 prop.2.1 prop.2.2.2
      (fun r m => ⟨(spec r m).2.1,prop.2.2.1.trans_lt (spec r m).1⟩) eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · have one := erase_balance pm (c:=37) (L':=2^31) (D':=1083504033) (by decide) (by decide) (by decide) bal
    have eq := erase_balance m2 (c:=1) (L':=2^38) (D':=137605012191) (by decide) (by decide) (by decide) one
    have v : (73+1 : ℕ).factorization 3 = 0 := by decide +kernel
    rw [v] at vs n
    have f1 : ((R.erase 73).filter (fun r => (r+1).factorization 3 = 2)).card + 0 = 1 := n
    have f2 : (S.filter (fun r => (r+1).factorization 3 = 2)).card + 0 = ((R.erase 73).filter (fun r => (r+1).factorization 3 = 2)).card := n2
    have count : (S.filter (fun r => (r+1).factorization 3 = 2)).card = 1 := by omega
    apply Nat.le_trans (m:=B) _ (le_max_right _ _)
    apply hB a S ha lo sieve spec eq (fun r m => lock r (sub m)) (by omega)
      (fun r m => small r (sub m)) count _ big
    intro q hq
    have prop : q.Prime ∧ 2<q ∧ q≤127 ∧ 2^27720 ≡ 1 [MOD q] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    rw [ledger (by decide : 0<137605012191) ha prop.1 prop.2.1 prop.2.2.2
      (fun r m => ⟨(spec r m).2.1,prop.2.2.1.trans_lt (spec r m).1⟩) eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R2
