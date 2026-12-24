import OMAReductions.R_Erdos727_erdos_727_R1_H4_R1

/-!
Choose a prime at which factorial-square divisibility fails. The last 2d
factors of (2n)! split into d even factors and d odd factors. Cancelling
the first d descending factors of n against the central-binomial witness
leaves a valuation comparison between the odd factors together with 2^d
and a descending block of length 2d. The latter is divisible by (2d)!,
which excludes p = 2.

For an odd prime, pick a term of largest valuation among the d odd factors.
The valuations at the other terms are bounded by those of their index
differences from this term. Those differences have product dividing
(d - 1)!, so the selected factor supplies the required prime power.
Failure of factorial-square divisibility also requires a multiple of the
same prime in the first d descending factors of n. The two multiples give
the stated congruences and the bound p ≤ 2d - 1.
-/

open Nat Finset
open scoped BigOperators

namespace OMA.FactorialCollision

private def oddTerm (n j : ℕ) : ℕ := 2*n - (2*j+1)

private def oddProduct (n d : ℕ) : ℕ := ∏ j ∈ range d, oddTerm n j

private theorem oddTerm_pos {n d j : ℕ} (hn : d ≤ n) (hj : j < d) :
    0 < oddTerm n j := by unfold oddTerm; omega

private theorem oddProduct_pos {n d : ℕ} (hn : d ≤ n) : 0 < oddProduct n d :=
  Finset.prod_pos fun _ hj => oddTerm_pos hn (mem_range.mp hj)

private theorem descending_even_odd (n d : ℕ) :
    (2*n).descFactorial (2*d) = 2^d * n.descFactorial d * oddProduct n d := by
  induction d with
  | zero => simp [oddProduct]
  | succ d ih =>
    rw [show 2*(d+1) = 2*d+1+1 by omega, descFactorial_succ,
      descFactorial_succ, ih, descFactorial_succ, pow_succ]
    rw [show oddProduct n (d+1) = oddProduct n d * oddTerm n d by simp [oddProduct, prod_range_succ]]
    have h : 2*n - 2*d = 2 * (n-d) := by omega
    rw [h]
    unfold oddTerm
    change (2*n-(2*d+1)) * (2*(n-d)*(2^d * n.descFactorial d * oddProduct n d)) =
      (2^d * 2) * ((n-d) * n.descFactorial d) * (oddProduct n d * (2*n-(2*d+1)))
    ac_rfl

private theorem two_pow_dvd_even_factorial (d : ℕ) : 2^d ∣ (2*d)! := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2*(d+1)=2*d+1+1 by omega, factorial_succ, factorial_succ, pow_succ']
    have hv : 2 ∣ 2*d+1+1 := by omega
    exact (Nat.mul_dvd_mul hv ih).trans (by
      rw [← Nat.mul_assoc, Nat.mul_comm (2*d+1+1) (2*d+1), Nat.mul_assoc]
      exact dvd_mul_left _ _)

private theorem factorization_factorial_sum (p v : ℕ) :
    v.factorial.factorization p = ∑ i ∈ range v, (i+1).factorization p := by
  rw [factorial_eq_prod_range_add_one]
  exact factorization_prod_apply (fun i _ => Nat.succ_ne_zero i)

private theorem factorization_desc_sum (p n d : ℕ) (hn : d ≤ n) :
    (n.descFactorial d).factorization p = ∑ j ∈ range d, (n-j).factorization p := by
  rw [descFactorial_eq_prod_range]
  exact factorization_prod_apply (fun j hj => by have := mem_range.mp hj; omega)

private theorem dist_sum (p d k : ℕ) (hk : k < d) :
    (∑ j ∈ (range d).erase k, (max j k - min j k).factorization p) =
      k.factorial.factorization p + (d-k-1).factorial.factorization p := by
  have hzero : (max k k - min k k).factorization p = 0 := by simp
  rw [← Nat.add_zero (∑ j ∈ (range d).erase k, (max j k - min j k).factorization p), ← hzero,
    sum_erase_add _ _ (mem_range.mpr hk)]
  rw [show d = k + (d-k-1+1) by omega, sum_range_add]
  have hleft : (∑ j ∈ range k, (max j k - min j k).factorization p) =
      k.factorial.factorization p := by
    rw [← descFactorial_self k, factorization_desc_sum p k k le_rfl]
    apply Finset.sum_congr rfl
    intro j hj
    have h := (mem_range.mp hj).le
    rw [max_eq_right h, min_eq_left h]
  have hright : (∑ j ∈ range (d-k-1+1), (max (k+j) k - min (k+j) k).factorization p) =
      (d-k-1).factorial.factorization p := by
    simp only [max_eq_left (Nat.le_add_right _ _), min_eq_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    rw [sum_range_succ', factorization_factorial_sum]
    simp
  rw [show k+(d-k-1+1)-k-1 = d-k-1 by omega]
  exact congrArg₂ (· + ·) hleft hright

/-- Apart from one term of maximal p-adic valuation, the odd terms contribute
at most the valuation of the factorial of one less than the window length. -/
private theorem oddProduct_bound {p n d : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hd : 0 < d) (hn : d ≤ n) :
    ∃ k < d, (oddProduct n d).factorization p ≤
      (oddTerm n k).factorization p + (d-1).factorial.factorization p := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (range d)
    (fun j => (oddTerm n j).factorization p) (by exact ⟨0, mem_range.mpr hd⟩)
  have hk' := mem_range.mp hk
  refine ⟨k, hk', ?_⟩
  have hrest : ∑ j ∈ (range d).erase k, (oddTerm n j).factorization p ≤
      ∑ j ∈ (range d).erase k, (max j k - min j k).factorization p := by
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hjk, hjd⟩ := mem_erase.mp hj
    let a := (oddTerm n j).factorization p
    have hjp : p^a ∣ oddTerm n j := (hp.pow_dvd_iff_le_factorization
      (oddTerm_pos hn (mem_range.mp hjd)).ne').mpr le_rfl
    have hkp : p^a ∣ oddTerm n k := (hp.pow_dvd_iff_le_factorization
      (oddTerm_pos hn hk').ne').mpr (hmax j hjd)
    have hdiff : p^a ∣ 2*(max j k - min j k) := by
      by_cases hjle : j ≤ k
      · rw [max_eq_right hjle, min_eq_left hjle, show 2*(k-j) = oddTerm n j - oddTerm n k by
          unfold oddTerm
          have := mem_range.mp hjd
          omega]
        exact Nat.dvd_sub hjp hkp
      · have hkle : k ≤ j := by omega
        rw [max_eq_left hkle, min_eq_right hkle, show 2*(j-k) = oddTerm n k - oddTerm n j by
          unfold oddTerm
          have := mem_range.mp hjd
          omega]
        exact Nat.dvd_sub hkp hjp
    have hc : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr
      (fun h => hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    have hjk' : max j k - min j k ≠ 0 := by omega
    exact (hp.pow_dvd_iff_le_factorization hjk').mp ((hc.pow_left a).dvd_of_dvd_mul_left hdiff)
  have hf : (k.factorial * (d-k-1).factorial).factorization p ≤ (d-1).factorial.factorization p := by
    have h := Nat.factorial_mul_factorial_dvd_factorial (show k ≤ d-1 by omega)
    rw [show d-1-k = d-k-1 by omega] at h
    exact (factorization_le_iff_dvd (Nat.mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _))
      (factorial_ne_zero _)).mpr h p
  rw [Nat.factorization_mul (factorial_ne_zero _) (factorial_ne_zero _), Finsupp.add_apply] at hf
  rw [dist_sum p d k hk'] at hrest
  have hsum : (oddProduct n d).factorization p = ∑ j ∈ range d, (oddTerm n j).factorization p :=
    factorization_prod_apply (fun j hj => (oddTerm_pos hn (mem_range.mp hj)).ne')
  rw [hsum, ← sum_erase_add _ (fun j => (oddTerm n j).factorization p) hk]
  omega

private theorem val_mul (p : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]

private theorem factorial_square_dvd (n : ℕ) : n.factorial ^ 2 ∣ (2*n).factorial := by
  rw [pow_two, two_mul]
  exact Nat.factorial_mul_factorial_dvd_factorial_add _ _

private theorem offending_prime {d n : ℕ}
    (hbad : ¬ n.factorial^2 ∣ (2*(n-d)).factorial) :
    ∃ p, p.Prime ∧ (2*(n-d)).factorial.factorization p < (n.factorial^2).factorization p := by
  have hnot := mt (factorization_le_iff_dvd (pow_ne_zero _ (factorial_ne_zero _))
    (factorial_ne_zero _)).mp hbad
  rw [Finsupp.le_def] at hnot
  push Not at hnot
  obtain ⟨p,hp⟩ := hnot
  refine ⟨p, ?_, hp⟩
  by_contra hp'
  rw [factorization_eq_zero_of_not_prime (n.factorial^2) hp'] at hp
  omega

private theorem divisibility_in_lower_end {p d n : ℕ} (hp : p.Prime) (hdn : d ≤ n)
    (hbad : (2*(n-d)).factorial.factorization p < (n.factorial^2).factorization p) :
    ∃ i < d, p ∣ n-i := by
  by_contra! h
  have htop : (n.descFactorial d).factorization p = 0 := by
    apply factorization_eq_zero_of_not_dvd
    rw [descFactorial_eq_prod_range, hp.prime.dvd_finsetProd_iff]
    rintro ⟨i,hi,hdvd⟩
    exact h i (mem_range.mp hi) hdvd
  have hsplit := congrArg (fun x : ℕ => x.factorization p)
    (Nat.factorial_mul_descFactorial hdn)
  rw [val_mul p (factorial_ne_zero _) ((descFactorial_pos.mpr hdn).ne'), htop, add_zero] at hsplit
  have hle := (factorization_le_iff_dvd (pow_ne_zero _ (factorial_ne_zero _))
    (factorial_ne_zero _)).mpr (factorial_square_dvd (n-d)) p
  have hpow (m : ℕ) : (m.factorial^2).factorization p = 2 * m.factorial.factorization p := by
    rw [pow_two, val_mul p (factorial_ne_zero _) (factorial_ne_zero _), two_mul]
  rw [hpow, hsplit, ← hpow] at hle
  exact (not_lt_of_ge hle) hbad

private theorem odd_pow_val_gt {p d n : ℕ} (hn : 3*d ≤ n)
    (hw : n.descFactorial (3*d) ∣ n.centralBinom)
    (hbad : (2*(n-d)).factorial.factorization p < (n.factorial^2).factorization p) :
    ((n-d).descFactorial (2*d)).factorization p <
      (2^d).factorization p + (oddProduct n d).factorization p := by
  have hdn : d ≤ n := by omega
  have hlow : (n-d).descFactorial (2*d) ≠ 0 := (descFactorial_pos.mpr (by omega)).ne'
  have htop : n.descFactorial d ≠ 0 := (descFactorial_pos.mpr hdn).ne'
  have htotal : n.descFactorial (3*d) ≠ 0 := (descFactorial_pos.mpr hn).ne'
  have hdouble : (2*n).descFactorial (2*d) ≠ 0 := (descFactorial_pos.mpr (by omega)).ne'
  have hsplit : (n-d).descFactorial (2*d) * n.descFactorial d = n.descFactorial (3*d) := by
    have h := Nat.descFactorial_mul_descFactorial (n := n) (show d ≤ 3*d by omega)
    rwa [show 3*d-d = 2*d by omega] at h
  have hv := (factorization_le_iff_dvd htotal (centralBinom_ne_zero _)).mpr hw p
  rw [← hsplit, val_mul p hlow htop] at hv
  have hbinom : n.centralBinom * n.factorial ^ 2 = (2*n).factorial := by
    have hb := Nat.choose_mul_factorial_mul_factorial (n := 2*n) (k := n) (by omega)
    rw [show 2*n-n = n by omega] at hb
    simpa only [centralBinom_eq_two_mul_choose, pow_two, Nat.mul_assoc] using hb
  have hc := congrArg (fun x : ℕ => x.factorization p) hbinom
  rw [val_mul p (centralBinom_ne_zero _) (pow_ne_zero _ (factorial_ne_zero _))] at hc
  have hrem : (2*(n-d)).factorial * (2*n).descFactorial (2*d) = (2*n).factorial := by
    simpa only [show 2*n-2*d = 2*(n-d) by omega] using
      (Nat.factorial_mul_descFactorial (show 2*d ≤ 2*n by omega))
  have hr := congrArg (fun x : ℕ => x.factorization p) hrem
  rw [val_mul p (factorial_ne_zero _) hdouble] at hr
  have he := congrArg (fun x : ℕ => x.factorization p) (descending_even_odd n d)
  have hpow : 2^d ≠ 0 := pow_ne_zero _ (by decide)
  rw [val_mul p (Nat.mul_ne_zero hpow htop) (oddProduct_pos hdn).ne',
    val_mul p hpow htop] at he
  omega

private theorem solve : ∀ d n : ℕ, 4 ≤ d → 3*d ≤ n → n.descFactorial (3*d) ∣ n.centralBinom →
    ¬ n.factorial^2 ∣ (2*(n-d)).factorial →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ 2*d-1 ∧ ∃ i < d, ∃ j < d,
      Nat.ModEq p n i ∧ Nat.ModEq
        (p^(1+((2*d).factorial.factorization p-(d-1).factorial.factorization p))) (2*n) (2*j+1) := by
  intro d n hd hn hw hbad
  obtain ⟨p,hp,hbadp⟩ := offending_prime hbad
  have hdn : d ≤ n := by omega
  have hlow : (n-d).descFactorial (2*d) ≠ 0 := (descFactorial_pos.mpr (by omega)).ne'
  have hgt := odd_pow_val_gt hn hw hbadp
  have hfactorial := (factorization_le_iff_dvd (factorial_ne_zero _) hlow).mpr
    (Nat.factorial_dvd_descFactorial (n-d) (2*d)) p
  have hp₂ : p ≠ 2 := by
    intro he
    subst p
    have hodd : (oddProduct n d).factorization 2 = 0 := by
      apply factorization_eq_zero_of_not_dvd
      rw [oddProduct, Nat.prime_two.prime.dvd_finsetProd_iff]
      rintro ⟨i,hi,hdvd⟩
      have := mem_range.mp hi
      unfold oddTerm at hdvd
      omega
    have hle := (factorization_le_iff_dvd (pow_ne_zero d (by decide : (2:ℕ) ≠ 0))
      hlow).mpr ((two_pow_dvd_even_factorial d).trans (Nat.factorial_dvd_descFactorial (n-d) (2*d))) 2
    omega
  have hzero : (2^d).factorization p = 0 := by
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hp₂]
  obtain ⟨j,hj,hjbound⟩ := oddProduct_bound hp hp₂ (by omega) hdn
  let e := 1 + ((2*d).factorial.factorization p - (d-1).factorial.factorization p)
  have hfac : (d-1).factorial.factorization p ≤ (2*d).factorial.factorization p := by
    exact (factorization_le_iff_dvd (factorial_ne_zero _) (factorial_ne_zero _)).mpr
      (factorial_dvd_factorial (by omega)) p
  have hz : e ≤ (oddTerm n j).factorization p := by dsimp [e]; omega
  have hjdv : p^e ∣ oddTerm n j := (hp.pow_dvd_iff_le_factorization (oddTerm_pos hdn hj).ne').mpr hz
  have hmodj : Nat.ModEq (p^e) (2*n) (2*j+1) :=
    ((Nat.modEq_iff_dvd' (show 2*j+1 ≤ 2*n by omega)).mpr hjdv).symm
  obtain ⟨i,hi,hidv⟩ := divisibility_in_lower_end hp hdn hbadp
  have hmodi : Nat.ModEq p n i := ((Nat.modEq_iff_dvd' (show i ≤ n by omega)).mpr hidv).symm
  have hjp : p ∣ oddTerm n j := (dvd_pow_self _ (by dsimp [e]; omega)).trans hjdv
  have hjmod : Nat.ModEq p (2*n) (2*j+1) :=
    ((Nat.modEq_iff_dvd' (show 2*j+1 ≤ 2*n by omega)).mpr hjp).symm
  have hcong : Nat.ModEq p (2*i) (2*j+1) := (hmodi.mul_left 2).symm.trans hjmod
  have hpbound : p ≤ 2*d-1 := by
    by_cases h : 2*i ≤ 2*j+1
    · have hdiv := (Nat.modEq_iff_dvd' h).mp hcong
      have hle' := Nat.le_of_dvd (by omega : 0 < 2*j+1-2*i) hdiv
      omega
    · have hdiv := (Nat.modEq_iff_dvd' (show 2*j+1 ≤ 2*i by omega)).mp hcong.symm
      have hle' := Nat.le_of_dvd (by omega : 0 < 2*i-(2*j+1)) hdiv
      omega
  exact ⟨p,hp,hp₂,hpbound,i,hi,j,hj,hmodi,hmodj⟩

end OMA.FactorialCollision

theorem OMA.solution : OMA.R_Erdos727_erdos_727_R1_H4_R1.H1 :=
  OMA.FactorialCollision.solve
