import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1_H2_R1_H2_R1

/-!
Use the half-differences and half-sums of the smaller entries as roots of
the shifted congruences. When both smallest entries are at least five,
their widths force equality if either shifted odd factor is five times
a prime power. This adapts the companion-width method of Hughes (2026)
to the even shifted factors.
-/
namespace OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1_H2_R1_H2_R1_H2_R1

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers (IsNormalizedMarkovTriple)
open OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1
  (markov_coprime markov_lt_of_gt_two markov_sq_add_lt)

private theorem width {a b c : ℕ} (ht : IsNormalizedMarkovTriple a b c)
    (hc : 2 < c) (hA : 2 ≤ a) : 3*a*b < c+b := by
  have hbc := markov_lt_of_gt_two hc ht
  obtain ⟨ha,hab,_,he⟩ := ht
  have hb : 0 < b := ha.trans_le hab
  have hSq := markov_sq_add_lt ha hab hbc he
  have ht' : (3*a*b)*c < (2*c)*c := by nlinarith only [hSq,he]
  have hAB : 3*a*b < 2*c := by
    by_contra! h
    exact (not_le_of_gt ht') (Nat.mul_le_mul_right c h)
  have h6 : 6*b ≤ 3*a*b := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 3 hA)
  have hMul := Nat.mul_lt_mul_of_pos_left (show 2*b < c by omega) hb
  have hLess : (3*a*b)*c < (c+b)*c := by
    nlinarith only [he,hMul,Nat.pow_le_pow_left hab 2]
  by_contra! h
  exact (not_le_of_gt hLess) (Nat.mul_le_mul_right c h)

private theorem entry_square_le {a b c : ℕ} (ht : IsNormalizedMarkovTriple a b c) : a^2 ≤ c := by
  obtain ⟨ha, hab, hbc, he⟩ := ht
  have hc : 0 < c := (ha.trans_le hab).trans_le hbc
  have hA := Nat.pow_le_pow_left (hab.trans hbc) 2
  have hB := Nat.pow_le_pow_left hbc 2
  have hMul : (a*b)*(3*c) ≤ c*(3*c) := by nlinarith only [he,hA,hB]
  have hProd := Nat.le_of_mul_le_mul_right hMul (show 0 < 3*c by positivity)
  rw [pow_two]
  exact (Nat.mul_le_mul_left a hab).trans hProd

private theorem entry_bound {a b c : ℕ} (ht : IsNormalizedMarkovTriple a b c)
    (hc : 16384 ≤ c) : 128*a ≤ c := by
  by_cases ha : 128 ≤ a
  · have h := Nat.mul_le_mul_right a ha
    rw [← pow_two] at h
    exact h.trans (entry_square_le ht)
  · omega

private theorem same_first {a b b' c : ℕ} (ht : IsNormalizedMarkovTriple a b c)
    (ht' : IsNormalizedMarkovTriple a b' c) : b=b' := by
  have h1 : (a : ℤ)^2+(b : ℤ)^2+(c : ℤ)^2=3*(a : ℤ)*(b : ℤ)*(c : ℤ) := by
    exact_mod_cast ht.2.2.2
  have h2 : (a : ℤ)^2+(b' : ℤ)^2+(c : ℤ)^2=3*(a : ℤ)*(b' : ℤ)*(c : ℤ) := by
    exact_mod_cast ht'.2.2.2
  have hProd : ((b : ℤ)-(b' : ℤ))*((b : ℤ)+(b' : ℤ)-3*(a : ℤ)*(c : ℤ)) = 0 := by
    linear_combination h1-h2
  have hB : (b : ℤ) ≤ c := by exact_mod_cast ht.2.2.1
  have hB' : (b' : ℤ) ≤ c := by exact_mod_cast ht'.2.2.1
  have ha : (1 : ℤ) ≤ a := by exact_mod_cast ht.1
  have hc : (0 : ℤ) < c := by exact_mod_cast (ht.1.trans_le (ht.2.1.trans ht.2.2.1))
  have hi := mul_le_mul_of_nonneg_right ha hc.le
  rcases mul_eq_zero.mp hProd with h | h
  · exact_mod_cast sub_eq_zero.mp h
  · exfalso
    nlinarith only [h,hB,hB',hi,hc]

private theorem bounded_prime_root {q k n m u v : ℕ} (hq : q.Prime) (hq2 : q≠2) (hk : k≠0)
    (hqm : ¬ q∣m) (hpow : q^k∣n) (hu : n∣u^2+m^2) (hv : n∣v^2+m^2)
    (hOrder : v≤u) (hWidth : u+v<q^k) : u=v := by
  have hqu : ¬ q∣u := by
    intro hd
    have hqUp : q∣u^2 := hd.trans (dvd_pow_self u (by decide : (2 : ℕ)≠0))
    have hqn : q∣n := (dvd_pow_self q hk).trans hpow
    have hqm2 := Nat.dvd_sub (hqn.trans hu) hqUp
    rw [show (u^2+m^2)-u^2=m^2 by omega] at hqm2
    exact hqm (hq.dvd_of_dvd_pow hqm2)
  have hDvd := Nat.dvd_sub (hpow.trans hu) (hpow.trans hv)
  have hDiff : (u^2+m^2)-(v^2+m^2) = (u-v)*(u+v) := by
    rw [Nat.sub_mul]
    have h1 : u*(u+v)=u^2+u*v := by ring
    have h2 : v*(u+v)=u*v+v^2 := by ring
    omega
  rw [hDiff] at hDvd
  by_cases hSub : q∣u-v
  · have hs : ¬q∣u+v := by
      intro hd
      have h := Nat.dvd_add hSub hd
      rw [show (u-v)+(u+v)=2*u by omega] at h
      rcases hq.dvd_mul.mp h with h | h
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
      · exact hqu h
    have hCop := (hq.coprime_iff_not_dvd.mpr hs).pow_left k
    have h := hCop.dvd_mul_right.mp hDvd
    by_contra hne
    have hle := Nat.le_of_dvd (show 0 < u-v by omega) h
    omega
  · have hCop := (hq.coprime_iff_not_dvd.mpr hSub).pow_left k
    have h := hCop.dvd_mul_left.mp hDvd
    by_contra hne
    have hle := Nat.le_of_dvd (show 0 < u+v by omega) h
    omega

private theorem narrow_prime_roots {q k n m u v : ℕ} (hq : q.Prime) (hq2 : q≠2) (hk : k≠0)
    (hqm : ¬ q∣m) (hpow : q^k∣n) (hu : n∣u^2+m^2) (hv : n∣v^2+m^2)
    (hWidth : u+v<q^k) : u=v := by
  rcases le_total v u with huv | hvu
  · exact bounded_prime_root hq hq2 hk hqm hpow hu hv huv hWidth
  · exact (bounded_prime_root hq hq2 hk hqm hpow hv hu hvu (by simpa [add_comm] using hWidth)).symm

private theorem odd_of_coprime_even {n c : ℕ} (h : n.Coprime c) (hc : 2 ∣ c) : Odd n := by
  apply Nat.odd_iff.mpr
  by_contra hn
  have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
  have hOne := Nat.dvd_gcd hd hc
  rw [Nat.coprime_iff_gcd_eq_one.mp h] at hOne
  norm_num at hOne

private theorem half_norms {a b c t : ℕ} (ht : IsNormalizedMarkovTriple a b c) (hc : c=32*t+2) :
    ∃ X Y : ℕ, a+2*X=b ∧ 2*Y=a+b ∧
      X^2+(16*t+1)^2=(24*t+1)*a*b ∧ Y^2+(16*t+1)^2=2*(12*t+1)*a*b := by
  have hcEven : 2 ∣ c := ⟨16*t+1,by omega⟩
  obtain ⟨_,hbc,hac⟩ := markov_coprime ht
  have hAO := Nat.odd_iff.mp (odd_of_coprime_even hac hcEven)
  have hBO := Nat.odd_iff.mp (odd_of_coprime_even hbc hcEven)
  have hAB := ht.2.1
  let X := (b-a)/2
  let Y := (a+b)/2
  have hX : a+2*X=b := by dsimp [X]; omega
  have hY : 2*Y=a+b := by dsimp [Y]; omega
  have hMark : (a : ℤ)^2+(b : ℤ)^2+(c : ℤ)^2=3*(a : ℤ)*(b : ℤ)*(c : ℤ) := by
    exact_mod_cast ht.2.2.2
  have hCZ : (c : ℤ)=32*(t : ℤ)+2 := by exact_mod_cast hc
  have hXZ : (b : ℤ)-(a : ℤ)=2*(X : ℤ) := by
    have h : (a : ℤ)+2*(X : ℤ)=b := by exact_mod_cast hX
    omega
  have hYZ : (a : ℤ)+(b : ℤ)=2*(Y : ℤ) := by exact_mod_cast hY.symm
  have hC2 : (c : ℤ)=2*(16*(t : ℤ)+1) := by omega
  have hD : 3*(c : ℤ)-2=4*(24*(t : ℤ)+1) := by omega
  have hE : 3*(c : ℤ)+2=8*(12*(t : ℤ)+1) := by omega
  have hC2Sq := congrArg (fun z : ℤ => z^2) hC2
  refine ⟨X,Y,hX,hY,?_ ,?_⟩
  · have hXSq := congrArg (fun z : ℤ => z^2) hXZ
    have h : (X : ℤ)^2+(16*(t : ℤ)+1)^2=(24*(t : ℤ)+1)*(a : ℤ)*(b : ℤ) := by
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination hMark-hXSq-hC2Sq+(a : ℤ)*(b : ℤ)*hD
    exact_mod_cast h
  · have hYSq := congrArg (fun z : ℤ => z^2) hYZ
    have h : (Y : ℤ)^2+(16*(t : ℤ)+1)^2=2*(12*(t : ℤ)+1)*(a : ℤ)*(b : ℤ) := by
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination hMark-hYSq-hC2Sq+(a : ℤ)*(b : ℤ)*hE
    exact_mod_cast h

private theorem pair_of_diff {a b a' b' X : ℕ} (ha : 0 < a) (h1 : a+2*X=b)
    (h2 : a'+2*X=b') (hProd : a*b=a'*b') : a=a' ∧ b=b' := by
  have h1z : (a : ℤ)+2*(X : ℤ)=b := by exact_mod_cast h1
  have h2z : (a' : ℤ)+2*(X : ℤ)=b' := by exact_mod_cast h2
  have hDiff : (b : ℤ)-(a : ℤ)=((b' : ℤ)-(a' : ℤ)) := by omega
  have hP : (a : ℤ)*(b : ℤ)=(a' : ℤ)*(b' : ℤ) := by exact_mod_cast hProd
  have h : ((a : ℤ)-(a' : ℤ))*((a : ℤ)+(b' : ℤ))=0 := by
    linear_combination hP-(a : ℤ)*hDiff
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha
  have hbZ : (0 : ℤ) ≤ b' := by positivity
  have hEq : a=a' := by
    rcases mul_eq_zero.mp h with hz | hz
    · exact_mod_cast sub_eq_zero.mp hz
    · omega
  exact ⟨hEq,by omega⟩

private theorem pair_of_sum {a b a' b' Y : ℕ} (hab : a≤b) (hab' : a'≤b') (h1 : 2*Y=a+b)
    (h2 : 2*Y=a'+b') (hProd : a*b=a'*b') : a=a' ∧ b=b' := by
  have hSum : (a : ℤ)+(b : ℤ)=(a' : ℤ)+(b' : ℤ) := by
    exact_mod_cast (h1.symm.trans h2)
  have hP : (a : ℤ)*(b : ℤ)=(a' : ℤ)*(b' : ℤ) := by exact_mod_cast hProd
  have hz : ((a : ℤ)-(a' : ℤ))*((a : ℤ)-(b' : ℤ))=0 := by
    linear_combination (a : ℤ)*hSum-hP
  rcases mul_eq_zero.mp hz with h | h
  · have he : a=a' := by exact_mod_cast sub_eq_zero.mp h
    exact ⟨he,by omega⟩
  · have he : a=b' := by exact_mod_cast sub_eq_zero.mp h
    exact ⟨by omega,by omega⟩

private theorem width14 {a b c : ℕ} (ht : IsNormalizedMarkovTriple a b c) (hc : 2 < c)
    (ha : 5 ≤ a) : 14*b<c := by
  have h := width ht hc (by omega)
  have hMul : 15*b ≤ 3*a*b := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 3 ha)
  omega

private theorem width17 {a b c : ℕ} (ht : IsNormalizedMarkovTriple a b c) (hc : 2 < c)
    (ha : 6 ≤ a) : 17*b<c := by
  have h := width ht hc (by omega)
  have hMul : 18*b ≤ 3*a*b := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 3 ha)
  omega

private theorem width_for_pair {a b c a' b' Y Y' : ℕ}
    (ht : IsNormalizedMarkovTriple a b c) (ht' : IsNormalizedMarkovTriple a' b' c) (hc : 16384 ≤ c)
    (ha : 5 ≤ a) (ha' : 5 ≤ a') (hDiff : a≠a')
    (hY : 2*Y=a+b) (hY' : 2*Y'=a'+b') : 40*(Y+Y') < 3*c := by
  have hA := entry_bound ht hc
  have hA' := entry_bound ht' hc
  have hbc : 238*(b+b') < 31*c := by
    by_cases h : 6 ≤ a
    · have hB := width17 ht (by omega) h
      have hB' := width14 ht' (by omega) ha'
      omega
    · have hB := width14 ht (by omega) ha
      have hB' := width17 ht' (by omega) (by omega)
      omega
  have hTotal : 15232*(Y+Y') < 1111*c := by omega
  omega

private def smallCofactor (t : ℕ) : Prop :=
  (∃ q k : ℕ, q.Prime ∧ q ≠ 2 ∧ 0 < k ∧ 24*t+1=5*q^k) ∨
  (∃ q k : ℕ, q.Prime ∧ q ≠ 2 ∧ 0 < k ∧ 12*t+1=5*q^k)

private theorem uniqueness_small_cofactor {a b c a' b' t : ℕ}
    (ht : IsNormalizedMarkovTriple a b c) (ht' : IsNormalizedMarkovTriple a' b' c)
    (hc : c=32*t+2) (htLarge : 1024 ≤ t) (ha : 5 ≤ a) (ha' : 5 ≤ a')
    (hFactor : smallCofactor t) : a=a' ∧ b=b' := by
  by_cases hEq : a=a'
  · subst a'
    exact ⟨rfl,same_first ht ht'⟩
  obtain ⟨X,Y,hX,hY,hXNorm,hYNorm⟩ := half_norms ht hc
  obtain ⟨X',Y',hX',hY',hXNorm',hYNorm'⟩ := half_norms ht' hc
  have hWidth := width_for_pair ht ht' (by omega) ha ha' hEq hY hY'
  have hYWidth : 5*(Y+Y') < 12*t+1 := by omega
  rcases hFactor with ⟨q,k,hq,hq2,hk,he⟩ | ⟨q,k,hq,hq2,hk,he⟩
  · have hPow : q^k ∣ 24*t+1 := ⟨5, by rw [he, mul_comm 5]⟩
    have hqd : q ∣ 24*t+1 := (dvd_pow_self q hk.ne').trans hPow
    have hNo : ¬ q ∣ 16*t+1 := by
      intro hqm
      have h := Nat.dvd_sub (dvd_mul_of_dvd_right hqm 3) (dvd_mul_of_dvd_right hqd 2)
      rw [show 3*(16*t+1)-2*(24*t+1)=1 by omega] at h
      exact hq.not_dvd_one h
    have hXN : 24*t+1 ∣ X^2+(16*t+1)^2 := ⟨a*b,by rw [hXNorm]; ring⟩
    have hXN' : 24*t+1 ∣ X'^2+(16*t+1)^2 := ⟨a'*b',by rw [hXNorm']; ring⟩
    have hNarrow : X+X' < q^k := by
      have hXY : X ≤ Y := by omega
      have hXY' : X' ≤ Y' := by omega
      omega
    have hx := narrow_prime_roots hq hq2 hk.ne' hNo hPow hXN hXN' hNarrow
    subst X'
    have hp : (24*t+1)*(a*b)=(24*t+1)*(a'*b') := by
      simpa only [← mul_assoc] using hXNorm.symm.trans hXNorm'
    exact pair_of_diff ht.1 hX hX' (mul_left_cancel₀ (by omega) hp)
  · have hPow : q^k ∣ 12*t+1 := ⟨5, by rw [he, mul_comm 5]⟩
    have hqe : q ∣ 12*t+1 := (dvd_pow_self q hk.ne').trans hPow
    have hNo : ¬ q ∣ 16*t+1 := by
      intro hqm
      have h := Nat.dvd_sub (dvd_mul_of_dvd_right hqe 4) (dvd_mul_of_dvd_right hqm 3)
      rw [show 4*(12*t+1)-3*(16*t+1)=1 by omega] at h
      exact hq.not_dvd_one h
    have hYN : 12*t+1 ∣ Y^2+(16*t+1)^2 := ⟨2*a*b,by rw [hYNorm]; ring⟩
    have hYN' : 12*t+1 ∣ Y'^2+(16*t+1)^2 := ⟨2*a'*b',by rw [hYNorm']; ring⟩
    have hy := narrow_prime_roots hq hq2 hk.ne' hNo hPow hYN hYN' (by omega)
    subst Y'
    have hp : (2*(12*t+1))*(a*b)=(2*(12*t+1))*(a'*b') := by
      simpa only [← mul_assoc] using hYNorm.symm.trans hYNorm'
    exact pair_of_sum ht.2.1 ht'.2.1 hY hY' (mul_left_cancel₀ (by omega) hp)

private theorem smallest_eq_one {a b c t : ℕ} (ht : IsNormalizedMarkovTriple a b c)
    (hc : c=32*t+2) (ht3 : t%3=1) (ha : a<5) : a=1 := by
  have hEven : 2 ∣ c := ⟨16*t+1,by omega⟩
  have hOdd := Nat.odd_iff.mp (odd_of_coprime_even (markov_coprime ht).2.2 hEven)
  have hPos := ht.1
  rcases (show a=1 ∨ a=3 by omega) with he | rfl
  · exact he
  · have hC : c%3=1 := by omega
    have hEq := congrArg (fun z : ℕ => z%3) ht.2.2.2
    change (3^2+b^2+c^2)%3 = (3*3*b*c)%3 at hEq
    have hr : (3*3*b*c)%3=0 := Nat.mod_eq_zero_of_dvd ⟨3*b*c,by ring⟩
    have hMod : (b^2+c^2)%3=0 := by omega
    rw [Nat.add_mod, Nat.pow_mod b, Nat.pow_mod c, hC] at hMod
    rcases (show b%3=0 ∨ b%3=1 ∨ b%3=2 by omega) with h | h | h <;>
      norm_num [h] at hMod

private def supports (t : ℕ) : Prop :=
  ∀ n ∈ ({16*t+1, 24*t+1, 12*t+1} : Finset ℕ),
    2 ≤ n.primeFactors.card ∧ (∀ q ∈ n.primeFactors, q%4=1)

/-- One of the two triples has smallest entry one. -/
def H1 : Prop := ∀ a b c a' b' t : ℕ,
  IsNormalizedMarkovTriple a b c → IsNormalizedMarkovTriple a' b' c →
  c=32*t+2 → 1024 ≤ t → t%3=1 → supports t →
  (a=1 ∨ a'=1) → a=a' ∧ b=b'

/-- Both smallest entries are at least five and neither shifted factor has the special form. -/
def H2 : Prop := ∀ a b c a' b' t : ℕ,
  IsNormalizedMarkovTriple a b c → IsNormalizedMarkovTriple a' b' c →
  c=32*t+2 → 1024 ≤ t → t%3=1 → supports t →
  5 ≤ a → 5 ≤ a' → ¬ smallCofactor t → a=a' ∧ b=b'

theorem main : H1 → H2 →
    OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro hOne hTwo a b c a' b' t ht ht' hc htLarge ht3 hs
  by_cases hSmall : a<5 ∨ a'<5
  · have h := hSmall.elim (fun ha => Or.inl (smallest_eq_one ht hc ht3 ha))
      (fun ha' => Or.inr (smallest_eq_one ht' hc ht3 ha'))
    exact hOne a b c a' b' t ht ht' hc htLarge ht3 hs h
  · by_cases hf : smallCofactor t
    · exact uniqueness_small_cofactor ht ht' hc htLarge (by omega) (by omega) hf
    · exact hTwo a b c a' b' t ht ht' hc htLarge ht3 hs (by omega) (by omega) hf

end OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1_H2_R1_H2_R1_H2_R1
