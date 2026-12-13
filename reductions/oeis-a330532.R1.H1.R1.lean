import OMAReductions.R_oeis_a330532_R1

/-!
# A dyadic estimate for the triangular index problem

Credit to Sudharsan Rajendiran, Jaroslav Krizek and @Ciphore (#112228).
The final totient computation for Mersenne indices uses the sufficient
conditions in OEIS A066175. Here we prove they suffice for every index
of this form under the triangular multiperfect hypothesis.

Let the even member of the consecutive pair be 2Au with A a power of two
and u odd. Write v for the odd member, m=uv and σ(m)=A R. The key estimate
is σ(m)^4 ≤ T (512 m / 315)^4 with T the odd part of σ(m), dividing R.
For p ≥ 5 each local divisor sum with an odd factor ≥ 3 pays for its own
fourth power ratio since (5/4)^4 < 3. Pure power-of-two sums come only
from simple Mersenne primes. Their product of ratios is bounded by
(4/3)(8/7)(16/15), reserving the first factor also for higher powers of 3.

When u=1 and v=2A−1 this forces R=2 or 3 for A>1. In the other orientation
u=1 is impossible by the sum of odd divisors. When u>1, R³ ≤ (5u²)^4
and v divides (u−1)R or (u+1)R. The two remaining searches are finite
for each odd u, with no uniform bound on u proved here.
-/
namespace OMA.R_oeis_a330532_R1_H1_R1
open Finset ArithmeticFunction

set_option maxHeartbeats 850000 in
private lemma weight109_tail (T : Finset ℕ)
    (hp : ∀ p ∈ T, ∃ d : ℕ, p + 1 = 2 ^ d)
    (n : ℕ) (hn : 0 < n) (hl : ∀ p ∈ T, n ≤ p + 1) :
    1 - 2 / (n : ℚ) ≤ ∏ p ∈ T, (p : ℚ) / (p + 1) := by
  induction T using Finset.induction_on_min generalizing n with
  | empty =>
    rw [prod_empty]
    exact sub_le_self _ (by positivity)
  | insert p T hlt ih =>
    have hm := hl p (mem_insert_self ..)
    obtain ⟨d, hd⟩ := hp p (mem_insert_self ..)
    have ht : ∀ q ∈ T, ∃ e : ℕ, q + 1 = 2 ^ e :=
      fun q hq => hp q (mem_insert_of_mem hq)
    have hs : ∀ q ∈ T, 2 * (p + 1) ≤ q + 1 := by
      intro q hq
      obtain ⟨e, he⟩ := ht q hq
      have hde : d < e := by
        apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        rw [← hd, ← he]
        exact Nat.succ_lt_succ (hlt q hq)
      rw [hd, he, mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide) hde
    have hstep := ih ht (2 * (p + 1)) (by omega) hs
    push_cast at hstep
    rw [prod_insert (show p ∉ T from fun h => (lt_irrefl _) (hlt p h))]
    calc
      1 - 2 / (n : ℚ) ≤ 1 - 2 / ((p : ℚ) + 1) := by
        exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by exact_mod_cast hm)) _
      _ ≤ (p : ℚ) / (p + 1) * (1 - 2 / (2 * ((p : ℚ) + 1))) := by
        field_simp
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hstep (by positivity)

set_option maxHeartbeats 850000 in
private lemma weight109 (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ Odd p) :
    ∃ w : ℕ → ℚ, (∀ p ∈ S, 1 ≤ w p) ∧
      (∀ p ∈ S, (∃ d : ℕ, p + 1 = 2 ^ d) → ((p : ℚ) + 1) / p ≤ w p) ∧
      (∏ p ∈ S, w p) ≤ (512 : ℚ) / 315 := by
  classical
  let P := fun p : ℕ => ∃ d : ℕ, p + 1 = 2 ^ d
  let W := fun p : ℕ => ((p : ℚ) + 1) / p
  have hW (p : ℕ) (hp : 0 < p) : 1 ≤ W p := by
    dsimp [W]
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
  refine ⟨fun p => if P p then W p else 1, ?_, ?_, ?_⟩
  · intro p hp
    change 1 ≤ if P p then W p else 1
    split
    · exact hW p (hs p hp).1.pos
    · exact le_rfl
  · intro p _ h
    change W p ≤ if P p then W p else 1
    rw [if_pos (show P p from h)]
  rw [← prod_filter]
  let F := S.filter P
  let T := (F.erase 3).erase 7
  have hF (p : ℕ) (hp : p ∈ T) : p ∈ F :=
    (mem_erase.mp (mem_erase.mp hp).2).2
  have hP (p : ℕ) (hp : p ∈ T) : P p := (mem_filter.mp (hF p hp)).2
  have hl (p : ℕ) (hp : p ∈ T) : 32 ≤ p + 1 := by
    obtain ⟨d, hd⟩ := hP p hp
    by_cases h : 5 ≤ d
    · rw [hd]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hprime := (hs p (mem_filter.mp (hF p hp)).1).1
    have hp2 := hprime.two_le
    have hp7 := (mem_erase.mp hp).1
    have hp3 := (mem_erase.mp (mem_erase.mp hp).2).1
    have hp15 : p ≠ 15 := fun he => (by decide : ¬ Nat.Prime 15) (he ▸ hprime)
    interval_cases d <;> norm_num at hd <;> omega
  have htail : (∏ p ∈ T, W p) ≤ (16 : ℚ) / 15 := by
    have hi := weight109_tail T hP 32 (by decide) hl
    calc
      (∏ p ∈ T, W p) = 1 / (∏ p ∈ T, (p : ℚ) / (p + 1)) := by
        rw [one_div, ← prod_inv_distrib]
        simp only [W, inv_div]
      _ ≤ 1 / (1 - 2 / (32 : ℚ)) := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hi)
      _ = _ := by norm_num
  calc
    (∏ p ∈ F, W p) ≤ ∏ p ∈ insert 3 (insert 7 T), W p := by
      apply prod_le_prod_of_subset_of_one_le
      · intro p hp
        simp only [mem_insert, T, mem_erase, hp]
        tauto
      · intro p _
        dsimp [W]
        positivity
      · intro p hp hpf
        apply hW
        simp only [mem_insert, T, mem_erase, hpf, and_false, or_false] at hp
        omega
    _ = (4 : ℚ) / 3 * (8 / 7 * ∏ p ∈ T, W p) := by
      rw [prod_insert (by simp [T]), prod_insert (by simp [T])]
      norm_num [W]
    _ ≤ 4 / 3 * (8 / 7 * (16 / 15 : ℚ)) := by gcongr
    _ = _ := by norm_num

set_option maxHeartbeats 850000 in
private lemma oddLength109 {p n d : ℕ} (hp : 1 < p) (ho : Odd p) (hn : Odd n)
    (hd : (∑ i ∈ range n, p ^ i) ∣ 2 ^ d) : n ≤ 1 := by
  have hodd : Odd (∑ i ∈ range n, p ^ i) := by
    rw [odd_sum_iff_odd_card_odd]
    simpa [ho.pow] using hn
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hk0 : k = 0 := by
    by_contra hk0
    rw [hk] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_two.pow_of_ne_zero hk0)
  calc
    n = ∑ _i ∈ range n, 1 := by simp
    _ ≤ ∑ i ∈ range n, p ^ i := sum_le_sum fun i _ => one_le_pow₀ hp.le
    _ = 1 := by rw [hk, hk0, pow_zero]

set_option maxHeartbeats 850000 in
private lemma pureBlock109 {p e d : ℕ} (hp : Nat.Prime p) (ho : Odd p) (he : 0 < e)
    (hs : sigma 1 (p ^ e) = 2 ^ d) : e = 1 := by
  rw [sigma_one_apply_prime_pow hp] at hs
  obtain ⟨m, hm⟩ : Even (e + 1) := by
    by_contra h
    have := oddLength109 hp.one_lt ho (Nat.not_even_iff_odd.mp h) (dvd_of_eq hs)
    omega
  rw [hm, sum_range_add, show (∑ i ∈ range m, p ^ (m + i)) =
      p ^ m * ∑ i ∈ range m, p ^ i by simp_rw [pow_add, mul_sum],
      ← one_add_mul] at hs
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
  · have hd : 1 + p ^ m ∣ 2 ^ d := hs ▸ dvd_mul_right _ _
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hlarge : 1 < p ^ m := one_lt_pow₀ hp.one_lt (by omega)
    obtain ⟨a, ha⟩ : Odd (p ^ k) := ho.pow
    rw [hk, pow_add, ha, show 1 + (2 * a + 1) * (2 * a + 1) =
        4 * (a * a + a) + 2 by ring] at hb
    rw [hk, pow_add, ha] at hlarge
    rcases b with _ | _ | b
    · norm_num at hb
      omega
    · norm_num at hb
      nlinarith
    · rw [pow_succ, pow_succ] at hb
      omega
  · have hd : (∑ i ∈ range m, p ^ i) ∣ 2 ^ d := hs ▸ dvd_mul_left _ _
    have := oddLength109 hp.one_lt ho hodd hd
    omega

set_option maxHeartbeats 850000 in
private lemma local109 {p e d t : ℕ} {w : ℚ} (hp : Nat.Prime p) (ho : Odd p)
    (he : 0 < e) (hw : 1 ≤ w) (hw' : (∃ b : ℕ, p + 1 = 2 ^ b) → ((p : ℚ) + 1) / p ≤ w)
    (ht : Odd t) (hs : sigma 1 (p ^ e) = 2 ^ d * t) :
    (sigma 1 (p ^ e) : ℚ) ^ 4 ≤ (t : ℚ) * (w * (p : ℚ) ^ e) ^ 4 := by
  have hpQ : 1 < (p : ℚ) := by exact_mod_cast hp.one_lt
  by_cases ht1 : t = 1
  · subst t
    rw [mul_one] at hs
    have he1 := pureBlock109 hp ho he hs
    rw [he1, sigma_one_apply_prime_pow hp, geom_sum_two] at hs ⊢
    rw [Nat.cast_add, Nat.cast_one, one_mul, pow_one]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by linarith : 0 < (p : ℚ))).mp
      (hw' ⟨d, hs⟩)) _
  have ht3 : (3 : ℚ) ≤ t := by
    have : 3 ≤ t := by obtain ⟨a, ha⟩ := ht; omega
    exact_mod_cast this
  have hratio : (p : ℚ) ≤ (5 / 4 : ℚ) * w * (p - 1 : ℚ) := by
    by_cases h3 : p = 3
    · subst p
      have := hw' ⟨2, rfl⟩
      norm_num at this ⊢
      linarith
    · have hp5 : (5 : ℚ) ≤ p := by
        have : 5 ≤ p := by
          have := hp.two_le
          obtain ⟨a, ha⟩ := ho
          omega
        exact_mod_cast this
      nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hpQ.le)]
  have hsum : (sigma 1 (p ^ e) : ℚ) * (p - 1 : ℚ) = (p : ℚ) ^ e * p - 1 := by
    rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
    simp_rw [Nat.cast_pow]
    rw [geom_sum_mul, pow_succ]
  have hbound : (sigma 1 (p ^ e) : ℚ) ≤ (5 / 4 : ℚ) * (w * (p : ℚ) ^ e) := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hpQ)
    rw [hsum]
    linarith [mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ (p : ℚ) ^ e)]
  calc
    _ ≤ ((5 / 4 : ℚ) * (w * (p : ℚ) ^ e)) ^ 4 := pow_le_pow_left₀ (by positivity) hbound _
    _ = (5 / 4 : ℚ) ^ 4 * (w * (p : ℚ) ^ e) ^ 4 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

set_option maxHeartbeats 850000 in
private lemma odd109 (n : ℕ) (hn : 0<n) : ∃ d t : ℕ, Odd t ∧ n=2^d*t := by
  let d := n.factorization 2
  obtain ⟨t,ht⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr (le_refl d)
  refine ⟨d,t,Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr ?_),ht⟩
  intro hd
  have h : 2^(d+1) ∣ n := by rw [pow_succ]; exact (Nat.mul_dvd_mul_left _ hd).trans (dvd_of_eq ht.symm)
  exact Nat.not_succ_le_self _ ((Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp h)

set_option maxHeartbeats 850000 in
private lemma product109 {m : ℕ} (ho : Odd m)
    (w : ℕ → ℚ) (hw : ∀ p ∈ m.primeFactors, 1 ≤ w p)
    (hb : (∏ p ∈ m.primeFactors, w p) ≤ (512:ℚ)/315)
    (hlocal : ∀ p ∈ m.primeFactors, ∀ d t : ℕ, Odd t → sigma 1 (p^m.factorization p)=2^d*t →
      (sigma 1 (p^m.factorization p) : ℚ)^4 ≤ (t:ℚ)*(w p*(p:ℚ)^m.factorization p)^4) :
    ∃ T : ℕ, Odd T ∧ T ∣ sigma 1 m ∧ (sigma 1 m : ℚ)^4 ≤ (T:ℚ)*((512:ℚ)/315*m)^4 := by
  let s (p : ℕ) := sigma 1 (p^m.factorization p)
  have he (p) (hp : p ∈ m.primeFactors) := odd109 (s p)
    (sigma_pos_iff.mpr (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _))
  choose! d t ht ht' using he
  have hs : (∏ p ∈ m.primeFactors,s p) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) ho.pos.ne').symm
  have hodd (S : Finset ℕ) (hS : S ⊆ m.primeFactors) : Odd (∏ p ∈ S,t p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [prod_insert hp]
      exact (ht p (hS (mem_insert_self _ _))).mul (ih ((subset_insert _ _).trans hS))
  refine ⟨_,hodd _ (Subset.refl _),?_,?_⟩
  · rw [← hs]
    exact prod_dvd_prod_of_dvd _ _ fun p hp => dvd_of_mul_left_eq _ (ht' p hp).symm
  have hprod : (∏ p ∈ m.primeFactors,(s p:ℚ)^4) ≤
      ∏ p ∈ m.primeFactors,(t p:ℚ)*(w p*(p:ℚ)^m.factorization p)^4 :=
    prod_le_prod (fun _ _ => by positivity) fun p hp => hlocal p hp _ _ (ht p hp) (ht' p hp)
  have hn : (∏ p ∈ m.primeFactors, (p:ℚ)^m.factorization p) = m := by
    exact_mod_cast Nat.prod_factorization_pow_eq_self ho.pos.ne'
  rw [prod_mul_distrib,prod_pow,prod_pow,prod_mul_distrib,hn,← Nat.cast_prod,hs,
    ← Nat.cast_prod] at hprod
  have hnon : 0 ≤ ∏ p ∈ m.primeFactors,w p := prod_nonneg fun p hp => zero_le_one.trans (hw p hp)
  exact hprod.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hb (by positivity)) _) (by positivity))

set_option maxHeartbeats 850000 in
private lemma ratio109 {m A K T : ℕ} (ha : 0<A) (hk : 0<K) (hm : m<2*A)
    (ht : Odd T) (hd : T ∣ K) (hb : ((A:ℚ)*K)^4 ≤ (T:ℚ)*((512:ℚ)/315*m)^4) : K≤3 := by
  have hT : 0 < (T:ℚ) := by exact_mod_cast ht.pos
  have hA : 0 < (A:ℚ) := by exact_mod_cast ha
  have hK : 0 < (K:ℚ) := by exact_mod_cast hk
  have hu : (K:ℚ)^4 ≤ T*((1024:ℚ)/315)^4 := by
    apply le_of_mul_le_mul_left _ (show 0 < (A:ℚ)^4 by positivity)
    rw [← mul_pow]
    apply hb.trans
    rw [mul_left_comm,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith [show (m:ℚ)<2*A by exact_mod_cast hm]) _) hT.le
  have hl : K<5 := by
    have hx : (T:ℚ) ≤ K := by exact_mod_cast Nat.le_of_dvd hk hd
    have hc : (K:ℚ)^3 ≤ ((1024:ℚ)/315)^4 := by
      apply le_of_mul_le_mul_left _ hK
      rw [← pow_succ']
      exact hu.trans (mul_le_mul_of_nonneg_right hx (by positivity))
    by_contra! h
    have h5 : (5:ℚ)≤K := by exact_mod_cast h
    norm_num at hc
    linarith only [hc,pow_le_pow_left₀ (by norm_num : (0:ℚ)≤5) h5 3]
  by_contra! h
  obtain rfl : K=4 := by omega
  have ht1 : T=1 := by
    have hc : Nat.Coprime 4 T := (Nat.coprime_two_left.mpr ht).pow_left 2
    exact Nat.eq_one_of_dvd_coprimes hc hd (dvd_refl T)
  subst T
  norm_num at hu

-- The fixed-point criterion for these two multipliers comes from the OEIS A066175 comment.
set_option maxHeartbeats 850000 in
private lemma totient109 {a h K : ℕ} (ha : 1 ≤ a) (hh : h + 1 = 2 ^ (a + 1))
    (hk : K = 2 ∨ K = 3) (he : sigma 1 h = 2 ^ a * K) :
    sigma 1 (Nat.totient (sigma 1 h)) = h := by
  have hφ : Nat.totient (2 ^ a * K) = 2 ^ a := by
    rcases hk with rfl | rfl
    · rw [← pow_succ, Nat.totient_prime_pow_succ Nat.prime_two]
      exact Nat.mul_one _
    · have hc : Nat.Coprime (2 ^ a) 3 := (show Nat.Coprime 2 3 by decide).pow_left a
      rw [Nat.totient_mul hc, Nat.totient_prime_pow Nat.prime_two ha,
        Nat.totient_prime Nat.prime_three, show (2 : ℕ) - 1 = 1 by rfl, mul_one,
        show (3 : ℕ) - 1 = 2 by rfl, ← pow_succ, Nat.sub_add_cancel ha]
  rw [he, hφ, sigma_one_apply_prime_pow Nat.prime_two]
  have hg := geom_sum_mul_add (1 : ℕ) (a + 1)
  rw [mul_one, show (1 : ℕ) + 1 = 2 by rfl, ← hh] at hg
  exact Nat.add_right_cancel hg

set_option maxHeartbeats 850000 in
private lemma link109 {m a : ℕ} (ho : Odd m) (hd : 2^a*m ∣ sigma 1 (2^a*m)) :
    ∃ R T : ℕ, 0<R ∧ sigma 1 m=2^a*R ∧ m ∣ (2*2^a-1)*R ∧ Odd T ∧ T ∣ R ∧
      (((2^a:ℕ):ℚ)*R)^4 ≤ (T:ℚ)*((512:ℚ)/315*m)^4 := by
  have hp : 0<2^a := by positivity
  have hs : sigma 1 (2^a)+1=2*2^a := by
    rw [sigma_one_apply_prime_pow Nat.prime_two,← pow_succ']
    simpa only [one_add_one_eq_two,mul_one] using geom_sum_mul_add (1:ℕ) (a+1)
  have hoc : Odd (2*2^a-1) := ⟨2^a-1,by omega⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_two_left.mpr ho).pow_left _),
    show sigma 1 (2^a)=2*2^a-1 by omega] at hd
  obtain ⟨R,hr⟩ := ((Nat.coprime_two_left.mpr hoc).pow_left a).dvd_of_dvd_mul_left
    ((dvd_mul_right _ _).trans hd)
  have hrp : 0<R := Nat.pos_of_ne_zero fun h => (sigma_pos_iff.mpr ho.pos).ne' (by rw [hr,h,mul_zero])
  rw [hr,mul_left_comm (2*2^a-1),Nat.mul_dvd_mul_iff_left hp] at hd
  have hpr (p) (hq : p ∈ m.primeFactors) : p.Prime ∧ Odd p :=
    ⟨Nat.prime_of_mem_primeFactors hq,ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)⟩
  obtain ⟨w,hw,hw',hb⟩ := weight109 _ hpr
  obtain ⟨T,ht,hdT,hbT⟩ := product109 ho w hw hb (by
    intro p hq d t hodd he
    have hpos : 1 ≤ m.factorization p := ((hpr p hq).1.pow_dvd_iff_le_factorization ho.pos.ne').mp
      (by rw [pow_one];exact Nat.dvd_of_mem_primeFactors hq)
    exact local109 (hpr p hq).1 (hpr p hq).2 hpos (hw p hq) (hw' p hq) hodd he)
  rw [hr] at hdT hbT
  rw [Nat.cast_mul] at hbT
  exact ⟨R,T,hrp,hr,hd,ht,((Nat.coprime_two_left.mpr ht).symm.pow_right a).dvd_of_dvd_mul_left hdT,hbT⟩

set_option maxHeartbeats 850000 in
private lemma mersenne109 {a m : ℕ} (ho : Odd m) (hm : m+1=2*2^a)
    (hd : 2^a*m ∣ sigma 1 (2^a*m)) : sigma 1 (Nat.totient (sigma 1 m))=m := by
  by_cases h : a=0
  · simp [h] at hm
    simp [hm]
  have ha : 1≤a := by omega
  have hp : 2≤2^a := by simpa using Nat.pow_le_pow_right (by decide : 0<2) ha
  obtain ⟨R,T,hr,he,_,ht,htr,hb⟩ := link109 ho hd
  have hk := ratio109 (by omega : 0<2^a) hr (by omega : m<2*2^a) ht htr hb
  have hle : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self m ho.pos.ne')
  have hn : R≠1 := by intro hh;rw [he,hh,mul_one] at hle;omega
  exact totient109 ha (by rw [pow_succ'];exact hm) (by omega : R=2 ∨ R=3) he

set_option maxHeartbeats 850000 in
private lemma cut109 {A u v R : ℕ} (ha : 0 < A) (hu : 0 < u) (hv : 0 < v) (hr : 0 < R)
    (hd : v ∣ (2*A-1)*R) (he : 2*A*u = v+1 ∨ v = 2*A*u+1)
    (hb : ((A:ℚ)*R)^4 ≤ (R:ℚ)*((512:ℚ)/315*(u*v:ℕ))^4) :
    (R^3 ≤ (5*u^2)^4) ∧ (2*A*u = v+1 → v ∣ (u-1)*R) ∧ (v = 2*A*u+1 → v ∣ (u+1)*R) := by
  constructor
  · have hvle : v ≤ 3*A*u := by
      have hau : 0 < A*u := Nat.mul_pos ha hu
      rcases he with h | h <;> nlinarith
    have huv : u*v ≤ 3*A*u^2 := calc
      u*v ≤ u*(3*A*u) := Nat.mul_le_mul_left u hvle
      _ = 3*A*u^2 := by ring
    have hq : ((u*v : ℕ) : ℚ) ≤ 3*A*(u:ℚ)^2 := by exact_mod_cast huv
    have hscale : (512:ℚ)/315*(u*v:ℕ) ≤ (A:ℚ)*(5*(u:ℚ)^2) := by
      linarith [show (0:ℚ) < (u*v:ℕ) by positivity]
    have hR : (R:ℚ)^3 ≤ (5*(u:ℚ)^2)^4 := by
      apply le_of_mul_le_mul_left _ (show 0 < (R:ℚ)*(A:ℚ)^4 by positivity)
      calc
        (R:ℚ)*(A:ℚ)^4*(R:ℚ)^3 = ((A:ℚ)*R)^4 := by ring
        _ ≤ (R:ℚ)*((512:ℚ)/315*(u*v:ℕ))^4 := hb
        _ ≤ (R:ℚ)*((A:ℚ)*(5*(u:ℚ)^2))^4 := by gcongr
        _ = (R:ℚ)*(A:ℚ)^4*(5*(u:ℚ)^2)^4 := by ring
    exact_mod_cast hR
  · have hsum : (2*A-1)*u + u = 2*A*u := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    have hsub : v ∣ (v - (2*A-1)*u)*R := by
      rw [Nat.sub_mul, mul_right_comm (2*A-1) u R]
      exact Nat.dvd_sub (dvd_mul_right v R) (dvd_mul_of_dvd_left hd u)
    constructor
    · intro h
      rwa [show v - (2*A-1)*u = u-1 by omega] at hsub
    · intro h
      rwa [show v - (2*A-1)*u = u+1 by omega] at hsub

set_option maxHeartbeats 850000 in
private lemma plus109 {A v R : ℕ} (ha : 0<A) (hv : v=2*A+1) (hd : v ∣ 2*R)
    (hs : sigma 1 v=A*R) : False := by
  have ho : Odd v := ⟨A,hv⟩
  have hdR : v ∣ R := (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hd
  by_cases hA : A=1
  · subst A
    subst v
    change sigma 1 3 = 1*R at hs
    rw [show sigma 1 3 = 4 by decide,one_mul] at hs
    subst R
    exact (by decide : ¬3 ∣ 4) hdR
  have hr : 0<R := Nat.pos_of_mul_pos_left (hs ▸ sigma_pos_iff.mpr ho.pos)
  have hsub : v.divisors ⊆ (range (A+1)).image (fun i => 2*i+1) := by
    intro d h
    have hdiv := (Nat.mem_divisors.mp h).1
    have hle := Nat.le_of_dvd ho.pos hdiv
    obtain ⟨i,rfl⟩ := ho.of_dvd_nat hdiv
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  have hb : sigma 1 v ≤ (A+1)^2 := by
    rw [sigma_one_apply]
    refine (sum_le_sum_of_subset (f := id) hsub).trans_eq ?_
    rw [sum_image (by intro i _ j _ hij; dsimp at hij; omega)]
    simp only [id_eq]
    rw [sum_add_distrib,← mul_sum,mul_comm 2,sum_range_id_mul_two,
      sum_const,card_range,smul_eq_mul,Nat.add_sub_cancel,mul_one]
    ring
  have hlo := Nat.mul_le_mul_left A (Nat.le_of_dvd hr hdR)
  rw [hs] at hb
  rw [hv] at hlo
  have h2 : 2≤A := by omega
  nlinarith [Nat.mul_le_mul_left A h2]

set_option maxHeartbeats 850000 in
private lemma pair109 {h : ℕ} (hp : 0<h) :
    ∃ a u v : ℕ, Odd u ∧ Odd v ∧ h*(h+1)/2=2^a*(u*v) ∧
      ((h=v ∧ v+1=2*2^a*u) ∨ (h=2*2^a*u ∧ v=2*2^a*u+1)) := by
  rcases Nat.even_or_odd h with he|ho
  · obtain ⟨k,hk⟩ := even_iff_two_dvd.mp he
    obtain ⟨a,u,hu,hku⟩ := odd109 k (by omega)
    rw [hku,← mul_assoc] at hk
    refine ⟨a,u,h+1,hu,⟨k,by rw [hku,hk,mul_assoc]⟩,?_,Or.inr ⟨hk,by rw [hk]⟩⟩
    rw [show h*(h+1)=2*(2^a*(u*(h+1))) by rw [hk];ring,Nat.mul_div_cancel_left _ (by decide)]
  · obtain ⟨k,hk⟩ := even_iff_two_dvd.mp (show Even (h+1) from by obtain ⟨l,hl⟩ := ho;exact ⟨l+1,by omega⟩)
    obtain ⟨a,u,hu,hku⟩ := odd109 k (by omega)
    rw [hku,← mul_assoc] at hk
    refine ⟨a,u,h,hu,ho,?_,Or.inl ⟨rfl,hk⟩⟩
    rw [show h*(h+1)=2*(2^a*(u*h)) by rw [hk];ring,Nat.mul_div_cancel_left _ (by decide)]

set_option maxHeartbeats 850000 in
private lemma index109 {a u : ℕ} (ho : Odd u) :
    sigma 1 (2*2^a*u)=(4*2^a-1)*sigma 1 u := by
  rw [← pow_succ',isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_two_left.mpr ho).pow_left _),
    sigma_one_apply_prime_pow Nat.prime_two]
  have hg := geom_sum_mul_add (1:ℕ) (a+1+1)
  rw [mul_one,one_add_one_eq_two,pow_succ' _ (a+1),pow_succ' _ a] at hg
  congr 1
  omega

/-- Odd index v. The even neighbor is 2Au with A dyadic. -/
def H1 : Prop :=
  ∀ u : ℕ, 3≤u → Odd u → ∀ R ∈ Icc 1 ((5*u^2)^4), R^3 ≤ (5*u^2)^4 →
    ∀ v ∈ ((u-1)*R).divisors, Odd v →
      let A := (v+1)/(2*u)
      v+1=2*A*u → (∃ a : ℕ, A=2^a) →
      u*v ∣ (2*A-1)*R → sigma 1 (u*v)=A*R → sigma 1 (Nat.totient (sigma 1 v))=v

/-- Even index v−1. Compute its divisor sum from the odd part u. -/
def H2 : Prop :=
  ∀ u : ℕ, 3≤u → Odd u → ∀ R ∈ Icc 1 ((5*u^2)^4), R^3 ≤ (5*u^2)^4 →
    ∀ v ∈ ((u+1)*R).divisors, Odd v →
      let A := (v-1)/(2*u)
      v=2*A*u+1 → (∃ a : ℕ, A=2^a) →
      u*v ∣ (2*A-1)*R → sigma 1 (u*v)=A*R → sigma 1 (Nat.totient ((4*A-1)*sigma 1 u))=v-1

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → OMA.R_oeis_a330532_R1.H1 := by
  intro h1 h2 h hp hn
  have hs (n : ℕ) : OMA.S_oeis_a330532.sigma n=sigma 1 n := (sigma_one_apply n).symm
  rw [hs,hs]
  have hd := hn.2
  rw [hs] at hd
  obtain ⟨a,u,v,hu,hv,he,hc⟩ := pair109 hp
  rw [he] at hd
  have ha : 0<2^a := by positivity
  obtain ⟨R,T,hr,hsig,hm,ht,htr,hb⟩ := link109 (hu.mul hv) hd
  have htv : (T:ℚ) ≤ R := by exact_mod_cast Nat.le_of_dvd hr htr
  obtain ⟨hrb,hmin,hplus⟩ := cut109 ha hu.pos hv.pos hr ((dvd_mul_left v u).trans hm)
    (hc.imp (fun h => h.2.symm) (fun h => h.2))
    (hb.trans (mul_le_mul_of_nonneg_right htv (by positivity)))
  have hmem := mem_Icc.mpr ⟨hr,(Nat.le_self_pow (by decide : 3≠0) R).trans hrb⟩
  have hpu := hu.pos
  have hou := Nat.odd_iff.mp hu
  rcases hc with ⟨rfl,hh⟩|⟨rfl,hh⟩
  · by_cases hue : u=1
    · subst u
      rw [one_mul] at hd
      rw [mul_one] at hh
      exact mersenne109 hv hh hd
    have hm' := Nat.mem_divisors.mpr ⟨hmin hh.symm,Nat.mul_ne_zero (by omega) hr.ne'⟩
    specialize h1 u (by omega) hu R hmem hrb _ hm' hv
    have hw : (h+1)/(2*u)=2^a := Nat.div_eq_of_eq_mul_right (by positivity) (by rw [hh];ring)
    dsimp only at h1
    rw [hw] at h1
    exact h1 hh ⟨a,rfl⟩ hm hsig
  · have hdv := hplus hh
    by_cases hue : u=1
    · subst u
      rw [one_mul] at hsig
      rw [mul_one] at hh
      exact (plus109 ha hh hdv hsig).elim
    have hm' := Nat.mem_divisors.mpr ⟨hdv,Nat.mul_ne_zero (by omega) hr.ne'⟩
    specialize h2 u (by omega) hu R hmem hrb _ hm' hv
    have hv' : v-1=2*2^a*u := by omega
    have hw : (v-1)/(2*u)=2^a := Nat.div_eq_of_eq_mul_right (by positivity) (by rw [hv'];ring)
    dsimp only at h2
    rw [hw] at h2
    rw [index109 hu, h2 hh ⟨a,rfl⟩ hm hsig,hv']

end OMA.R_oeis_a330532_R1_H1_R1

