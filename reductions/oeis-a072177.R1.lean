import OMAStatements.S_oeis_a072177
import Mathlib

-- Reduction oeis-a072177.R1
-- Credit: @para1lel
/-!
For any fixed r, indices whose factorial contains at most r threes have
upper Banach density zero (`sparse_threes`). We remove the trailing zeros
and work modulo 5^d. Two base-five words separated by a sufficiently long
zero gap have multiplicative stripped factorials at this precision. Varying
an isolated digit from 0 to 2 gives a generator of the unit group. This
produces an explicit variance contraction on aligned intervals. We bound
the mean of 2^(-number of threes) by grouping digits in decimal pairs.

The two open estimates H1 and H2 ask for further decay of this sum at
precisions 200m and 400m on intervals of length 25^m. The first estimate
starts at the precision controlled by the unconditional result. Together
they imply that the total weight is too small for any single exception.
The separate finite proof `initial` checks all k through 32768. Its packed
decimal digit counts and factorial windows adapt my A072178 proof (#292605).
-/
namespace OMA.R_oeis_a072177_R1
open Finset

def H1 : Prop :=
  ∀ m q : ℕ, 3 ≤ m → 1 ≤ q → q < 25 →
    let L := 5^(2*m)
    let t := Nat.log 5 m / 24
    let W := fun d : ℕ => ∑ i ∈ Finset.range L,
      let f := (q*L+i).factorial
      (1/2:ℝ) ^ ((Nat.digits 10 ((f/10^padicValNat 5 f) % 10^d)).count 3)
    2^18 * 5^m * (49/50:ℝ)^t * W (200*m) ≤ W (2*t)

def H2 : Prop :=
  ∀ m q : ℕ, 3 ≤ m → 1 ≤ q → q < 25 →
    let L := 5^(2*m)
    let W := fun d : ℕ => ∑ i ∈ Finset.range L,
      let f := (q*L+i).factorial
      (1/2:ℝ) ^ ((Nat.digits 10 ((f/10^padicValNat 5 f) % 10^d)).count 3)
    2^18 * (5:ℝ)^m * W (400*m) ≤ W (200*m)

private theorem five_prime : Nat.Prime 5 := by decide
private instance : Fact (Nat.Prime 5) := ⟨five_prime⟩

private def e (n : ℕ) := padicValNat 5 n.factorial
private def u (n : ℕ) := n / 5 ^ padicValNat 5 n
private def F (n : ℕ) := n.factorial / 10 ^ e n

private lemma e_step (n : ℕ) : e (n+1) = padicValNat 5 (n+1) + e n := by
  unfold e
  rw [Nat.factorial_succ,padicValNat.mul (by omega) (Nat.factorial_pos _).ne']

lemma e_five (n : ℕ) : e (5*n) = e n + n := by
  unfold e
  simp only [← Nat.factorization_def _ five_prime,Nat.factorization_factorial_mul five_prime]

private lemma e_bound (n : ℕ) : 4 * e n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n
    · simp [e]
    by_cases h : 5 ∣ n+1
    · obtain ⟨m,hm⟩ := h
      rw [hm,e_five]
      have := ih m (by omega)
      omega
    rw [e_step,padicValNat.eq_zero_of_not_dvd h,zero_add]
    exact (ih n (by omega)).trans (by omega)

private lemma even_room (n : ℕ) : 2^(n/2) ∣ n.factorial := by
  apply dvd_trans _ (Nat.factorial_dvd_factorial (show 2 * (n/2) ≤ n by omega))
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_pos _).ne',
    Nat.factorization_factorial_mul Nat.prime_two]
  omega

private lemma strip_eq (n : ℕ) : 10^e n * F n = n.factorial := by
  apply Nat.mul_div_cancel'
  rw [show (10:ℕ) = 2*5 by decide,mul_pow]
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 5)).pow_right _)
  · exact Nat.pow_dvd_of_le_of_pow_dvd (by have := e_bound n; omega) (even_room n)
  exact pow_padicValNat_dvd

private lemma strip_u (n : ℕ) : 2^e n * F n = u n.factorial := by
  apply Nat.eq_div_of_mul_eq_right (by positivity)
  change 5^e n * (2^e n * F n) = n.factorial
  rw [←mul_assoc,←mul_pow,show (5:ℕ)*2 = 10 by decide,strip_eq]

private lemma unit5 {m : ℕ} (hm : 0 < m) : Nat.Coprime (u m) 5 := by
  rw [Nat.coprime_comm,five_prime.coprime_iff_not_dvd]
  unfold u
  rw [Nat.dvd_div_iff_mul_dvd pow_padicValNat_dvd,← pow_succ,padicValNat_dvd_iff_le hm.ne']
  omega

private lemma F_unit (n : ℕ) : (F n).Coprime 5 := by
  have h := unit5 (Nat.factorial_pos n)
  rw [← strip_u] at h
  exact (Nat.coprime_mul_iff_left.mp h).2

private lemma F_even {n d : ℕ} (hn : 4*d ≤ n) : 2^d ∣ F n := by
  have h : 2^(e n + d) ∣ n.factorial :=
    Nat.pow_dvd_of_le_of_pow_dvd (by have := e_bound n; omega) (even_room n)
  rw [←strip_eq n,pow_add,show (10:ℕ) = 2*5 by decide,mul_pow,mul_assoc] at h
  exact (((Nat.Coprime.pow_left d (by decide : Nat.Coprime 2 5)).pow_right (e n)).dvd_mul_left).mp
    (Nat.dvd_of_mul_dvd_mul_left (by positivity) h)

private lemma u_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : u (m*n) = u m*u n := by
  unfold u
  rw [padicValNat.mul hm.ne' hn.ne',pow_add]
  symm
  apply Nat.eq_div_of_mul_eq_right (by positivity)
  rw [mul_mul_mul_comm,Nat.mul_div_cancel' pow_padicValNat_dvd,Nat.mul_div_cancel' pow_padicValNat_dvd]

private lemma local_unit {x i r d : ℕ} (hd : 0 < d) (hx : 5^(r+d) ∣ x)
    (hi : 0 < i) (hr : i < 5^r) :
    padicValNat 5 (x+i) = padicValNat 5 i ∧ u (x+i) ≡ u i [MOD 5^d] := by
  let k := padicValNat 5 i
  have hk : k < r := by
    by_contra! h
    exact (Nat.le_of_dvd hi ((padicValNat_dvd_iff_le hi.ne').mpr h)).not_gt hr
  obtain ⟨b,hb⟩ := Nat.pow_dvd_of_le_of_pow_dvd (show k+d ≤ r+d by omega) hx
  have hv : x+i = 5^k*(5^d*b+u i) := by
    rw [hb,pow_add,mul_add,←mul_assoc,show 5^k*u i = i from Nat.mul_div_cancel' pow_padicValNat_dvd]
  have h0 : 5^d*b+u i ≡ u i [MOD 5^d] := by simp [Nat.ModEq]
  have hn : ¬ 5 ∣ 5^d*b+u i := fun h =>
    (five_prime.coprime_iff_not_dvd.mp (unit5 hi).symm)
      ((h0.dvd_iff (dvd_pow_self _ hd.ne')).mp h)
  have hval : padicValNat 5 (x+i) = k := by
    rw [hv,padicValNat.mul (by positivity) (by intro h; rw [h,mul_zero] at hv; omega),
      padicValNat.pow,padicValNat.self (by decide),padicValNat.eq_zero_of_not_dvd hn,mul_one,add_zero]
  refine ⟨hval,?_⟩
  change (x+i) / 5^padicValNat 5 (x+i) ≡ u i [MOD 5^d]
  rw [hval,hv,Nat.mul_div_cancel_left _ (by positivity)]
  exact h0

private lemma separate {x y r d : ℕ} (hd : 0 < d) (hx : 5^(r+d) ∣ x) (hy : y < 5^r) :
    F (x+y) ≡ F x * F y [MOD 5^d] := by
  have full : e (x+y) = e x + e y ∧
      u (x+y).factorial ≡ u x.factorial * u y.factorial [MOD 5^d] := by
    induction y with
    | zero => simp [e,u,Nat.ModEq]
    | succ y ih =>
      obtain ⟨he,hu⟩ := ih (by omega)
      obtain ⟨hv,hw⟩ := local_unit hd hx (by omega) hy
      rw [← add_assoc] at hv hw
      rw [← add_assoc,e_step,e_step y,hv,he,Nat.factorial_succ,Nat.factorial_succ,
        u_mul (by omega) (Nat.factorial_pos _),u_mul (by omega) (Nat.factorial_pos _),
        mul_left_comm (u x.factorial)]
      exact ⟨by omega,hw.mul hu⟩
  apply Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 5 2).pow_left d).pow_right (e (x+y)))
  rw [strip_u,full.1,pow_add,mul_mul_mul_comm,strip_u,strip_u]
  exact full.2

private lemma u_prime {a : ℕ} (h : ¬ 5 ∣ a) : u a = a := by
  simp [u,padicValNat.eq_zero_of_not_dvd h]

private lemma u5 (a : ℕ) (ha : 0 < a) : u (5*a) = u a := by
  rw [u_mul (by decide) ha,show u 5 = 1 by simp [u],one_mul]

private lemma four_step (n : ℕ) : u (5*(n+1)).factorial ≡
    24 * u (n+1) * u (5*n).factorial [MOD 25] := by
  have step (a : ℕ) : u (a+1).factorial = u (a+1) * u a.factorial := by
    rw [Nat.factorial_succ,u_mul (by omega) (Nat.factorial_pos _)]
  have q : (5*n+4)*(5*n+3)*(5*n+2)*(5*n+1) ≡ 24 [MOD 25] := by
    rw [show (5*n+4)*(5*n+3)*(5*n+2)*(5*n+1) =
          25*(25*n^4+50*n^3+35*n^2+10*n)+24 by ring]
    simp [Nat.ModEq]
  rw [mul_add,mul_one,step,step,step,step,step,show 5*n+5 = 5*(n+1) by ring,u5 _ (by omega),
    u_prime (a:=5*n+4) (by omega),u_prime (a:=5*n+3) (by omega),
    u_prime (a:=5*n+2) (by omega),u_prime (a:=5*n+1) (by omega)]
  convert (q.mul_right (u (n+1))).mul_right (u (5*n).factorial) using 1
  ring

private lemma u_five (n : ℕ) : u (5*n).factorial ≡ 24^n*u n.factorial [MOD 25] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    refine (four_step n).trans ?_
    rw [pow_succ,Nat.factorial_succ,u_mul (by omega) (Nat.factorial_pos _)]
    convert ih.mul_left (24*u (n+1)) using 1
    ring

private lemma alternating (a : ℕ) :
    F (2*5^(a+1)) ≡ 13 [MOD 25] ∨ F (2*5^(a+1)) ≡ 12 [MOD 25] := by
  induction a with
  | zero =>
    left
    rw [show 2*5^(0+1) = 5*2 by decide,F,e_five,
        show e 2 = 0 by exact padicValNat.eq_zero_of_not_dvd (by decide)]
    decide
  | succ a ih =>
    let n := 2*5^(a+1)
    have q : 24^n ≡ 1 [MOD 25] := by
      rw [show n = 2*5^(a+1) from rfl,pow_mul]
      simpa using (show 24^2 ≡ 1 [MOD 25] by decide).pow (5^(a+1))
    have ht : 2^n ≡ 24 [MOD 25] := by
      rw [show n = 10 * 5^a by unfold n; ring,pow_mul]
      have : 24^(5^a) ≡ 24 [MOD 25] := by
        obtain ⟨k,hk⟩ := (show Odd (5^a) from (by decide : Odd 5).pow)
        rw [hk,pow_add,pow_mul]
        simpa using (((show 24^2 ≡ 1 [MOD 25] by decide).pow k).mul_right 24)
      exact ((show 2^10 ≡ 24 [MOD 25] by decide).pow _).trans this
    have hf : F (5*n) ≡ 24 * F n [MOD 25] := by
      apply Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime 25 (2^e (5*n)) from
        (by decide : Nat.Coprime 25 2).pow_right _)
      rw [strip_u,e_five,pow_add]
      refine ((u_five n).trans (q.mul_right _)).trans ?_
      rw [one_mul,← strip_u,show 2^e n * 2^n * (24*F n) = 2^e n * (2^n*24)*F n by ring]
      have htwo := (ht.mul_right 24).trans (show 24*24 ≡ 1 [MOD 25] by decide)
      simpa using ((htwo.mul_left (2^e n)).mul_right (F n)).symm
    rw [show 2*5^(a+1+1) = 5*n by unfold n; ring]
    rcases ih with h|h
    · exact Or.inr ((hf.trans (h.mul_left 24)).trans (by decide))
    · exact Or.inl ((hf.trans (h.mul_left 24)).trans (by decide))

private abbrev G (d : ℕ) := (ZMod (5^d))ˣ
private def state (d n : ℕ) : G d := ZMod.unitOfCoprime _ ((F_unit n).pow_right d)

private lemma generator_test {x n d : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hx : x ≡ 13 [MOD 25] ∨ x ≡ 12 [MOD 25]) (he : x^n ≡ 1 [MOD 5^d]) :
    5^(d-1)*4 ∣ n := by
  have hbig : 1 < x := by
    have := Nat.mod_le x 25
    rcases hx with h|h <;> unfold Nat.ModEq at h <;> omega
  have h4 : 4 ∣ n := by
    have hm := he.of_dvd (dvd_pow_self 5 hd.ne')
    have ht : x^4 ≡ 1 [MOD 5] := by
      rcases hx with h|h <;> exact ((h.of_dvd (by decide : 5 ∣ 25)).pow 4).trans (by decide)
    have h : x^(n%4) ≡ 1 [MOD 5] := by
      have hh : x^n ≡ x^(n%4) [MOD 5] := by
        conv => lhs; rw [←Nat.mod_add_div n 4,pow_add,pow_mul]
        simpa using (ht.pow (n/4)).mul_left (x^(n%4))
      exact hh.symm.trans hm
    apply Nat.dvd_of_mod_eq_zero
    have hf : ∀ j : Fin 4, (13^j.val ≡ 1 [MOD 5] ∨ 12^j.val ≡ 1 [MOD 5]) → j.val = 0 := by decide
    apply hf ⟨n%4,Nat.mod_lt _ (by decide)⟩
    rcases hx with g|g
    · exact Or.inl (((g.of_dvd (by decide : 5 ∣ 25)).pow _).symm.trans h)
    · exact Or.inr (((g.of_dvd (by decide : 5 ∣ 25)).pow _).symm.trans h)
  have hx4 : 1 < x^4 := Nat.one_lt_pow (by decide) hbig
  have h5 : 5 ∣ x^4-1 := by
    rw [←Nat.modEq_iff_dvd' hx4.le]
    symm
    rcases hx with h|h <;> exact ((h.of_dvd (by decide : 5 ∣ 25)).pow 4).trans (by decide)
  have hv : padicValNat 5 (x^4-1) ≤ 1 := by
    by_contra! h
    have hm : 25 ∣ x^4-1 := (padicValNat_dvd_iff_le (by omega : x^4-1 ≠ 0)).mpr
      (show 2 ≤ padicValNat 5 (x^4-1) from h)
    rw [←Nat.modEq_iff_dvd' hx4.le] at hm
    rcases hx with g|g
    · exact (by decide : ¬ (1 ≡ 13^4 [MOD 25])) (hm.trans (g.pow _))
    · exact (by decide : ¬ (1 ≡ 12^4 [MOD 25])) (hm.trans (g.pow _))
  have hxn : ¬ 5 ∣ x^4 := by omega
  have hl := padicValNat.pow_sub_pow (by decide : Odd 5) hx4 h5 hxn hn.ne'
  rw [one_pow] at hl
  have ht : 1 < (x^4)^n := Nat.one_lt_pow hn.ne' hx4
  have hp : 5^d ∣ (x^4)^n-1 := by
    rw [←Nat.modEq_iff_dvd' ht.le,← pow_mul,mul_comm,pow_mul]
    simpa using he.symm.pow 4
  rw [padicValNat_dvd_iff_le (by omega),hl] at hp
  exact ((by decide : Nat.Coprime 5 4).pow_left _).mul_dvd_of_dvd_of_dvd
    ((padicValNat_dvd_iff_le hn.ne').mpr (by omega)) h4

private lemma generates {a d : ℕ} (hd : 0 < d) (ha : 0 < a) :
    orderOf (state d (2*5^a)) = Fintype.card (G d) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  apply le_antisymm orderOf_le_card_univ
  have he := pow_orderOf_eq_one (state d (2*5^(a+1)))
  have hp : F (2*5^(a+1)) ^ orderOf (state d (2*5^(a+1))) ≡ 1 [MOD 5^d] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
    simpa only [Units.val_pow_eq_pow_val, state, ZMod.coe_unitOfCoprime] using Units.val_eq_one.mpr he
  rw [ZMod.card_units_eq_totient,Nat.totient_prime_pow five_prime hd]
  exact Nat.le_of_dvd (orderOf_pos _) (generator_test hd (orderOf_pos _) (alternating a) hp)

section
variable {H : Type} [CommGroup H] [Fintype H]

private noncomputable def energy (f : H → ℝ) := ∑ x, f x ^ 2
private noncomputable def delta (f : H → ℝ) (g : H) := ∑ x, (f x - f (x*g))^2

private lemma circle (f : H → ℝ) (hf : ∑ x, f x = 0) (g : H)
    (hg : orderOf g = Fintype.card H) : energy f ≤ (Fintype.card H:ℝ)^2 * delta f g := by
  classical
  have atx (x : H) : f x ^ 2 ≤ (Fintype.card H:ℝ) * delta f g := by
    obtain ⟨y,hy⟩ : ∃ y, f x * f y ≤ 0 := by
      by_contra! h
      have hp := sum_pos (s:=univ) (fun y _ => h y) univ_nonempty
      rw [← mul_sum,hf,mul_zero] at hp
      exact lt_irrefl _ hp
    let P := fun i : ℕ => x * g^i
    have hi : Set.InjOn P ↑(range (orderOf g)) := by
      intro i hi j hj h
      exact pow_injOn_Iio_orderOf (mem_range.mp hi) (mem_range.mp hj) (mul_left_cancel h)
    have hall : (range (orderOf g)).image P = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injOn hi,card_range,hg]
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (show y ∈ (range (orderOf g)).image P by rw [hall]; simp)
    let D := fun z => f z - f (z*g)
    have hs : (∑ i ∈ range k, D (P i)) = f x - f (P k) := by
      simpa [P,D,pow_succ,mul_assoc] using sum_range_sub' (fun i => f (P i)) k
    have hk' := mem_range.mp hk
    have hk'' : Set.InjOn P ↑(range k) := hi.mono (range_mono hk'.le)
    have hle : (∑ i ∈ range k, D (P i)^2) ≤ delta f g := by
      have hu := sum_le_univ_sum_of_nonneg (s:=(range k).image P)
        (f:=fun j => D j ^ 2) (fun _ => sq_nonneg _)
      rwa [sum_image hk''] at hu
    have hc := sum_mul_sq_le_sq_mul_sq (range k) (fun _ => (1:ℝ)) (fun i => D (P i))
    simp only [one_mul,one_pow,hs,sum_const,nsmul_eq_mul,mul_one,card_range] at hc
    have hkr : (k:ℝ) ≤ Fintype.card H := by exact_mod_cast hk'.le.trans hg.le
    exact (show f x ^ 2 ≤ (f x - f (P k))^2 by nlinarith [sq_nonneg (f (P k))]).trans
      (hc.trans (mul_le_mul hkr hle (by positivity) (by positivity)))
  have h := sum_le_sum (s:=univ) (fun x _ => atx x)
  simpa [energy,sq,mul_assoc] using h

private lemma variance_gap (f : ℕ → ℝ) {b a : ℕ} (ha : a < b) :
    (∑ i ∈ range b, f i)^2 + (f 0-f a)^2 / 2 ≤ b * ∑ i ∈ range b, f i^2 := by
  have h : (f 0-f a)^2 ≤ ∑ i ∈ range b, ∑ j ∈ range b, (f i - f j)^2 := by
    refine (single_le_sum (s:=range b) (f:=fun j => (f 0 - f j)^2)
      (fun _ _ => by positivity) (mem_range.mpr ha)).trans ?_
    exact single_le_sum (f:=fun i => ∑ j ∈ range b, (f i - f j)^2)
      (fun _ _ => by positivity) (mem_range.mpr (by omega : 0 < b))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,
    sum_const,nsmul_eq_mul,card_range] at h
  linarith

end

section
variable {H : Type} [CommGroup H] [Fintype H]

private lemma decay {b a : ℕ} (ha : a < b) (P : ℕ → H → ℝ) (g : H)
    (hg : orderOf g = Fintype.card H) (h0 : ∑ x, P 0 x = 0)
    (hs : ∀ x, P a x = P 0 (x*g)) (M : ℝ) (hM : ∀ i < b, energy (P i) ≤ M) :
    energy (fun x => ∑ i ∈ range b, P i x) ≤
      ((b:ℝ)^2 - 1/(2*(Fintype.card H:ℝ)^2)) * M := by
  have h := sum_le_sum (s:=univ) (fun x _ => variance_gap (fun i => P i x) ha)
  simp only [hs,sum_add_distrib,← sum_div,← mul_sum] at h
  rw [sum_comm (s:=univ) (t:=range b)] at h
  change energy (fun x => ∑ i ∈ range b, P i x) + delta (P 0) g / 2 ≤
    b * ∑ i ∈ range b, energy (P i) at h
  have hsum : ∑ i ∈ range b, energy (P i) ≤ energy (P 0) + ((b:ℝ)-1)*M := by
    have hz : 0 ∈ range b := mem_range.mpr (by omega)
    rw [← add_sum_erase _ _ hz]
    have hc : ((range b).erase 0).card = b-1 := by rw [card_erase_of_mem hz,card_range]
    have hu := sum_le_card_nsmul ((range b).erase 0) (fun i => energy (P i)) M
      (fun i hi => hM _ (mem_range.mp (mem_of_mem_erase hi)))
    rw [hc,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one] at hu
    exact add_le_add le_rfl hu
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hc : 1 ≤ (Fintype.card H:ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card H from Fintype.card_pos)
  have hr : 1/(2*(Fintype.card H:ℝ)^2) ≤ (b:ℝ) := by
    apply le_trans _ hb
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hgap := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (hM 0 (by omega)))
  have ht : 1/(2*(Fintype.card H:ℝ)^2) * energy (P 0) ≤ delta (P 0) g / 2 := by
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    nlinarith [circle _ h0 g hg]
  linarith only [h.trans (mul_le_mul_of_nonneg_left hsum (by positivity)),hgap,ht]

end

private lemma chunks (a b : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (a*b), f j = ∑ i ∈ range a, ∑ j ∈ range b, f (i*b+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

private def B (d : ℕ) := 5^(2*d+1)
private lemma Bpos (d : ℕ) : 0 < B d := by unfold B; positivity

private lemma state_mul {x y r d : ℕ} (hd : 0 < d) (hx : 5^(r+d) ∣ x) (hy : y < 5^r) :
    state d (x+y) = state d x * state d y := by
  apply Units.ext
  rw [Units.val_mul,state,state,state,ZMod.coe_unitOfCoprime,ZMod.coe_unitOfCoprime,
    ZMod.coe_unitOfCoprime,←Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  exact separate hd hx hy

private lemma switch {d : ℕ} (hd : 0 < d) (n q : ℕ) {t : ℕ} (ht : t < B d ^ n) :
    state d ((q * B d + 2*5^d) * B d^n+t) =
    state d (q * B d * B d^n+t) * state d (2*5^((2*d+1)*n+d)) := by
  let r := (2*d+1)*n
  have he : B d ^ n = 5^r := by simp [B,r,pow_mul]
  rw [he] at ht ⊢
  let x := q * B d * 5^r
  let z := 2 * 5^(r+d)
  have hx : 5^(r+d+1+d) ∣ x := by
    have h : x = q * 5^(r+d+1+d) := by
      unfold x B
      rw [mul_assoc,←pow_add,show 2*d+1+r = r+d+1+d by omega]
    rw [h]; exact dvd_mul_left _ _
  have hx' : 5^(r+d) ∣ x := dvd_trans (Nat.pow_dvd_pow _ (by omega)) hx
  have hz : 5^(r+d) ∣ z := dvd_mul_left _ _
  have hu : z < 5^(r+d+1) := by
    rw [pow_succ]; unfold z
    have : 0 < 5^(r+d) := by positivity
    omega
  rw [add_mul,mul_assoc 2,←pow_add,add_comm d r]
  change state d (x+z+t) = state d (x+t) * state d z
  rw [state_mul hd (dvd_add hx' hz) ht,state_mul hd hx hu,state_mul hd hx' ht]
  ac_rfl

private noncomputable def blockSum {d : ℕ} (f : G d → ℝ) (n q : ℕ) (x : G d) :=
  ∑ j ∈ range (B d^n), f (x * state d (q * B d^n + j))

private lemma block_zero {d : ℕ} {f : G d → ℝ} (hf : ∑ x, f x = 0) (n q : ℕ) :
    ∑ x, blockSum f n q x = 0 := by
  unfold blockSum
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  exact (Equiv.sum_comp (Equiv.mulRight _) f).trans hf

private noncomputable def rate (d : ℕ) :=
  (B d:ℝ)^2 - 1/(2*(Fintype.card (G d):ℝ)^2)

private lemma mixing {d : ℕ} (hd : 0 < d) {f : G d → ℝ} (hf : ∑ x, f x = 0) (n q : ℕ) :
    energy (blockSum f n q) ≤ rate d ^ n * energy f := by
  induction n generalizing q with
  | zero =>
    simp [blockSum,energy]
    exact le_of_eq (Equiv.sum_comp (Equiv.mulRight (state d q)) (fun x => f x ^ 2))
  | succ n ih =>
    have eq : blockSum f (n+1) q = fun x => ∑ i ∈ range (B d), blockSum f n (q*B d+i) x := by
      funext x
      unfold blockSum
      rw [pow_succ',chunks]
      simp only [add_mul,add_assoc,mul_assoc]
    rw [eq,pow_succ',mul_assoc]
    have hlt : 2*5^d < B d := by
      unfold B
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 5) (show d+1 ≤ 2*d+1 by omega))
      rw [pow_succ]; have : 0 < 5^d := by positivity
      omega
    refine decay hlt (fun i => blockSum f n (q*B d+i)) _ (generates hd (by omega : 0 < (2*d+1)*n+d))
      (block_zero hf _ _) ?_ _ (fun i _ => ih _)
    intro x
    simp only [add_zero,blockSum]
    refine sum_congr rfl (fun i hi => ?_)
    rw [switch hd n q (mem_range.mp hi)]
    congr 1
    ac_rfl

private def threes (n : ℕ) := (Nat.digits 10 n).count 3

private lemma more (q i : ℕ) (hi : i < 10) :
    threes (i + 10*q) = threes q + if i = 3 then 1 else 0 := by
  by_cases h : i+10*q = 0
  · have : i = 0 := by omega
    have : q = 0 := by omega
    simp_all
  unfold threes
  rw [Nat.digits_eq_cons_digits_div (by decide) h,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hi,zero_add]
  simp [List.count_cons]

private lemma fewer (n k : ℕ) : threes (n/10^k) ≤ threes n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    have hc := more ((n/10^k)/10) ((n/10^k)%10) (Nat.mod_lt _ (by decide))
    rw [Nat.mod_add_div] at hc
    omega

private noncomputable def wt (m : ℕ) : ℝ := (1/2:ℝ)^threes m
private def table : ℕ := 7007640321155119047364406444495810874948607098064616135949795461378117048559514031848639093338556736451578306906504576351771619489620842067470101835870766837475233356447968534516138985910808949073948832104929992807538368560292151729515362111675588918702827364660268724521146179251873507180642083405951052279144229177744671033308819520147947184611832536962978810548444953399203480041240299828795221656028071432393839018103977078846659815623570730299376279271543263473618604867113439561662497159606945275384761130289222212196953841249586428797677621444844714495470248409486246946881887487040564494400

private lemma peel (x : ℕ) : threes x = threes (x/10) + if x%10 = 3 then 1 else 0 := by
  have h := more (x/10) (x%10) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_add_div] at h
  exact h

private def hit (n : ℕ) := if n%10 = 3 then 1 else 0
private def triple (n : ℕ) := hit (n/100) + hit (n/10) + hit n
private def read3 (n : ℕ) := (table >>> (2*(n%1000))) % 4

set_option maxRecDepth 4000 in
private lemma read3_ok (n : ℕ) : read3 n = triple n := by
  have h : ∀ i : Fin 1000, (table >>> (2*i.val))%4 = triple i.val := by decide +kernel
  refine (h ⟨n%1000,Nat.mod_lt _ (by decide)⟩).trans ?_
  change triple (n%1000) = triple n
  unfold triple hit
  have e1 : n%1000/100%10 = n/100%10 := by omega
  have e2 : n%1000/10%10 = n/10%10 := by omega
  have e3 : n%1000%10 = n%10 := by omega
  rw [e1,e2,e3]

private lemma group3 (n : ℕ) : threes n = threes (n/1000) + read3 n := by
  rw [read3_ok,peel,peel (n/10),peel (n/10/10)]
  simp only [triple,hit,Nat.div_div_eq_div_mul,add_assoc]

private def scan : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n = 0 then 0 else read3 n + scan k (n/1000)

private lemma scan_eq {k n : ℕ} (h : n < 1000^k) : scan k n = threes n := by
  induction k generalizing n with
  | zero => simp only [pow_zero] at h; simp [show n=0 by omega,scan,threes]
  | succ k ih =>
    rw [pow_succ] at h
    rw [scan]
    split
    · subst n; simp [threes]
    · rw [ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 1000)).mpr h),add_comm,← group3]

set_option maxRecDepth 6000 in
private theorem first_cases (x : ℕ) (hx : x < 245) : threes x.factorial ≠ 34 := by
  have h : ∀ i : Fin 245, scan 165 i.val.factorial ≠ 34 := by decide +kernel
  have hs : x.factorial < 1000^165 := (Nat.factorial_le (show x ≤ 244 by omega)).trans_lt (by decide +kernel)
  rw [← scan_eq hs]
  exact h ⟨x,hx⟩

private def enough : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, b, x =>
    let a := read3 x
    if b ≤ a then true else enough k (b-a) (x/1000)

private lemma enough_ok {k b x : ℕ} (h : enough k b x) : b ≤ threes x := by
  induction k generalizing b x with
  | zero => simp [enough] at h
  | succ k ih =>
    rw [group3]
    simp only [enough] at h
    split at h
    · omega
    · have := ih h
      omega

private lemma mod_threes (k x : ℕ) : threes (x%10^k) ≤ threes x := by
  induction k generalizing x with
  | zero => rw [pow_zero,Nat.mod_one]; simp [threes]
  | succ k ih =>
    rw [pow_succ',peel,peel x,Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
    exact Nat.add_le_add_right (ih _) _

-- Counting across all last two digits in one residue class modulo four.
private lemma count_split {a d : ℕ} (ha : a < 10^d) (b : ℕ) :
    threes (a + 10^d*b) = threes a + threes b := by
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · simp [threes]
  have h := (Nat.digits_length_le_iff (by decide : 1 < 10) a).mpr ha
  have he := Nat.digits_append_zeroes_append_digits (n:=a) (k:=d-(Nat.digits 10 a).length)
    (by decide : 1 < 10) hb
  rw [Nat.add_sub_of_le h] at he
  simp [threes,←he,List.count_append,List.count_replicate]

private lemma weight_pos (x : ℕ) : 0 < wt x := by unfold wt; positivity
private lemma weight_le (x : ℕ) : wt x ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private lemma last_two {r : ℕ} (hr : r < 4) :
    (∑ j ∈ range 25, wt (r+4*j)) ≤ 49/2 := by
  have h : wt (r+4*8) ≤ 1/2 := by
    interval_cases r <;> norm_num [wt,threes,Nat.digits_def']
  have h8 : 8 ∈ range 25 := by decide
  rw [← add_sum_erase _ _ h8]
  have hs := sum_le_card_nsmul ((range 25).erase 8) (fun j => wt (r+4*j)) 1
    (fun _ _ => weight_le _)
  rw [card_erase_of_mem h8,card_range,nsmul_eq_mul] at hs
  exact (add_le_add h hs).trans (by norm_num)

private lemma pair_weight (d : ℕ) {i : ℕ} (hi : i < 5^d) :
    (∑ j ∈ range 25, wt (2^(d+2)*(j*5^d+i))) ≤ 49/2 * wt (2^d*(4*i%5^d)) := by
  let r := 4*i / 5^d
  have hr : r < 4 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  let a := 2^d*(4*i%5^d)
  have ha : a < 10^d := by
    rw [show (10:ℕ) = 2*5 by decide,mul_pow]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by positivity)) (by positivity)
  have he (j : ℕ) : 2^(d+2)*(j*5^d+i) = a+10^d*(r+4*j) := by
    rw [pow_add,show (10:ℕ) = 2*5 by decide,mul_pow]
    calc
      _ = 2^d*(4*i) + 2^d*5^d*(4*j) := by ring
      _ = a + 2^d*5^d*(r + 4*j) := by
        rw [←Nat.mod_add_div (4*i) (5^d)]
        unfold a r
        ring
  have hw (j : ℕ) : wt (2^(d+2)*(j*5^d+i)) = wt (r+4*j)*wt a := by
    rw [he]; unfold wt; rw [count_split ha,pow_add,mul_comm]
  simp_rw [hw]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (last_two hr) (weight_pos _).le

private lemma residue_sum {d : ℕ} {α : Type} [Fintype α] (v : α → ℕ)
    (hl : ∀ i, v i < 5^d) (hi : Function.Injective v) :
    (∑ i, wt (2^d*v i)) ≤ ∑ i ∈ range (5^d), wt (2^d*i) := by
  have hs : univ.image v ⊆ range (5^d) := by
    intro i h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (hl j)
  have hm := sum_le_sum_of_subset_of_nonneg (f:=fun i => wt (2^d*i)) hs
    (fun _ _ _ => (weight_pos _).le)
  rwa [sum_image hi.injOn] at hm

private lemma decimal_weight (t : ℕ) :
    (∑ i ∈ range (5^(2*t)), wt (2^(2*t)*i)) ≤ (49/2)^t := by
  induction t with
  | zero => simp [wt,threes]
  | succ t ih =>
    let d := 2*t
    have inj : Function.Injective (fun i : Fin (5^d) => 4*i.val%5^d) := by
      intro i j h
      have he : i.val ≡ j.val [MOD 5^d] :=
        Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 5 4).pow_left d) h
      exact Fin.ext (he.eq_of_lt_of_lt i.isLt j.isLt)
    have hs := residue_sum (d:=d) _ (fun _ => Nat.mod_lt _ (by positivity)) inj
    rw [Fin.sum_univ_eq_sum_range (fun i => wt (2^d*(4*i%5^d)))] at hs
    rw [Nat.mul_succ,pow_add 5,mul_comm (5^(2*t)),chunks,sum_comm,pow_succ' (49/2:ℝ) t]
    refine le_trans (sum_le_sum fun i hi => pair_weight d (mem_range.mp hi)) ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hs.trans ih) (by norm_num : (0:ℝ) ≤ 49/2)

private def two (d : ℕ) : G d :=
  ZMod.unitOfCoprime _ (((by decide : Nat.Coprime 2 5).pow_left d).pow_right d)
private def repr {d : ℕ} (x : G d) := (((two d)⁻¹*x).val).val
private noncomputable def weight {d : ℕ} (x : G d) := wt (2^d * repr x)

private lemma repr_inj (d : ℕ) : Function.Injective (repr (d:=d)) := by
  intro x y h
  exact mul_left_cancel (a:=(two d)⁻¹) (Units.ext (ZMod.val_injective _ h))

private lemma repr_state {d k : ℕ} (hk : 4*d ≤ k) :
    2^d * repr (state d k) = F k % 10^d := by
  obtain ⟨y,hy⟩ := F_even hk
  have h : state d k = two d * ZMod.unitOfCoprime y
      ((Nat.coprime_mul_iff_left.mp (hy ▸ F_unit k : Nat.Coprime (2^d*y) 5)).2.pow_right d) := by
    apply Units.ext
    simp only [state,two,Units.val_mul,ZMod.coe_unitOfCoprime,hy,Nat.cast_mul]
  rw [hy,show (10:ℕ) = 2*5 by decide,mul_pow,Nat.mul_mod_mul_left]
  unfold repr
  rw [h,inv_mul_cancel_left,ZMod.coe_unitOfCoprime,ZMod.val_natCast]

private theorem major {d k : ℕ} (hk : 4*d ≤ k) : wt k.factorial ≤ weight (state d k) := by
  unfold weight
  rw [repr_state hk]
  unfold wt
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  exact (mod_threes _ _).trans (fewer _ _)

private noncomputable def mean (d : ℕ) : ℝ := (∑ x : G d, weight x) / Fintype.card (G d)

private lemma mean_bound {t : ℕ} (ht : 0 < t) : mean (2*t) ≤ 2 * (49/50:ℝ)^t := by
  have h : (∑ x : G (2*t), weight x) ≤ (49/2:ℝ)^t :=
    (residue_sum repr (fun _ => ZMod.val_lt _) (repr_inj _)).trans (decimal_weight t)
  unfold mean
  apply (div_le_iff₀ (by positivity)).mpr
  apply h.trans
  have he : 5 * Fintype.card (G (2*t)) = 4*25^t := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime_pow five_prime (by omega),
      ←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega),pow_mul]
    ring
  have he' : 5 * (Fintype.card (G (2*t)):ℝ) = 4*(25:ℝ)^t := by exact_mod_cast he
  have hw : (49/2:ℝ)^t = (49/50:ℝ)^t*25^t := by rw [←mul_pow];norm_num
  rw [hw,show (Fintype.card (G (2*t)):ℝ) = 4*(25:ℝ)^t/5 by linarith]
  nlinarith [show 0 ≤ (49/50:ℝ)^t*25^t by positivity]

private noncomputable def centered (d : ℕ) (x : G d) := weight x - mean d

private lemma zero_mean (d : ℕ) : ∑ x, centered d x = 0 := by
  have hc : (0:ℝ) < Fintype.card (G d) := by positivity
  simp only [centered,mean,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

private lemma energy_bound (d : ℕ) : energy (centered d) ≤ Fintype.card (G d) := by
  have hm : mean d * (Fintype.card (G d):ℝ) = ∑ x : G d, weight x := by
    unfold mean
    exact div_mul_cancel₀ _ (by positivity)
  have hsum : (∑ x : G d, weight x ^ 2) ≤ ∑ _x : G d, (1:ℝ) := by
    apply sum_le_sum
    intro x _
    exact pow_le_one₀ (weight_pos _).le (weight_le _)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hsum
  simp only [energy,centered,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,
    ← mul_sum,sum_const,card_univ,nsmul_eq_mul,←hm]
  nlinarith [show 0 ≤ (Fintype.card (G d):ℝ) * mean d ^ 2 by positivity]

private lemma members (d : ℕ) : Fintype.card (G d) ≤ 5^d := by
  rw [ZMod.card_units_eq_totient];exact Nat.totient_le _

private lemma rate_pos (d : ℕ) : 0 ≤ rate d := by
  have hc : 1 ≤ (Fintype.card (G d):ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (G d) from Fintype.card_pos)
  have hb : 1 ≤ (B d:ℝ) := by exact_mod_cast Bpos d
  apply sub_nonneg.mpr
  refine le_trans ?_ (show (1:ℝ) ≤ (B d:ℝ)^2 by nlinarith)
  rw [div_le_iff₀ (by positivity)]; nlinarith

private lemma rate_bound {d s : ℕ} (hs : 2 * B d ^ 2 * (5^d)^5 ≤ s) :
    rate d ^ s * Fintype.card (G d) ≤ ((B d:ℝ)^s * (1 / 5^d))^2 := by
  let c : ℝ := Fintype.card (G d)
  let A : ℝ := 2 * (B d:ℝ)^2 * c^2
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ (5:ℝ)^d := by unfold c; exact_mod_cast members d
  have hb : 0 < (B d:ℝ) := by exact_mod_cast Bpos d
  have hA : 0 < A := by unfold A; positivity
  have hstep : rate d * (1+1/A) ≤ (B d:ℝ)^2 := by
    unfold rate
    change ((B d:ℝ)^2 - 1/(2*c^2)) * _ ≤ _
    unfold A
    field_simp
    nlinarith
  have hn : A * (5^d)^3 ≤ (s:ℝ) := by
    have hs' : 2 * (B d:ℝ)^2 * ((5:ℝ)^d)^5 ≤ s := by exact_mod_cast hs
    unfold A
    calc
      _ ≤ 2 * (B d:ℝ)^2 * ((5:ℝ)^d)^2 * ((5:ℝ)^d)^3 := by gcongr
      _ = 2 * (B d:ℝ)^2 * ((5:ℝ)^d)^5 := by ring
      _ ≤ _ := hs'
  have he : c * ((5:ℝ)^d)^2 ≤ (1+1/A)^s := by
    have h0 : 0 < 1/A := by positivity
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ 1/A) s)
    have hm : ((5:ℝ)^d)^3 ≤ s * (1/A) := by rw [←mul_div_assoc,mul_one,le_div_iff₀ hA]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg ((5:ℝ)^d))]
  have hh := pow_le_pow_left₀ (mul_nonneg (rate_pos _) (by positivity)) hstep s
  rw [mul_pow,←pow_mul,mul_comm 2 s,pow_mul] at hh
  rw [mul_pow,one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (pow_nonneg (rate_pos _) _)).trans hh

private noncomputable def suffix (d k : ℕ) := wt (F k % 10^d)

private lemma average {t s q : ℕ} (ht : 0 < t)
    (hs : 2 * B (2*t) ^ 2 * (5^(2*t))^5 ≤ s) (hq : 4*(2*t) ≤ q * B (2*t)^s) :
    ∑ j ∈ range (B (2*t)^s), suffix (2*t) (q * B (2*t)^s + j) ≤
      3*(49/50:ℝ)^t * (B (2*t):ℝ)^s := by
  let d := 2*t
  have hd : 0 < d := by omega
  have he := (mixing hd (zero_mean d) s q).trans ((mul_le_mul_of_nonneg_left (energy_bound _)
    (pow_nonneg (rate_pos _) _)).trans (rate_bound hs))
  have hx := (single_le_sum (s:=univ) (f:=fun x => blockSum (centered d) s q x ^ 2)
    (fun _ _ => by positivity) (mem_univ 1)).trans he
  have hy : blockSum (centered d) s q 1 ≤ (B d:ℝ)^s * (1 / 5^d) := by
    nlinarith [show 0 ≤ (B d:ℝ)^s * (1 / 5^d) by positivity]
  have hm : 1 / (5:ℝ)^d ≤ (49/50:ℝ)^t := by
    rw [show d = 2*t from rfl,pow_mul,one_div,←inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  simp only [blockSum,centered,one_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_pow] at hy
  have eq (j : ℕ) : weight (state d (q * B d^s+j)) = suffix d (q*B d^s+j) := by
    unfold weight suffix
    rw [repr_state (hq.trans (Nat.le_add_right _ _))]
  simp_rw [eq] at hy
  change ∑ j ∈ range (B d^s), suffix d (q*B d^s+j) ≤ 3*(49/50:ℝ)^t * (B d:ℝ)^s
  have hf : mean d ≤ 2*(49/50:ℝ)^t := mean_bound ht
  nlinarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ (B d:ℝ)^s by positivity),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ (B d:ℝ)^s by positivity)]

private lemma longer {t s q L : ℕ} (ht : 0 < t)
    (hs : 2 * B (2*t) ^ 2 * (5^(2*t))^5 ≤ s) (hq : 4*(2*t) ≤ q * L)
    (hl : B (2*t)^s ∣ L) :
    ∑ j ∈ range L, suffix (2*t) (q*L+j) ≤ 3 * (49/50:ℝ)^t * L := by
  obtain ⟨c,rfl⟩ := hl
  rw [mul_comm (B (2*t)^s) c,chunks]
  have h (i : ℕ) : (∑ j ∈ range (B (2*t)^s),
      suffix (2*t) (q * (c * B (2*t)^s) + (i*B (2*t)^s+j))) ≤
      3 * (49/50:ℝ)^t * (B (2*t):ℝ)^s := by
    have hb : 4*(2*t) ≤ (q*c+i) * B (2*t)^s := by
      rw [add_mul,mul_assoc,mul_comm c]
      exact hq.trans (Nat.le_add_right _ _)
    simpa only [add_mul,mul_assoc,add_assoc] using average ht hs hb
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
  exact le_of_eq (by ring)

private lemma s_enough {t : ℕ} (ht : 0 < t) :
    (2 * B (2*t)^2 * (5^(2*t))^5) * (2*(2*t)+1) ≤ 5^(24*t) := by
  have h : 2*(2*t)+1 ≤ 5^t := by
    induction t with
    | zero => decide
    | succ t ih =>
      rcases Nat.eq_zero_or_pos t with rfl|hn
      · decide
      rw [pow_succ]; have := ih hn; omega
  unfold B
  calc
    _ ≤ (5^1 * (5^(2*(2*t)+1))^2 * (5^(2*t))^5) * 5^t := by gcongr; decide
    _ = 5^(1 + (2*(2*t)+1)*2 + (2*t)*5 + t) := by
      rw [←pow_mul 5 _ 2,←pow_mul 5 _ 5,←pow_add,←pow_add,←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private lemma low_sum {m q : ℕ} (hm : 3 ≤ m) (hq : 1 ≤ q) :
    let t := Nat.log 5 m / 24
    let L := 5^(2*m)
    ∑ j ∈ range L, suffix (2*t) (q*L+j) ≤ 3 * (49/50:ℝ)^t * L := by
  let t := Nat.log 5 m / 24
  change ∑ j ∈ range (5^(2*m)), suffix (2*t) (q*5^(2*m)+j) ≤ 3 * (49/50:ℝ)^t * ↑((5:ℕ)^(2*m))
  rcases Nat.eq_zero_or_pos t with h|h
  · rw [h]
    refine (sum_le_card_nsmul _ _ 1 (fun i _ => weight_le _)).trans ?_
    rw [nsmul_eq_mul,mul_one,card_range,pow_zero]
    linarith [show 0 ≤ (↑((5:ℕ)^(2*m)):ℝ) by positivity]
  have ht : 5^(24*t) ≤ m := by
    refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) ?_) (Nat.pow_log_le_self _ (by omega))
    unfold t;omega
  have hb : 24*t < 5^(24*t) := Nat.lt_pow_self (by decide)
  have hy : 2*m < 5^(2*m) := Nat.lt_pow_self (by decide)
  have hl : 4*(2*t) ≤ q * 5^(2*m) := by
    have he : 5^(2*m) ≤ q * 5^(2*m) := Nat.le_mul_of_pos_left _ hq
    omega
  refine longer h le_rfl hl ?_
  unfold B
  rw [←pow_mul,mul_comm (2*(2*t)+1)]
  exact Nat.pow_dvd_pow _ (((s_enough h).trans ht).trans (by omega))

private lemma interval_sum (t : ℕ) (ht : 0 < t) :
    ∃ L : ℕ, 0 < L ∧ ∀ x n : ℕ, L ≤ n →
      ∑ i ∈ Ico x (x+n), suffix (2*t) i ≤ L + 9 * (49/50:ℝ)^t * n := by
  let d := 2*t
  let s := 2 * B d ^ 2 * (5^d)^5 + 4*d
  let L := B d^s
  have hb : 1 < B d := Nat.one_lt_pow (by omega) (by decide)
  have hl : 4*d ≤ L := (Nat.le_add_left _ _).trans (Nat.lt_pow_self hb (n:=s)).le
  have hp : 0 < L := by unfold L;exact pow_pos (Bpos _) _
  refine ⟨L,hp,?_⟩
  intro x n hn
  let q := x/L
  let c := n/L+1
  have hq : q*L ≤ x := Nat.div_mul_le_self _ _
  have hq' : x < q*L+L := Nat.lt_div_mul_add hp
  have hc : n < c*L := by unfold c;rw [add_mul,one_mul];exact Nat.lt_div_mul_add hp
  have hc' : c*L ≤ 2*n := by
    unfold c;rw [add_mul,one_mul];have := Nat.div_mul_le_self n L;omega
  let a := (q+1)*L
  have ha : a = q*L+L := by unfold a;ring
  have hu : Ico x (x+n) ⊆ Ico (q*L) (a+c*L) := by
    intro i h;rw [mem_Ico] at h ⊢;omega
  have hh : ∑ i ∈ Ico (q*L) a, suffix d i ≤ (L:ℝ) := by
    refine (sum_le_card_nsmul _ _ 1 (fun i _ => weight_le _)).trans ?_
    rw [Nat.card_Ico,ha,Nat.add_sub_cancel_left,nsmul_eq_mul,mul_one]
  have ht' : ∑ i ∈ Ico a (a+c*L), suffix d i ≤ 3*(49/50:ℝ)^t * ↑(c*L) := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,chunks]
    have h (i : ℕ) : (∑ j ∈ range L, suffix d (a+(i*L+j))) ≤ 3*(49/50:ℝ)^t * L := by
      have hh' : 4*(2*t) ≤ (q+1+i)*L :=
        hl.trans (Nat.le_mul_of_pos_left _ ((Nat.succ_pos q).trans_le (Nat.le_add_right _ i)))
      have h0 := average (s:=s) ht (Nat.le_add_right _ (4*d)) hh'
      rw [add_mul (q+1)] at h0
      simpa only [a,L,add_assoc,Nat.cast_pow] using h0
    refine (sum_le_sum (fun i _ => h i)).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul];exact le_of_eq (by ring)
  refine (sum_le_sum_of_subset_of_nonneg (f:=suffix d) hu (fun _ _ _ => (weight_pos _).le)).trans ?_
  rw [←sum_Ico_consecutive _ (show q*L ≤ a by omega) (Nat.le_add_right _ _)]
  refine add_le_add hh (ht'.trans ?_)
  have hc'' : (↑(c*L):ℝ) ≤ 3*n := by exact_mod_cast (show c*L ≤ 3*n by omega)
  nlinarith [mul_le_mul_of_nonneg_left hc'' (show 0 ≤ (49/50:ℝ)^t by positivity)]

/-- The input interval may start arbitrarily far from zero. -/
theorem sparse_threes (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℕ,
      (((Ico x (x+n)).filter fun k => (Nat.digits 10 k.factorial).count 3 ≤ r).card : ℝ) ≤ ε*n := by
  let c := (1/2:ℝ)^r
  have hc : 0 < c := by unfold c;positivity
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε*c/18) (by norm_num : (49/50:ℝ)<1)
  let t := j+1
  have ht : 9*(49/50:ℝ)^t ≤ ε*c/2 := by
    have hle : (49/50:ℝ)^t ≤ (49/50:ℝ)^j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  obtain ⟨L,_,hL⟩ := interval_sum t (by omega)
  obtain ⟨M,hM⟩ := exists_nat_gt (L/(ε*c/2))
  refine ⟨max L M,?_⟩
  intro n hn x
  let S := (Ico x (x+n)).filter fun k => threes k.factorial ≤ r
  have hS : (S.card:ℝ)*c ≤ ∑ i ∈ Ico x (x+n), suffix (2*t) i := by
    rw [←nsmul_eq_mul,←sum_const]
    refine (sum_le_sum (s:=S) (g:=suffix (2*t)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (weight_pos _).le))
    intro k hk
    have h := (mem_filter.mp hk).2
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (((mod_threes _ _).trans (fewer _ _)).trans h)
  have hn' : (M:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right L M) hn)
  have hh := (div_lt_iff₀ (by positivity)).mp (hM.trans_le hn')
  change (S.card:ℝ) ≤ ε*n
  apply le_of_mul_le_mul_right _ hc
  refine (hS.trans (hL x n (by omega))).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) n)]

private theorem excludes (h1 : H1) (h2 : H2) {k : ℕ} (hk : 25^3 ≤ k) :
    34 < threes k.factorial := by
  let m := Nat.log 25 k
  let L := 5^(2*m)
  let q := k / L
  let t := Nat.log 5 m / 24
  have hL : 0 < L := by unfold L; positivity
  have hL' : L = 25^m := by unfold L;rw [pow_mul];rfl
  have hm : 3 ≤ m := Nat.le_log_of_pow_le (by decide) hk
  have hq : 1 ≤ q := by
    rw [show q = k/L by rfl,Nat.le_div_iff_mul_le hL,one_mul,hL']
    exact Nat.pow_log_le_self _ (by omega)
  have hq' : q < 25 := by
    rw [show q = k/L by rfl,Nat.div_lt_iff_lt_mul hL,hL',←pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  let W := fun d => ∑ i ∈ range L, suffix d (q*L+i)
  have hw : 2^18 * (5:ℝ)^m * (49/50:ℝ)^t * W (200*m) ≤ W (2*t) := h1 m q hm hq hq'
  have hv : 2^18 * (5:ℝ)^m * W (400*m) ≤ W (200*m) := h2 m q hm hq hq'
  have ha : W (2*t) ≤ 3 * (49/50:ℝ)^t * ↑L := low_sum hm hq
  have hu := (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2^18*(5:ℝ)^m*(49/50:ℝ)^t)).trans
    (hw.trans ha)
  have bound : W (400*m) < (1/2:ℝ)^34 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2^18*(5:ℝ)^m*(49/50:ℝ)^t*(2^18*(5:ℝ)^m))
    rw [← mul_assoc] at hu
    refine hu.trans_lt ?_
    rw [show (L:ℝ) = ((5:ℝ)^m)^2 by unfold L; push_cast;rw [mul_comm 2,pow_mul]]
    nlinarith [show 0 < (49/50:ℝ)^t*((5:ℝ)^m)^2 by positivity]
  have hb : suffix (400*m) k ≤ W (400*m) := by
    have hi := single_le_sum (f:=fun i => suffix (400*m) (q*L+i))
      (fun _ _ => (weight_pos _).le) (mem_range.mpr (Nat.mod_lt k hL))
    rw [show q*L+k%L = k by unfold q;rw [mul_comm,Nat.div_add_mod]] at hi
    exact hi
  by_contra! h
  have he := ((mod_threes (400*m) (F k)).trans (fewer _ _)).trans h
  exact bound.not_ge ((pow_le_pow_of_le_one (by norm_num) (by norm_num) he).trans hb)

private lemma vlower (k : ℕ) : k/5 + e (k/5) ≤ e k := by
  rw [add_comm,←e_five]
  apply (padicValNat_dvd_iff_le (Nat.factorial_pos k).ne').mp
  exact dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial (by omega))

private lemma strip_low {k : ℕ} (hk : k ≤ 125000) : 10^(k/4-8) ∣ k.factorial := by
  apply dvd_trans _ (show 10^e k ∣ k.factorial from ⟨F k,(strip_eq _).symm⟩)
  apply Nat.pow_dvd_pow
  have h1 := vlower k
  have h2 := vlower (k/5)
  have h3 := vlower (k/5/5)
  have h4 := vlower (k/5/5/5)
  have h5 := vlower (k/5/5/5/5)
  have h6 := vlower (k/5/5/5/5/5)
  have h7 := vlower (k/5/5/5/5/5/5)
  omega

private def verify : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, n, m => enough 256 35 m && verify k (n+1) (((n+1)*m) % 10^768)

private def Zone (a b : ℕ) := ∀ n, a ≤ n → n < b → 35 ≤ threes n.factorial

private lemma verify_ok (k n r m : ℕ) (he : 10^r*m = n.factorial)
    (h : verify k n (m%10^768)) : Zone n (n+k) := by
  induction k generalizing n m with
  | zero => intro i hl hu; omega
  | succ k ih =>
    rw [verify,Bool.and_eq_true,Nat.mul_mod_mod] at h
    intro i hi hu
    rcases eq_or_lt_of_le hi with rfl|hl
    · have hd := fewer n.factorial r
      rw [←he,Nat.mul_div_cancel_left _ (by positivity),he] at hd
      exact (enough_ok h.1).trans ((mod_threes _ _).trans hd)
    · have e' : 10^r * ((n+1)*m) = (n+1).factorial := by
        rw [mul_left_comm,he,Nat.factorial_succ]
      exact ih _ _ e' h.2 _ hl (by omega)

private lemma combine {a b c : ℕ} (u : Zone a b) (v : Zone b c) : Zone a c := by
  intro n hl hu
  rcases lt_or_ge n b with h|h
  · exact u n hl h
  · exact v n h hu

private def block : ℕ → ℕ → ℕ → ℕ
  | 0, x, n => x.ascFactorial n
  | k+1, x, n => block k x (n/2) * block k (x+n/2) (n-n/2)

private lemma block_eq (k x n : ℕ) : block k x n = x.ascFactorial n := by
  induction k generalizing x n with
  | zero => rfl
  | succ k ih =>
    rw [block,ih,ih,Nat.ascFactorial_mul_ascFactorial,Nat.add_sub_of_le (by omega)]

private lemma checked {a b : ℕ} (h : a ≤ 125000 ∧
    verify (b-a) a ((block 9 1 a / 10^(a/4-8))%10^768)) : Zone a b := by
  rw [block_eq,Nat.one_ascFactorial] at h
  intro i hi hu
  exact verify_ok _ _ _ _ (Nat.mul_div_cancel' (strip_low h.1)) h.2 i hi (by omega)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem through : Zone 245 32769 := by
  have u0 : Zone 245 549 := checked (by decide +kernel)
  have u1 : Zone 549 853 := checked (by decide +kernel)
  have u2 : Zone 853 1157 := checked (by decide +kernel)
  have u3 : Zone 1157 1461 := checked (by decide +kernel)
  have u4 : Zone 1461 1765 := checked (by decide +kernel)
  have u5 : Zone 1765 2069 := checked (by decide +kernel)
  have u6 : Zone 2069 2373 := checked (by decide +kernel)
  have u7 : Zone 2373 2677 := checked (by decide +kernel)
  have u8 : Zone 2677 2981 := checked (by decide +kernel)
  have u9 : Zone 2981 3285 := checked (by decide +kernel)
  have u10 : Zone 3285 3589 := checked (by decide +kernel)
  have u11 : Zone 3589 3893 := checked (by decide +kernel)
  have u12 : Zone 3893 4197 := checked (by decide +kernel)
  have u13 : Zone 4197 4501 := checked (by decide +kernel)
  have u14 : Zone 4501 4805 := checked (by decide +kernel)
  have u15 : Zone 4805 5109 := checked (by decide +kernel)
  have u16 : Zone 5109 5413 := checked (by decide +kernel)
  have u17 : Zone 5413 5717 := checked (by decide +kernel)
  have u18 : Zone 5717 6021 := checked (by decide +kernel)
  have u19 : Zone 6021 6325 := checked (by decide +kernel)
  have u20 : Zone 6325 6629 := checked (by decide +kernel)
  have u21 : Zone 6629 6933 := checked (by decide +kernel)
  have u22 : Zone 6933 7237 := checked (by decide +kernel)
  have u23 : Zone 7237 7541 := checked (by decide +kernel)
  have u24 : Zone 7541 7845 := checked (by decide +kernel)
  have u25 : Zone 7845 8149 := checked (by decide +kernel)
  have u26 : Zone 8149 8453 := checked (by decide +kernel)
  have u27 : Zone 8453 8757 := checked (by decide +kernel)
  have u28 : Zone 8757 9061 := checked (by decide +kernel)
  have u29 : Zone 9061 9365 := checked (by decide +kernel)
  have u30 : Zone 9365 9669 := checked (by decide +kernel)
  have u31 : Zone 9669 9973 := checked (by decide +kernel)
  have u32 : Zone 9973 10277 := checked (by decide +kernel)
  have u33 : Zone 10277 10581 := checked (by decide +kernel)
  have u34 : Zone 10581 10885 := checked (by decide +kernel)
  have u35 : Zone 10885 11189 := checked (by decide +kernel)
  have u36 : Zone 11189 11493 := checked (by decide +kernel)
  have u37 : Zone 11493 11797 := checked (by decide +kernel)
  have u38 : Zone 11797 12101 := checked (by decide +kernel)
  have u39 : Zone 12101 12405 := checked (by decide +kernel)
  have u40 : Zone 12405 12709 := checked (by decide +kernel)
  have u41 : Zone 12709 13013 := checked (by decide +kernel)
  have u42 : Zone 13013 13317 := checked (by decide +kernel)
  have u43 : Zone 13317 13621 := checked (by decide +kernel)
  have u44 : Zone 13621 13925 := checked (by decide +kernel)
  have u45 : Zone 13925 14229 := checked (by decide +kernel)
  have u46 : Zone 14229 14533 := checked (by decide +kernel)
  have u47 : Zone 14533 14837 := checked (by decide +kernel)
  have u48 : Zone 14837 15141 := checked (by decide +kernel)
  have u49 : Zone 15141 15445 := checked (by decide +kernel)
  have u50 : Zone 15445 15749 := checked (by decide +kernel)
  have u51 : Zone 15749 16053 := checked (by decide +kernel)
  have u52 : Zone 16053 16357 := checked (by decide +kernel)
  have u53 : Zone 16357 16661 := checked (by decide +kernel)
  have u54 : Zone 16661 16965 := checked (by decide +kernel)
  have u55 : Zone 16965 17269 := checked (by decide +kernel)
  have u56 : Zone 17269 17573 := checked (by decide +kernel)
  have u57 : Zone 17573 17877 := checked (by decide +kernel)
  have u58 : Zone 17877 18181 := checked (by decide +kernel)
  have u59 : Zone 18181 18485 := checked (by decide +kernel)
  have u60 : Zone 18485 18789 := checked (by decide +kernel)
  have u61 : Zone 18789 19093 := checked (by decide +kernel)
  have u62 : Zone 19093 19397 := checked (by decide +kernel)
  have u63 : Zone 19397 19701 := checked (by decide +kernel)
  have u64 : Zone 19701 20005 := checked (by decide +kernel)
  have u65 : Zone 20005 20309 := checked (by decide +kernel)
  have u66 : Zone 20309 20613 := checked (by decide +kernel)
  have u67 : Zone 20613 20917 := checked (by decide +kernel)
  have u68 : Zone 20917 21221 := checked (by decide +kernel)
  have u69 : Zone 21221 21525 := checked (by decide +kernel)
  have u70 : Zone 21525 21829 := checked (by decide +kernel)
  have u71 : Zone 21829 22133 := checked (by decide +kernel)
  have u72 : Zone 22133 22437 := checked (by decide +kernel)
  have u73 : Zone 22437 22741 := checked (by decide +kernel)
  have u74 : Zone 22741 23045 := checked (by decide +kernel)
  have u75 : Zone 23045 23349 := checked (by decide +kernel)
  have u76 : Zone 23349 23653 := checked (by decide +kernel)
  have u77 : Zone 23653 23957 := checked (by decide +kernel)
  have u78 : Zone 23957 24261 := checked (by decide +kernel)
  have u79 : Zone 24261 24565 := checked (by decide +kernel)
  have u80 : Zone 24565 24869 := checked (by decide +kernel)
  have u81 : Zone 24869 25173 := checked (by decide +kernel)
  have u82 : Zone 25173 25477 := checked (by decide +kernel)
  have u83 : Zone 25477 25781 := checked (by decide +kernel)
  have u84 : Zone 25781 26085 := checked (by decide +kernel)
  have u85 : Zone 26085 26389 := checked (by decide +kernel)
  have u86 : Zone 26389 26693 := checked (by decide +kernel)
  have u87 : Zone 26693 26997 := checked (by decide +kernel)
  have u88 : Zone 26997 27301 := checked (by decide +kernel)
  have u89 : Zone 27301 27605 := checked (by decide +kernel)
  have u90 : Zone 27605 27909 := checked (by decide +kernel)
  have u91 : Zone 27909 28213 := checked (by decide +kernel)
  have u92 : Zone 28213 28517 := checked (by decide +kernel)
  have u93 : Zone 28517 28821 := checked (by decide +kernel)
  have u94 : Zone 28821 29125 := checked (by decide +kernel)
  have u95 : Zone 29125 29429 := checked (by decide +kernel)
  have u96 : Zone 29429 29733 := checked (by decide +kernel)
  have u97 : Zone 29733 30037 := checked (by decide +kernel)
  have u98 : Zone 30037 30341 := checked (by decide +kernel)
  have u99 : Zone 30341 30645 := checked (by decide +kernel)
  have u100 : Zone 30645 30949 := checked (by decide +kernel)
  have u101 : Zone 30949 31253 := checked (by decide +kernel)
  have u102 : Zone 31253 31557 := checked (by decide +kernel)
  have u103 : Zone 31557 31861 := checked (by decide +kernel)
  have u104 : Zone 31861 32165 := checked (by decide +kernel)
  have u105 : Zone 32165 32469 := checked (by decide +kernel)
  have u106 : Zone 32469 32769 := checked (by decide +kernel)
  exact (combine (combine (combine (combine (combine (combine u0 (combine u1 u2)) (combine u3 (combine u4 u5))) (combine (combine u6 (combine u7 u8)) (combine (combine u9 u10) (combine u11 u12)))) (combine (combine (combine u13 (combine u14 u15)) (combine u16 (combine u17 u18))) (combine (combine u19 (combine u20 u21)) (combine (combine u22 u23) (combine u24 u25))))) (combine (combine (combine (combine u26 (combine u27 u28)) (combine u29 (combine u30 u31))) (combine (combine u32 (combine u33 u34)) (combine (combine u35 u36) (combine u37 u38)))) (combine (combine (combine u39 (combine u40 u41)) (combine (combine u42 u43) (combine u44 u45))) (combine (combine u46 (combine u47 u48)) (combine (combine u49 u50) (combine u51 u52)))))) (combine (combine (combine (combine (combine u53 (combine u54 u55)) (combine u56 (combine u57 u58))) (combine (combine u59 (combine u60 u61)) (combine (combine u62 u63) (combine u64 u65)))) (combine (combine (combine u66 (combine u67 u68)) (combine (combine u69 u70) (combine u71 u72))) (combine (combine u73 (combine u74 u75)) (combine (combine u76 u77) (combine u78 u79))))) (combine (combine (combine (combine u80 (combine u81 u82)) (combine u83 (combine u84 u85))) (combine (combine u86 (combine u87 u88)) (combine (combine u89 u90) (combine u91 u92)))) (combine (combine (combine u93 (combine u94 u95)) (combine (combine u96 u97) (combine u98 u99))) (combine (combine u100 (combine u101 u102)) (combine (combine u103 u104) (combine u105 u106)))))))

theorem initial (k : ℕ) (hk : k ≤ 32768) : (Nat.digits 10 k.factorial).count 3 ≠ 34 := by
  rcases lt_or_ge k 245 with h|h
  · exact first_cases k h
  · exact (show 34 < threes k.factorial from through k h (by omega)).ne'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072177.main := by
  intro h1 h2 k
  rcases le_or_gt k 32768 with h|h
  · exact initial k h
  · exact (excludes h1 h2 (k:=k) (by omega)).ne'

end OMA.R_oeis_a072177_R1
