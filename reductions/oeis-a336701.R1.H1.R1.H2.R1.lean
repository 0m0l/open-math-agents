import OMAReductions.R_oeis_a336701_R1_H1_R1

/-!
# A336701, σ(k) = 4k + 2 with k even

Credit to @EN1AK for the parent and @Air-crypto #174168 for the dyadic
split. This develops our #272994 adaptive bound, using the support sieve
of #272838, the Euler decomposition of #271943 and a residue argument
as in #271287. The Euler prime is distinguished by its exponent, not size.

Write k = 2^a m. The odd part m is coprime to σ(m), which is twice an
odd number. At a threshold U, the local fractions are either 1, exact,
or (p−1)/p. If their product X/Y has odd numerator then every numerator
divides its own block and each denominator divides its divisor sum.
Thus Y = 2X would force X = 1 by coprimality, hence Y = 1, a contradiction.
This supplies separation even with the Mersenne factor above threshold.

Remove the Euler block p^b, leaving t². With t fixed, the bound on the
Mersenne factor leaves finitely many a. Recover the prime by division
and, when b > 1, the entire power by a second division. Both uniform
exclusions are open.
-/

namespace OMA.R_oeis_a336701_R1_H1_R1_H2_R1
open Finset ArithmeticFunction

/-- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
private lemma product_threshold {ι : Type} (w : ι → ℕ) (A : ℕ) (s : Finset ι)
    (hw : ∀ i ∈ s, 0 < w i) (B : ℕ) (hb : 0 < B) :
    ∃ U, A*B ≤ U ∧ U ≤ (A*B)^(2^s.card) ∧
      A*B*∏ i ∈ s, (if w i ≤ U then w i else 1) ≤ U := by
  classical
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, w i ≤ A*B
    · obtain ⟨i,hi,hi'⟩ := h
      have hwi := hw i hi
      obtain ⟨U,hU,hmax,hprod⟩ := ih (s.erase i) (erase_ssubset hi)
        (fun j hj => hw j (mem_of_mem_erase hj)) _ (Nat.mul_pos hb hwi)
      have hstep : A*B ≤ A*(B*w i) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hwi)
      refine ⟨U,hstep.trans hU,hmax.trans ?_,?_⟩
      · have hcard : s.card = (s.erase i).card + 1 := by
          rw [card_erase_of_mem hi];have := card_pos.mpr ⟨i,hi⟩;omega
        rw [hcard,pow_succ',pow_mul]
        exact Nat.pow_le_pow_left (by rw [← mul_assoc,sq];exact Nat.mul_le_mul_left _ hi') _
      · rw [← mul_prod_erase _ _ hi,if_pos (hi'.trans (hstep.trans hU)),← mul_assoc,mul_assoc A B]
        exact hprod
    · push Not at h
      refine ⟨A*B,le_rfl,Nat.le_self_pow (by positivity) _,?_⟩
      rw [prod_eq_one (fun i hi => if_neg (h i hi).not_ge),mul_one]

private lemma mc_block_ratio {p i : ℕ} (hp : Nat.Prime p) :
    0 < sigma 1 (p^i) ∧ p^i ≤ sigma 1 (p^i) ∧
    ((p^i : ℕ) : ℚ) / sigma 1 (p^i) - ((p-1 : ℕ) : ℚ) / p =
      1 / ((p : ℚ) * sigma 1 (p^i)) := by
  have hp0 := hp.pos
  have ha : p^i ≤ sigma 1 (p^i) := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ]
    exact Nat.le_add_left _ _
  have hs : 0 < sigma 1 (p^i) := lt_of_lt_of_le (pow_pos hp0 i) ha
  have hg : sigma 1 (p^i) * (p-1) + 1 = p^i * p := by
    rw [sigma_one_apply_prime_pow hp, ← pow_succ]
    simpa only [Nat.sub_add_cancel (show 1 ≤ p from hp0)] using geom_sum_mul_add (p-1) (i+1)
  have he : (sigma 1 (p^i) : ℚ) * ((p-1 : ℕ) : ℚ) + 1 = ((p^i : ℕ) : ℚ) * p := by
    exact_mod_cast hg
  refine ⟨hs, ha, ?_⟩
  field_simp
  linarith only [he]

private lemma mc_mul_error {x y a b e f : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hx : |x-a| ≤ e) (hb : |y-b| ≤ f) :
    |x*y-a*b| ≤ e+f := by
  calc
    |x*y-a*b| ≤ |x*y-a*y| + |a*y-a*b| := abs_sub_le _ _ _
    _ = |x-a| * y + a * |y-b| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg ha]
    _ ≤ e+f := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy').trans hx)
      ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hb)


/-- Odd numerator means only exact and omitted blocks occurred.
For those products the two divisibilities preserve coprimality. -/
private lemma local73 {p e U : ℕ} (hp : p.Prime) (ho : Odd p) (he0 : 0 < e) (hu : 0 < U) :
    ∃ x y : ℕ, 0 < y ∧ x ≤ y ∧ y ∣ p^e * sigma 1 (p^e) ∧
      (Odd x → x ∣ p^e ∧ y ∣ sigma 1 (p^e) ∧ (x = 1 → y = 1)) ∧
      y ≤ (if p ≤ U then p else 1)*(if sigma 1 (p^e) ≤ U then sigma 1 (p^e) else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/sigma 1 (p^e)| ≤ 1/(U:ℚ) := by
  have hp0 := hp.pos
  obtain ⟨hsp,ha,he⟩ := mc_block_ratio (i := e) hp
  have hne : p^e ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt he0.ne')
  have hc : Odd (p-1) → False := by rw [Nat.odd_iff] at ho ⊢; omega
  split_ifs with h h' h''
  · refine ⟨p^e,_,hsp,ha,dvd_mul_left _ _,fun _ => ⟨dvd_refl _,dvd_refl _,fun hh => (hne hh).elim⟩,
      Nat.le_mul_of_pos_left _ hp0,?_⟩
    rw [sub_self,abs_zero]; positivity
  · refine ⟨p-1,p,hp0,Nat.sub_le _ _,dvd_mul_of_dvd_left (dvd_pow_self _ he0.ne') _,
      fun h => (hc h).elim,by simp,?_⟩
    rw [abs_sub_comm,he,abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast (le_of_not_ge h').trans (Nat.le_mul_of_pos_left _ hp0)
  · refine ⟨p^e,_,hsp,ha,dvd_mul_left _ _,fun _ => ⟨dvd_refl _,dvd_refl _,fun hh => (hne hh).elim⟩,
      by simp,?_⟩
    rw [sub_self,abs_zero]; positivity
  · refine ⟨1,1,Nat.one_pos,le_rfl,one_dvd _,by simp,by simp,?_⟩
    have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
      rw [Nat.cast_sub hp0,Nat.cast_one];field_simp;ring
    have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
    exact le_trans (by linarith only [he,hdiff,hn] : _ ≤ (1:ℚ)/p)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h))

private lemma joint73 {m U : ℕ} (hm : 0 < m) (ho : Odd m) (hu : 0 < U) :
    ∃ X Y : ℕ, 0 < Y ∧ Y ∣ m*sigma 1 m ∧
      (Odd X → X ∣ m ∧ Y ∣ sigma 1 m ∧ (X=1 → Y=1)) ∧
      Y ≤ ∏ p ∈ m.primeFactors,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
      |(X:ℚ)/Y - (m:ℚ)/sigma 1 m| ≤ (m.primeFactors.card:ℚ)/U := by
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have hall (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) :
      let a := ∏ p ∈ s, p^m.factorization p
      let b := ∏ p ∈ s, sigma 1 (p^m.factorization p)
      ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ a*b ∧
        (Odd X → X ∣ a ∧ Y ∣ b ∧ (X=1 → Y=1)) ∧ Y ≤ ∏ p ∈ s,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
        |(X:ℚ)/Y - (a:ℚ)/b| ≤ (s.card:ℚ)/U := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,by simp⟩
    | @insert p s hps ih =>
      have hp := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have he0 : 0 < m.factorization p :=
        (hp'.dvd_iff_one_le_factorization hm.ne').mp (Nat.dvd_of_mem_primeFactors hp)
      obtain ⟨x,y,hy,hxy,hy',hxo,hdy,he⟩ := local73 hp' (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) he0 hu
      obtain ⟨X,Y,hY,hXY,hY',hXo,hdY,hE⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      refine ⟨x*X,y*Y,Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,?_,?_,?_,?_⟩
      · rw [prod_insert hps,prod_insert hps,mul_mul_mul_comm]
        exact Nat.mul_dvd_mul hy' hY'
      · rw [prod_insert hps,prod_insert hps,Nat.odd_mul]
        rintro ⟨hx,hX⟩
        obtain ⟨hx,hy,h1⟩ := hxo hx
        obtain ⟨hX,hY,h2⟩ := hXo hX
        refine ⟨Nat.mul_dvd_mul hx hX,Nat.mul_dvd_mul hy hY,fun hh => ?_⟩
        have hx' := Nat.eq_one_of_dvd_one (hh ▸ dvd_mul_right x X : x ∣ 1)
        have hX' := Nat.eq_one_of_dvd_one (hh ▸ dvd_mul_left X x : X ∣ 1)
        rw [h1 hx',h2 hX',mul_one]
      · rw [prod_insert hps]; exact Nat.mul_le_mul hdy hdY
      · simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_mul,mul_div_mul_comm,
          Nat.cast_add,Nat.cast_one,add_div]
        obtain ⟨hsp,ha,_⟩ := mc_block_ratio (i := m.factorization p) hp'
        rw [add_comm]
        exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
          (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) he hE
  have h := hall m.primeFactors (Subset.refl _)
  have hmp : (∏ p ∈ m.primeFactors, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  rw [hmp,hsprod] at h
  obtain ⟨X,Y,hy,_,hyd,hxo,hd,he⟩ := h
  exact ⟨X,Y,hy,hyd,hxo,hd,he⟩

/-- Even when M is above threshold, an accidental ratio 1/2 is impossible.
If the numerator is odd, it uses only exact blocks and ones. Coprimality
then forces it to be one, leaving a denominator of one as well. -/
private lemma exclude73 {X Y m S : ℕ} (ho : Odd m) (hs : ¬ 4 ∣ S) (hc : m.Coprime S)
    (hy : Y ∣ m*S) (he : Odd X → X ∣ m ∧ Y ∣ S ∧ (X=1 → Y=1)) :
    ¬ 4 ∣ Y ∧ 2*X ≠ Y := by
  have h4 : ¬ 4 ∣ Y := fun hd => hs ((ho.coprime_two_left.pow_left 2).dvd_of_dvd_mul_left (hd.trans hy))
  refine ⟨h4,fun hh => ?_⟩
  have hxo : Odd X := by rw [Nat.odd_iff];omega
  obtain ⟨hxm,hys,h1⟩ := he hxo
  have hxy : X ∣ Y := ⟨2,hh.symm.trans (mul_comm _ _)⟩
  have hx : X = 1 := Nat.eq_one_of_dvd_one (by simpa [hc.gcd_eq_one] using Nat.dvd_gcd hxm (hxy.trans hys))
  have := h1 hx
  omega

/-- Separate the reciprocal from the dyadic target by the odd denominator.
When M is omitted, the comparison target is 1/2 instead of M/(2M+2). -/
private lemma sep73 {u v X Y m S U s : ℕ} (hne : 2*v*X ≠ u*Y)
    (hy : 0 < Y) (hu : 0 < U) (hv : v ≤ 2*u)
    (herr : |(X:ℚ)/Y-(m:ℚ)/S| ≤ (s:ℚ)/U)
    (hrem : |2*(v:ℚ)*(m/S)-(u:ℚ)| ≤ 5*u/U)
    (hden : (4*s+5)*u*Y < U) : False := by
  have hsmall : |2*(v:ℚ)*X-u*Y| < 1 := by
    rw [show 2*(v:ℚ)*X-u*Y = (2*v*((X:ℚ)/Y-(m:ℚ)/S)+(2*v*((m:ℚ)/S)-u))*Y by
      field_simp; ring, abs_mul,abs_of_pos (by exact_mod_cast hy : (0:ℚ)<Y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity))
    rw [abs_mul,abs_of_nonneg (show (0:ℚ) ≤ 2*v by positivity)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left herr (by positivity)) hrem) (by positivity))
    rw [← mul_div_assoc,← add_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show (2*v*s+5*u)*Y < U by
      apply lt_of_le_of_lt _ hden
      apply Nat.mul_le_mul_right
      nlinarith only [Nat.mul_le_mul_right s hv])
  obtain ⟨hl,hr⟩ := abs_lt.mp hsmall
  have h₁ : 2*v*X < u*Y+1 := by exact_mod_cast (show 2*(v:ℚ)*X < u*Y+1 by linarith)
  have h₂ : u*Y < 2*v*X+1 := by exact_mod_cast (show (u:ℚ)*Y < 2*v*X+1 by linarith)
  have heq : 2*v*X=u*Y := by omega
  exact hne heq

private lemma gap73 {M X Y m S U s : ℕ} (ho : Odd M) (h4 : ¬ 4 ∣ Y) (h2 : 2*X ≠ Y)
    (hy : 0 < Y) (hu : 0 < U) (hs : U ≤ M*S) (hm : 0 < m) (hl : m ≤ S)
    (he : M*S = 2*(M+1)*m+2) (herr : |(X:ℚ)/Y-(m:ℚ)/S| ≤ (s:ℚ)/U)
    (hden : (4*s+5)*(if M ≤ U then M else 1)*Y < U) : False := by
  have hS := hm.trans_le hl
  have hM := ho.pos
  have he' : (M:ℚ)*S = 2*(M+1:ℚ)*m+2 := by exact_mod_cast he
  split at hden
  next h =>
    refine sep73 (v := M+1) ?_ hy hu (by omega) herr ?_ hden
    · intro hh
      apply h4
      apply (ho.coprime_two_left.pow_left 2).dvd_of_dvd_mul_left
      rw [← hh]
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 2 ho.add_one.two_dvd) _
    rw [show 2*((M+1:ℕ):ℚ)*(m/S)-M = -(2/S) by
      push_cast;field_simp;linear_combination -he',abs_neg,abs_of_pos (by positivity : (0:ℚ)<2/S)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show 2*U ≤ 5*M*S by nlinarith only [hs,Nat.zero_le U])
  next h =>
    refine sep73 (v := 1) (by simpa using h2) hy hu (by decide) herr ?_ hden
    rw [show 2*((1:ℕ):ℚ)*(m/S)-((1:ℕ):ℚ) = -((2*m+2)/(M*S)) by
      push_cast;field_simp;linear_combination -he',abs_neg,abs_of_pos (by positivity : (0:ℚ)<(2*m+2)/(M*S))]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (2*m+2)*U ≤ 5*1*(M*S) by
      rw [mul_comm M]
      exact (Nat.mul_le_mul (show 2*m+2 ≤ 5*1*S by omega) (le_of_not_ge h)).trans (by rw [mul_assoc]))

/-- A single additional weight M handles the entire power of two.
Consequently the bound only depends on the number of distinct odd primes. -/
private lemma uniform73 {M m : ℕ} (hM : Odd M) (hm : 0 < m) (ho : Odd m)
    (hs : ¬4 ∣ sigma 1 m) (hc : m.Coprime (sigma 1 m)) (he : M*sigma 1 m=2*(M+1)*m+2) :
    M*sigma 1 m < (4*m.primeFactors.card+6)^(2^(m.primeFactors.card*2+1)) := by
  let A := 4*m.primeFactors.card+6
  let s := m.primeFactors ×ˢ (univ : Finset Bool)
  let w (i : ℕ × Bool) := if i.1 = 0 then M else
    if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hn : (0,false) ∉ s := fun h => (Nat.prime_of_mem_primeFactors
    (mem_product.mp h).1).ne_zero rfl
  have hw (i : ℕ × Bool) (hi : i ∈ insert (0,false) s) : 0 < w i := by
    rcases mem_insert.mp hi with rfl|hi
    · exact hM.pos
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w;rw [if_neg hp.ne_zero]
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold w A _ hw 1 Nat.one_pos
  rw [mul_one,card_insert_of_notMem hn,show s.card = m.primeFactors.card*2 by
    unfold s;rw [card_product,show (univ : Finset Bool).card = 2 by decide]] at hmax
  have hu : 0 < U := lt_of_lt_of_le (by unfold A;positivity) hU
  obtain ⟨X,Y,hy,hyz,ht,hd,herr⟩ := joint73 hm ho hu
  obtain ⟨h4,h2⟩ := exclude73 ho hs hc hyz ht
  have hden : (4*m.primeFactors.card+5)*(if M ≤ U then M else 1)*Y < U := by
    rw [mul_one,prod_insert hn,show w (0,false) = M from rfl,← mul_assoc] at hprod
    apply lt_of_lt_of_le _ hprod
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
      (show 4*m.primeFactors.card+5 < A by unfold A;omega)
      (by split;exact hM.pos;exact Nat.one_pos)) hy)
    apply Nat.mul_le_mul_left
    apply hd.trans
    unfold s
    rw [prod_product]
    apply le_of_eq
    refine prod_congr rfl (fun p hp => ?_)
    simp only [Fintype.prod_bool,w,(Nat.prime_of_mem_primeFactors hp).ne_zero,
      if_true,if_false,Bool.false_eq_true]
    exact mul_comm _ _
  apply lt_of_lt_of_le _ hmax
  by_contra! h
  have hms : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩)
  exact gap73 hM h4 h2 hy hu h hm hms he herr hden

-- Adapted from the prime-power comparison in our A65 Abundant.lean, necessary_product.
private lemma euler70 {m : ℕ} (hm : 0 < m) :
    sigma 1 m * (∏ p ∈ m.primeFactors, (p-1)) ≤ m * (∏ p ∈ m.primeFactors, p) := by
  have hprod : (∏ p ∈ m.primeFactors, p^m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have h : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p) * (p-1)) ≤
      ∏ p ∈ m.primeFactors, p^m.factorization p * p := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [sigma_one_apply_prime_pow hpr, ← pow_succ]
    have hg := geom_sum_mul_add (p-1) (m.factorization p+1)
    rw [Nat.sub_add_cancel hpr.one_le] at hg
    omega
  rwa [prod_mul_distrib, prod_mul_distrib, hsprod, hprod] at h

/-- Exchange every prime outside the trial list for a missing smaller candidate.
This is the reciprocal version of our comparison for A067843 (#268401). -/
private lemma compare71 {m D b : ℕ} (s : Finset ℕ) (hD : 1 < D)
    (hs : ∀ p ∈ s, 1 < p ∧ p ≤ D)
    (ho : ∀ p ∈ m.primeFactors, p ∉ s → D ≤ p)
    (hk : m.primeFactors.card ≤ s.card)
    (hc : 1000 * (∏ p ∈ s, p) < b * (∏ p ∈ s, (p-1))) :
    1000 * (∏ p ∈ m.primeFactors, p) < b * (∏ p ∈ m.primeFactors, (p-1)) := by
  let w := fun p : ℕ => (p : ℚ) / (p-1 : ℕ)
  have mono {x y : ℕ} (hx : 1 < x) (hxy : x ≤ y) : w y ≤ w x := by
    unfold w
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt (hx.trans_le hxy))
      (by exact_mod_cast Nat.sub_pos_of_lt hx), Nat.cast_sub hx.le,
      Nat.cast_sub (hx.le.trans hxy), Nat.cast_one]
    linarith only [show (x:ℚ) ≤ y by exact_mod_cast hxy]
  have hcD : 1 ≤ w D := by
    rw [show w D = (D:ℚ)/(D-1:ℕ) from rfl, one_le_div (by exact_mod_cast Nat.sub_pos_of_lt hD)]
    exact_mod_cast Nat.sub_le D 1
  let t := m.primeFactors
  have hdiff : (t \ s).card ≤ (s \ t).card := by
    have h₁ := card_sdiff_add_card_inter t s
    have h₂ := card_sdiff_add_card_inter s t
    rw [inter_comm] at h₂
    change t.card ≤ s.card at hk
    omega
  have hnn (p : ℕ) : 0 ≤ w p := by unfold w; positivity
  have hprod : (∏ p ∈ t, w p) ≤ ∏ p ∈ s, w p := by
    rw [← prod_inter_mul_prod_sdiff t s, ← prod_inter_mul_prod_sdiff s t, inter_comm s t]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p _ => hnn p)
    calc
      _ ≤ ∏ _p ∈ t \ s, w D := prod_le_prod (fun p _ => hnn p) fun p hp =>
        mono hD (ho p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
      _ ≤ ∏ _p ∈ s \ t, w D := by simpa only [prod_const] using pow_le_pow_right₀ hcD hdiff
      _ ≤ _ := prod_le_prod (fun _ _ => hnn _) fun p hp =>
        (hs p (mem_sdiff.mp hp).1).elim fun h k => mono h k
  unfold w at hprod
  rw [prod_div_distrib, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    ← Nat.cast_prod, ← Nat.cast_prod] at hprod
  have ht0 : 0 < ∏ p ∈ t, (p-1) := prod_pos fun _ hp =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hs0 : 0 < ∏ p ∈ s, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (hs p hp).1
  have hh := (div_le_div_iff₀ (by exact_mod_cast ht0) (by exact_mod_cast hs0)).mp hprod
  have hnat : (∏ p ∈ t, p)*(∏ p ∈ s, (p-1)) ≤ (∏ p ∈ s, p)*(∏ p ∈ t, (p-1)) := by
    exact_mod_cast hh
  have hlt : 1000*(∏ p ∈ t, p) < b*(∏ p ∈ t, (p-1)) := by
    apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ s, (p-1))
    nlinarith only [hnat, Nat.mul_lt_mul_of_pos_right hc ht0]
  exact hlt
private lemma apply71 {m b c d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hs : c * sigma 1 m * (∏ p ∈ m.primeFactors, (p-1)) ≤
      d * m * (∏ p ∈ m.primeFactors, p))
    (ht : 1000 * (∏ p ∈ m.primeFactors, p) < b * (∏ p ∈ m.primeFactors, (p-1))) :
    1000 * c * sigma 1 m < b * d * m := by
  apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ m.primeFactors, (p-1))
  have hu := Nat.mul_lt_mul_of_pos_left ht (Nat.mul_pos hd hm)
  nlinarith only [Nat.mul_le_mul_left 1000 hs, hu]

private lemma basic71 {m b : ℕ} (hm : 0 < m)
    (ht : 1000 * (∏ p ∈ m.primeFactors, p) < b * (∏ p ∈ m.primeFactors, (p-1))) :
    1000 * sigma 1 m < b * m := by
  simpa using apply71 (c := 1) (d := 1) hm (by decide) (by simpa using euler70 hm) ht

private lemma trial72 {m : ℕ} (hm : Odd m) (D b k lo : ℕ)
    (hr : ∀ p ∈ m.primeFactors, lo ≤ p)
    (hk : m.primeFactors.card ≤ k) (hD : 1 < D)
    (hc : let s := (range D).filter fun q => lo ≤ q ∧ Nat.Prime q
          k ≤ s.card ∧ 1000*(∏ p ∈ s, p) < b*(∏ p ∈ s, (p-1))) :
    1000*sigma 1 m < b*m := by
  let s := (range D).filter fun q => lo ≤ q ∧ Nat.Prime q
  apply basic71 hm.pos
  refine compare71 s hD ?_ ?_ (hk.trans hc.1) hc.2
  · intro p hp
    obtain ⟨h,_,hp⟩ := mem_filter.mp hp
    exact ⟨hp.one_lt,(mem_range.mp h).le⟩
  · intro p hp hnot
    exact le_of_not_gt (fun h => hnot (mem_filter.mpr
      ⟨mem_range.mpr h, hr p hp, Nat.prime_of_mem_primeFactors hp⟩))

private lemma support73 {M m : ℕ} (hm : Odd m) (he : M*sigma 1 m=2*(M+1)*m+2) :
    3 ≤ m.primeFactors.card ∧ (M=3 → 6 ≤ m.primeFactors.card) ∧
    (¬3 ∣ m → 7 ≤ m.primeFactors.card) ∧
    (¬3 ∣ m → ¬5 ∣ m → 15 ≤ m.primeFactors.card) := by
  have hlo (p : ℕ) (hp : p ∈ m.primeFactors) : 3 ≤ p := by
    have ho := Nat.odd_iff.mp (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hg : 2*m < sigma 1 m := by
    by_contra! h
    nlinarith only [he,Nat.mul_le_mul_left M h,Nat.zero_le m]
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! ht
    have := trial72 hm 6 2000 2 3 hlo (by omega) (by decide) (by decide +kernel)
    omega
  · rintro rfl
    by_contra! ht
    have := trial72 hm 14 2666 5 3 hlo (by omega) (by decide) (by decide +kernel)
    omega
  · intro h3
    by_contra! ht
    have := trial72 hm 20 2000 6 5 (by
      intro p hp
      have ho := Nat.odd_iff.mp (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
      have hn : p ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have := hlo p hp; omega) (by omega) (by decide) (by decide +kernel)
    omega
  · intro h3 h5
    by_contra! ht
    have := trial72 hm 60 2000 14 7 (by
      intro p hp
      have ho := Nat.odd_iff.mp (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
      have hn : p ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have hn' : p ≠ 5 := fun h => h5 (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have := hlo p hp; omega) (by omega) (by decide) (by decide +kernel)
    omega

private lemma count73 {t p b m : ℕ} (ht : Odd t) (hp : p.Prime) (hb : 0 < b)
    (hc : (t^2).Coprime (p^b)) (he : m = t^2*p^b) :
    m.primeFactors.card=t.primeFactors.card+1 := by
  have hnot : p ∉ t.primeFactors := by
    intro h
    have h₁ := dvd_pow (Nat.dvd_of_mem_primeFactors h) (show 2 ≠ 0 by decide)
    have h₂ := dvd_pow_self p hb.ne'
    exact hp.not_dvd_one (by simpa [hc.gcd_eq_one] using Nat.dvd_gcd h₁ h₂)
  rw [he,Nat.primeFactors_mul (pow_ne_zero _ ht.pos.ne') (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_pow t (by decide),Nat.primeFactors_pow p hb.ne',Nat.Prime.primeFactors hp,
    union_comm,singleton_union,card_insert_of_notMem hnot]

private lemma twenty73 {m : ℕ} (hm : Odd m) (h3 : ¬3 ∣ m)
    (he : 3*sigma 1 m=2*(3+1)*m+2) : 20 ≤ m.primeFactors.card := by
  by_contra! h
  have := trial72 hm 74 2666 19 5 (by
    intro p hp
    have ho := Nat.odd_iff.mp (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    have hn : p ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega) (by omega) (by decide) (by decide +kernel)
  omega

-- The sum parity argument adapts @para1lel's odd_sigma_square for oeis-a339599.R1.H2.R1.
private lemma geom_odd73 {p : ℕ} (hp : Odd p) (a : ℕ) :
    Odd (∑ i ∈ range (a + 1), p ^ i) ↔ Even a := by
  rw [odd_sum_iff_odd_card_odd, filter_eq_self.mpr (fun i _ => hp.pow),
    card_range, Nat.odd_add_one, Nat.not_odd_iff_even]

private lemma square73 {n : ℕ} (hn : Odd n) (hs : Odd (sigma 1 n)) : IsSquare n := by
  rw [sigma_one_apply, Nat.sum_divisors hn.pos.ne'] at hs
  rw [Nat.prod_primeFactors_pow_factorization hn.pos.ne']
  refine isSquare_prod _ fun p hp => ?_
  have ho := hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  exact ((geom_odd73 ho _).mp (hs.of_dvd_nat (dvd_prod_of_mem _ hp))).isSquare_pow p

private lemma geom_pair73 (q k : ℕ) :
    (∑ i ∈ range (2 * k), q ^ i) = (q + 1) * ∑ i ∈ range k, (q ^ 2) ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, pow_succ, pow_mul]
    ring

-- Adapted from the Euler form argument for superperfect numbers, as in the discussion
-- of Yamada (2020), Corollary 1.5. Here the odd multiplier M is retained throughout.
private lemma euler73 {m M n : ℕ} (hm : Odd m) (hM : Odd M) (hn : Odd n)
    (hs : M*sigma 1 m = 2*n) :
    ∃ t p b : ℕ, Odd t ∧ p.Prime ∧ p%4=1 ∧ b%4=1 ∧ (t^2).Coprime (p^b) ∧
      m=t^2*p^b ∧ Odd (sigma 1 (t^2)) ∧ (p+1)/2 ∣ n := by
  have h2 : 2 ∣ sigma 1 m := by
    apply (Nat.prime_two.dvd_mul.mp (show 2 ∣ M*sigma 1 m by rw [hs]; exact dvd_mul_right _ _)).resolve_left
    exact hM.not_two_dvd_nat
  let f := fun p : ℕ => ∑ i ∈ range (m.factorization p + 1), p ^ i
  rw [sigma_one_apply, Nat.sum_divisors hm.pos.ne'] at h2
  obtain ⟨p, hp, hp2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff f).mp h2
  have hprime := Nat.prime_of_mem_primeFactors hp
  have ho := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hexp : Odd (m.factorization p) := by
    apply Nat.not_even_iff_odd.mp
    intro he
    exact Nat.not_even_iff_odd.mpr ((geom_odd73 ho _).mpr he) (even_iff_two_dvd.mpr hp2)
  obtain ⟨j, hj⟩ := hexp.exists_bit1
  have hpodd := Nat.odd_iff.mp ho
  let x := ordCompl[p] m
  have hx : Odd x := hm.of_dvd_nat (Nat.ordCompl_dvd m p)
  have hcop : x.Coprime (p^m.factorization p) :=
    (Nat.coprime_ordCompl hprime hm.pos.ne').symm.pow_right _
  have hxm : x*p^m.factorization p = m := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self m p
  have hsplit : M * (sigma 1 x * ((p+1)/2 * ∑ i ∈ range (j+1), (p^2)^i)) = n := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [mul_left_comm 2 M, mul_left_comm 2 (sigma 1 x), ← mul_assoc 2,
      show 2 * ((p+1)/2) = p+1 by omega, ← geom_pair73, ← hs, ← hxm,
      isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply_prime_pow hprime,
      hj, Nat.mul_succ]
  rw [← hsplit, Nat.odd_mul, Nat.odd_mul, Nat.odd_mul] at hn
  have hhalf := Nat.odd_iff.mp hn.2.2.1
  have he := Nat.even_iff.mp ((geom_odd73 ho.pow j).mp hn.2.2.2)
  obtain ⟨t, ht⟩ := square73 hx hn.2.1
  rw [← sq] at ht
  refine ⟨t, p, m.factorization p, ?_, hprime, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [ht] at hx
    exact hx.of_dvd_nat (dvd_pow_self _ (by decide : 2 ≠ 0))
  · rwa [← ht]
  · rw [← ht, hxm]
  · rw [← ht]
    exact hn.2.1
  · rw [← hsplit]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _

-- The dyadic decomposition follows the setup for A336701.
private lemma setup73 {k : ℕ} (hk : 0 < k) (he : Even k) (h : sigma 1 k = 4*k+2) :
    ∃ a m M t p b : ℕ, 1 ≤ a ∧ Odd m ∧ 3 ≤ M ∧ Odd M ∧ M+1=2^(a+1) ∧
      M*sigma 1 m = 2*(M+1)*m+2 ∧ ¬4 ∣ sigma 1 m ∧ m.Coprime (sigma 1 m) ∧
      Odd t ∧ p.Prime ∧ p%4=1 ∧ b%4=1 ∧ (t^2).Coprime (p^b) ∧ m=t^2*p^b ∧
      Odd (sigma 1 (t^2)) ∧ (p+1)/2 ∣ 2^(a+1)*m+1 := by
  let a := k.factorization 2
  let m := ordCompl[2] k
  let M := sigma 1 (2^a)
  have ha : 1 ≤ a := (Nat.prime_two.dvd_iff_one_le_factorization hk.ne').mp he.two_dvd
  have heq : 2^a*m=k := Nat.ordProj_mul_ordCompl_eq_self k 2
  have ho : Odd m := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hk.ne')
  have hM : M+1=2^(a+1) := by
    unfold M
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa using geom_sum_mul_add (1 : ℕ) (a+1)
  have hm : 3 ≤ M := by
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ a+1)
    omega
  have hMo : Odd M := by
    rw [pow_succ] at hM
    rw [Nat.odd_iff]
    omega
  have hs : M*sigma 1 m = 2*(M+1)*m+2 := by
    rw [← heq, isMultiplicative_sigma.map_mul_of_coprime (ho.coprime_two_left.pow_left a)] at h
    rw [hM, pow_succ]
    exact h.trans (by ring)
  have hn : Odd (2^(a+1)*m+1) := by
    rw [pow_succ', mul_assoc]
    exact ⟨_, rfl⟩
  have hs' : M*sigma 1 m = 2*(2^(a+1)*m+1) := by rw [hs, hM]; ring
  obtain ⟨t, p, b, hrest⟩ := euler73 ho hMo hn hs'
  refine ⟨a, m, M, t, p, b, ha, ho, hm, hMo, hM, hs, ?_, ?_, hrest⟩
  · intro h4
    have hd : 4 ∣ M*sigma 1 m := dvd_mul_of_dvd_right h4 M
    rw [hs'] at hd
    have := Nat.odd_iff.mp hn
    omega
  · have hc : m.Coprime (M*sigma 1 m) := by
      rw [hs, add_comm, Nat.coprime_add_mul_right_right]
      exact ho.coprime_two_right
    exact (Nat.coprime_mul_iff_right.mp hc).2

/-- Adapted from our A72 `recover72_bound`. For G = r^b and T the preceding
geometric sum, N = S*(T+G)-2*t*G controls both T and G. -/
private lemma recover73_bound {M t S r T G : ℕ} (ht : 0 < t) (hs : Odd S)
    (hT : 1 ≤ T) (hAB : M*S < 2*(M+1)*t) (hg : T*r+1 = G+T)
    (he : M*S*(T+G) = 2*(M+1)*t*G+2) : M ≤ 32*t^2 := by
  have ht2 : 1 ≤ t^2 := pow_pos ht _
  by_cases h : 2*t < S
  · have hMS := Nat.mul_le_mul_left M (show 2*t+1 ≤ S from h)
    nlinarith only [hAB, hMS, ht2, Nat.le_mul_of_pos_right t ht]
  have hS : S < 2*t := by obtain ⟨k,hk⟩ := hs; omega
  let d := 2*t-S
  have hd : 0 < d := Nat.sub_pos_of_lt hS
  have ed : d+S = 2*t := Nat.sub_add_cancel hS.le
  have eM : M*(S*(T+G)) = M*(2*t*G)+2*t*G+2 := by nlinarith only [he]
  have hlt : 2*t*G < S*(T+G) := by
    by_contra! hle
    have := Nat.mul_le_mul_left M hle
    omega
  let N := S*(T+G)-2*t*G
  have hN : 0 < N := Nat.sub_pos_of_lt hlt
  have eN : N+2*t*G = S*(T+G) := Nat.sub_add_cancel hlt.le
  have hM : M*N = 2*t*G+2 := by
    rw [← eN, mul_add] at eM
    omega
  have e : N+d+d*r*T = 2*t*T := by
    nlinarith only [eN, congrArg (·*(T+G)) ed, congrArg (d*·) hg]
  have hdr : d*r < 2*t := by
    by_contra! hle
    have := Nat.mul_le_mul_right T hle
    omega
  have hr : r ≤ 2*t := (Nat.le_mul_of_pos_left r hd).trans hdr.le
  have hTN : T ≤ N+d := by
    have hle := Nat.mul_le_mul_right T (show d*r+1 ≤ 2*t from hdr)
    rw [add_mul, one_mul] at hle
    omega
  have hG : G ≤ 4*t*N := by
    nlinarith only [hg, hT, Nat.mul_le_mul_right r hTN, Nat.mul_le_mul_left N hr,
      Nat.le_mul_of_pos_right (2*t) hN, hdr]
  apply Nat.le_of_mul_le_mul_right _ hN
  nlinarith only [hM, Nat.mul_le_mul_left (2*t) hG, Nat.le_mul_of_pos_right (t^2) hN, ht2]

/-- Adapted from our A72 `recover72` and A66 `recover_block`. For b = 1 the
geometric sum T equals 1, giving the exact factorization B-2 = D*(r+1). -/
private lemma recover73 {M t S r b : ℕ} (hm : 3 ≤ M) (hmo : Odd M) (ht : 0 < t)
    (hs : Odd S) (hr : 5 ≤ r) (hb : 1 ≤ b)
    (he : M*S*(∑ i ∈ range (b+1), r^i) = 2*(M+1)*t*r^b+2) :
    let B := 2*(M+1)*t
    let D := B-M*S
    let h := B-D*r
    M*S < B ∧ M ≤ 32*t^2 ∧ (b = 1 → (B-2)/D-1 = r) ∧
    (2 ≤ b → 1 < D ∧ 0 < h ∧ h < D ∧ B/D = r ∧ D+2 = h*(∑ i ∈ range b, r^i) ∧
      r^b = (D+2)/h*(r-1)+1) := by
  let B := 2*(M+1)*t
  let T := ∑ i ∈ range b, r^i
  have hT : 1 ≤ T := by
    have hw := sum_le_sum_of_subset (f := fun i => r^i) (range_mono hb)
    simpa [T] using hw
  have hg : T*(r-1)+1 = r^b := by
    simpa only [show r-1+1=r by omega] using geom_sum_mul_add (r-1) b
  have hg' : T*r+1 = r^b+T := by
    rw [Nat.mul_sub,mul_one] at hg
    have := Nat.mul_le_mul_left T (show 1 ≤ r by omega)
    omega
  rw [sum_range_succ] at he
  change M*S*(T+r^b) = B*r^b+2 at he
  have hAB : M*S < B := by
    by_contra! h
    have := Nat.mul_le_mul_right (r^b) h
    have hMS : 0 < M*S := by obtain ⟨k,hk⟩ := hmo.mul hs; omega
    have h₁ := Nat.le_of_dvd hMS (dvd_mul_right M S)
    have h₂ := Nat.le_mul_of_pos_right (M*S) hT
    rw [mul_add] at he
    omega
  let D := B-M*S
  have eD : D+M*S=B := Nat.sub_add_cancel hAB.le
  have eT : D*r*T+(D+2)=B*T := by
    nlinarith only [he,congrArg (D*·) hg',congrArg (·*r^b) eD,congrArg (·*T) eD]
  refine ⟨hAB, recover73_bound ht hs hT hAB hg' he, ?_, ?_⟩
  · intro hb1
    have hT1 : T = 1 := by simp [T,hb1]
    rw [hT1, mul_one, mul_one] at eT
    have heq : B-2 = D*(r+1) := by rw [mul_add, mul_one]; omega
    change (B-2)/D-1 = r
    rw [heq, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hAB), Nat.add_sub_cancel]
  intro hb2
  have hTr : 1+r ≤ T := by
    have hw := sum_le_sum_of_subset (f := fun i => r^i) (range_mono hb2)
    simpa [sum_range_succ,T] using hw
  have hlt : D*r < B := by
    by_contra! h
    have := Nat.mul_le_mul_right T h
    omega
  let H := B-D*r
  have hH : H+D*r = B := Nat.sub_add_cancel hlt.le
  have hx : D+2=H*T := by
    have h := congrArg (·*T) hH
    rw [add_mul] at h
    omega
  have hp : 0 < H := Nat.sub_pos_of_lt hlt
  have hHT := Nat.mul_le_mul_left H (show 6 ≤ T by omega)
  have hsmall : H < D := by omega
  refine ⟨by omega,hp,hsmall,?_,hx,?_⟩
  · change B/D = r
    exact Nat.div_eq_of_lt_le (by rw [mul_comm]; exact hlt.le)
      (by rw [mul_comm, mul_add, mul_one]; omega)
  · change r^b = (D+2)/H*(r-1)+1
    rw [hx, Nat.mul_div_cancel_left _ hp, hg]

/-- The half-successor of the Euler prime divides 2^(a+1)t²−1. -/
private lemma half73 {a p b t : ℕ} (hp4 : p%4=1) (hb : b%4=1)
    (hd : (p+1)/2 ∣ 2^(a+1)*(t^2*p^b)+1) :
    2^(a+1)*t^2 ≡ 1 [MOD (p+1)/2] := by
  let q := (p+1)/2
  have hp : (p : ZMod q) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (p+1) q).mpr (Nat.div_dvd_of_dvd
      (by omega : 2 ∣ p+1))
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  have hbo : Odd b := by rw [Nat.odd_iff];omega
  push_cast at hz
  rw [hp,hbo.neg_one_pow] at hz
  apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
  push_cast
  linear_combination -hz

private lemma even73 {a p b t : ℕ} (ha : Even a) (hp4 : p%4=1) (hb : b%4=1)
    (hd : (p+1)/2 ∣ 2^(a+1)*(t^2*p^b)+1) :
    ∀ d, d ∣ (p+1)/2 → d%8 = 1 ∨ d%8 = 7 := by
  have h := half73 hp4 hb hd
  intro d hdiv
  induction d using Nat.recOnMul with
  | zero => have := Nat.eq_zero_of_zero_dvd hdiv;omega
  | one => exact .inl rfl
  | prime q hq =>
    have h2 : q ≠ 2 := by rintro rfl;omega
    let : Fact q.Prime := ⟨hq⟩
    apply (ZMod.exists_sq_eq_two_iff h2).mp
    have hz := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (h.of_dvd hdiv)
    obtain ⟨u,hu⟩ := ha
    rw [hu,← mul_two,pow_succ,pow_mul] at hz
    push_cast at hz
    refine ⟨(2 : ZMod q)^u*2*t,?_⟩
    linear_combination -2 * hz
  | mul x y hx hy =>
    rw [Nat.mul_mod]
    rcases hx ((dvd_mul_right _ _).trans hdiv) with h | h <;>
      rcases hy ((dvd_mul_left _ _).trans hdiv) with h' | h' <;> norm_num [h, h']

private lemma odd73 {a M p b t : ℕ} (ha : Odd a) (hM : M+1=2^(a+1)) (hb : b%4=1)
    (he : M*sigma 1 (t^2*p^b) = 2*(M+1)*(t^2*p^b)+2) :
    p%3=2 ∧ ¬3 ∣ t^2*p^b := by
  have h3 : 3 ∣ M := by
    rw [show M=2^(a+1)-1 by omega]
    exact Nat.pow_sub_one_dvd_pow_sub_one 2 ha.add_one.two_dvd
  have hz := dvd_mul_of_dvd_left h3 (sigma 1 (t^2*p^b))
  rw [he,mul_add,add_mul,mul_one] at hz
  have h3' : 3 ∣ 2*M*(t^2*p^b) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _
  have hm : (t^2*p^b)%3 = 2 := by omega
  refine ⟨?_,by omega⟩
  have hp : p^b ≡ p [MOD 3] := by
    have hs : p^3 ≡ p [MOD 3] := by
      change p^3%3 = p%3
      rw [Nat.pow_mod]
      have hlt := Nat.mod_lt p (by decide : 3 > 0)
      interval_cases hp : p%3 <;> decide
    have hbo : Odd b := by rw [Nat.odd_iff];omega
    obtain ⟨j,hj⟩ := hbo.exists_bit1
    rw [hj]
    clear hj hb hm he hz h3'
    induction j with
    | zero => simp; rfl
    | succ j ih =>
      rw [show 2*(j+1)+1=2*j+1+2 by omega,pow_add]
      exact (ih.mul_right (p^2)).trans (by rw [← pow_succ'];exact hs)
  change p^b%3 = p%3 at hp
  rw [Nat.mul_mod,hp,Nat.pow_mod] at hm
  have ht := Nat.mod_lt t (by decide : 3 > 0)
  interval_cases h : t%3 <;> norm_num at hm <;> omega

/-- A single Euler prime. The division must be exact. -/
def H1 : Prop := ∀ t a : ℕ, Odd t → 2 ≤ t.primeFactors.card → 1 ≤ a →
  let M := 2^(a+1)-1
  let k := t.primeFactors.card+1
  let B := 2*(M+1)*t^2
  let D := B-M*sigma 1 (t^2)
  let p := (B-2)/D-1
  let m := t^2*p
  M ≤ 32*(t^2)^2 → p.Prime → p%4=1 → (t^2).Coprime p →
  (Odd a → p%3=2 ∧ ¬3 ∣ m) → (M=3 → 20 ≤ k) →
  (¬3 ∣ m → 7 ≤ k) → (¬3 ∣ m → ¬5 ∣ m → 15 ≤ k) →
  (Even a → ∀ d, d ∣ (p+1)/2 → d%8=1 ∨ d%8=7) →
  M*sigma 1 m < (4*k+6)^(2^(k*2+1)) → D*(p+1) ≠ B-2

/-- Higher Euler exponents are at least five and are recovered by a logarithm. -/
def H2 : Prop := ∀ t a : ℕ, Odd t → 2 ≤ t.primeFactors.card → 1 ≤ a →
  let M := 2^(a+1)-1
  let k := t.primeFactors.card+1
  let B := 2*(M+1)*t^2
  let D := B-M*sigma 1 (t^2)
  let p := B/D
  let h := B-D*p
  let V := (D+2)/h*(p-1)+1
  let b := Nat.log p V
  let m := t^2*V
  M ≤ 32*(t^2)^2 → 1 < D → 0 < h → h ∣ D+2 → p.Prime → p%4=1 →
  5 ≤ b → b%4=1 → (t^2).Coprime V →
  (Odd a → p%3=2 ∧ ¬3 ∣ m) → (M=3 → 20 ≤ k) →
  (¬3 ∣ m → 7 ≤ k) → (¬3 ∣ m → ¬5 ∣ m → 15 ≤ k) →
  (Even a → ∀ d, d ∣ (p+1)/2 → d%8=1 ∨ d%8=7) →
  M*sigma 1 m < (4*k+6)^(2^(k*2+1)) → V ≠ p^b

theorem main : H1 → H2 → OMA.R_oeis_a336701_R1_H1_R1.H2 := by
  intro h₁ h₂ k hk hev h
  obtain ⟨a,m,M,t,p,b,ha,ho,hm,hmo,hM,he,hs,hc,ht,hp,hp4,hb,hco,heq,hS,hd⟩ := setup73 hk hev h
  have hb1 : 1 ≤ b := by omega
  have hp5 : 5 ≤ p := by have := hp.two_le;omega
  have hf := uniform73 hmo ho.pos ho hs hc he
  have hsup := support73 ho he
  have hcard := count73 ht hp hb1 hco heq
  rw [hcard,heq] at hf hsup
  have ht2 : 2 ≤ t.primeFactors.card := by have := hsup.1; omega
  rw [heq] at he hd ho
  have hodd := fun ha' => odd73 ha' hM hb he
  have heven := fun ha' => even73 ha' hp4 hb hd
  have htw : M=3 → 20 ≤ t.primeFactors.card+1 := by
    intro h3
    have ha' : a=1 := by
      by_contra! hn
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ a+1 by omega)
      omega
    have hn := (hodd (by rw [ha'];decide)).2
    rw [← hcard,heq]
    exact twenty73 ho hn (h3 ▸ he)
  rw [isMultiplicative_sigma.map_mul_of_coprime hco,sigma_one_apply_prime_pow hp,
    ← mul_assoc,← mul_assoc (2*(M+1))] at he
  obtain ⟨hpos,hmax,hlin,hpow⟩ := recover73 hm hmo (pow_pos ht.pos 2) hS hp5 hb1 he
  by_cases hb' : b=1
  · have test := h₁ t a ht ht2 ha
    dsimp only at test
    rw [← hM,Nat.add_sub_cancel,hlin hb'] at test
    subst b
    rw [pow_one] at hco hf hsup hodd he
    specialize test hmax hp hp4 hco hodd htw hsup.2.2.1 hsup.2.2.2 heven hf
    apply test
    rw [sum_range_succ,sum_range_one,pow_zero,pow_one] at he
    rw [Nat.sub_mul]
    apply Nat.sub_eq_of_eq_add'
    have hB : 2 ≤ 2*(M+1)*t^2 := by have := ht.pos; exact Nat.le_mul_of_pos_right _ (by positivity) |>.trans' (by omega)
    have := Nat.sub_add_cancel hB
    nlinarith
  · obtain ⟨hD,hh,_,hq,hdiv,hv⟩ := hpow (by omega)
    have test := h₂ t a ht ht2 ha
    dsimp only at test
    rw [← hM,Nat.add_sub_cancel,hq,← hv,Nat.log_pow hp.one_lt] at test
    exact test hmax hD hh ⟨_,hdiv⟩ hp hp4 (by omega) hb hco hodd htw hsup.2.2.1 hsup.2.2.2 heven hf rfl

end OMA.R_oeis_a336701_R1_H1_R1_H2_R1

