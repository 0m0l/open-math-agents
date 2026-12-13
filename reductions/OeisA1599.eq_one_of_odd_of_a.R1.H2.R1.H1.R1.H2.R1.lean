import OMAReductions.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1_H1_R1

-- Reduction OeisA1599.eq_one_of_odd_of_a.R1.H2.R1.H1.R1.H2.R1 of step OeisA1599.eq_one_of_odd_of_a.R1.H2.R1.H1.R1.H2
-- Credit: @para1lel

namespace OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1_H1_R1_H2_R1

/-
Strip from the square all blocks p^e with e+1 supported on 3 and 5
and p congruent to 1 modulo neither. Write h for the remaining core
and s for the stripped product. Every prime in σ(s) is 1 modulo 3
or 5 by multiplicative order. No such prime divides s τ(s).

Reduce σ(h)/(h τ(h)) to D/R. Then σ(s) divides R and D divides s τ(s).
Only eligible factors of R count towards the possible number of primes
of s. This bounds h by an Euler cut with a divisor-count estimate.
Divisor labels of R recover the removed blocks and their divisor counts
via a logarithm. The two uniform exclusions as the parameters vary
remain open.

Credit: Ore (1948), @marcusbuffett, @rickmanelius and @Oceanswave for
the parent reductions, the DescartesNumber argument cited below via
LTS Wiki, our #284164, #285218 and #285478, and Artjuhov and Kanold
via Paul Pollack https://www.pollack-math.net/dickson-fixed.pdf.
-/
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


/-- Odd approximate numerator means that no limiting factor (p−1)/p was
used. The only remaining errors then all have the same sign. -/
private lemma merge_order {x y a b X Y A B : ℕ}
    (ha : 0 < a) (hA : 0 < A) (hy : 0 < y) (hY : 0 < Y)
    (hl : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b))
    (hr : Odd X → A*Y ≤ X*B ∧ (A*Y=X*B → Y=B))
    (ho : Odd (x*X)) : (a*A)*(y*Y) ≤ (x*X)*(b*B) ∧
        ((a*A)*(y*Y)=(x*X)*(b*B) → y*Y=b*B) := by
  obtain ⟨h₁,e₁⟩ := hl (ho.of_dvd_nat (dvd_mul_right _ _))
  obtain ⟨h₂,e₂⟩ := hr (ho.of_dvd_nat (dvd_mul_left _ _))
  rw [mul_mul_mul_comm a A y Y,mul_mul_mul_comm x X b B]
  refine ⟨Nat.mul_le_mul h₁ h₂,fun he => ?_⟩
  have el : a*y=x*b := h₁.eq_or_lt.resolve_right fun h =>
    (Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hA hY)).not_ge
      (le_trans (Nat.mul_le_mul_left _ h₂) he.ge)
  have er : A*Y=X*B := by
    rw [← el] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hy) he
  rw [e₁ el,e₂ er]

private lemma super_local {p e U : ℕ} (hp : p.Prime) (ho : Odd p) (he : e ≠ 0) (hu : 0 < U) :
    ∃ x y : ℕ, 0 < y ∧ x ≤ y ∧ y ∣ p^e*sigma 1 (p^e) ∧
      y ≤ (if p ≤ U then p else 1)*(if sigma 1 (p^e) ≤ U then sigma 1 (p^e) else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/sigma 1 (p^e)| ≤ 1/(U:ℚ) ∧
      (Odd x → p^e*y ≤ x*sigma 1 (p^e) ∧ (p^e*y=x*sigma 1 (p^e) → y=sigma 1 (p^e))) := by
  have hp0 := hp.pos
  obtain ⟨hsp,ha,heq⟩ := mc_block_ratio (i := e) hp
  by_cases h : sigma 1 (p^e) ≤ U
  · have h₁ : p ≤ U := (Nat.le_self_pow he p).trans (ha.trans h)
    refine ⟨p^e,_,hsp,ha,dvd_mul_left _ _,?_,?_,fun _ => ⟨le_rfl,fun _ => rfl⟩⟩
    · simp only [if_pos h₁,if_pos h];exact Nat.le_mul_of_pos_left _ hp0
    · rw [sub_self,abs_zero];positivity
  by_cases h₁ : p ≤ U
  · refine ⟨p-1,p,hp0,Nat.sub_le _ _,dvd_mul_of_dvd_left (dvd_pow_self _ he) _,by simp [h,h₁],?_,?_⟩
    · rw [abs_sub_comm,heq,abs_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast (le_of_not_ge h).trans (Nat.le_mul_of_pos_left _ hp0)
    · intro heven
      rw [Nat.odd_iff] at ho heven
      omega
  refine ⟨1,1,Nat.one_pos,le_rfl,one_dvd _,by simp [h,h₁],?_,?_⟩
  · have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
      rw [Nat.cast_sub hp0,Nat.cast_one];field_simp;ring
    have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
    exact le_trans (by linarith only [heq,hdiff,hn] : _ ≤ (1:ℚ)/p)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h₁))
  · intro _
    rw [mul_one,one_mul]
    refine ⟨ha,fun heq => False.elim ?_⟩
    rw [sigma_one_apply_prime_pow hp,sum_range_succ] at heq
    have h1 : 1 ≤ ∑ i ∈ range e, p^i := by
      simpa using single_le_sum (f:=fun i => p^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.pos_of_ne_zero he))
    omega

private lemma super_product {m U : ℕ} (hm : 0 < m) (ho : Odd m) (hu : 0 < U) :
    ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ m*sigma 1 m ∧ Y ≤ ∏ p ∈ m.primeFactors,
      (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
      |(X:ℚ)/Y - (m:ℚ)/sigma 1 m| ≤ (m.primeFactors.card:ℚ)/U ∧
      (Odd X → m*Y ≤ X*sigma 1 m ∧ (m*Y=X*sigma 1 m → Y=sigma 1 m)) := by
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have hall (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) :
      let a := ∏ p ∈ s, p^m.factorization p
      let b := ∏ p ∈ s, sigma 1 (p^m.factorization p)
      ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ a*b ∧ Y ≤ ∏ p ∈ s,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
        |(X:ℚ)/Y - (a:ℚ)/b| ≤ (s.card:ℚ)/U ∧
        (Odd X → a*Y ≤ X*b ∧ (a*Y=X*b → Y=b)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,by simp⟩
    | @insert p s hps ih =>
      have hp := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      obtain ⟨x,y,hy,hxy,hdy,hwy,herr,hord⟩ := super_local hp' (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) he hu
      obtain ⟨X,Y,hY,hXY,hdY,hwY,hErr,hOrd⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      refine ⟨x*X,y*Y,Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,?_,?_,?_,?_⟩
      · rw [prod_insert hps,prod_insert hps,mul_mul_mul_comm (p^_)]
        exact mul_dvd_mul hdy hdY
      · rw [prod_insert hps]; exact Nat.mul_le_mul hwy hwY
      · simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_mul,mul_div_mul_comm,
          Nat.cast_add,Nat.cast_one,add_div]
        obtain ⟨hsp,ha,_⟩ := mc_block_ratio (i := m.factorization p) hp'
        rw [add_comm]
        exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
          (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) herr hErr
      · rw [prod_insert hps,prod_insert hps]
        exact merge_order (pow_pos hp'.pos _) (prod_pos fun q hq => pow_pos
          (Nat.prime_of_mem_primeFactors (hsub (mem_insert_of_mem hq))).pos _) hy hY hord hOrd
  have h := hall m.primeFactors (Subset.refl _)
  have hmp : (∏ p ∈ m.primeFactors, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  rw [hmp,hsprod] at h
  exact h

-- Adapted from the integral forcing argument of @para1lel (#276023).
private lemma fixed_force92 {a b x y k U D M : ℕ} (hM : 0 < M) (ho : Odd a) (he : M*b=D*a)
    (hD : 0<D) (hy : 0 < y) (hd : y ∣ a*b) (hden : (D*k+1)*y ≤ U)
    (hgap : |(x:ℚ)/y - (a:ℚ)/b| ≤ (k:ℚ)/U)
    (hord : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b)) : b ≤ U := by
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hden
  have hb : 0 < b := Nat.pos_of_ne_zero fun h =>
    (Nat.mul_pos hD ho.pos).ne (by rw [← he,h,mul_zero])
  have hex : (a:ℚ)/b = (M:ℚ)/D := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    exact_mod_cast (show a*D=M*b by rw [he,mul_comm])
  rw [hex] at hgap
  have hs : |(D:ℚ)*x-M*y| < 1 := by
    rw [show (D:ℚ)*x-M*y=((x:ℚ)/y-M/D)*(D*y) by field_simp,abs_mul,
      abs_of_pos (by positivity : (0:ℚ)<D*y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(D*y)<U by nlinarith only [hden,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : D*x < M*y+1 := by exact_mod_cast (show (D:ℚ)*x<M*y+1 by linarith)
  have h₂ : M*y < D*x+1 := by exact_mod_cast (show (M:ℚ)*y<D*x+1 by linarith)
  have hxy : M*y=D*x := by omega
  have hx : Odd x := by
    have hd' := Nat.mul_dvd_mul_left M hd
    rw [hxy,mul_left_comm M a,he,mul_left_comm a D] at hd'
    exact (ho.mul ho).of_dvd_nat ((Nat.mul_dvd_mul_iff_left hD).mp hd')
  have hab : a*y=x*b := by
    apply Nat.eq_of_mul_eq_mul_left hM
    rw [mul_left_comm M a,hxy,mul_left_comm M x,he,mul_left_comm a D,mul_left_comm x D,mul_comm a x]
  have hyb := (hord hx).2 hab
  exact hyb ▸ (Nat.le_mul_of_pos_left y (by omega : 0 < D*k+1)).trans hden

private lemma fixed92 {m D M : ℕ} (ho : Odd m) (hd : 0<D) (hm : 0<M)
    (he : M*sigma 1 m=D*m) :
    sigma 1 m ≤ (D*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (D*m.primeFactors.card+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  obtain ⟨x,y,hy,_,hdy,hwy,hg,hord⟩ := super_product ho.pos ho
    (lt_of_lt_of_le (by positivity) hU)
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  apply le_trans _ hmax
  refine fixed_force92 hm ho he hd hy hdy ?_ hg hord
  apply le_trans _ hprod
  exact Nat.mul_le_mul_left _ (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))
private lemma tau122 {d : ℕ} (hd : 0 < d) (B : ℕ) (hB : 0 < B) :
    d.divisors.card ^ B ≤ (2 * B) ^ (B * d.primeFactors.card) * d := by
  rw [Nat.card_divisors hd.ne', ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ d.primeFactors, (2 * B) ^ B * p ^ d.factorization p := by
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro p hp
      let e := d.factorization p
      have he : e + 1 ≤ 2 ^ (e / B) * B := (Nat.div_lt_iff_lt_mul hB).mp Nat.lt_two_pow_self
      refine (Nat.pow_le_pow_left he B).trans ?_
      rw [mul_comm _ B, mul_pow, ← pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : B ≤ 2 * B) B)
        ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self e B)).trans
          (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le e))
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul,
        ← Nat.prod_primeFactors_pow_factorization hd.ne']
private lemma base122 {m D M : ℕ} (ho : Odd m) (hd : 0<D) (hm : 0<M)
    (he : M*sigma 1 m=D*m) : m ≤ (D*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
  refine le_trans ?_ (fixed92 ho hd hm he)
  rw [sigma_one_apply]
  exact single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self m ho.pos.ne')

private lemma ore122 {d H : ℕ} (ho : Odd d) (ht : 0<d.divisors.card) (hh : 0<H)
    (he : H*sigma 1 d=d.divisors.card*d) :
    let k := d.primeFactors.card
    let B := 2^(k*2)*2
    d ≤ (k+1)^B*(2*B)^(B*k) := by
  intro k B
  have h := base122 ho ht hh he
  have hB : 0<B := by unfold B; positivity
  have hT := tau122 ho.pos B hB
  apply Nat.le_of_mul_le_mul_right _ ho.pos
  calc
    d*d = d^2 := (sq _).symm
    _ ≤ ((d.divisors.card*k+1)^(2^(k*2)))^2 := Nat.pow_le_pow_left h _
    _ = (d.divisors.card*k+1)^B := (pow_mul _ _ _).symm
    _ ≤ ((k+1)*d.divisors.card)^B := Nat.pow_le_pow_left (by rw [add_mul,one_mul,mul_comm k];omega) _
    _ ≤ (k+1)^B*((2*B)^(B*k)*d) := by rw [mul_pow];exact Nat.mul_le_mul_left _ hT
    _ = _ := (mul_assoc _ _ _).symm

-- The divisor d determines the exponent, and p occurs exactly once in d−1.
private lemma identify114 {p e : ℕ} (hp : Nat.Prime p) (he : 0 < e) :
    let d := sigma 1 (p^e)
    p ∈ (d-1).primeFactors ∧ ¬ p^2 ∣ d-1 ∧ Nat.log p d = e := by
  let d := sigma 1 (p^e)
  have hg : d * (p-1) + 1 = p^(e+1) := by
    unfold d
    rw [sigma_one_apply_prime_pow hp]
    simpa only [Nat.sub_add_cancel (show 1 ≤ p from hp.pos)] using geom_sum_mul_add (p-1) (e+1)
  have hlo : p^e ≤ d := (mc_block_ratio hp).2.1
  have hp' := hp.two_le
  have hpd : p ≤ d := (Nat.le_self_pow he.ne' p).trans hlo
  have hi : d < p^(e+1) := by
    have := Nat.le_mul_of_pos_right d (by omega : 0 < p-1)
    omega
  have hstep : d-1+p^(e+1) = d*p := by
    rw [← hg,Nat.mul_sub,mul_one];have := Nat.le_mul_of_pos_right d hp.pos;omega
  have hadd : p ∣ d-1+p^(e+1) := by rw [hstep];exact dvd_mul_left p d
  have hd : p ∣ d-1 := (Nat.dvd_add_iff_left (dvd_pow_self p (Nat.succ_ne_zero e))).mpr hadd
  refine ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by change d-1 ≠ 0;omega⟩,?_,
    Nat.log_eq_of_pow_le_of_lt_pow hlo hi⟩
  intro h
  have hq : p*p ∣ d*p := by
    rw [← hstep,← sq];exact dvd_add h (pow_dvd_pow p (by omega))
  have h1 := (Nat.mul_dvd_mul_iff_right hp.pos).mp hq
  have h2 : p ∣ d-1+1 := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)]
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr h2)

private lemma lift125 {d k : ℕ} (ho : Odd d) (hv : sigma 1 d ∣ d*sigma 0 d)
    (hk : d.primeFactors.card ≤ k) :
    let B := 2^(k*2)*2
    d ≤ (k+1)^B*(2*B)^(B*k) := by
  intro B
  have ht : 0 < d.divisors.card := card_pos.mpr ⟨d, Nat.mem_divisors_self d ho.pos.ne'⟩
  rw [sigma_zero_apply] at hv
  obtain ⟨H,hH⟩ := hv
  have hh : 0 < H := Nat.pos_of_ne_zero fun h =>
    (Nat.mul_pos ho.pos ht).ne' (by rw [hH,h,mul_zero])
  have he : H*sigma 1 d = d.divisors.card*d := by rw [mul_comm H, ← hH, mul_comm]
  have hB : 2^(d.primeFactors.card*2)*2 ≤ B := Nat.mul_le_mul_right 2
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right 2 hk))
  refine (ore122 ho ht hh he).trans (Nat.mul_le_mul ?_ ?_)
  · exact (Nat.pow_le_pow_left (Nat.succ_le_succ hk) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hB)
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hB) _).trans
      (Nat.pow_le_pow_right (by unfold B; positivity) (Nat.mul_le_mul hB hk))

-- Order argument adapted from cyclotomic_prime_mod_three (via LTS Wiki):
-- https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/DescartesNumber.descartes_cubeFree_not_dvd_three_primeFactors_gt_million.lean#L30-L53
private lemma order125 {p q e : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h : q ∣ sigma 1 (p ^ e)) :
    (q ∣ e + 1 ∧ p % q = 1) ∨ ∃ r ∈ (e + 1).primeFactors, q % r = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  rw [sigma_one_apply_prime_pow hp] at h
  have hz : ∑ i ∈ range (e + 1), (p : ZMod q) ^ i = 0 := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ q).mpr h
  by_cases h1 : (p : ZMod q) = 1
  · left
    constructor
    · apply (ZMod.natCast_eq_zero_iff _ q).mp
      simpa [h1] using hz
    · rw [← Nat.mod_eq_of_lt hq.one_lt]
      exact (ZMod.natCast_eq_natCast_iff p 1 q).mp (by simpa using h1)
  · right
    have hpow : (p : ZMod q) ^ (e + 1) = 1 := by
      apply sub_eq_zero.mp
      rw [← geom_sum_mul, hz, zero_mul]
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro h0
      simp [h0] at hpow
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (orderOf_eq_one_iff.not.mpr h1)
    refine ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hd.trans (orderOf_dvd_of_pow_eq_one hpow),
      Nat.succ_ne_zero _⟩, ?_⟩
    rw [← Nat.mod_eq_of_lt hr.one_lt]
    exact ((Nat.modEq_iff_dvd' hq.one_lt.le).mpr
      (hd.trans (ZMod.orderOf_dvd_card_sub_one hp0))).symm
private lemma budget125 {s d : ℕ} (hs : 0 < s) (hd : 0 < d) (P : ℕ → Prop) [DecidablePred P]
    (hv : sigma 1 s ∣ d) (hq : ∀ q ∈ (sigma 1 s).primeFactors, P q) :
    s.primeFactors.card ≤ (d.primeFactorsList.filter (fun q => decide (P q))).length := by
  have hkeep : ((sigma 1 s).primeFactorsList.filter (fun q => decide (P q))) =
      (sigma 1 s).primeFactorsList := by
    exact List.filter_eq_self.mpr fun q h => decide_eq_true (hq q (List.mem_toFinset.mpr h))
  have hsub := ((Nat.primeFactorsList_sublist_of_dvd hv hd.ne').filter
    (fun q => decide (P q))).length_le
  rw [hkeep, ← cardFactors_apply] at hsub
  refine le_trans ?_ hsub
  rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hs.ne',
    Finsupp.prod, Nat.support_factorization]
  have hcost (T : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ T, 1 < f p) :
      T.card ≤ cardFactors (∏ p ∈ T, f p) := by
    induction T using Finset.induction_on with
    | empty => exact Nat.zero_le _
    | @insert p T hp ih =>
      rw [Finset.forall_mem_insert] at hf
      have hpos : ∀ q ∈ T, 0 < f q := fun q h => Nat.zero_lt_of_lt (hf.2 q h)
      rw [card_insert_of_notMem hp, prod_insert hp, cardFactors_mul
        (Nat.zero_lt_of_lt hf.1).ne' (prod_pos hpos).ne', Nat.add_comm]
      exact Nat.add_le_add (List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr hf.1))
        (ih hf.2)
  refine hcost _ _ ?_
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  rw [sigma_one_apply_prime_pow pp]
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  exact (Nat.one_lt_pow hp pp.one_lt).trans_le (single_le_sum (f := fun i => p ^ i)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self _)))
private lemma split125 {m : ℕ} (hm : 0 < m) :
    ∃ h s : ℕ, m = h * s ∧ h.Coprime s ∧
      (∀ p ∈ h.primeFactors, ¬ (p % 3 ≠ 1 ∧ p % 5 ≠ 1 ∧ ∀ q ∈ (h.factorization p + 1).primeFactors, q = 3 ∨ q = 5)) ∧
      (∀ p ∈ s.primeFactors, p % 3 ≠ 1 ∧ p % 5 ≠ 1 ∧ ∀ q ∈ (s.factorization p + 1).primeFactors, q = 3 ∨ q = 5) := by
  classical
  let P (p : ℕ) := p % 3 ≠ 1 ∧ p % 5 ≠ 1 ∧ ∀ q ∈ (m.factorization p + 1).primeFactors, q = 3 ∨ q = 5
  let part (Q : ℕ → Prop) [DecidablePred Q] : ℕ := (m.factorization.filter Q).prod (· ^ ·)
  have key (Q : ℕ → Prop) [DecidablePred Q] {p : ℕ} (hp : p ∈ (part Q).primeFactors) :
      Q p ∧ (part Q).factorization p = m.factorization p := by
    have hf : (part Q).factorization = m.factorization.filter Q := by
      unfold part
      apply Nat.prod_pow_factorization_eq_self
      intro q hq
      rw [Finsupp.support_filter, Nat.support_factorization, mem_filter] at hq
      exact Nat.prime_of_mem_primeFactors hq.1
    rw [← Nat.support_factorization, hf, Finsupp.support_filter, mem_filter] at hp
    exact ⟨hp.2, by rw [hf, Finsupp.filter_apply_pos _ _ hp.2]⟩
  let N (p : ℕ) := ¬ P p
  have he : m = part N * part P := by
    rw [Nat.mul_comm]
    exact ((Finsupp.prod_filter_mul_prod_filter_not P m.factorization (· ^ ·)).trans
      (Nat.prod_factorization_pow_eq_self hm.ne')).symm
  refine ⟨part N, part P, he, ?_, ?_, ?_⟩
  · have hn : part N * part P ≠ 0 := by rw [← he]; exact hm.ne'
    obtain ⟨hh, hs⟩ := mul_ne_zero_iff.mp hn
    rw [← Nat.disjoint_primeFactors hh hs, Finset.disjoint_left]
    exact fun _ hp hq => (key N hp).1 (key P hq).1
  · intro p hp
    rw [(key N hp).2]
    exact (key N hp).1
  · intro p hp
    rw [(key P hp).2]
    exact (key P hp).1
private lemma clean125 {s : ℕ} (hs : 0 < s)
    (ht : ∀ p ∈ s.primeFactors, p % 3 ≠ 1 ∧ p % 5 ≠ 1 ∧
      ∀ q ∈ (s.factorization p+1).primeFactors, q=3 ∨ q=5) :
    (∀ q ∈ (sigma 1 s).primeFactors, q%3=1 ∨ q%5=1) ∧
    (sigma 1 s).Coprime (s*sigma 0 s) := by
  have key (q : ℕ) (hq : Nat.Prime q) (hd : q ∣ sigma 1 s) : q%3=1 ∨ q%5=1 := by
    rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hs.ne',
      Finsupp.prod,Nat.support_factorization] at hd
    obtain ⟨p,hp,h⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨a,b,c⟩ := ht p hp
    rcases order125 (Nat.prime_of_mem_primeFactors hp) hq h with ⟨he,hm⟩|⟨r,hr,hm⟩
    · rcases c q (Nat.mem_primeFactors.mpr ⟨hq,he,Nat.succ_ne_zero _⟩) with rfl|rfl <;> contradiction
    · rcases c r hr with rfl|rfl <;> simp [hm]
  refine ⟨fun q hq => key q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq),
    Nat.coprime_of_dvd ?_⟩
  intro q hq hd hv
  have hm := key q hq hd
  rcases hq.dvd_mul.mp hv with h|h
  · obtain ⟨a,b,_⟩ := ht q (Nat.mem_primeFactors.mpr ⟨hq,h,hs.ne'⟩)
    exact hm.elim a b
  rw [sigma_zero_apply, Nat.card_divisors hs.ne'] at h
  obtain ⟨p,hp,hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
  rcases (ht p hp).2.2 q (Nat.mem_primeFactors.mpr ⟨hq,hqp,Nat.succ_ne_zero _⟩) with
    rfl|rfl <;> norm_num at hm

private lemma cross125 {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : Nat.Coprime x y) (hd : a*x ∣ b*y) :
    let g := Nat.gcd a b
    0 < b/g ∧ x ∣ b/g ∧ a/g ∣ y := by
  intro g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hx : a/g*x ∣ b/g*y := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [← mul_assoc,← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact hd
  exact ⟨Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg,
    hc.dvd_of_dvd_mul_right ((dvd_mul_left _ _).trans hx),
    hcop.dvd_of_dvd_mul_left ((dvd_mul_right _ _).trans hx)⟩
private lemma labels125 {s R : ℕ} (hs : 0 < s) (hr : 0 < R) (hd : sigma 1 s ∣ R) :
    ∃ T : Finset (ℕ × ℕ), Set.InjOn Prod.snd (T : Set (ℕ × ℕ)) ∧
      (∀ x ∈ T, x.1 ∈ R.divisors ∧ x.2 ∈ (x.1-1).primeFactors ∧
        ¬ x.2^2 ∣ x.1-1 ∧ sigma 1 (x.2 ^ Nat.log x.2 x.1) = x.1) ∧
      (∏ x ∈ T, x.1) ∣ R ∧ (∏ x ∈ T, x.2 ^ Nat.log x.2 x.1) = s ∧
      (∏ x ∈ T, (Nat.log x.2 x.1+1)) = sigma 0 s := by
  let f := fun p : ℕ => (sigma 1 (p^s.factorization p),p)
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  let T := s.primeFactors.image f
  have prod : (∏ x ∈ T, x.1) ∣ R := by
    unfold T
    rw [prod_image inj.injOn]
    exact dvd_trans (dvd_of_eq (isMultiplicative_sigma.multiplicative_factorization
      (sigma 1) hs.ne').symm) hd
  have key (p : ℕ) (hp : p ∈ s.primeFactors) := identify114 (Nat.prime_of_mem_primeFactors hp)
    (show 0 < s.factorization p from Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (by rwa [Nat.support_factorization])))
  refine ⟨T,?_,?_,prod,?_,?_⟩
  · rintro _ hx _ hy h
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    obtain ⟨r,_,rfl⟩ := mem_image.mp hy
    exact congrArg f (show p = r from h)
  · intro x hx
    refine ⟨Nat.mem_divisors.mpr ⟨(dvd_prod_of_mem Prod.fst hx).trans prod,hr.ne'⟩,?_⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,h₂,h₃⟩ := key p hp
    exact ⟨h₁,h₂,congrArg (fun i => sigma 1 (p^i)) h₃⟩
  · unfold T
    rw [prod_image inj.injOn]
    exact (prod_congr rfl fun p hp => congrArg (p^·) (key p hp).2.2).trans
      (Nat.prod_primeFactors_pow_factorization hs.ne').symm
  · unfold T
    rw [prod_image inj.injOn,sigma_zero_apply,Nat.card_divisors hs.ne']
    exact prod_congr rfl fun p hp => congrArg (·+1) (key p hp).2.2

/-- No block can be removed. Every block with 3,5-smooth exponent plus
one has base 1 modulo at least one of these primes. -/
def H1 : Prop := ∀ k : ℕ,
    let B := 2^(k*2)*2
    ∀ m : ℕ, 15 ≤ m → Odd m → ¬ IsPrimePow m → (m^2).primeFactors.card=k →
    m^2 ≤ (k+1)^B*(2*B)^(B*k) →
    (∀ p ∈ (m^2).primeFactors, ¬ (p%3 ≠ 1 ∧ p%5 ≠ 1 ∧
      ∀ q ∈ ((m^2).factorization p+1).primeFactors, q=3 ∨ q=5)) →
    ¬ sigma 1 (m^2) ∣ m^2 * sigma 0 (m^2)

/-- Search the residual cores by rank k and the number j of eligible prime
factors of R counted with multiplicity. A set of divisor labels recovers
the entire removed part and its divisor count. -/
def H2 : Prop := ∀ k j : ℕ,
    let B := 2^((k+j)*2)*2
    ∀ h : ℕ, 1 < h → Odd h → h.primeFactors.card = k → h ≤ (k+j+1)^B*(2*B)^(B*(k+j)) →
    (∀ p ∈ h.primeFactors, ¬ (p%3 ≠ 1 ∧ p%5 ≠ 1 ∧
      ∀ q ∈ (h.factorization p+1).primeFactors, q=3 ∨ q=5)) →
    let g := Nat.gcd (sigma 1 h) (h*sigma 0 h)
    let R := h*sigma 0 h/g
    (R.primeFactorsList.filter (fun q => decide (q%3=1 ∨ q%5=1))).length = j →
    ∀ T : Finset (ℕ × ℕ), Set.InjOn Prod.snd (T : Set (ℕ × ℕ)) →
    (∀ x ∈ T, x.1 ∈ R.divisors ∧ x.2 ∈ (x.1-1).primeFactors ∧
      ¬ x.2^2 ∣ x.1-1 ∧ sigma 1 (x.2 ^ Nat.log x.2 x.1) = x.1) →
    (∏ x ∈ T, x.1) ∣ R →
    let s := ∏ x ∈ T, x.2 ^ Nat.log x.2 x.1
    1 < s → Odd s → h.Coprime s → IsSquare (h*s) → s.primeFactors.card ≤ j →
    (∀ p ∈ s.primeFactors, p%3 ≠ 1 ∧ p%5 ≠ 1 ∧
      ∀ q ∈ (s.factorization p+1).primeFactors, q=3 ∨ q=5) →
    ¬ sigma 1 h/g ∣ s * ∏ x ∈ T, (Nat.log x.2 x.1+1)

set_option maxHeartbeats 550000 in
theorem main : H1 → H2 → OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1_H1_R1.H2 := by
  intro one two m hm ho hnp hd
  have odd : Odd (m^2) := ho.pow
  obtain ⟨h,s,he,hc,hh,ht⟩ := split125 odd.pos
  by_cases hs : s=1
  · rw [hs,mul_one] at he
    subst h
    exact one _ m hm ho hnp rfl (lift125 odd hd le_rfl) hh hd
  rw [he] at odd hd
  obtain ⟨oh,os⟩ := Nat.odd_mul.mp odd
  have s1 : 1 < s := lt_of_le_of_ne os.pos (Ne.symm hs)
  have cs := clean125 os.pos ht
  have cross : sigma 1 h*sigma 1 s ∣ h*sigma 0 h*(s*sigma 0 s) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc,isMultiplicative_sigma.map_mul_of_coprime hc,
      mul_mul_mul_comm h s] at hd
    exact hd
  let R := h*sigma 0 h/Nat.gcd (sigma 1 h) (h*sigma 0 h)
  obtain ⟨hr,hdiv,back⟩ := cross125 (sigma_pos 1 h oh.pos.ne')
    (mul_pos oh.pos (sigma_pos 0 h oh.pos.ne')) cs.2 cross
  have h1 : 1 < h := by
    by_contra! hsmall
    have h0 : h = 1 := le_antisymm hsmall oh.pos
    have hsle : s ≤ sigma 1 s := by
      rw [sigma_one_apply]
      exact single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self s os.pos.ne')
    have le := hsle.trans (Nat.le_of_dvd hr hdiv)
    simp [h0] at le
    omega
  let j := (R.primeFactorsList.filter (fun q => decide (q%3=1 ∨ q%5=1))).length
  have rank : s.primeFactors.card ≤ j := budget125 os.pos hr (fun q => q%3=1 ∨ q%5=1) hdiv cs.1
  have all : (h*s).primeFactors.card ≤ h.primeFactors.card+j := by
    rw [Nat.primeFactors_mul oh.pos.ne' os.pos.ne']
    exact (card_union_le _ _).trans (Nat.add_le_add_left rank _)
  have le := (Nat.le_mul_of_pos_right h os.pos).trans (lift125 odd hd all)
  obtain ⟨T,hi,hl,hprod,hsT,hτ⟩ := labels125 os.pos hr hdiv
  have rest := two _ j h h1 oh rfl le hh rfl T hi hl hprod
  dsimp only at rest
  rw [hsT,hτ] at rest
  exact rest s1 os hc ⟨m,by rw [← he,sq]⟩ rank ht back

end OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1_H1_R1_H2_R1
