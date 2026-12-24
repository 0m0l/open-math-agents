import OMAReductions.R_oeis_a064807_R1_H2_R1_H2_R1

-- Reduction oeis-a064807.R1.H2.R1.H2.R1.H1.R1 of step oeis-a064807.R1.H2.R1.H2.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a064807_R1_H2_R1_H2_R1_H1_R1

/-!
Write the odd input as h*s, putting in s all maximal prime powers p^e
with p = 2 mod 3 and e+1 a power of three. The geometric sum breaks into
third cyclotomic factors, so no prime of s can divide σ(s). Consequently
s and σ(s) are exactly the reduced numerator and denominator of σ(h)/(2jh).
Only h is enumerated. Integer separation bounds its height at given rank.
Exact Euler-product comparisons require at least 140 distinct primes at
index four and 2696 at index six or higher. The tests over all ranks remain open.

Credits: Ivan N. Ianakiev (OEIS A064807), @ShoQo, @ordinarybob (#131385),
@aryamthecodebreaker (#117311), the DescartesNumber lemma linked below,
and our #276900, #277072, #281158, #284246 and #285066. For fixed-rank
bounds see Artjuhov and Kanold via Pollack,
https://www.pollack-math.net/dickson-fixed.pdf.
-/
open Finset ArithmeticFunction
-- Adapted from @para1lel #276900 (euler74 and the maximum-removal proof of telescope74).
private lemma euler91 {n : ℕ} (hn : 0 < n) :
    sigma 1 n * (∏ p ∈ n.primeFactors, (p-1)) ≤ n * (∏ p ∈ n.primeFactors, p) := by
  have h : (∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p) * (p-1)) ≤
      ∏ p ∈ n.primeFactors, p^n.factorization p * p := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [sigma_one_apply_prime_pow hpr, ← pow_succ]
    have hg := geom_sum_mul_add (p-1) (n.factorization p+1)
    rw [Nat.sub_add_cancel hpr.one_le] at hg
    omega
  have hs : (∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p)) = sigma 1 n :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hn.ne').symm
  have hn' : (∏ p ∈ n.primeFactors, p^n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  rwa [prod_mul_distrib, prod_mul_distrib, hs, hn'] at h

private lemma telescope91 (s : Finset ℕ) (hl : ∀ p ∈ s, 3 ≤ p) :
    2*(∏ p ∈ s, p) ≤ (s.card+2)*(∏ p ∈ s, (p-1)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · let p := s.max' hn
      have hp : p ∈ s := max'_mem _ hn
      have hsub : s ⊆ Icc 3 p := fun q hq => mem_Icc.mpr ⟨hl q hq, le_max' _ _ hq⟩
      have hc := card_le_card hsub
      rw [Nat.card_Icc] at hc
      have hmax : s.card+2 ≤ p := by have := hl p hp; omega
      have hi := ih (s.erase p) (erase_ssubset hp) (fun q hq => hl q (mem_of_mem_erase hq))
      have hs : p*((s.erase p).card+2) ≤ (s.card+2)*(p-1) := by
        rw [card_erase_of_mem hp, show s.card-1+2 = s.card+1 by have := card_pos.mpr hn; omega]
        nlinarith only [hmax, show p-1+1 = p by omega]
      rw [← mul_prod_erase _ _ hp, ← mul_prod_erase _ (fun p => p-1) hp, mul_left_comm 2]
      refine (Nat.mul_le_mul_left p hi).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hs
    · simp [not_nonempty_iff_eq_empty.mp hn]

private lemma multiplier92 {m A K M : ℕ} (ho : Odd m) (ha : 0<A) (hm : M<2*A)
    (he : M*sigma 1 m=K*A*m) : K ≤ m.primeFactors.card+2 := by
  have hl (p) (hp : p ∈ m.primeFactors) : 3 ≤ p := by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    omega
  have hpos : 0 < ∏ p ∈ m.primeFactors, (p-1) := prod_pos fun p hp => by have := hl p hp; omega
  have hp := ho.pos
  apply Nat.le_of_mul_le_mul_right _ hpos
  apply Nat.le_of_mul_le_mul_right _ hp
  apply Nat.le_of_mul_le_mul_right _ ha
  calc
    _ = K*A*m*(∏ p ∈ m.primeFactors, (p-1)) := by ring
    _ = M*(sigma 1 m*(∏ p ∈ m.primeFactors, (p-1))) := by rw [← he,mul_assoc]
    _ ≤ 2*A*(m*(∏ p ∈ m.primeFactors,p)) := Nat.mul_le_mul hm.le (euler91 hp)
    _ = 2*(∏ p ∈ m.primeFactors,p)*m*A := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (telescope91 _ hl))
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

private lemma fixed92 {m A K M : ℕ} (ho : Odd m) (ha : 0<A) (hk : 0<K) (hm : Odd M)
    (he : M*sigma 1 m=K*A*m) :
    sigma 1 m ≤ (K*A*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (K*A*m.primeFactors.card+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  obtain ⟨x,y,hy,_,hdy,hwy,hg,hord⟩ := super_product ho.pos ho
    (lt_of_lt_of_le (by positivity) hU)
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  apply le_trans _ hmax
  refine fixed_force92 hm.pos ho he (Nat.mul_pos hk ha) hy hdy ?_ hg hord
  apply le_trans _ hprod
  exact Nat.mul_le_mul_left _ (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/DescartesNumber.descartes_cubeFree_not_dvd_three_primeFactors_gt_million.lean#L30-L53 (via LTS Wiki)
private theorem cyclotomic_prime_mod_three {p q : ℕ} (hq : q.Prime)
    (h : q ∣ p ^ 2 + p + 1) : q = 3 ∨ q % 3 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q) ^ 2 + p + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr h
  by_cases h1 : (p : ZMod q) = 1
  · left
    have hz3 : (3 : ZMod q) = 0 := by norm_num [h1] at hz ⊢; exact hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast hz3)
    exact (Nat.prime_three.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
  · right
    have hpow : (p : ZMod q) ^ 3 = 1 := by
      linear_combination ((p : ZMod q) - 1) * hz
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro hz0
      simp [hz0] at hz
    have ho := orderOf_dvd_of_pow_eq_one hpow
    have ho3 := (Nat.prime_three.eq_one_or_self_of_dvd _ ho).resolve_left
      (orderOf_eq_one_iff.not.mpr h1)
    have hd := ZMod.orderOf_dvd_card_sub_one hp0
    rw [ho3] at hd
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have hq2 := hq.two_le
    omega
-- `three_dvd_sigma` is from @aryamthecodebreaker's reduction oeis-a064807.R1.H2.R2 (PR #117311).
private theorem three_dvd_sigma (n : ℕ) (hn : n % 3 = 2) : 3 ∣ sigma 1 n := by
  have hlocal : ∀ x y : ZMod 3, x * y = 2 → x + y = 0 := by decide
  have hterm (d : ℕ) (hd : d ∈ n.divisors) :
      (d : ZMod 3) + ((n / d : ℕ) : ZMod 3) = 0 := by
    apply hlocal
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1,
      ← ZMod.natCast_mod n 3, hn]
    rfl
  have hsum := Finset.sum_eq_zero hterm
  rw [Finset.sum_add_distrib, Nat.sum_div_divisors] at hsum
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [sigma_one_apply, Nat.cast_sum]
  exact (show ∀ x : ZMod 3, x + x = 0 → x = 0 by decide) _ hsum

private lemma split120 {m : ℕ} (hm : 0 < m) :
    ∃ h s : ℕ, m = h * s ∧ h.Coprime s ∧
      (∀ p ∈ h.primeFactors, p % 3 = 2 → ∀ a : ℕ, h.factorization p + 1 ≠ 3 ^ a) ∧
      (∀ p ∈ s.primeFactors, p % 3 = 2 ∧ ∃ a : ℕ, s.factorization p + 1 = 3 ^ a) := by
  classical
  let P (p : ℕ) := p % 3 = 2 ∧ ∃ a : ℕ, m.factorization p + 1 = 3 ^ a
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
  · intro p hp hmod a ha
    rw [(key N hp).2] at ha
    exact (key N hp).1 ⟨hmod, a, ha⟩
  · intro p hp
    rw [(key P hp).2]
    exact (key P hp).1
-- Every third-power layer introduces only 3 or primes congruent to 1 mod 3.
private lemma layers120 {q : ℕ} (hq : q.Prime) (hr : q%3=2) (p a : ℕ) :
    ¬ q ∣ ∑ i ∈ range (3^a),p^i := by
  induction a with
  | zero => simpa using hq.not_dvd_one
  | succ a ih =>
    have eq (d : ℕ) : (∑ i ∈ range (d*3),p^i) =
        ((p^d)^2+p^d+1)*(∑ i ∈ range d,p^i) := by
      rw [show d*3=d+(d+d) by omega,sum_range_add,sum_range_add]
      simp only [pow_add,← mul_sum]
      ring
    rw [pow_succ,eq,hq.dvd_mul]
    rintro (hd|hd)
    · have := cyclotomic_prime_mod_three hq hd
      omega
    · exact ih hd

private lemma clean120 {s : ℕ} (hs : 0 < s)
    (ht : ∀ p ∈ s.primeFactors, p%3=2 ∧ ∃ a : ℕ, s.factorization p+1 = 3^a) :
    s.Coprime (sigma 1 s) ∧ s%3=1 ∧ IsSquare s := by
  have heven (p : ℕ) (hp : p ∈ s.primeFactors) : Even (s.factorization p) := by
    obtain ⟨a,ha⟩ := (ht p hp).2
    have ho : Odd (3^a) := (show Odd 3 by decide).pow
    rw [← ha,Nat.odd_iff] at ho
    rw [Nat.even_iff]; omega
  refine ⟨Nat.coprime_of_dvd ?_,?_,?_⟩
  · intro q hq hd hdiv
    have hr := (ht q (hq.mem_primeFactors hd hs.ne')).1
    have eq : sigma 1 s = ∏ p ∈ s.primeFactors,sigma 1 (p^s.factorization p) :=
      isMultiplicative_sigma.multiplicative_factorization (sigma 1) hs.ne'
    rw [eq] at hdiv
    obtain ⟨p,hp,hpd⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdiv
    obtain ⟨a,ha⟩ := (ht p hp).2
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp),ha] at hpd
    exact layers120 hq hr p a hpd
  · have he : (∏ p ∈ s.primeFactors,p^s.factorization p) ≡ 1 [MOD 3] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_prod,Nat.cast_one]
      apply prod_eq_one
      intro p hp
      obtain ⟨e,h⟩ := heven p hp
      have hz : (p : ZMod 3)=2 := by rw [← ZMod.natCast_mod p 3,(ht p hp).1];norm_num
      rw [Nat.cast_pow,h,hz,← two_mul,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
    have hprod : (∏ p ∈ s.primeFactors,p^s.factorization p) = s := Nat.prod_factorization_pow_eq_self hs.ne'
    rw [hprod] at he
    exact he
  · refine ⟨∏ p ∈ s.primeFactors,p^(s.factorization p/2),?_⟩
    rw [← prod_mul_distrib]
    refine (Nat.prod_factorization_pow_eq_self hs.ne').symm.trans (prod_congr rfl ?_)
    intro p hp
    rw [← pow_add]
    congr 1
    have := Nat.even_iff.mp (heven p hp)
    omega

private lemma recover120 {h s K : ℕ} (hh : 0<h) (hk : 0<K)
    (hc : h.Coprime s) (hcop : s.Coprime (sigma 1 s))
    (he : sigma 1 (h*s)=K*(h*s)) : sigma 1 h / Nat.gcd (sigma 1 h) (K*h) = s := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,← mul_assoc] at he
  have spec (y : ℕ) : sigma 1 h / Nat.gcd (sigma 1 h) (K*h) ∣ y ↔ sigma 1 h ∣ K*h*y :=
    (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _)
      (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hk hh))).trans Nat.dvd_gcd_mul_iff_dvd_mul
  refine Nat.dvd_antisymm ((spec s).mpr (by rw [← he];exact dvd_mul_right _ _)) ?_
  set y := sigma 1 h / Nat.gcd (sigma 1 h) (K*h)
  apply hcop.dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hk hh)
  rw [← mul_assoc,← he]
  exact Nat.mul_dvd_mul_right ((spec y).mp (dvd_refl y)) _
-- The smallest possible primes give the largest Euler product. Compare the
-- two differences of sets at their common cutoff, cancelling the intersection.
private lemma ratio120 {s t : Finset ℕ} {D k : ℕ} (hd : 0 < D) (hk : 0 < k)
    (hs : ∀ p ∈ s, 0 < p ∧ p ≤ D) (ht : ∀ p ∈ t, 0 < p)
    (hout : ∀ p ∈ t, p ∉ s → D ≤ p) (hsize : t.card ≤ s.card)
    (hc : (∏ p ∈ s, p) < k * (∏ p ∈ s, (p-1))) :
    (∏ p ∈ t, p) < k * (∏ p ∈ t, (p-1)) := by
  let w := fun p : ℕ => ((p-1 : ℕ) : ℚ) / p
  have nonneg (p : ℕ) : 0 ≤ w p := by unfold w; positivity
  have mono {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : w p ≤ w q := by
    have hq := hp.trans_le hpq
    unfold w
    rw [Nat.cast_sub hp, Nat.cast_sub hq, Nat.cast_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show (p : ℚ) ≤ q by exact_mod_cast hpq]
  have bound (u : Finset ℕ) (hu : ∀ p ∈ u, 0 < p) :
      (1 : ℚ) / k < ∏ p ∈ u, w p ↔ (∏ p ∈ u, p) < k * (∏ p ∈ u, (p-1)) := by
    have hp : 0 < ((∏ p ∈ u, p : ℕ) : ℚ) := by exact_mod_cast prod_pos hu
    have hprod : (∏ p ∈ u, w p) = ((∏ p ∈ u, (p-1) : ℕ) : ℚ) / ((∏ p ∈ u, p : ℕ) : ℚ) := by
      simp only [w, prod_div_distrib, Nat.cast_prod]
    rw [hprod, div_lt_div_iff₀ (by positivity) hp, one_mul, mul_comm _ (k : ℚ)]
    norm_cast
  have hle : w D ≤ 1 := by
    unfold w
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast Nat.sub_le D 1
  have hcard : (t \ s).card ≤ (s \ t).card := by
    have h₁ := card_sdiff_add_card_inter s t
    have h₂ := card_sdiff_add_card_inter t s
    rw [inter_comm] at h₂
    omega
  have hdiff : (∏ p ∈ s \ t, w p) ≤ ∏ p ∈ t \ s, w p := calc
    _ ≤ ∏ _p ∈ s \ t, w D := by
      apply prod_le_prod (fun p _ => nonneg p)
      intro p hp
      obtain ⟨hpos, hsmall⟩ := hs p (mem_sdiff.mp hp).1
      exact mono hpos hsmall
    _ = w D ^ (s \ t).card := by simp
    _ ≤ w D ^ (t \ s).card := pow_le_pow_of_le_one (nonneg D) hle hcard
    _ = ∏ _p ∈ t \ s, w D := by simp
    _ ≤ _ := by
      apply prod_le_prod (fun _ _ => nonneg D)
      intro p hp
      exact mono hd (hout p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
  rw [← bound t ht]
  refine ((bound s (fun p hp => (hs p hp).1)).mpr hc).trans_le ?_
  rw [← prod_inter_mul_prod_sdiff s t, ← prod_inter_mul_prod_sdiff t s, inter_comm t s]
  exact mul_le_mul_of_nonneg_left hdiff (prod_nonneg fun p _ => nonneg p)

-- A single gcd tests all trial divisors up to 155. Truncating at q-1
-- keeps even the small primes, and only this inclusion is needed below.
private def candidates120 (n : ℕ) : List ℕ :=
  ((List.range n).map (fun i => 2*i+5)).filter fun q =>
    Nat.gcd q (min 155 (q-1)).factorial == 1

private lemma trial120 (q : ℕ) (hq : q.Prime) :
    (Nat.gcd q (min 155 (q-1)).factorial == 1) = true := by
  have h : min 155 (q-1) < q := (min_le_right _ _).trans_lt (by have := hq.two_le; omega)
  exact beq_iff_eq.mpr (hq.coprime_factorial_of_lt h).gcd_eq_one

private lemma count120 {m j : ℕ} (ho : Odd m) (h3 : ¬3 ∣ m) (he : sigma 1 m = 2*j*m)
    (k n r : ℕ) (hk : 0 < k) (hj : k ≤ 2*j)
    (hc : let l := candidates120 n
          l.length = r ∧ l.prod < k*(l.map (fun q => q-1)).prod) :
    r+1 ≤ m.primeFactors.card := by
  let D := 2*n+5
  let l := candidates120 n
  have inj : Function.Injective (fun i : ℕ => 2*i+5) := by
    intro i j h
    change 2*i+5 = 2*j+5 at h
    omega
  have hn : l.Nodup := (List.nodup_range.map inj).filter _
  have hs (q : ℕ) (hq : q ∈ l.toFinset) : 0 < q ∧ q ≤ D := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
    have := List.mem_range.mp hi
    unfold D
    omega
  have hout (q : ℕ) (hq : q ∈ m.primeFactors) (hnq : q ∉ l.toFinset) : D ≤ q := by
    by_contra! h
    have hp := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have odd := Nat.odd_iff.mp (ho.of_dvd_nat hd)
    have := hp.two_le
    have hne : q ≠ 3 := by rintro rfl; exact h3 hd
    apply hnq
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨(q-5)/2, List.mem_range.mpr (by unfold D at h; omega), by omega⟩,
      trial120 q hp⟩
  by_contra! h
  have size : m.primeFactors.card ≤ l.toFinset.card := by
    rw [List.toFinset_card_of_nodup hn, hc.1]
    omega
  have cert : (∏ p ∈ l.toFinset, p) < k*(∏ p ∈ l.toFinset, (p-1)) := by
    rw [List.prod_toFinset _ hn, List.prod_toFinset _ hn, List.map_id']
    exact hc.2
  apply (ratio120 (show 0 < D by unfold D; omega) hk hs (fun _ hp => Nat.pos_of_mem_primeFactors hp)
    hout size cert).not_ge
  have hprod := euler91 ho.pos
  rw [he, mul_comm (2*j), mul_assoc] at hprod
  exact (Nat.mul_le_mul_right _ hj).trans (Nat.le_of_mul_le_mul_left hprod ho.pos)

-- Just before the Euler products cross 4 and 6 the next primes are 821
-- and 24247, respectively. Both comparisons use exact natural products.
set_option maxRecDepth 45000 in
set_option maxHeartbeats 9000000 in
private lemma sieve120 {m j : ℕ} (ho : Odd m) (h3 : ¬3 ∣ m) (he : sigma 1 m = 2*j*m) :
    (2 ≤ j → 140 ≤ m.primeFactors.card) ∧ (3 ≤ j → 2696 ≤ m.primeFactors.card) := by
  constructor
  · intro hj
    exact count120 ho h3 he 4 408 139 (by decide) (by omega) (by decide +kernel)
  · intro hj
    exact count120 ho h3 he 6 12121 2695 (by decide) (by omega) (by decide +kernel)
private lemma denominator120 {a b x y : ℕ} (ha : 0<a) (hb : 0<b)
    (he : a*y=b*x) (hx : a/a.gcd b=x) : y=b/a.gcd b := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hga := Nat.gcd_dvd_left a b
  have hgb := Nat.gcd_dvd_right a b
  apply Nat.eq_of_mul_eq_mul_left ha
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [he,← hx,mul_left_comm _ b,mul_left_comm (a.gcd b) a,Nat.mul_div_cancel' hga,
    Nat.mul_div_cancel' hgb,mul_comm]

/-- Indices 2 and 4 require residue 4. Enumerate only cores without any
prime 2 mod 3 at exponent 2, 8, 26, ... and check the reduced denominator. -/
def H1 : Prop := ∀ k j : ℕ, 1 ≤ j → j ≤ 2 → (j=2 → 140 ≤ k) →
    ∀ h : ℕ, 0<h → h ≤ (2*j*k+1)^(2^(k*2)) → Odd h → h%3=1 →
    (∀ p ∈ h.primeFactors, p%3=2 → ∀ a : ℕ, h.factorization p+1 ≠ 3^a) →
    let g := Nat.gcd (sigma 1 h) (2*j*h)
    let s := sigma 1 h / g
    h.Coprime s → IsSquare s →
    (∀ p ∈ s.primeFactors, p%3=2 ∧ ∃ a : ℕ, s.factorization p+1 = 3^a) →
    (h*s)%9=4 → (h*s).primeFactors.card=k → sigma 1 s ≠ 2*j*h/g

/-- Larger indices start at 2696 distinct primes. Residue 2 forces an
additional factor 3 in the scale. -/
def H2 : Prop := ∀ k j : ℕ, 2696 ≤ k → 3 ≤ j → 2*j ≤ k+2 →
    ∀ h : ℕ, 0<h → h ≤ (2*j*k+1)^(2^(k*2)) → Odd h →
    (∀ p ∈ h.primeFactors, p%3=2 → ∀ a : ℕ, h.factorization p+1 ≠ 3^a) →
    let g := Nat.gcd (sigma 1 h) (2*j*h)
    let s := sigma 1 h / g
    h.Coprime s → IsSquare s →
    (∀ p ∈ s.primeFactors, p%3=2 ∧ ∃ a : ℕ, s.factorization p+1 = 3^a) →
    ((h*s)%9=4 ∨ ((h*s)%9=2 ∧ 3 ∣ j)) → (h*s).primeFactors.card=k → sigma 1 s ≠ 2*j*h/g

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H2_R1_H2_R1.H1 := by
  intro small large m j hm ho hr he
  have h3 : ¬3 ∣ m := by omega
  have hj : 0<j := by
    have := sigma_pos 1 m hm.ne'
    by_contra! h
    simp [show j=0 by omega] at he
    omega
  have hcase : m%9=4 ∨ (m%9=2 ∧ 3 ∣ j) := by
    rcases hr with h|h
    · have hdiv := three_dvd_sigma m (by omega)
      rw [he] at hdiv
      exact Or.inr ⟨h,by have := (Nat.prime_three.dvd_mul.mp hdiv).resolve_right h3;omega⟩
    · exact Or.inl h
  obtain ⟨h,s,hms,hc,hhead,ht⟩ := split120 hm
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => by simp [hz,hm.ne'] at hms
  have hs : 0 < s := Nat.pos_of_ne_zero fun hz => by simp [hz,hm.ne'] at hms
  have hodd := ho.of_dvd_nat (show h ∣ m by rw [hms];exact dvd_mul_right _ _)
  have hbound : h ≤ (2*j*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
    have he' : 1*sigma 1 m=2*j*1*m := by simpa using he
    have hlim := fixed92 ho (by decide : 0 < 1) (by positivity : 0 < 2*j) (by decide : Odd 1) he'
    rw [mul_one] at hlim
    refine le_trans ?_ hlim
    rw [sigma_one_apply]
    exact single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨by rw [hms];exact dvd_mul_right _ _,hm.ne'⟩)
  have hjk := multiplier92 ho (by decide : 0<1) (by decide : 1<2*1)
    (show 1*sigma 1 m=2*j*1*m by simpa using he)
  obtain ⟨h2,h6⟩ := sieve120 ho h3 he
  obtain ⟨hclean,hs3,hsq⟩ := clean120 hs ht
  have hprod : sigma 1 (h*s)=2*j*(h*s) := by rw [← hms];exact he
  have hrec := recover120 hh (by positivity : 0<2*j) hc hclean hprod
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,← mul_assoc] at hprod
  have hden := denominator120 (sigma_pos 1 h hh.ne') (by positivity : 0<2*j*h) hprod hrec
  by_cases hj2 : j ≤ 2
  · have hm4 : (h*s)%9=4 := by rw [← hms];omega
    have hh3 : h%3=1 := by
      have hr3 : (h*s)%3=1 := by omega
      rw [Nat.mul_mod,hs3,mul_one,Nat.mod_mod] at hr3
      exact hr3
    have hf := small _ j hj hj2 (fun heq => h2 (by omega)) h hh hbound hodd hh3 hhead
    dsimp only at hf
    rw [hrec] at hf
    exact hf hc hsq ht hm4 (by rw [hms]) hden
  · have hj3 : 3 ≤ j := by omega
    have hf := large _ j (h6 hj3) hj3 hjk h hh hbound hodd hhead
    dsimp only at hf
    rw [hrec] at hf
    exact hf hc hsq ht (by rw [← hms];exact hcase) (by rw [hms]) hden

end OMA.R_oeis_a064807_R1_H2_R1_H2_R1_H1_R1
