import OMAReductions.R_oeis_a351458_R1_H2_R1

-- Reduction oeis-a351458.R1.H2.R1.H3.R1 of step oeis-a351458.R1.H2.R1.H3
-- Credit: @para1lel

namespace OMA.R_oeis_a351458_R1_H2_R1_H3_R1

/-!
For the other composite indices both directions have finite tests once
the number of distinct input primes is fixed. A passing digit bounds
the input exponent. In the opposite direction, integrality forces one
small geometric denominator because the product of ratios is strictly
above its limiting integer. Absorb this numerator and iterate. Thus
all prime powers at primes of the index are controlled. For even index
this bounds the dyadic part directly. For odd index the Euler cut would
otherwise force 2σ(u)=ru for odd u. The remaining height estimate uses
the same integral separation as in our A114888 and A054030 reductions.

Credits: Antti Karttunen on A351458, Sudharsan Rajendiran, @YouXiangyu
(#172799), @ordinarybob (#252310). Adapts our #276900, #277072, #282729
and #283609. See Artjuhov and Kanold via Pollack,
https://www.pollack-math.net/dickson-fixed.pdf.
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
private lemma distance92 {m M K A x y U k : ℕ} (ho : Odd m) (hk : 0<K) (ha : 0<A)
    (he : M*sigma 1 m=K*A*m) (hM : M+1=2*A) (hy : 0<y) (hu : U≤A)
    (hd : (K*k+2)*y ≤ U) (hg : |(x:ℚ)/y - (m:ℚ)/sigma 1 m| ≤ (k:ℚ)/U) :
    K*x=2*y := by
  have hp : 0 < sigma 1 m := sigma_pos_iff.mpr ho.pos
  have hU : 0<U := lt_of_lt_of_le (by positivity) hd
  have hx : (m:ℚ)/sigma 1 m = (M:ℚ)/(K*A) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast (show m*(K*A)=M*sigma 1 m by rw [he,mul_comm m])
  have hq : (M:ℚ)+1=2*A := by exact_mod_cast hM
  have hg' : |(K:ℚ)*x-2*y| < 1 := by
    rw [hx] at hg
    have haux : (K:ℚ)*x-2*y=((x:ℚ)/y - M/((K:ℚ)*A))*(K*y)-y/A := by
      field_simp
      linear_combination (y:ℚ) * hq
    rw [haux]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul,abs_of_pos (by positivity : (0:ℚ)<K*y),abs_of_pos (by positivity : (0:ℚ)<y/A)]
    refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right hg (by positivity))
      (div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℚ)<U) (by exact_mod_cast hu))) ?_
    rw [div_mul_eq_mul_div,← add_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(K*y)+y<U by nlinarith only [hd,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hg'
  have h₁ : K*x < 2*y+1 := by exact_mod_cast (show (K:ℚ)*x<2*y+1 by linarith)
  have h₂ : 2*y < K*x+1 := by exact_mod_cast (show (2:ℚ)*y<K*x+1 by linarith)
  omega
-- Adapted from @para1lel #276023, with the approximating factors specified explicitly.
private lemma cut92_local {p e U : ℕ} (hp : p.Prime) (he : e ≠ 0) (hu : 0 < U) :
    let f := sigma 1 (p^e)
    let x := if p ≤ U then (if f ≤ U then p^e else p-1) else 1
    let y := if p ≤ U then (if f ≤ U then f else p) else 1
    0 < y ∧ x ≤ y ∧ y ≤ (if p ≤ U then p else 1)*(if f ≤ U then f else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/f| ≤ 1/(U:ℚ) := by
  dsimp only
  have hp0 := hp.pos
  obtain ⟨hsp,ha,heq⟩ := mc_block_ratio (i := e) hp
  by_cases h : sigma 1 (p^e) ≤ U
  · have h₁ : p ≤ U := (Nat.le_self_pow he p).trans (ha.trans h)
    simp only [if_pos h₁,if_pos h]
    refine ⟨hsp,ha,Nat.le_mul_of_pos_left _ hp0,?_⟩
    rw [sub_self,abs_zero]
    positivity
  by_cases h₁ : p ≤ U
  · simp only [if_pos h₁,if_neg h,mul_one]
    refine ⟨hp0,Nat.sub_le _ _,le_rfl,?_⟩
    rw [abs_sub_comm,heq,abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast (le_of_not_ge h).trans (Nat.le_mul_of_pos_left _ hp0)
  simp only [if_neg h₁,if_neg h,mul_one]
  refine ⟨Nat.one_pos,le_rfl,le_rfl,?_⟩
  have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
  rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
  have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
    rw [Nat.cast_sub hp0,Nat.cast_one]
    field_simp
    ring
  have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
  exact le_trans (by linarith only [heq,hdiff,hn] : _ ≤ (1:ℚ)/p)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h₁))

set_option maxHeartbeats 800000 in
private lemma cut92 {m U : ℕ} (ho : Odd m) (hu : 0 < U) :
    let S := m.primeFactors
    let f := fun p => sigma 1 (p^m.factorization p)
    let x := fun p => if p ≤ U then (if f p ≤ U then p^m.factorization p else p-1) else 1
    let y := fun p => if p ≤ U then (if f p ≤ U then f p else p) else 1
    0 < ∏ p ∈ S, y p ∧
      (∏ p ∈ S, y p) ≤ ∏ p ∈ S, (if p ≤ U then p else 1)*(if f p ≤ U then f p else 1) ∧
      |((∏ p ∈ S, x p : ℕ):ℚ)/(∏ p ∈ S, y p : ℕ) - (m:ℚ)/sigma 1 m| ≤ (S.card:ℚ)/U := by
  intro S f x y
  have hm : 0 < m := ho.pos
  have hall (s : Finset ℕ) (hsub : s ⊆ S) :
      0 < ∏ p ∈ s, y p ∧ (∏ p ∈ s, x p) ≤ ∏ p ∈ s, y p ∧
      (∏ p ∈ s, y p) ≤ ∏ p ∈ s, (if p ≤ U then p else 1)*(if f p ≤ U then f p else 1) ∧
      |((∏ p ∈ s, x p : ℕ):ℚ)/(∏ p ∈ s, y p : ℕ) -
        ((∏ p ∈ s, p^m.factorization p : ℕ):ℚ)/(∏ p ∈ s, f p : ℕ)| ≤ (s.card:ℚ)/U := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      have hp : p ∈ m.primeFactors := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      obtain ⟨hy,hxy,hwy,herr⟩ := cut92_local hp' he hu
      obtain ⟨hY,hXY,hwY,hErr⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_mul,mul_div_mul_comm,
        Nat.cast_add,Nat.cast_one,add_div]
      refine ⟨Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,Nat.mul_le_mul hwy hwY,?_⟩
      obtain ⟨hsp,ha,_⟩ := mc_block_ratio (i := m.factorization p) hp'
      rw [add_comm]
      exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
        (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) herr hErr
  obtain ⟨hy,_,hw,herr⟩ := hall S (Subset.refl _)
  have hmp : (∏ p ∈ S, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  have hsprod : (∏ p ∈ S, f p) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  rw [hmp,hsprod] at herr
  exact ⟨hy,hw,herr⟩
private lemma prefix92 {m U K : ℕ} (ho : Odd m)
    (hl : ∀ p ∈ m.primeFactors, p ∣ K → sigma 1 (p^m.factorization p) ≤ U) :
    let S := m.primeFactors
    let f := fun p => sigma 1 (p^m.factorization p)
    let x := fun p => if p ≤ U then (if f p ≤ U then p^m.factorization p else p-1) else 1
    let y := fun p => if p ≤ U then (if f p ≤ U then f p else p) else 1
    K*(∏ p ∈ S, x p) = 2*(∏ p ∈ S, y p) →
      ∃ u v : ℕ, m = u*v ∧ u.Coprime v ∧ 2*sigma 1 u = K*u ∧ u ≤ ∏ p ∈ S, y p := by
  intro S f x y he
  -- A largest limiting prime cannot divide any numerator block.
  have hall (p : ℕ) (hp : p ∈ S) (hpU : p ≤ U) : f p ≤ U := by
    by_contra hpf
    let B := S.filter (fun q => q ≤ U ∧ ¬f q ≤ U)
    have hb : B.Nonempty := ⟨p, mem_filter.mpr ⟨hp, hpU, hpf⟩⟩
    let r := B.max' hb
    obtain ⟨hr, hrU, hrf⟩ := mem_filter.mp (show r ∈ B from B.max'_mem hb)
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hd : r ∣ K*(∏ q ∈ S, x q) := by
      rw [he]
      apply dvd_mul_of_dvd_right
      have hy : y r = r := by simp only [y, if_pos hrU, if_neg hrf]
      exact hy ▸ dvd_prod_of_mem y hr
    have hx := (hrp.dvd_mul.mp hd).resolve_left (fun h => hrf (hl r hr h))
    obtain ⟨q, hq, hdq⟩ := hrp.prime.exists_mem_finset_dvd hx
    have hqp := Nat.prime_of_mem_primeFactors hq
    by_cases hqU : q ≤ U
    · simp only [x, if_pos hqU] at hdq
      by_cases hqf : f q ≤ U
      · rw [if_pos hqf] at hdq
        have heq := (hqp.dvd_iff_eq hrp.ne_one).mp (hrp.dvd_of_dvd_pow hdq)
        exact hrf (heq ▸ hqf)
      · rw [if_neg hqf] at hdq
        have hqr : q ≤ r := le_max' B q (mem_filter.mpr ⟨hq, hqU, hqf⟩)
        exact ((Nat.sub_lt hqp.pos Nat.one_pos).trans_le hqr).not_ge
          (Nat.le_of_dvd (Nat.sub_pos_of_lt hqp.one_lt) hdq)
    · simp only [x, if_neg hqU] at hdq
      exact hrp.not_dvd_one hdq
  let a := fun p : ℕ => p^m.factorization p
  let T := S.filter (· ≤ U)
  have hx : (∏ p ∈ T, a p) = ∏ p ∈ S, x p := by
    unfold T
    rw [prod_filter]
    refine prod_congr rfl fun p hp => ?_
    by_cases h : p ≤ U
    · simp only [x, if_pos h, if_pos (hall p hp h), a]
    · simp only [x, if_neg h]
  have hy : (∏ p ∈ T, f p) = ∏ p ∈ S, y p := by
    unfold T
    rw [prod_filter]
    refine prod_congr rfl fun p hp => ?_
    by_cases h : p ≤ U
    · simp only [y, if_pos h, if_pos (hall p hp h)]
    · simp only [y, if_neg h]
  have hc (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) (hne : p ≠ q) :
      Nat.Coprime (a p) (a q) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ ((Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hne))
  refine ⟨∏ p ∈ T, a p, ∏ p ∈ S with ¬p ≤ U, a p, ?_, ?_, ?_, ?_⟩
  · unfold T
    rw [prod_filter_mul_prod_filter_not]
    exact (Nat.prod_factorization_pow_eq_self ho.pos.ne').symm
  · refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    obtain ⟨hp, hpU⟩ := mem_filter.mp hp
    obtain ⟨hq, hqU⟩ := mem_filter.mp hq
    exact hc p hp q hq (fun e => hqU (e ▸ hpU))
  · have hs : sigma 1 (∏ p ∈ T, a p) = ∏ p ∈ T, f p :=
      isMultiplicative_sigma.map_prod a T fun p hp q hq =>
        hc p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
    rw [hs, hx, hy]
    exact he.symm
  · rw [← hy]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
    unfold f a
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1),
      sum_range_succ]
    exact Nat.le_add_left _ _
private lemma setup92 {n K : ℕ} (hn : 0<n) (hev : Even n) (he : sigma 1 n=K*n) :
    ∃ a m : ℕ, n=2^a*m ∧ 1 ≤ a ∧ Odd m ∧ (2^(a+1)-1)*sigma 1 m=K*2^a*m := by
  let a := n.factorization 2
  obtain ⟨m,hm⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr (le_refl a)
  have ha : 1 ≤ a := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp
    (by rw [pow_one];exact even_iff_two_dvd.mp hev)
  have ho : Nat.Coprime 2 m := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    have hd : 2^(a+1) ∣ n := by
      rw [pow_succ];exact (Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq hm.symm)
    exact Nat.not_succ_le_self _ ((Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp hd)
  have hg : sigma 1 (2^a) + 1 = 2^(a+1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa only [one_add_one_eq_two, mul_one] using geom_sum_mul_add (1 : ℕ) (a+1)
  refine ⟨a,m,hm,ha,Nat.coprime_two_left.mp ho,?_⟩
  rw [hm,isMultiplicative_sigma.map_mul_of_coprime (ho.pow_left _),← mul_assoc K] at he
  rw [← hg,Nat.add_sub_cancel];exact he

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
set_option maxHeartbeats 800000 in
private lemma height117 {n r L : ℕ} (hn : 0<n) (hr : 1<r) (he : sigma 1 n=r*n)
    (hl : ∀ p ∈ r.primeFactors, (∑ j ∈ range (n.factorization p+1),p^j) ≤ L) :
    let k := n.primeFactors.card
    let D := (r*k+L+2)^(2^(k*2))
    r ≤ k+2 ∧ n ≤ D*(r*D*k+1)^(2^(k*2)) := by
  intro k D
  have hrp : 0<r := by omega
  obtain ⟨a,m,hd,ho,he'⟩ : ∃ a m : ℕ, n=2^a*m ∧ Odd m ∧
      (2^(a+1)-1)*sigma 1 m=r*2^a*m := by
    rcases Nat.even_or_odd n with hev | ho
    · obtain ⟨a,m,hd,_,ho,h⟩ := setup92 hn hev he
      exact ⟨a,m,hd,ho,h⟩
    · exact ⟨0,n,by simp,ho,by simpa using he⟩
  have hmn : m ∣ n := dvd_of_mul_left_eq _ hd.symm
  have hk : m.primeFactors.card ≤ k := card_le_card fun p hp => Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,(Nat.dvd_of_mem_primeFactors hp).trans hmn,hn.ne'⟩
  have hexp : 2^(m.primeFactors.card*2) ≤ 2^(k*2) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right 2 hk)
  have hA : 0<2^a := by positivity
  have hM : 2^(a+1)-1+1=2*2^a := by rw [pow_succ']; omega
  refine ⟨(multiplier92 ho hA (by omega) he').trans (Nat.add_le_add_right hk 2),?_⟩
  have hblock (p) (hp : p ∈ r.primeFactors) (b : ℕ) (hb : p^b ∣ n) : sigma 1 (p^b) ≤ L := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hle := (hpr.pow_dvd_iff_le_factorization hn.ne').mp hb
    rw [sigma_one_apply_prime_pow hpr]
    exact (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hle))
      (fun _ _ _ => Nat.zero_le _)).trans (hl p hp)
  have hD : 2^a ≤ D := by
    rcases Nat.even_or_odd r with hev | hodd
    · have hp : 2 ∈ r.primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_two,even_iff_two_dvd.mp hev,hrp.ne'⟩
      have hb := hblock 2 hp a (dvd_of_mul_right_eq _ hd.symm)
      exact (mc_block_ratio Nat.prime_two).2.1.trans (hb.trans
        ((show L ≤ r*k+L+2 by omega).trans (Nat.le_self_pow (by positivity) _)))
    let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
    have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
      have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
      unfold w
      split
      · exact (mc_block_ratio hp).1
      · exact hp.pos
    obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (r*k+L+2) _ hw 1 Nat.one_pos
    rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
    rw [mul_one] at hU
    by_cases hsmall : 2^a < U
    · exact hsmall.le.trans (hmax.trans (Nat.pow_le_pow_right (by positivity) hexp))
    obtain ⟨hy,hyw,hg⟩ := cut92 ho (show 0<U by omega)
    rw [mul_one,prod_product] at hprod
    simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
    have hbase : r*m.primeFactors.card+2 ≤ r*k+L+2 := by
      have := Nat.mul_le_mul_left r hk
      omega
    have hden := (Nat.mul_le_mul hbase
      (hyw.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))).trans hprod
    have hratio := distance92 ho hrp hA he' hM hy (not_lt.mp hsmall) hden hg
    have hl' (p) (hp : p ∈ m.primeFactors) (hp' : p ∣ r) : sigma 1 (p^m.factorization p) ≤ U := by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpow := (hpr.pow_dvd_iff_le_factorization ho.pos.ne').mpr (le_refl (m.factorization p))
      exact (hblock p (Nat.mem_primeFactors.mpr ⟨hpr,hp',hrp.ne'⟩) _ (hpow.trans hmn)).trans
        (by omega)
    obtain ⟨u,v,hu,_,heq,_⟩ := prefix92 ho hl' hratio
    obtain ⟨j,hj⟩ := hodd.mul (ho.of_dvd_nat (dvd_of_mul_right_eq v hu.symm))
    omega
  have hm : Odd (2^(a+1)-1) := by rw [Nat.odd_iff]; omega
  have hms : m ≤ sigma 1 m := by
    rw [sigma_apply]
    simpa only [pow_one] using single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl m,ho.pos.ne'⟩)
  rw [hd]
  refine Nat.mul_le_mul hD (hms.trans ((fixed92 ho hA hrp hm he').trans ?_))
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.mul_le_mul_left r hD) hk) 1) _).trans
    (Nat.pow_le_pow_right (by positivity) hexp)
private lemma geo117 {n r p : ℕ} (hr : 1 < r) (hp : p ∈ r.primeFactors) :
    let e := n.factorization p
    let d := r.factorization p
    let y := ∑ j ∈ range (e + 1), p ^ j
    let x := ∑ j ∈ range (d + e + 1), p ^ j
    0 < y ∧ p ^ d * y < x ∧ x ≤ p ^ d * y + r ∧ p ^ d ≤ r ∧ (e < p → y ≤ r ^ r) := by
  intro e d y x
  obtain ⟨pp, hpr, hr0⟩ := Nat.mem_primeFactors.mp hp
  have hd : 0 < d := pp.factorization_pos_of_dvd hr0 hpr
  have hrpos : 0 < r := Nat.zero_lt_of_lt hr
  have hpow : p ^ d ≤ r := Nat.le_of_dvd hrpos (Nat.ordProj_dvd r p)
  have hpos (k : ℕ) (hk : 0 < k) : 0 < ∑ j ∈ range k, p ^ j :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr hk, by simp⟩
  have hsum (k : ℕ) : ∑ j ∈ range k, p ^ j ≤ p ^ k := by
    have h := geom_sum_mul_add (p - 1) k
    rw [Nat.sub_add_cancel pp.one_lt.le] at h
    exact (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt pp.one_lt)).trans
      ((Nat.le_succ _).trans_eq h)
  have hx : x = (∑ j ∈ range d, p ^ j) + p ^ d * y := by
    dsimp only [x, y]
    rw [Nat.add_assoc, sum_range_add, Finset.mul_sum]
    simp only [pow_add]
  rw [hx]
  refine ⟨hpos _ (Nat.succ_pos e), Nat.lt_add_of_pos_left (hpos d hd), ?_, hpow, ?_⟩
  · rw [Nat.add_comm]
    exact add_le_add le_rfl ((hsum d).trans hpow)
  · intro he
    have hle := Nat.le_of_dvd hrpos hpr
    exact (hsum (e + 1)).trans ((Nat.pow_le_pow_left hle _).trans
      (Nat.pow_le_pow_right hrpos ((Nat.succ_le_of_lt he).trans hle)))
-- The normalized product differs from its limiting integer by at most
-- (2*r)^k/t when every denominator is at least t.
private lemma gap117 (x y b : ℕ → ℕ) (r t : ℕ) (s : Finset ℕ)
    (hl : ∀ p ∈ s, 0 < y p ∧ b p*y p < x p ∧ x p ≤ b p*y p+r ∧ b p ≤ r)
    (ht : ∀ p ∈ s, t ≤ y p) :
    (∏ p ∈ s, x p) ≤ (2*r)^s.card*(∏ p ∈ s, y p) ∧
    t*(∏ p ∈ s, x p) ≤ (t*(∏ p ∈ s, b p)+(2*r)^s.card)*(∏ p ∈ s, y p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    obtain ⟨hp,_,hx,hb⟩ := hl p (mem_insert_self _ _)
    have htp := ht p (mem_insert_self _ _)
    obtain ⟨h₁,h₂⟩ := ih (fun i hi => hl i (mem_insert_of_mem hi))
      (fun i hi => ht i (mem_insert_of_mem hi))
    rw [prod_insert h,prod_insert h,prod_insert h,card_insert_of_notMem h,pow_succ']
    have hx' : x p ≤ 2*r*y p := by
      have hy := Nat.le_mul_of_pos_right r hp
      nlinarith only [hx,hy,Nat.mul_le_mul_right (y p) hb]
    constructor
    · exact (Nat.mul_le_mul hx' h₁).trans (by apply le_of_eq;ring)
    calc
      _ ≤ t*((b p*y p+r)*(∏ i ∈ s, x i)) := by gcongr
      _ = b p*y p*(t*(∏ i ∈ s, x i))+t*r*(∏ i ∈ s, x i) := by ring
      _ ≤ b p*y p*((t*(∏ i ∈ s, b i)+(2*r)^s.card)*(∏ i ∈ s, y i)) +
          y p*r*((2*r)^s.card*(∏ i ∈ s, y i)) := by gcongr
      _ ≤ _ := by
        have hh := Nat.mul_le_mul_right (y p*(2*r)^s.card*(∏ i ∈ s, y i)) hb
        linarith only [hh]

-- Integrality forces one small denominator. Absorb the corresponding
-- numerator into C and repeat. The bound squares at most once per prime.
private lemma integral117 (x y b : ℕ → ℕ) (r : ℕ) (s : Finset ℕ)
    (hl : ∀ p ∈ s, 0 < y p ∧ b p*y p < x p ∧ x p ≤ b p*y p+r ∧ b p ≤ r)
    (hb : ∀ p ∈ s, 0 < b p)
    (C : ℕ) (hc : 0<C) (hd : (∏ p ∈ s, y p) ∣ C*(∏ p ∈ s, x p)) :
    ∀ p ∈ s, y p ≤ (C*(2*r)^s.card)^(2^s.card) := by
  induction s using Finset.strongInductionOn generalizing C with
  | _ s ih =>
    intro p hp
    obtain ⟨i,hi,hmin⟩ := exists_min_image s y ⟨p,hp⟩
    have hpos : 0 < ∏ j ∈ s, y j := prod_pos fun j hj => (hl j hj).1
    have hstrict : (∏ j ∈ s, b j)*(∏ j ∈ s, y j) < ∏ j ∈ s, x j := by
      rw [← prod_mul_distrib]
      exact prod_lt_prod (fun j hj => Nat.mul_pos (hb j hj) (hl j hj).1) (fun j hj => (hl j hj).2.1.le)
        ⟨i,hi,(hl i hi).2.1⟩
    have hgap := (gap117 x y b r (y i) s hl hmin).2
    have ht : y i ≤ C*(2*r)^s.card := by
      obtain ⟨k,hk⟩ := hd
      have hlt := Nat.mul_lt_mul_of_pos_left hstrict hc
      rw [hk, ← mul_assoc, mul_comm _ k] at hlt
      have hstep := Nat.mul_le_mul_right (∏ j ∈ s, y j)
        (show C*(∏ j ∈ s, b j)+1 ≤ k from Nat.lt_of_mul_lt_mul_right hlt)
      rw [mul_comm k,← hk] at hstep
      apply Nat.le_of_mul_le_mul_right _ hpos
      linarith only [Nat.mul_le_mul_left (y i) hstep,Nat.mul_le_mul_left C hgap]
    by_cases he : p=i
    · subst p
      exact ht.trans (Nat.le_self_pow (by positivity) _)
    have hs : s.card = (s.erase i).card+1 := by
      rw [card_erase_of_mem hi];have := card_pos.mpr ⟨i,hi⟩;omega
    have hc' : 0 < C*x i := Nat.mul_pos hc (Nat.zero_lt_of_lt (hl i hi).2.1)
    have hd' : (∏ j ∈ s.erase i, y j) ∣ C*x i*(∏ j ∈ s.erase i, x j) := by
      rw [← mul_prod_erase _ _ hi,← mul_prod_erase s x hi,← mul_assoc] at hd
      exact dvd_trans (dvd_mul_left _ _) hd
    refine (ih _ (erase_ssubset hi) (fun j hj => hl j (mem_of_mem_erase hj))
      (fun j hj => hb j (mem_of_mem_erase hj)) _ hc' hd' p
      (mem_erase.mpr ⟨he,hp⟩)).trans ?_
    have hx : x i ≤ 2*r*y i := by
      obtain ⟨hyi,_,hxi,hbi⟩ := hl i hi
      nlinarith only [hxi,Nat.le_mul_of_pos_right r hyi,Nat.mul_le_mul_right (y i) hbi]
    have hb : C*x i*(2*r)^(s.erase i).card ≤ (C*(2*r)^s.card)^2 := calc
      _ ≤ C*(2*r*y i)*(2*r)^(s.erase i).card := by gcongr
      _ = C*(2*r)^s.card*y i := by rw [hs,pow_succ'];ring
      _ ≤ _ := by rw [sq];exact Nat.mul_le_mul_left _ ht
    rw [show 2^s.card=2*2^(s.erase i).card by rw [hs,pow_succ'],pow_mul]
    exact Nat.pow_le_pow_left hb _
/-- At each rank k, test only the short geometric sums permitted by the digits. -/
def H1 : Prop := ∀ k r : ℕ, 1 < r → r ≤ k+2 →
    (¬ ∃ i b : ℕ, 0 < b ∧ r=(Nat.nth Nat.Prime i)^b) →
    (¬ ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ r=2*q) →
    let D := (r*k+r^r+2)^(2^(k*2))
    ∀ m : ℕ, 0 < m → m ≤ D*(r*D*k+1)^(2^(k*2)) → m.primeFactors.card=k →
    sigma 1 m=r*m → (∀ p ∈ r.primeFactors, m.factorization p < p) →
    (∀ p ∈ r.primeFactors, r.factorization p+m.factorization p ≤
      (m/(∏ j ∈ range (Nat.count Nat.Prime p),Nat.nth Nat.Prime j))%p) →
    (∏ p ∈ r.primeFactors,∑ j ∈ range (m.factorization p+1),p^j) ∣
      (∏ p ∈ r.primeFactors,∑ j ∈ range (r.factorization p+m.factorization p+1),p^j)

/-- For the reverse test, enumerate possible integer quotients and the
bounded denominators before testing the digits. -/
def H2 : Prop := ∀ k r : ℕ, 1 < r → r ≤ k+2 →
    (¬ ∃ i b : ℕ, 0 < b ∧ r=(Nat.nth Nat.Prime i)^b) →
    (¬ ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ r=2*q) →
    let B := (2*r)^r.primeFactors.card
    let L := B^(2^r.primeFactors.card)
    let D := (r*k+L+2)^(2^(k*2))
    ∀ J : ℕ, r < J → J ≤ B → ∀ m : ℕ, 0 < m → m ≤ D*(r*D*k+1)^(2^(k*2)) →
    m.primeFactors.card=k → sigma 1 m=r*m →
    (∀ p ∈ r.primeFactors, (∑ j ∈ range (m.factorization p+1),p^j) ≤ L) →
    (∏ p ∈ r.primeFactors,∑ j ∈ range (r.factorization p+m.factorization p+1),p^j) =
      J*(∏ p ∈ r.primeFactors,∑ j ∈ range (m.factorization p+1),p^j) →
    ∀ p ∈ r.primeFactors, r.factorization p+m.factorization p ≤
      (m/(∏ j ∈ range (Nat.count Nat.Prime p),Nat.nth Nat.Prime j))%p

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_oeis_a351458_R1_H2_R1.H3 := by
  intro forward backward m r hm hr hpp hsp he
  have eq : sigma 1 m=r*m := by rw [sigma_one_apply];exact he
  let s := r.primeFactors
  let b := fun p => p^r.factorization p
  let y := fun p => ∑ j ∈ range (m.factorization p+1),p^j
  let x := fun p => ∑ j ∈ range (r.factorization p+m.factorization p+1),p^j
  constructor
  · intro hd
    have he' (p) (hp : p ∈ s) : m.factorization p < p := by
      have h := (hd p hp).trans_lt (Nat.mod_lt _ (Nat.pos_of_mem_primeFactors hp))
      omega
    have hl (p) (hp : p ∈ s) : y p ≤ r^r := (geo117 (n:=m) hr hp).2.2.2.2 (he' p hp)
    obtain ⟨hk,hbound⟩ := height117 hm hr eq hl
    exact forward _ _ hr hk hpp hsp _ hm hbound rfl eq he' hd
  · intro hd
    have hl (p) (hp : p ∈ s) :
        0 < y p ∧ b p*y p < x p ∧ x p ≤ b p*y p+r ∧ b p ≤ r := by
      obtain ⟨hy,hlt,hx,hb,_⟩ := geo117 (n:=m) hr hp
      exact ⟨hy,hlt,hx,hb⟩
    have hb (p) (hp : p ∈ s) : 0 < b p := pow_pos (Nat.pos_of_mem_primeFactors hp) _
    have ht := integral117 x y b r s hl hb 1 Nat.one_pos (by rw [one_mul];exact hd)
    rw [one_mul] at ht
    obtain ⟨hk,hbound⟩ := height117 hm hr eq ht
    have hy : 0 < ∏ p ∈ s, y p := prod_pos fun p hp => (hl p hp).1
    have hfac : (∏ p ∈ s, b p) = r := Nat.prod_factorization_pow_eq_self (by omega)
    have hs : s.Nonempty := by
      by_contra! h
      rw [h,prod_empty] at hfac
      omega
    obtain ⟨i,hi⟩ := hs
    obtain ⟨J,hJ⟩ := hd
    have hquot : (∏ p ∈ s, x p) = J*(∏ p ∈ s, y p) := hJ.trans (mul_comm _ _)
    have hgt : r < J := by
      suffices r*(∏ p ∈ s, y p) < J*(∏ p ∈ s, y p) from Nat.lt_of_mul_lt_mul_right this
      rw [← hquot,← hfac,← prod_mul_distrib]
      exact prod_lt_prod (fun p hp => Nat.mul_pos (hb p hp) (hl p hp).1)
        (fun p hp => (hl p hp).2.1.le) ⟨i,hi,(hl i hi).2.1⟩
    have hle : J ≤ (2*r)^s.card := by
      apply Nat.le_of_mul_le_mul_right _ hy
      rw [← hquot]
      exact (gap117 x y b r 0 s hl (fun _ _ => Nat.zero_le _)).1
    exact backward _ _ hr hk hpp hsp J hgt hle _ hm hbound rfl eq ht hquot

end OMA.R_oeis_a351458_R1_H2_R1_H3_R1
