import OMAReductions.R_oeis_a054030_R1

-- Reduction oeis-a054030.R1.H1.R1 of step oeis-a054030.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a054030_R1_H1_R1

/-!
The valuations at two and three cannot simultaneously reach 3 and 2.
Stripping these primes from the two geometric sums produces two divisors of
the cofactor. Comparing their contributions forces a collision. One possible
collision is excluded modulo 8 and the other would give large squares seven apart.

This also removes the exceptional saturated prime 3 in an adaptive Euler cut.
The remaining uniform bounds concern finite searches for each given count of
prime-power blocks whose sum of divisors is not divisible by 2 or 3, respectively.

Credits: @loopstudioapp for the parent, T. D. Noe (A054030), Jens Kruse Andersen
and Antti Karttunen (A005820) for the link with odd perfect numbers. The height
argument builds on our #277072 and #282474. For classical fixed-rank results see
Artjuhov and Kanold in Paul Pollack, Finiteness theorems for perfect numbers and
their kin, Theorems 5 and 6, https://www.pollack-math.net/dickson-fixed.pdf.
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

set_option maxHeartbeats 550000 in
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

set_option maxHeartbeats 650000 in
private lemma dyadic111 {a m : ℕ} (ho : Odd m)
    (he : (2^(a+1)-1)*sigma 1 m=3*2^a*m) (hl : 3 ≤ a → m.factorization 3 ≤ 1) :
    2^a ≤ (3*m.primeFactors.card+6)^(2^(m.primeFactors.card*2)) := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (3*m.primeFactors.card+6) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  rw [mul_one] at hU
  have hp : 0<U := by omega
  by_cases hsmall : 2^a < U
  · exact hsmall.le.trans hmax
  obtain ⟨hy,hyw,hg⟩ := cut92 ho hp
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  have hden := (Nat.mul_le_mul (Nat.le_add_right (3*m.primeFactors.card+2) 4)
    (hyw.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))).trans hprod
  have hA : 0<2^a := by positivity
  have hM : 2^(a+1)-1+1=2*2^a := by rw [pow_succ'];omega
  have exactRatio := distance92 ho (by decide : 0<3) hA he hM hy (not_lt.mp hsmall) hden hg
  have ha : 3 ≤ a := by
    by_contra! h
    have : 2^a ≤ (2:ℕ)^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hl' (p) (hp : p ∈ m.primeFactors) (hd : p ∣ 3) : sigma 1 (p^m.factorization p) ≤ U := by
    have h3 : Nat.Prime 3 := by decide
    have := (h3.dvd_iff_eq (Nat.prime_of_mem_primeFactors hp).ne_one).mp hd
    subst p
    have hn : m.factorization 3 ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [show m.factorization 3=1 by have := hl ha;omega,sigma_one_apply_prime_pow h3]
    norm_num [sum_range_succ]
    omega
  obtain ⟨u,v,hu,_,hk,_⟩ := prefix92 ho hl' exactRatio
  obtain ⟨j,hj⟩ := ho.of_dvd_nat (dvd_of_mul_right_eq v hu.symm)
  omega

private lemma recover92 {m K a : ℕ} (ho : Odd m) (he : (2^(a+1)-1)*sigma 1 m=K*2^a*m) :
    0<2*sigma 1 m-K*m ∧ sigma 1 m/(2*sigma 1 m-K*m)=2^a ∧
    (2*sigma 1 m-K*m)*2^a=sigma 1 m := by
  have hp : 0<sigma 1 m := sigma_pos_iff.mpr ho.pos
  have ha : 0<2^a := by positivity
  have eq : (2*sigma 1 m-K*m)*2^a=sigma 1 m := by
    rw [Nat.sub_mul,show 2*sigma 1 m*2^a=2^(a+1)*sigma 1 m by ring,
      show K*m*2^a=K*2^a*m by ring,← he, Nat.sub_mul,one_mul,pow_succ']
    have := Nat.le_mul_of_pos_left (sigma 1 m) (by omega : 0<2*2^a)
    omega
  have hd := Nat.pos_of_ne_zero (left_ne_zero_of_mul
    (show (2*sigma 1 m-K*m)*2^a ≠ 0 by rw [eq]; exact hp.ne'))
  refine ⟨hd,?_,eq⟩
  exact Nat.div_eq_of_eq_mul_right hd eq.symm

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


set_option maxHeartbeats 650000 in
private lemma oddPart111 {n : ℕ} (hn : 0<n) (he : sigma 1 n=3*n) :
    ∃ a m : ℕ, n=2^a*m ∧ Odd m ∧ (2^(a+1)-1)*sigma 1 m=3*2^a*m := by
  rcases Nat.even_or_odd n with h|h
  · obtain ⟨a,m,hm,_,ho,he'⟩ := setup92 hn h he
    exact ⟨a,m,hm,ho,he'⟩
  · exact ⟨0,n,by simp,h,by simpa using he⟩


set_option maxHeartbeats 650000 in
private lemma cycle111 {a t n : ℕ} (h : a ^ t ≡ 1 [MOD n]) (k : ℕ) :
    a ^ k % n = a ^ (k % t) % n := by
  calc
    _ = (a ^ (k % t) * (a ^ t) ^ (k / t)) % n := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ = _ := by
      show a ^ (k % t) * (a ^ t) ^ (k / t) ≡ a ^ (k % t) [MOD n]
      simpa using (h.pow (k / t)).mul_left (a ^ (k % t))

set_option maxHeartbeats 650000 in
private lemma strip111 {d e M S r : ℕ} (hd : 4 ≤ d) (he : 3 ≤ e) (hM : M + 1 = 2 ^ d)
    (hS : 2 * S + 1 = 3 ^ e)
    (eq : M * (2 * S) * sigma 1 r = (M + 1) * (2 * S + 1) * r)
    (h5 : ¬5 ∣ r) (h7 : ¬7 ∣ r) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ∣ r ∧ y ∣ r ∧ (M = x ∨ M = 3 * x) ∧ (S = y ∨ S = 4 * y) := by
  have forceM {k : ℕ} (hk : k ∣ M) (h3 : ¬3 ∣ k) : k ∣ r := by
    have hv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hk (2 * S)) (sigma 1 r)
    rw [eq, hS] at hv
    have hc : k.Coprime (M + 1) := Nat.Coprime.of_dvd_left hk (by simp)
    exact (hc.mul_right ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right e)).dvd_of_dvd_mul_left hv
  have forceS {k : ℕ} (hk : k ∣ S) (h2 : ¬2 ∣ k) : k ∣ r := by
    have hk' := dvd_mul_of_dvd_right hk 2
    have hv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hk' M) (sigma 1 r)
    rw [eq, hM] at hv
    have hc : k.Coprime (2 * S + 1) := Nat.Coprime.of_dvd_left hk' (by simp)
    exact (((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.pow_right d).mul_right hc).dvd_of_dvd_mul_left hv
  -- Modulo 7 * 9, every power of 2 congruent to 1 modulo 9 is also 1 modulo 7.
  have h9 : ¬9 ∣ M := by
    have h7M : ¬7 ∣ M := fun h => h7 (forceM h (by decide))
    have hc := cycle111 (a := 2) (t := 6) (n := 63) (by decide) d
    rw [← hM] at hc
    have hlt := Nat.mod_lt d (by decide : 0 < 6)
    interval_cases d % 6 <;> norm_num at hc <;> omega
  -- Modulo 5 * 16, the four residues of 3 ^ e give S ≡ 0, 1, 4, 13 modulo 40.
  have hpar : ¬2 ∣ S ∨ (4 ∣ S ∧ ¬8 ∣ S) := by
    have h5S : ¬5 ∣ S := fun h => h5 (forceS h (by decide))
    have hc := cycle111 (a := 3) (t := 4) (n := 80) (by decide) e
    rw [← hS] at hc
    have hlt := Nat.mod_lt e (by decide : 0 < 4)
    interval_cases e % 4 <;> norm_num at hc <;> omega
  have hm : 16 ≤ M + 1 := by
    rw [hM]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have hs : 27 ≤ 2 * S + 1 := by
    rw [hS]
    exact Nat.pow_le_pow_right (by decide : 0 < 3) he
  obtain ⟨x, hx, hxr, hxm⟩ : ∃ x : ℕ, 1 < x ∧ x ∣ r ∧ (M = x ∨ M = 3 * x) := by
    by_cases h : 3 ∣ M
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, by omega, forceM (by rw [hx]; simp) (by omega), .inr hx⟩
    · exact ⟨M, by omega, forceM (dvd_refl _) h, .inl rfl⟩
  rcases hpar with h | ⟨⟨y, hy⟩, h8⟩
  · exact ⟨x, S, hx, by omega, hxr, forceS (dvd_refl _) h, hxm, .inl rfl⟩
  · exact ⟨x, y, hx, by omega, hxr, forceS (by rw [hy]; simp) (by omega), hxm, .inr hy⟩

-- The divisor subsums here and in distinct111 adapt our proofs from #282474.
set_option maxHeartbeats 650000 in
private lemma single111 {M S r p : ℕ} (hr : 0 < r)
    (eq : M * (2 * S) * sigma 1 r = (M + 1) * (2 * S + 1) * r)
    (hp : 1 < p) (hlt : (M + 2 * S + 1) * p < M * (2 * S)) : ¬p ∣ r := by
  intro hd
  have hsum : r + r / p ≤ sigma 1 r := by
    rw [sigma_one_apply]
    calc
      _ = ∑ d ∈ ({r, r / p} : Finset ℕ), d := by simp [(Nat.div_lt_self hr hp).ne']
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_divisors]
        exact ⟨⟨dvd_refl _, hr.ne'⟩, Nat.div_dvd_of_dvd hd, hr.ne'⟩
  have hbound := Nat.mul_le_mul_left (M * (2 * S)) hsum
  rw [eq] at hbound
  have hlt' := Nat.mul_lt_mul_of_pos_right hlt (Nat.div_pos (Nat.le_of_dvd hr hd) (by omega))
  rw [mul_assoc, Nat.mul_div_cancel' hd] at hlt'
  linarith only [hbound, hlt']

set_option maxHeartbeats 650000 in
private lemma small111 {M S r p : ℕ} (hm : 15 ≤ M) (hs : 13 ≤ S) (hr : 0 < r)
    (eq : M * (2 * S) * sigma 1 r = (M + 1) * (2 * S + 1) * r)
    (hp : 1 < p) (hp' : p ≤ 7) : ¬p ∣ r := by
  apply single111 hr eq hp
  linarith only [hm, hs, Nat.mul_le_mul_left M hs, Nat.mul_le_mul_right (2 * S) hm,
    Nat.mul_le_mul_left (M + 2 * S + 1) hp']

set_option maxHeartbeats 650000 in
private lemma distinct111 {M S r x y : ℕ} (hm : 15 ≤ M) (hs : 13 ≤ S) (hr : 0 < r)
    (eq : M * (2 * S) * sigma 1 r = (M + 1) * (2 * S + 1) * r)
    (hx : 1 < x) (hy : 1 < y) (hxr : x ∣ r) (hyr : y ∣ r)
    (hMx : M = x ∨ M = 3 * x) (hSy : S = y ∨ S = 4 * y) : M = y := by
  have hyS : y ≤ S := by omega
  by_cases hxy : x = y
  · subst y
    rcases hMx with h | h
    · exact h
    · exfalso
      refine single111 hr eq hx ?_ hxr
      rw [h]
      linarith only [Nat.mul_lt_mul_of_pos_right (show 3 * x + 1 < 4 * S by omega)
        (show 0 < x by omega)]
  have hd : r / x ≠ r / y := by
    intro h
    have ha := Nat.mul_div_cancel' hxr
    rw [h] at ha
    exact hxy (Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd hr hyr) (by omega))
      (ha.trans (Nat.mul_div_cancel' hyr).symm))
  have hsum : r + (r / x + r / y) ≤ sigma 1 r := by
    rw [sigma_one_apply]
    calc
      _ = ∑ d ∈ ({r, r / x, r / y} : Finset ℕ), d := by
        simp [hd, (Nat.div_lt_self hr hx).ne', (Nat.div_lt_self hr hy).ne']
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_divisors]
        exact ⟨⟨dvd_refl _, hr.ne'⟩, ⟨Nat.div_dvd_of_dvd hxr, hr.ne'⟩,
          Nat.div_dvd_of_dvd hyr, hr.ne'⟩
  have hbound := Nat.mul_le_mul_left (M * (2 * S)) hsum
  rw [eq] at hbound
  have h₁ := Nat.mul_le_mul_right (r / x) (show x ≤ M by omega)
  have h₂ := Nat.mul_le_mul_right (r / y) hyS
  rw [Nat.mul_div_cancel' hxr] at h₁
  rw [Nat.mul_div_cancel' hyr] at h₂
  have hlt : (M + 1) * r < 2 * M * r := Nat.mul_lt_mul_of_pos_right (by omega) hr
  linarith only [hbound, hlt, Nat.mul_le_mul_left (2 * S) h₁, Nat.mul_le_mul_left (2 * M) h₂]

set_option maxHeartbeats 650000 in
private lemma collision111 {d e M S : ℕ} (hd : 4 ≤ d) (he : 3 ≤ e)
    (hM : M + 1 = 2 ^ d) (hS : 2 * S + 1 = 3 ^ e) (hc : S = M ∨ S = 4 * M) : False := by
  have h4 : 4 ∣ M + 1 := by
    rw [hM]
    exact Nat.pow_dvd_pow 2 (show 2 ≤ d by omega)
  obtain ⟨k, hk⟩ : ∃ k, e = k * 2 := by
    refine ⟨e / 2, ?_⟩
    by_contra h
    have hmod : 3 ^ e % 8 = 3 := by
      rw [show e = 2 * (e / 2) + 1 by omega, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    omega
  have hmod : 3 ^ e % 8 = 1 := by
    rw [hk, Nat.mul_comm k, pow_mul, Nat.pow_mod]
    norm_num
  have hseven : 3 ^ e + 7 = 2 ^ (d + 3) := by
    rw [pow_add, ← hM]
    norm_num
    omega
  obtain ⟨j, hj⟩ : ∃ j, d + 3 = j * 2 := by
    refine ⟨(d + 3) / 2, ?_⟩
    by_contra h
    have hthree : 3 ∣ 3 ^ e := dvd_pow_self _ (by omega)
    have hmod' : 2 ^ (d + 3) % 3 = 2 := by
      rw [show d + 3 = 2 * ((d + 3) / 2) + 1 by omega, pow_succ, pow_mul,
        Nat.mul_mod, Nat.pow_mod]
      norm_num
    omega
  rw [hk, pow_mul, hj, pow_mul] at hseven
  have hlarge : 3 < 3 ^ k :=
    Nat.pow_lt_pow_right (show 1 < (3 : ℕ) by decide) (show 1 < k by omega)
  have hlt : 3 ^ k + 1 ≤ 2 ^ j := by
    by_contra! h
    have hle : 2 ^ j ≤ 3 ^ k := by omega
    have := Nat.pow_le_pow_left hle 2
    omega
  nlinarith [Nat.pow_le_pow_left hlt 2]

-- Strip the power of three. The two missing Euler corrections account for
-- exactly the excess of the remaining factor.
set_option maxHeartbeats 650000 in
private lemma low111 {m a : ℕ} (ho : Odd m) (ha : 3 ≤ a)
    (he : (2^(a+1)-1)*sigma 1 m=3*2^a*m) : m.factorization 3 ≤ 1 := by
  let b := m.factorization 3
  by_contra! h
  have hb : 2 ≤ b := h
  have hp : Nat.Prime 3 := by decide
  obtain ⟨r,hr⟩ := (hp.pow_dvd_iff_le_factorization ho.pos.ne').mpr (le_refl b)
  have hpos := (ho.of_dvd_nat (dvd_of_mul_left_eq (3^b) hr.symm)).pos
  have hc : Nat.Coprime 3 r := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hd' : 3^(b+1) ∣ m := by
      rw [pow_succ];exact (Nat.mul_dvd_mul_left _ hd).trans (dvd_of_eq hr.symm)
    exact Nat.not_succ_le_self _ ((hp.pow_dvd_iff_le_factorization ho.pos.ne').mp hd')
  let M := 2^(a+1)-1
  let S := sigma 1 (3^b)
  have h₁ : 2^4 ≤ (2:ℕ)^(a+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 3^3 ≤ (3:ℕ)^(b+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hM : M+1=2^(a+1) := Nat.sub_add_cancel (by omega)
  have hS : 2*S+1=3^(b+1) := by
    unfold S
    rw [sigma_one_apply_prime_pow hp,mul_comm]
    exact geom_sum_mul_add 2 (b+1)
  have eq : M*(2*S)*sigma 1 r=(M+1)*(2*S+1)*r := by
    rw [hr,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _)] at he
    change M*(S*sigma 1 r)=3*2^a*(3^b*r) at he
    rw [hM,hS,pow_succ',pow_succ' 3]
    linear_combination 2 * he
  have hm : 15 ≤ M := by omega
  have hs : 13 ≤ S := by omega
  have hsml {p : ℕ} := small111 (p:=p) hm hs hpos eq
  obtain ⟨x,y,hx,hy,hxr,hyr,hMx,hSy⟩ := strip111 (by omega : 4 ≤ a+1)
    (by omega : 3 ≤ b+1) hM hS eq (hsml (by decide) (by decide)) (hsml (by decide) (by decide))
  have hMy := distinct111 hm hs hpos eq hx hy hxr hyr hMx hSy
  exact collision111 (by omega : 4 ≤ a+1) (by omega : 3 ≤ b+1) hM hS (by omega)

-- At most two blocks may contribute this prime to the numerator.
set_option maxHeartbeats 650000 in
private lemma count111 {p m : ℕ} (hm : 0 < m) (h : ¬ p^3 ∣ sigma 1 m) :
    m.primeFactors.card ≤ (m.primeFactors.filter fun q => ¬ p ∣ sigma 1 (q^m.factorization q)).card + 2 := by
  let f := fun q : ℕ => sigma 1 (q^m.factorization q)
  let t := m.primeFactors.filter fun q => p ∣ f q
  have hd : p^t.card ∣ sigma 1 m := by
    have hprod : (∏ q ∈ m.primeFactors, f q) = sigma 1 m :=
      (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
    rw [← hprod,← prod_const]
    refine dvd_trans ?_ (prod_dvd_prod_of_subset t m.primeFactors f (filter_subset _ _))
    exact prod_dvd_prod_of_dvd _ _ fun q hq => (mem_filter.mp hq).2
  have ht : t.card ≤ 2 := by
    by_contra! he
    exact h ((pow_dvd_pow p he).trans hd)
  have hc := card_filter_add_card_filter_not (s:=m.primeFactors) (fun q => p ∣ f q)
  unfold t f at ht
  unfold f at hc
  omega

set_option maxHeartbeats 650000 in
private lemma lowTwo111 {m a : ℕ} (ho : Odd m) (ha : a ≤ 2)
    (he : (2^(a+1)-1)*sigma 1 m=3*2^a*m) : ¬ 2^3 ∣ sigma 1 m := by
  intro h
  have hd := h.trans (dvd_mul_left (sigma 1 m) (2^(a+1)-1))
  rw [he] at hd
  obtain ⟨j,hj⟩ := ho
  interval_cases a <;> norm_num at hd <;> omega

set_option maxHeartbeats 650000 in
private lemma lowThree111 {m a : ℕ} (ho : Odd m) (hl : m.factorization 3 ≤ 1)
    (he : (2^(a+1)-1)*sigma 1 m=3*2^a*m) : ¬ 3^3 ∣ sigma 1 m := by
  intro h
  have hd := h.trans (dvd_mul_left (sigma 1 m) (2^(a+1)-1))
  rw [he,show (3:ℕ)^3=3*3^2 by decide,mul_assoc] at hd
  have hc : Nat.Coprime (3^2) (2^a) := (show Nat.Coprime 3 2 by decide).pow _ _
  have hd' := hc.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left (by decide : 0<3)).mp hd)
  have := ((show Nat.Prime 3 by decide).pow_dvd_iff_le_factorization ho.pos.ne').mp hd'
  omega

/-- Small dyadic part. Count only blocks with odd divisor sum. -/
def H1 : Prop := ∃ J : ℕ, ∀ m : ℕ, Odd m →
    let k := (m.primeFactors.filter fun p => ¬ 2 ∣ sigma 1 (p^m.factorization p)).card
    m ≤ (12*(k+2)+1)^(2^((k+2)*2)) →
    (sigma 1 m=3*m ∨ sigma 1 m=2*m ∨ 7*sigma 1 m=12*m) → k ≤ J

/-- Large dyadic part. Count only blocks with divisor sum prime to three.
The odd input determines the dyadic part B. -/
def H2 : Prop := ∃ J : ℕ, ∀ m : ℕ, Odd m → m.factorization 3 ≤ 1 →
    let k := (m.primeFactors.filter fun p => ¬ 3 ∣ sigma 1 (p^m.factorization p)).card
    let A := (3*(k+2)+6)^(2^((k+2)*2))
    let D := 2*sigma 1 m-3*m
    let B := sigma 1 m / D
    m ≤ (3*A*(k+2)+1)^(2^((k+2)*2)) → 0 < D → D ∣ sigma 1 m →
      8 ≤ B → B ≤ A → (∃ a : ℕ, B=2^a) → k ≤ J

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → OMA.R_oeis_a054030_R1.H1 := by
  rintro ⟨J₁,h₁⟩ ⟨J₂,h₂⟩
  let J := max J₁ J₂+2
  let A := (3*J+6)^(2^(J*2))
  apply (Set.finite_Iic (A*((3*A*J+1)^(2^(J*2))))).subset
  rintro n ⟨hn,heq⟩
  obtain ⟨a,m,rfl,ho,he⟩ := oddPart111 hn heq
  have hp : 0<2^a := by positivity
  have hM : 2^(a+1)-1+1=2*2^a := by rw [pow_succ'];omega
  have hm : Odd (2^(a+1)-1) := ⟨2^a-1,by omega⟩
  have hd := dyadic111 ho he (fun h => low111 ho h he)
  have hf := fixed92 ho hp (by decide : 0<3) hm he
  have hle : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self m ho.pos.ne')
  have hj : m.primeFactors.card ≤ J := by
    rcases Nat.lt_or_ge a 3 with ha|ha
    · have hc := count111 ho.pos (lowTwo111 ho (by omega : a ≤ 2) he)
      refine hc.trans (Nat.add_le_add_right ?_ 2)
      apply le_trans _ (le_max_left J₁ J₂)
      apply h₁ m ho
      · refine (hle.trans hf).trans ?_
        have h12 : 3*2^a ≤ 12 := by
          have : 2^a ≤ (2:ℕ)^2 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        gcongr
        all_goals omega
      · interval_cases a <;> norm_num at he <;> omega
    · have hl := low111 ho ha he
      have hc := count111 ho.pos (lowThree111 ho hl he)
      have ha' : 8 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
      obtain ⟨hD,hB,hprod⟩ := recover92 ho he
      refine hc.trans (Nat.add_le_add_right ?_ 2)
      apply le_trans _ (le_max_right J₁ J₂)
      refine h₂ m ho hl ?_ hD ⟨2^a,hprod.symm⟩ (hB.symm ▸ ha') ?_ ⟨a,hB⟩
      · refine (hle.trans hf).trans ?_
        let k := (m.primeFactors.filter fun p => ¬ 3 ∣ sigma 1 (p^m.factorization p)).card
        have hb : 2^a ≤ (3*(k+2)+6)^(2^((k+2)*2)) := by
          refine hd.trans ?_
          unfold k
          gcongr
          all_goals omega
        gcongr
        all_goals omega
      · rw [hB]
        refine hd.trans ?_
        gcongr
        all_goals omega
  have ha : 2^a ≤ A := by
    refine hd.trans ?_
    unfold A
    gcongr
    all_goals omega
  change 2^a*m ≤ _
  refine Nat.mul_le_mul ha ((hle.trans hf).trans ?_)
  gcongr
  all_goals omega

end OMA.R_oeis_a054030_R1_H1_R1
