import OMAReductions.R_oeis_a348033_R1_H2_R1

-- Reduction oeis-a348033.R1.H2.R1.H2.R1 of step oeis-a348033.R1.H2.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a348033_R1_H2_R1_H2_R1

-- This concerns the multiplier-two statement used here. A019278 itself
-- allows arbitrary integral multipliers. We follow @YevhenDiachenko0 #76479,
-- @JensFred #126443, @EN1AK #203634, and @NickPlaysCrypto #249409.
-- Adapt the joint height bound and ternary separation from our A061652
-- #271943 (following @Value-DD #131112 and Yamada doi:10.5802/jtnb.1121)
-- and the factor split from our #276259. The shared-square argument
-- below uses both directions of the divisor-sum equations.
open Finset ArithmeticFunction

set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 850000 in
private lemma mc_mul_error {x y a b e f : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hx : |x-a| ≤ e) (hb : |y-b| ≤ f) :
    |x*y-a*b| ≤ e+f := by
  calc
    |x*y-a*b| ≤ |x*y-a*y| + |a*y-a*b| := abs_sub_le _ _ _
    _ = |x-a| * y + a * |y-b| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg ha]
    _ ≤ e+f := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy').trans hx)
      ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hb)


/- Odd approximate numerator means that no limiting factor (p−1)/p was
used. The only remaining errors then all have the same sign. -/
set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 850000 in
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

/- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 550000 in
set_option maxHeartbeats 850000 in
private lemma super_force {a b x y k U : ℕ} (ha : 0 < a) (ho : Odd a) (he : b=2*a)
    (hy : 0 < y) (hd : y ∣ a*b) (hden : (2*k+1)*y ≤ U)
    (hgap : |(x:ℚ)/y - (a:ℚ)/b| ≤ (k:ℚ)/U)
    (hord : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b)) : b ≤ U := by
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hden
  have hex : (a:ℚ)/b = 1/2 := by rw [he];push_cast;field_simp
  rw [hex] at hgap
  have hs : |2*(x:ℚ)-y| < 1 := by
    rw [show 2*(x:ℚ)-y=((x:ℚ)/y-1/2)*(2*y) by field_simp,abs_mul,
      abs_of_pos (by positivity : (0:ℚ)<2*y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(2*y)<U by nlinarith only [hden,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : 2*x < y+1 := by exact_mod_cast (show 2*(x:ℚ)<y+1 by linarith)
  have h₂ : y < 2*x+1 := by exact_mod_cast (show (y:ℚ)<2*x+1 by linarith)
  have hxy : y=2*x := by omega
  have hx : Odd x := by
    rw [he,hxy,mul_left_comm a] at hd
    exact (ho.mul ho).of_dvd_nat ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd)
  have hyb := (hord hx).2 (by rw [he,hxy];ring)
  exact hyb ▸ (Nat.le_mul_of_pos_left y (by omega : 0 < 2*k+1)).trans hden

set_option maxHeartbeats 850000 in
private lemma both_bounds {n M U : ℕ} (hn : Odd n) (hM : Odd M)
    (hs : sigma 1 n=M) (ht : sigma 1 M=2*n)
    (hu : 0 < U)
    (hbound : (2*(n.primeFactors.card+M.primeFactors.card)+1)*
      ((∏ p ∈ n.primeFactors, (if p ≤ U then p else 1)*(if sigma 1 (p^n.factorization p) ≤ U then sigma 1 (p^n.factorization p) else 1))*
       (∏ p ∈ M.primeFactors, (if p ≤ U then p else 1)*(if sigma 1 (p^M.factorization p) ≤ U then sigma 1 (p^M.factorization p) else 1))) ≤ U) :
    2*(n*M) ≤ U := by
  have hn0 := hn.pos
  have hM0 := hM.pos
  have sn : 0 < sigma 1 n := by omega
  have sM : 0 < sigma 1 M := by omega
  have hle : n ≤ sigma 1 n := by
    rw [sigma_one_apply]
    exact single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,hn0.ne'⟩)
  obtain ⟨x,y,hy,_,hdy,hwy,hg,hord⟩ := super_product hn0 hn hu
  obtain ⟨X,Y,hY,hXY,hdY,hwY,hG,hOrd⟩ := super_product hM0 hM hu
  have he : sigma 1 n*sigma 1 M=2*(n*M) := by rw [hs,ht];ring
  rw [← he]
  refine super_force (Nat.mul_pos hn0 hM0) (hn.mul hM) he (Nat.mul_pos hy hY) ?_
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul hwy hwY)).trans hbound) ?_
    (merge_order hn0 hM0 hy hY hord hOrd)
  · rw [mul_mul_mul_comm n M];exact mul_dvd_mul hdy hdY
  · simp only [Nat.cast_mul,mul_div_mul_comm,Nat.cast_add,add_div]
    exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hle))
      (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) hg hG

set_option maxHeartbeats 850000 in
private lemma joint_size {n M : ℕ} (hn : Odd n) (hM : Odd M)
    (hs : sigma 1 n=M) (ht : sigma 1 M=2*n) :
    let k := n.primeFactors.card+M.primeFactors.card
    2*(n*M) ≤ (2*k+1)^(2^(k*2)) := by
  let k := n.primeFactors.card+M.primeFactors.card
  let w (m : ℕ) (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  let s (m : ℕ) := m.primeFactors ×ˢ (univ : Finset Bool)
  have hw (m : ℕ) (i : ℕ × Bool) (hi : i ∈ s m) : 0 < w m i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  have hw' (i) (hi : i ∈ (s n).disjSum (s M)) : 0 < Sum.elim (w n) (w M) i := by
    cases i with
    | inl i => exact hw n i (by simpa using hi)
    | inr i => exact hw M i (by simpa using hi)
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (2*k+1) _ hw' 1 Nat.one_pos
  rw [mul_one,card_disjSum] at hmax
  simp only [s,card_product,show (univ : Finset Bool).card = 2 by decide,← add_mul] at hmax
  refine le_trans (both_bounds hn hM hs ht (lt_of_lt_of_le (by positivity) hU) ?_) hmax
  rw [mul_one,prod_disjSum] at hprod
  simp only [s,prod_product,Fintype.prod_bool,Sum.elim_inl,Sum.elim_inr,w,if_true,if_false,
    Bool.false_eq_true] at hprod
  simpa only [k,mul_comm (if sigma 1 _ ≤ U then sigma 1 _ else 1)] using hprod

-- The sum parity argument adapts @para1lel's odd_sigma_square for oeis-a339599.R1.H2.R1.
set_option maxHeartbeats 850000 in
private lemma super_geom_odd {p : ℕ} (hp : Odd p) (a : ℕ) :
    Odd (∑ i ∈ range (a + 1), p ^ i) ↔ Even a := by
  rw [odd_sum_iff_odd_card_odd, filter_eq_self.mpr (fun i _ => hp.pow),
    card_range, Nat.odd_add_one, Nat.not_odd_iff_even]

set_option maxHeartbeats 850000 in
private lemma three_geom_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    (∑ i ∈ range (n.factorization p + 1), p ^ i) ∣ sigma 1 n := by
  rw [sigma_one_apply, Nat.sum_divisors hn]
  exact dvd_prod_of_mem (fun q => ∑ i ∈ range (n.factorization q + 1), q ^ i) hp

set_option maxHeartbeats 850000 in
private lemma three_sq_dvd {n p : ℕ} (hn : n ≠ 0) (hs : ¬ 4 ∣ sigma 1 n)
    (hp : p.Prime) (h4 : 4 ∣ p + 1) (hd : p ∣ n) : p ^ 2 ∣ n := by
  rw [hp.pow_dvd_iff_le_factorization hn]
  by_contra! h
  have hpos := hp.factorization_pos_of_dvd hn hd
  have he : n.factorization p = 1 := by omega
  have hsum := three_geom_dvd hn (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)
  rw [he] at hsum
  apply hs
  apply h4.trans
  simpa [sum_range_succ, add_comm] using hsum

set_option maxHeartbeats 850000 in
private lemma three_sigma_bound {n M a b : ℕ} (hn : n ≠ 0) (hM : M ≠ 0)
    (hs : sigma 1 n = M) (ht : sigma 1 M = 2*n) (ha : a ∣ n) (hb : b ∣ M) :
    sigma 1 a * sigma 1 b ≤ 2 * (a*b) := by
  have ha0 := Nat.pos_of_dvd_of_pos ha (Nat.pos_of_ne_zero hn)
  have hb0 := Nat.pos_of_dvd_of_pos hb (Nat.pos_of_ne_zero hM)
  have htop : n.abundancyIndex * M.abundancyIndex = 2 := by
    simp only [Nat.abundancyIndex, ← sigma_one_apply, hs, ht, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have h : a.abundancyIndex * b.abundancyIndex ≤ 2 := by
    rw [← htop]
    exact mul_le_mul (Nat.abundancyIndex_le_of_dvd hn ha) (Nat.abundancyIndex_le_of_dvd hM hb)
      (by unfold Nat.abundancyIndex; positivity) (by unfold Nat.abundancyIndex; positivity)
  rw [Nat.abundancyIndex, Nat.abundancyIndex, ← sigma_one_apply, ← sigma_one_apply,
    div_mul_div_comm, div_le_iff₀ (by positivity)] at h
  exact_mod_cast h

set_option maxHeartbeats 550000 in
set_option maxHeartbeats 850000 in
private lemma super_three {n M : ℕ} (hn : Odd n) (hM : Odd M) (h3 : 3 ∣ n)
    (hs : sigma 1 n = M) (ht : sigma 1 M = 2*n) :
    9 ∣ n ∧ ¬ 3 ∣ M ∧ (∀ p ∈ n.primeFactors, p % 3 = 1 → ¬ 3 ∣ n.factorization p + 1) ∧
      (¬ 5 ∣ n*M ∨ ¬ 7 ∣ n*M) := by
  rw [Nat.odd_iff] at hn hM
  have hn0 : n ≠ 0 := by omega
  have hM0 : M ≠ 0 := by omega
  have hn4 : ¬ 4 ∣ sigma 1 n := by rw [hs]; omega
  have hM4 : ¬ 4 ∣ sigma 1 M := by rw [ht]; omega
  have h9 : 9 ∣ n := three_sq_dvd hn0 hn4 (by decide : Nat.Prime 3) (by decide) h3
  have hs9 : sigma 1 9 = 13 := by
    rw [show 9 = 3^2 by decide, sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    norm_num [sum_range_succ]
  have hnot : ¬ 3 ∣ M := by
    intro hd
    have h9M : 9 ∣ M := three_sq_dvd hM0 hM4 (by decide : Nat.Prime 3) (by decide) hd
    have h := three_sigma_bound hn0 hM0 hs ht h9 h9M
    rw [hs9] at h
    omega
  refine ⟨h9, hnot, ?_, ?_⟩
  · intro p hp hp3 hd
    have hmod : p ≡ 1 [MOD 3] := hp3
    have he : (∑ i ∈ range (n.factorization p + 1), p ^ i) ≡ n.factorization p + 1 [MOD 3] := by
      simpa using (Nat.ModEq.sum (s := range (n.factorization p + 1))
        (f := fun i => p ^ i) (g := fun i => 1 ^ i) (fun i _ => hmod.pow i))
    apply hnot
    rw [← hs]
    exact (Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr hd))).trans
      (three_geom_dvd hn0 hp)
  · by_contra! h
    have h7 : 49 ∣ n ∨ 49 ∣ M := by
      have hp : Nat.Prime 7 := by decide
      exact (hp.dvd_mul.mp h.2).imp (three_sq_dvd hn0 hn4 hp (by decide))
        (three_sq_dvd hM0 hM4 hp (by decide))
    have hbig : 2 * (9*5*49) < sigma 1 (9*5*49) := by
      have hs5 : sigma 1 5 = 6 := by
        simpa [sum_range_succ] using sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 5)
      have hs49 : sigma 1 49 = 57 := by
        rw [show 49 = 7^2 by decide, sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
        norm_num [sum_range_succ]
      rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (9*5) 49),
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 5), hs9, hs5, hs49]
      decide
    have hsmall (a b : ℕ) (ha : a ∣ n) (hb : b ∣ M) (hc : a.Coprime b) :
        sigma 1 (a*b) ≤ 2 * (a*b) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hc]
      exact three_sigma_bound hn0 hM0 hs ht ha hb
    apply hbig.not_ge
    rcases (by decide : Nat.Prime 5).dvd_mul.mp h.1 with h5 | h5 <;> rcases h7 with h7 | h7
    · have h45 := (by decide : Nat.Coprime 9 5).mul_dvd_of_dvd_of_dvd h9 h5
      have hall := (by decide : Nat.Coprime (9*5) 49).mul_dvd_of_dvd_of_dvd h45 h7
      exact hsmall (9*5*49) 1 hall (one_dvd M) (by decide)
    · exact hsmall (9*5) 49 ((by decide : Nat.Coprime 9 5).mul_dvd_of_dvd_of_dvd h9 h5)
        h7 (by decide)
    · exact hsmall (9*49) 5 ((by decide : Nat.Coprime 9 49).mul_dvd_of_dvd_of_dvd h9 h7)
        h5 (by decide)
    · exact hsmall 9 (5*49) h9 ((by decide : Nat.Coprime 5 49).mul_dvd_of_dvd_of_dvd h5 h7)
        (by decide)

-- The combination 3 | u and 7 | v nearly saturates the abundance budget.
-- A second three in u would exceed it. Exactly one three forces 13 | v.
set_option maxHeartbeats 850000 in
private lemma seven102 {u v : ℕ} (hu : Odd u) (h3 : 3 ∣ u) (hs : sigma 1 (u^2)=v^2)
    (h : ∀ a b : ℕ, a ∣ u^2 → b ∣ v^2 → sigma 1 a * (sigma 1 b)^2 ≤ 2*a*b^2) :
    ¬ 7 ∣ v := by
  intro h7
  have h9 : 9 ∣ u^2 := pow_dvd_pow_of_dvd h3 2
  have h49 : 49 ∣ v^2 := pow_dvd_pow_of_dvd h7 2
  have hnot : ¬ 9 ∣ u := by
    intro d
    have hineq := h 81 49 (pow_dvd_pow_of_dvd d 2) h49
    rw [show sigma 1 81=121 by decide,show sigma 1 49=57 by decide] at hineq
    contradiction
  have he : u.factorization 3 = 1 := by
    have hp := Nat.prime_three.factorization_pos_of_dvd hu.pos.ne' h3
    have hlt : ¬2 ≤ u.factorization 3 := fun k => hnot
      ((Nat.prime_three.pow_dvd_iff_le_factorization hu.pos.ne').mpr k)
    omega
  have h13 : 13 ∣ v^2 := by
    rw [← hs]
    have hg := three_geom_dvd (pow_ne_zero 2 hu.pos.ne')
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,dvd_pow h3 two_ne_zero,pow_ne_zero 2 hu.pos.ne'⟩)
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,he] at hg
    exact hg
  have h91 : 91 ∣ v := (show Nat.Coprime 7 13 by decide).mul_dvd_of_dvd_of_dvd h7
    ((show Nat.Prime 13 by decide).dvd_of_dvd_pow h13)
  have hineq := h 9 91 h9 (dvd_pow h91 two_ne_zero)
  rw [show sigma 1 9=13 by decide,show sigma 1 91=112 by decide] at hineq
  contradiction

-- Adapted from our #276259 split_core. Here every prime of exponent two enters t.
set_option maxHeartbeats 850000 in
private lemma strip102 {M : ℕ} (hm : 0 < M) :
    ∃ H t : ℕ, M = H*t^2 ∧ H.Coprime t ∧ Squarefree t ∧
      (∀ p ∈ H.primeFactors, H.factorization p ≠ 2) := by
  let S := M.primeFactors.filter fun p => M.factorization p = 2
  let T := M.primeFactors.filter fun p => ¬ M.factorization p = 2
  let t := ∏ p ∈ S, p
  let H := ∏ p ∈ T, p ^ M.factorization p
  have hp (p) (h : p ∈ S) := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have he : M = H*t^2 := by
    have ht : (∏ p ∈ S, p ^ M.factorization p) = t^2 := by
      unfold t
      rw [← prod_pow]
      exact prod_congr rfl fun p h => by rw [(mem_filter.mp h).2]
    rw [← ht, mul_comm]
    exact (Nat.prod_factorization_pow_eq_self hm.ne').symm.trans
      (prod_filter_mul_prod_filter_not M.primeFactors (fun p => M.factorization p = 2)
        (fun p => p ^ M.factorization p)).symm
  have hc : H.Coprime t := by
    refine Nat.Coprime.prod_left fun p h => Nat.Coprime.pow_left _ ?_
    refine Nat.Coprime.prod_right fun q k => ?_
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors h₁) (hp q k)).mpr
      (fun e => h₂ (e.symm ▸ (mem_filter.mp k).2))
  refine ⟨H,t,he,hc,?_,?_⟩
  · exact squarefree_prod_of_pairwise_isCoprime (fun p h q k hne =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p h) (hp q k)).mpr hne))
      (fun p h => (hp p h).squarefree)
  intro p h h₂
  obtain ⟨hpr, hd, hH⟩ := Nat.mem_primeFactors.mp h
  have hn := hpr.coprime_iff_not_dvd.mp (hc.of_dvd_left hd)
  have hM : M.factorization p = 2 := by
    have ht : t^2 ≠ 0 := right_ne_zero_of_mul (he ▸ hm.ne' : H*t^2 ≠ 0)
    rw [he, Nat.factorization_mul hH ht, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hn (hpr.dvd_of_dvd_pow h)), add_zero, h₂]
  have hps : p ∈ S := mem_filter.mpr
    ⟨hpr.mem_primeFactors (hd.trans ⟨_,he⟩) hm.ne', hM⟩
  exact hn (dvd_prod_of_mem (fun q => q) hps)

-- Adapted from our #276259 and #271943. The order argument is due to @dk8827
-- (LTS Wiki 19566, https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/DescartesNumber.descartes_cubeFree_not_dvd_three_primeFactors_gt_million.lean#L30-L53).
set_option maxHeartbeats 850000 in
private lemma tail102 {t p : ℕ} (ht : Squarefree t) (hp : p.Prime) (h3 : p ≠ 3)
    (hd : p ∣ sigma 1 (t^2)) : p%3 = 1 := by
  rw [sigma_one_apply, Nat.sum_divisors (pow_ne_zero _ ht.ne_zero),
    Nat.primeFactors_pow t two_ne_zero, hp.prime.dvd_finsetProd_iff] at hd
  obtain ⟨q, hq, hdq⟩ := hd
  have hq1 := Nat.factorization_eq_one_of_squarefree ht (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq)
  have hpoly : p ∣ q^2 + q + 1 := by
    simpa [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq1,
      sum_range_succ, add_assoc, add_comm, add_left_comm] using hdq
  let : Fact p.Prime := ⟨hp⟩
  have hz : (q : ZMod p)^2 + q + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr hpoly
  have h1 : (q : ZMod p) ≠ 1 := by
    intro heq
    have hz3 : (3 : ZMod p) = 0 := by norm_num [heq] at hz ⊢; exact hz
    have hdiv := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast hz3)
    exact h3 ((Nat.prime_three.eq_one_or_self_of_dvd p hdiv).resolve_left hp.ne_one)
  have hpow : (q : ZMod p)^3 = 1 := by
    linear_combination ((q : ZMod p) - 1) * hz
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro hz0
    simp [hz0] at hz
  have ho := orderOf_dvd_of_pow_eq_one hpow
  have ho3 := (Nat.prime_three.eq_one_or_self_of_dvd _ ho).resolve_left
    (orderOf_eq_one_iff.not.mpr h1)
  have hdiv := ZMod.orderOf_dvd_card_sub_one hq0
  rw [ho3, Nat.dvd_iff_mod_eq_zero] at hdiv
  have := hp.two_le
  omega

set_option maxHeartbeats 850000 in
private lemma bad102 {p n : ℕ} (hp : p.Prime) (h1 : p%3=1) (he : n.factorization p = 2)
    (hn : 0<n) : 3 ∣ sigma 1 n := by
  have hmem : p ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hn.ne'⟩
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at he
    contradiction
  rw [sigma_one_apply, Nat.sum_divisors hn.ne']
  refine dvd_trans ?_ (dvd_prod_of_mem (fun q => ∑ i ∈ range (n.factorization q + 1), q^i) hmem)
  rw [he, show (∑ i ∈ range (2+1), p^i) = p^2 + p + 1 by simp [sum_range_succ]; ring,
    Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (p^2), Nat.pow_mod, h1]

-- Based on @para1lel (#276259, #271943) and @dk8827 (via LTS Wiki #19566).
set_option maxHeartbeats 850000 in
private lemma size102 {H t B C u : ℕ} (ht : 0 < t) (hb : 0 < B) (hu : 1 < u)
    (hs : sigma 1 (u^2) = B) (hc : sigma 1 B = C) (he : sigma 1 (B*C) = 2*(u^2*B))
    (hm : B*C = H*t^2) (hd : B ∣ H * sigma 1 H) :
    H*t^2 < 2*(H*sigma 1 H)^2 ∧ sigma 1 H < 2*H ∧ t^2 < 8*H^3 := by
  have grow {n : ℕ} (hn : 1 < n) : n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have hsum : 1 ≤ ∑ d ∈ n.properDivisors, d :=
      single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
        (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
    exact lt_add_of_pos_left n (Nat.one_pos.trans_le hsum)
  have hu2 : 1 < u^2 := one_lt_pow₀ hu (by decide)
  have hub : u^2 < B := (grow hu2).trans_eq hs
  have hbc : B < C := (grow (hu2.trans hub)).trans_eq hc
  have hp : 0 < B*C := mul_pos hb (hb.trans hbc)
  have hH : 0 < H := pos_of_mul_pos_left (hm ▸ hp : 0 < H*t^2) (pow_pos ht 2).le
  have index (n : ℕ) (hn : 0 < n) : n.abundancyIndex < 2 ↔ sigma 1 n < 2*n := by
    rw [Nat.abundancyIndex, div_lt_iff₀ (by positivity), sigma_one_apply]
    norm_cast
  have hidx : (B*C).abundancyIndex < 2 := by
    rw [index _ hp, he, mul_comm B C]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (hub.trans hbc) hb) (by decide)
  have below {n : ℕ} (hn : n ∣ B*C) : sigma 1 n < 2*n :=
    (index n (Nat.pos_of_dvd_of_pos hn hp)).mp
      ((Nat.abundancyIndex_le_of_dvd hp.ne' hn).trans_lt hidx)
  have hsmall : sigma 1 H < 2*H := below (by rw [hm]; exact dvd_mul_right _ _)
  have hcb : C < 2*B := hc ▸ below (dvd_mul_right B C)
  have hsize : H*t^2 < 2*(H*sigma 1 H)^2 := by
    calc
      H*t^2 = B*C := hm.symm
      _ < B*(2*B) := Nat.mul_lt_mul_of_pos_left hcb hb
      _ = 2*B^2 := by ring
      _ ≤ 2*(H*sigma 1 H)^2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
        (Nat.le_of_dvd (mul_pos hH (sigma_pos 1 H hH.ne')) hd) 2)
  refine ⟨hsize, hsmall, Nat.lt_of_mul_lt_mul_left (a := H) ?_⟩
  calc
    H*t^2 < 2*(H*sigma 1 H)^2 := hsize
    _ < 2*(H*(2*H))^2 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left hsmall hH) (by decide)) (by decide)
    _ = H*(8*H^3) := by ring

-- If p divides both v and the exponent-two tail of M, then p² is the
-- entire p-block of both B and M. It cannot be supplied by another tail
-- block: that would put p ≡ 1 mod 3 and hence 3 in both M and σ(M).
set_option maxHeartbeats 850000 in
private lemma divide102 {v C H t : ℕ} (hv : Odd v) (h3 : ¬3 ∣ v) (hc : 0 < C)
    (hs : sigma 1 (v^2) = C) (hm : v^2*C=H*t^2) (hh : H.Coprime t) (ht : Squarefree t)
    (hb : v^2 ∣ sigma 1 (v^2*C)) (hno : 3 ∣ C → ¬3 ∣ sigma 1 (v^2*C)) :
    ∃ a d : ℕ, v=a*d ∧ a^2 ∣ H ∧ d ∣ t ∧ d^2 ∣ sigma 1 H ∧ d.Coprime C ∧
      ∀ p ∈ d.primeFactors, p%3=2 := by
  let d := Nat.gcd v t
  let a := v/d
  have vd : d ∣ v := Nat.gcd_dvd_left _ _
  have td : d ∣ t := Nat.gcd_dvd_right _ _
  have hd : 0<d := Nat.gcd_pos_of_pos_left t hv.pos
  have hprod : v=a*d := (Nat.div_mul_cancel vd).symm
  have ha : a^2 ∣ H := by
    have cop : a.Coprime (t/d) := Nat.coprime_div_gcd_div_gcd hd
    apply (cop.pow 2 2).dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_right (pow_pos hd 2)
    rw [mul_assoc,← mul_pow,← mul_pow,Nat.div_mul_cancel td,← hprod,← hm]
    exact dvd_mul_right _ _
  have val (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) :
      (v^2*C).factorization p=2 ∧ (v^2).factorization p=2 ∧ ¬p ∣ C := by
    have pt := hpd.trans td
    have pv := hpd.trans vd
    have hH : H ≠ 0 := left_ne_zero_of_mul (hm ▸ (mul_pos (pow_pos hv.pos 2) hc).ne' : H*t^2 ≠ 0)
    have hpH := hp.coprime_iff_not_dvd.mp (hh.symm.of_dvd_left pt)
    have hval : (v^2*C).factorization p=2 := by
      rw [hm,Nat.factorization_mul hH (pow_ne_zero 2 ht.ne_zero),Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpH,Nat.factorization_pow,Finsupp.smul_apply,
        smul_eq_mul,Nat.factorization_eq_one_of_squarefree ht hp pt]
    refine ⟨hval,?_⟩
    rw [Nat.factorization_mul (pow_ne_zero 2 hv.pos.ne') hc.ne',Finsupp.add_apply] at hval
    have h2 := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hv.pos.ne')).mp (pow_dvd_pow_of_dvd pv 2)
    refine ⟨by omega, fun h => ?_⟩
    have := hp.factorization_pos_of_dvd hc.ne' h
    omega
  have rem (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) : p%3=2 := by
    have hne : ¬3 ∣ p := fun h => h3 (h.trans (hpd.trans vd))
    by_contra h
    have h1 : p%3=1 := by omega
    obtain ⟨hm',hb',_⟩ := val p hp hpd
    apply hno (hs ▸ bad102 hp h1 hb' (pow_pos hv.pos 2))
    exact bad102 hp h1 hm' (mul_pos (pow_pos hv.pos 2) hc)
  refine ⟨a,d,hprod,ha,td,?_,Nat.coprime_of_dvd' (fun p hp hd' h => ((val p hp hd').2.2 h).elim),
    fun p hp => rem _ (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩
  have cop : d.Coprime (sigma 1 (t^2)) := by
    refine Nat.coprime_of_dvd' fun p hp hd' hs' => ?_
    have hne : p ≠ 3 := fun h => h3 (h ▸ hd'.trans vd)
    exact absurd (tail102 ht hp hne hs') (by have := rem p hp hd'; omega)
  apply (cop.pow_left 2).dvd_of_dvd_mul_right
  rw [← isMultiplicative_sigma.map_mul_of_coprime (hh.pow_right 2),← hm]
  exact (pow_dvd_pow_of_dvd vd 2).trans hb

-- If 3 is absent from the outer sum, every factor of σ(d²) is in H:
-- it is 1 mod 3, while none of the exponent-two primes can be 1 mod 3.
set_option maxHeartbeats 850000 in
private lemma reverse102 {a d H t C : ℕ} (hh : H.Coprime t) (ht : Squarefree t)
    (ha : a^2 ∣ H) (hd : d ∣ t) (hr : ∀ p ∈ d.primeFactors, p%3=2)
    (hs : sigma 1 ((a*d)^2)=C) (hm : (a*d)^2*C=H*t^2) (hM : 0 < H*t^2)
    (hno : ¬3 ∣ sigma 1 (H*t^2)) : sigma 1 (d^2) ∣ H ∧ (t/d)^2 ∣ sigma 1 (a^2) := by
  have hd' := ht.squarefree_of_dvd hd
  have hs' : C=sigma 1 (a^2)*sigma 1 (d^2) := by
    rw [← hs,mul_pow,isMultiplicative_sigma.map_mul_of_coprime
      (((hh.of_dvd_left ha).of_dvd_right hd).pow_right 2)]
  have h3 : ¬3 ∣ sigma 1 (d^2) := by
    rw [sigma_one_apply,Nat.sum_divisors (pow_ne_zero 2 hd'.ne_zero),
      Nat.primeFactors_pow d two_ne_zero,Nat.prime_three.prime.dvd_finsetProd_iff]
    rintro ⟨p,hp,h⟩
    have hf := Nat.factorization_eq_one_of_squarefree hd' (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
    have hz : 3 ∣ p^2+p+1 := by
      simpa [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hf,
        sum_range_succ,add_assoc,add_comm,add_left_comm] using h
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (p^2),Nat.pow_mod,hr p hp] at hz
    contradiction
  have cop : (sigma 1 (d^2)).Coprime t := by
    refine Nat.coprime_of_dvd' fun p hp hpd hpt => ?_
    have h1 := tail102 hd' hp (fun e => h3 (e ▸ hpd)) hpd
    apply False.elim
    apply hno
    refine bad102 hp h1 ?_ hM
    have hH := hp.coprime_iff_not_dvd.mp (hh.symm.of_dvd_left hpt)
    rw [Nat.factorization_mul (left_ne_zero_of_mul hM.ne') (pow_ne_zero 2 ht.ne_zero),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hH,Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_one_of_squarefree ht hp hpt]
  rw [hs',mul_pow] at hm
  refine ⟨(cop.pow_right 2).dvd_of_dvd_mul_right (by rw [← hm];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _),?_⟩
  have td : t/d ∣ t := Nat.div_dvd_of_dvd hd
  have hc := (((hh.of_dvd_left ha).mul_left cop).symm.of_dvd_left td).pow_left 2
  apply hc.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left (pow_pos (Nat.pos_of_ne_zero hd'.ne_zero) 2)
  rw [← mul_pow,Nat.mul_div_cancel' hd,show d^2*(a^2*sigma 1 (d^2)*sigma 1 (a^2))=H*t^2 by rw [← hm];ring]
  exact dvd_mul_left _ _

-- Enumerate the part H left after removing every exact exponent-two block
-- from M. For fixed H choose square divisors of H and σ(H). They give v,
-- and then u and the removed square root t are recovered by division.
-- With 3 in u we also eliminate 7 and long ternary lengths in n.
def H1 : Prop :=
  ∀ H : ℕ, Odd H → sigma 1 H < 2*H → (∀ p ∈ H.primeFactors, H.factorization p ≠ 2) →
    ∀ a d : ℕ, 1<a → a^2 ∣ H → d^2 ∣ sigma 1 H → (∀ p ∈ d.primeFactors, p%3=2) →
    let v := a*d
    let B := v^2
    let C := sigma 1 B
    let M := B*C
    let t := Nat.sqrt (M/H)
    let u := Nat.sqrt (sigma 1 M / (2*B))
    let n := u^2*B
    let k := n.primeFactors.card + M.primeFactors.card
    M=H*t^2 → H.Coprime t → Squarefree t → d ∣ t → d.Coprime C →
    t^2 < 8*H^3 → 2*(n*M) ≤ (2*k+1)^(2^(k*2)) →
    Odd v → ¬3 ∣ v → ¬5 ∣ v → ¬7 ∣ v → 3 ∣ u → ¬3 ∣ M →
    (∀ p ∈ n.primeFactors, p%3=1 → ¬3 ∣ n.factorization p+1) →
    Odd u → u.Coprime v → sigma 1 (u^2)=B → sigma 1 M ≠ 2*n

-- Without 3 in u we have reciprocal divisibilities d² | σ(H), σ(d²) | H.
-- Also the remaining square (t/d)² must occur in σ(a²).
def H2 : Prop :=
  ∀ H : ℕ, Odd H → sigma 1 H < 2*H → (∀ p ∈ H.primeFactors, H.factorization p ≠ 2) →
    ∀ a d : ℕ, 1<a → a^2 ∣ H → d^2 ∣ sigma 1 H → sigma 1 (d^2) ∣ H →
    (∀ p ∈ d.primeFactors, p%3=2) →
    let v := a*d
    let B := v^2
    let C := sigma 1 B
    let M := B*C
    let t := Nat.sqrt (M/H)
    let u := Nat.sqrt (sigma 1 M / (2*B))
    let n := u^2*B
    let k := n.primeFactors.card + M.primeFactors.card
    M=H*t^2 → H.Coprime t → Squarefree t → d ∣ t → d.Coprime C →
    (t/d)^2 ∣ sigma 1 (a^2) → t^2 < 8*H^3 → 2*(n*M) ≤ (2*k+1)^(2^(k*2)) →
    Odd v → ¬3 ∣ v → ¬5 ∣ v → ¬3 ∣ u →
    Odd u → u.Coprime v → sigma 1 (u^2)=B → sigma 1 M ≠ 2*n

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_oeis_a348033_R1_H2_R1.H2 := by
  intro h₁ h₂ u v hu huo hvo hc hs hbad h5 h3v hineq heq
  let B := v^2
  let C := sigma 1 B
  let M := B*C
  let n := u^2*B
  have hB : Odd B := hvo.pow
  have hn : Odd n := huo.pow.mul hB
  have hC : Odd C := by
    unfold C B
    rw [sigma_one_apply,Nat.sum_divisors hB.pos.ne',← Nat.coprime_two_left,Nat.coprime_prod_right_iff]
    intro p hp
    rw [Nat.coprime_two_left,super_geom_odd (hB.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)),
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact even_two.mul_right _
  have hM : Odd M := hB.mul hC
  have ht : sigma 1 M = 2*n := by unfold n;rw [← mul_assoc];exact heq
  have hsn : sigma 1 n = M := by
    rw [show n=u^2*B from rfl,isMultiplicative_sigma.map_mul_of_coprime (hc.pow 2 2),hs]
  have hno : 3 ∣ C → ¬3 ∣ sigma 1 M := by
    intro h3 h
    rw [ht] at h
    have h3n := (Nat.prime_three.dvd_mul.mp h).resolve_left (by decide)
    exact (super_three hn hM h3n hsn ht).2.1 (dvd_mul_of_dvd_right h3 _)
  have hb : B ∣ sigma 1 M := by rw [ht];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨H,t,hm,hh,hts,hcore⟩ := strip102 hM.pos
  have hH := hM.of_dvd_nat (show H ∣ M from ⟨_,hm⟩)
  obtain ⟨a,d,hv,ha,hd,hd2,hcop,hr⟩ := divide102 hvo h3v hC.pos rfl hm hh hts hb hno
  have ha1 : 1<a := by
    have hp : 0 < a*d := hv ▸ hvo.pos
    have hp' := Nat.pos_of_mul_pos_right hp
    by_contra! h
    have he : v=d := by rw [hv,show a=1 by omega,one_mul]
    apply hbad
    change B.Coprime C
    rw [show B=d^2 by rw [← he]]
    exact hcop.pow_left 2
  have hdiv : B ∣ H*sigma 1 H := by
    rw [show B=(a*d)^2 by rw [← hv],mul_pow]
    exact mul_dvd_mul ha hd2
  obtain ⟨_,hsize,hbound⟩ := size102 (Nat.pos_of_ne_zero hts.ne_zero) hB.pos hu hs rfl ht hm hdiv
  have hj := joint_size hn hM hsn ht
  have hroot : Nat.sqrt (M/H)=t := by rw [hm,Nat.mul_div_cancel_left _ hH.pos,sq,Nat.sqrt_eq]
  have hu' : Nat.sqrt (sigma 1 M / (2*B))=u := by
    rw [ht,show 2*n=u^2*(2*B) by unfold n;ring,Nat.mul_div_cancel _ (mul_pos (by decide) hB.pos),sq,Nat.sqrt_eq]
  unfold M C B at hroot hu'
  by_cases h3 : 3 ∣ u
  · have hn3 : 3 ∣ n := dvd_mul_of_dvd_left (dvd_pow h3 two_ne_zero) _
    obtain ⟨_,hM3,hres,_⟩ := super_three hn hM hn3 hsn ht
    have test := h₁ H hH hsize hcore a d ha1 ha hd2 hr
    dsimp only at test
    rw [← hv,hroot,hu'] at test
    exact test hm hh hts hd hcop hbound hj hvo h3v h5 (seven102 huo h3 hs hineq) h3 hM3 hres huo hc hs ht
  · have hn3 : ¬3 ∣ n := by
      rw [show n=(u*v)^2 by unfold n B;ring]
      exact fun e => (Nat.prime_three.dvd_mul.mp (Nat.prime_three.dvd_of_dvd_pow e)).elim h3 h3v
    have hout : ¬3 ∣ sigma 1 (H*t^2) := by
      rw [←hm,ht];exact fun e => (Nat.prime_three.dvd_mul.mp e).elim (by decide) hn3
    obtain ⟨hd',ht'⟩ := reverse102 (C:=C) hh hts ha hd hr (by rw [←hv])
      (by rw [←hv];exact hm) (hm ▸ hM.pos) hout
    have test := h₂ H hH hsize hcore a d ha1 ha hd2 hd' hr
    dsimp only at test
    rw [← hv,hroot,hu'] at test
    exact test hm hh hts hd hcop ht' hbound hj hvo h3v h5 h3 huo hc hs ht

end OMA.R_oeis_a348033_R1_H2_R1_H2_R1

