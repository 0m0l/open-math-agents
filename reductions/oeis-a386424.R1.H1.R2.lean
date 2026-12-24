import OMAReductions.R_oeis_a386424_R1

/-!
# A386424, finite search at fixed support for odd squares

Credit: @para1lel. Parent by @Value-DD (#129237), following @JeremyDevs.
The squarefree quotient also occurs in @William7743's receipt 77330
(note 2264036). The threshold argument adapts our #271453 and #271943.

Write σ(w²)=K w². A reciprocal approximation with integer separation
bounds σ(w²) in terms of the support alone, since K ≤ ω(w)+1. Remove
the largest prime power r^e and put W=t²=w²/r^e, A=σ(W). Then K is
⌊A/W⌋+1, and division of KW by KW−A recovers r and h=A/r^e.

A prime p with σ(p^c)=r^j for its full block p^c in W has p^(c−1)
dividing (e+1)h by lifting at p. This eliminates h=1. For prime h,
only one block can escape this constraint. Both remaining exclusions
are tests on t alone, with a finite range for every fixed support.
-/

namespace OMA.R_oeis_a386424_R1_H1_R2
open Finset ArithmeticFunction

/- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
set_option maxHeartbeats 550000 in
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

set_option maxHeartbeats 550000 in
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
set_option maxHeartbeats 550000 in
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

set_option maxHeartbeats 550000 in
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

set_option maxHeartbeats 550000 in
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

set_option maxHeartbeats 550000 in
private lemma integral_force {a b x y k U K : ℕ} (ha : 0 < a) (ho : Odd a) (he : b=K*a)
    (hK : 0<K) (hy : 0 < y) (hd : y ∣ a*b) (hden : (K*k+1)*y ≤ U)
    (hgap : |(x:ℚ)/y - (a:ℚ)/b| ≤ (k:ℚ)/U)
    (hord : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b)) : b ≤ U := by
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hden
  have hex : (a:ℚ)/b = 1/K := by rw [he];push_cast;field_simp
  rw [hex] at hgap
  have hs : |(K:ℚ)*x-y| < 1 := by
    rw [show (K:ℚ)*x-y=((x:ℚ)/y-1/K)*(K*y) by field_simp,abs_mul,
      abs_of_pos (by positivity : (0:ℚ)<K*y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(K*y)<U by nlinarith only [hden,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : K*x < y+1 := by exact_mod_cast (show (K:ℚ)*x<y+1 by linarith)
  have h₂ : y < K*x+1 := by exact_mod_cast (show (y:ℚ)<K*x+1 by linarith)
  have hxy : y=K*x := by omega
  have hx : Odd x := by
    rw [he,hxy,mul_left_comm a] at hd
    exact (ho.mul ho).of_dvd_nat ((Nat.mul_dvd_mul_iff_left hK).mp hd)
  have hyb := (hord hx).2 (by rw [he,hxy];ring)
  exact hyb ▸ (Nat.le_mul_of_pos_left y (by omega : 0 < K*k+1)).trans hden

set_option maxHeartbeats 550000 in
private lemma integral_bound {m K : ℕ} (hm : Odd m) (hK : 0 < K) (he : sigma 1 m=K*m) :
    sigma 1 m ≤ (K*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (K*m.primeFactors.card+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  obtain ⟨x,y,hy,_,hdy,hwy,hg,hord⟩ := super_product hm.pos hm
    (lt_of_lt_of_le (by positivity) hU)
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  apply le_trans _ hmax
  refine integral_force hm.pos hm he hK hy hdy ?_ hg hord
  apply le_trans _ hprod
  exact Nat.mul_le_mul_left _ (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))

set_option maxHeartbeats 550000 in
private lemma take_last {x : ℕ} (hx : 1 < x) (ho : Odd x) :
    ∃ t r b : ℕ, 0 < t ∧ Odd t ∧ r.Prime ∧ Odd r ∧ 2 ≤ b ∧ Even b ∧
      (t^2).Coprime (r^b) ∧ x^2=t^2*r^b ∧ (∀ p : ℕ, p.Prime → p ∣ t^2 → p+2 ≤ r) := by
  have hs := Nat.nonempty_primeFactors.mpr hx
  let r := x.primeFactors.max' hs
  have hr : r ∈ x.primeFactors := Finset.max'_mem _ hs
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hrOdd := ho.of_dvd_nat hd
  let t := ordCompl[r] x
  let j := x.factorization r
  have ht : 0 < t := Nat.ordCompl_pos r (by omega)
  have hxt : t ∣ x := Nat.ordCompl_dvd x r
  have hco : t.Coprime r := (Nat.coprime_ordCompl hp hx.ne_zero).symm
  have hj : 0 < j := by
    by_contra! h
    have he : r^j*t=x := Nat.ordProj_mul_ordCompl_eq_self x r
    rw [show j=0 by omega,pow_zero,one_mul] at he
    exact hp.coprime_iff_not_dvd.mp hco.symm (he.symm ▸ hd)
  refine ⟨t,r,j*2,ht,ho.of_dvd_nat hxt,hp,hrOdd,by omega,by rw [Nat.even_iff];omega,
    (hco.pow_left _).pow_right _,?_,?_⟩
  · have he : r^j*t=x := Nat.ordProj_mul_ordCompl_eq_self x r
    rw [pow_mul,← mul_pow,mul_comm t,he]
  · intro p hpp hpt
    have hpt' := hpp.dvd_of_dvd_pow hpt
    have hpx := hpt'.trans hxt
    have hle : p ≤ r := le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hpp,hpx,by omega⟩)
    have hne : p ≠ r := by rintro rfl;exact hp.coprime_iff_not_dvd.mp hco.symm hpt'
    have hop := ho.of_dvd_nat hpx
    exact (show ∀ a b : ℕ, Odd a → Odd b → a ≤ b → a ≠ b → a+2 ≤ b from by
      intro a b oa ob hab hne; rw [Nat.odd_iff] at oa ob;omega) _ _ hop hrOdd hle hne


set_option maxHeartbeats 550000 in
private lemma multiplier_max {m K r : ℕ} (hm : 0 < m) (hr : r ∈ m.primeFactors)
    (hmax : ∀ p ∈ m.primeFactors, p ≤ r) (he : sigma 1 m = K * m) :
    K ≤ m.primeFactors.card + 1 ∧ m.primeFactors.card + 1 ≤ r := by
  have hcard (s : Finset ℕ) (hs : s ⊆ m.primeFactors) (p : ℕ) (hp : p ∈ s)
      (hle : ∀ q ∈ s, q ≤ p) : s.card + 1 ≤ p := by
    have hp2 := (Nat.prime_of_mem_primeFactors (hs hp)).two_le
    have hsub : s ⊆ Icc 2 p := fun q hq =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (hs hq)).two_le, hle q hq⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    omega
  refine ⟨?_, hcard _ (Subset.refl _) r hr hmax⟩
  have bound (s : Finset ℕ) (hs : s ⊆ m.primeFactors) :
      (∏ p ∈ s, ∑ i ∈ range (m.factorization p + 1), p ^ i) ≤
        (s.card + 1) * ∏ p ∈ s, p ^ m.factorization p := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert p s hlt ih =>
      have hp : p ∉ s := fun h => (hlt p h).false
      have hc := hcard _ hs p (mem_insert_self _ _) (by
        intro q hq
        rcases mem_insert.mp hq with rfl | h
        · exact le_rfl
        · exact (hlt q h).le)
      rw [card_insert_of_notMem hp] at hc
      have hg : (∑ i ∈ range (m.factorization p), p ^ i) * (s.card + 1) ≤
          p ^ m.factorization p := by
        refine (Nat.mul_le_mul_left _ (show s.card + 1 ≤ p - 1 by omega)).trans ?_
        rw [geom_sum_mul_of_one_le (show 1 ≤ p by omega)]
        exact Nat.sub_le _ _
      rw [prod_insert hp, prod_insert hp, card_insert_of_notMem hp]
      refine (Nat.mul_le_mul_left _ (ih ((subset_insert _ _).trans hs))).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      apply Nat.mul_le_mul_right
      rw [sum_range_succ, add_mul, add_one_mul, add_comm ((s.card + 1) * _),
        mul_comm (s.card + 1)]
      exact Nat.add_le_add_right hg _
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [← he, sigma_one_apply, Nat.sum_divisors hm.ne']
  simpa only [← Nat.prod_primeFactors_pow_factorization hm.ne'] using
    bound m.primeFactors (Subset.refl _)

set_option maxHeartbeats 550000 in
private lemma final_support {w t r e K : ℕ} (hw : 1 < w) (ht : 0<t) (hr : r.Prime)
    (he : 2 ≤ e) (hw' : w^2=t^2*r^e) (hlt : ∀ p : ℕ, p.Prime → p ∣ t^2 → p+2 ≤ r)
    (hs : sigma 1 (w^2) = K*w^2) :
    (w^2).primeFactors.card=t.primeFactors.card+1 ∧ K ≤ t.primeFactors.card+2 ∧ K ≤ r := by
  have hne : e≠0 := by omega
  have hS : (w^2).primeFactors = insert r t.primeFactors := by
    rw [hw',Nat.primeFactors_mul (pow_ne_zero _ ht.ne') (pow_ne_zero _ hr.ne_zero),
      Nat.primeFactors_prime_pow hne hr,Nat.primeFactors_pow _ two_ne_zero,union_comm,singleton_union]
  have hp (p) (h : p ∈ t.primeFactors) : p+2 ≤ r :=
    hlt p (Nat.prime_of_mem_primeFactors h) (dvd_pow (Nat.dvd_of_mem_primeFactors h) two_ne_zero)
  have hn : r ∉ t.primeFactors := fun h => by have := hp r h;omega
  have hc : (w^2).primeFactors.card=t.primeFactors.card+1 := by rw [hS,card_insert_of_notMem hn]
  obtain ⟨hk,hr'⟩ := multiplier_max (show 0 < w^2 by positivity) (show r ∈ (w^2).primeFactors by simp [hS])
    (by intro p h;rw [hS,mem_insert] at h;rcases h with rfl|h;exact le_rfl;have := hp p h;omega) hs
  exact ⟨hc,by omega,hk.trans hr'⟩

-- Quotient idea from @William7743 (LTS receipt 77330), building on @Value-DD's R1 (#129237).
set_option maxHeartbeats 550000 in
private lemma pp_extract {w : ℕ} (hw : 1 < w) (ho : Odd w)
    (he : OMA.S_oeis_a386424.pp (sigma 1 (w ^ 2)) = OMA.S_oeis_a386424.pp (w ^ 2)) :
    ∃ K : ℕ, 3 ≤ K ∧ Odd K ∧ Squarefree K ∧ K.Coprime w ∧ sigma 1 (w ^ 2) = K * w ^ 2 := by
  have hw2 : 1 < w ^ 2 := one_lt_pow₀ hw two_ne_zero
  have hw0 : w ^ 2 ≠ 0 := (zero_lt_one.trans hw2).ne'
  have hpp : OMA.S_oeis_a386424.pp (w ^ 2) = w ^ 2 := by
    unfold OMA.S_oeis_a386424.pp
    rw [filter_eq_self.mpr _, ← Nat.prod_primeFactors_pow_factorization hw0]
    intro p hp
    rw [Nat.primeFactors_pow w two_ne_zero] at hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact (hp.pow_dvd_iff_le_factorization hw0).mp (pow_dvd_pow_of_dvd hd 2)
  let n := sigma 1 (w ^ 2)
  have hlt : w ^ 2 < n := by
    unfold n
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have h := single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hw2)
    omega
  have hn : n ≠ 0 := (zero_lt_one.trans (hw2.trans hlt)).ne'
  have hodd : Odd n := by
    unfold n
    rw [sigma_one_apply, Nat.odd_iff, sum_nat_mod]
    have hd : ∀ d ∈ (w ^ 2).divisors, d % 2 = 1 := fun _ h =>
      Nat.odd_iff.mp (ho.pow.of_dvd_nat (Nat.mem_divisors.mp h).1)
    rw [sum_congr rfl hd, sum_const, smul_eq_mul, mul_one, Nat.card_divisors hw0, prod_nat_mod]
    have hf : ∀ p ∈ (w ^ 2).primeFactors, ((w ^ 2).factorization p + 1) % 2 = 1 := by
      intro p _
      simp [Nat.factorization_pow, Nat.add_mod]
    rw [prod_congr rfl hf, prod_const_one]
    norm_num
  let S := n.primeFactors.filter (fun p => ¬ 2 ≤ n.factorization p)
  let K := ∏ p ∈ S, p
  have hp : ∀ p ∈ S, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hmul : n = K * w ^ 2 := by
    have hK : K = ∏ p ∈ S, p ^ n.factorization p := by
      refine prod_congr rfl fun p h => ?_
      obtain ⟨hmem, hlow⟩ := mem_filter.mp h
      have hpos := (hp p h).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hmem)
      rw [show n.factorization p = 1 by omega, pow_one]
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn
      _ = K * OMA.S_oeis_a386424.pp n := by
        rw [hK]
        exact (prod_filter_not_mul_prod_filter n.primeFactors (fun p => 2 ≤ n.factorization p)
          (fun p => p ^ n.factorization p)).symm
      _ = K * w ^ 2 := congrArg (K * ·) (he.trans hpp)
  have hko : Odd K := hodd.of_dvd_nat ⟨_, hmul⟩
  refine ⟨K, ?_, hko, ?_, ?_, hmul⟩
  · have hk : 1 < K := by
      by_contra! hk
      have h := Nat.mul_le_mul_right (w ^ 2) hk
      rw [one_mul, ← hmul] at h
      exact hlt.not_ge h
    rw [Nat.odd_iff] at hko
    omega
  · refine squarefree_prod_of_pairwise_isCoprime (fun p h q k hne => ?_)
      (fun p h => (hp p h).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p h) (hp q k)).mpr hne)
  · refine Nat.coprime_prod_left_iff.mpr fun p h => (hp p h).coprime_iff_not_dvd.mpr ?_
    intro hd
    apply (mem_filter.mp h).2
    apply ((hp p h).pow_dvd_iff_le_factorization hn).mp
    rw [hmul]
    exact (pow_dvd_pow_of_dvd hd 2).mul_left K

-- Quotient idea from @William7743 (LTS receipt 77330), building on @Value-DD #129237.
set_option maxHeartbeats 550000 in
private lemma exact_block {A W K r e : ℕ} (hA : 0 < A) (hw : 0 < W) (hk : 3 ≤ K)
    (hr : r.Prime) (hkr : K ≤ r) (he : 2 ≤ e) (heq : A * sigma 1 (r ^ e) = K * W * r ^ e) :
    let D := K * W - A
    0 < D ∧ K = A / W + 1 ∧ r = K * W / D ∧ 0 < K * W % D ∧
      r ^ e = A / (K * W % D) ∧ K * W % D ∣ A := by
  intro D
  let S := ∑ i ∈ range e, r ^ i
  have hS : 1 < S := by
    calc
      1 < ∑ i ∈ range 2, r ^ i := by simpa [sum_range_succ] using hr.pos
      _ ≤ S := sum_le_sum_of_subset (range_mono he)
  have hgeom : S * r + 1 = S + r ^ e := by
    calc
      _ = ∑ i ∈ range (e + 1), r ^ i := by
        rw [sum_range_succ']
        simp only [S, sum_mul, pow_succ, pow_zero]
      _ = _ := sum_range_succ _ _
  rw [sigma_one_apply_prime_pow hr, sum_range_succ, mul_add] at heq
  have hDS : A * S = D * r ^ e := by
    unfold D
    rw [Nat.sub_mul, ← heq, Nat.add_sub_cancel]
  have hD : 0 < D := by
    have hp : 0 < D * r ^ e := hDS ▸ Nat.mul_pos hA (by omega : 0 < S)
    exact Nat.pos_of_mul_pos_right hp
  have hkey : D * r * r ^ e + A = K * W * r ^ e := by
    calc
      _ = A * (S * r + 1) := by rw [mul_right_comm D, ← hDS, mul_add, mul_one, mul_assoc]
      _ = _ := by rw [hgeom, mul_add]; exact heq
  have hDr : D * r < K * W := Nat.lt_of_mul_lt_mul_right (by
    exact (Nat.lt_add_of_pos_right hA).trans_eq hkey)
  have hDW : D < W := by
    apply Nat.lt_of_mul_lt_mul_right (a := K)
    rw [mul_comm W]
    exact (Nat.mul_le_mul_left D hkr).trans_lt hDr
  have hK : A / W = K - 1 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hw, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ K)]
      omega
    · rw [Nat.le_div_iff_mul_le hw, Nat.sub_mul, one_mul]
      omega
  let R := K * W - D * r
  have hR : 0 < R := Nat.sub_pos_of_lt hDr
  have hRA : R * r ^ e = A := by
    unfold R
    rw [Nat.sub_mul, ← hkey, Nat.add_sub_cancel_left]
  have hRS : R * S = D := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hr.pos e)
    rw [mul_right_comm R, hRA, hDS]
  have hRD : R < D := (show R < R * S from by
    simpa using Nat.mul_lt_mul_of_pos_left hS hR).trans_eq hRS
  have hq : K * W / D = r := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; exact hDr.le
    · rw [add_mul, one_mul, mul_comm r]
      omega
  have hm := Nat.mod_add_div (K * W) D
  rw [hq] at hm
  have hmod : K * W % D = R := by omega
  rw [hmod]
  exact ⟨hD, by omega, hq.symm, hR, (Nat.div_eq_of_eq_mul_right hR hRA.symm).symm, ⟨_, hRA.symm⟩⟩

set_option maxHeartbeats 550000 in
private lemma reverse_lte {p r c e j h : ℕ} (hp : p.Prime) (ho : Odd p) (hc : 0 < c)
    (hr : r.Prime) (hh : 0 < h) (hpow : sigma 1 (p ^ c) = r ^ j)
    (hd : p ^ c ∣ sigma 1 (r ^ e) * h) : p ^ (c - 1) ∣ (e + 1) * h := by
  let : Fact p.Prime := ⟨hp⟩
  let S := ∑ i ∈ range c, p ^ i
  have hS : ¬ p ∣ S := by
    unfold S
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    rw [geom_sum_succ]
    simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt]
  have hS0 : S ≠ 0 := fun hz => hS (by rw [hz]; exact dvd_zero p)
  rw [sigma_one_apply_prime_pow hp, geom_sum_succ] at hpow
  have hsub : r ^ j - 1 = p * S := by rw [← hpow, Nat.add_sub_cancel]
  have hgt : 1 < r ^ j := by
    have := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hS0)
    omega
  have hnd : ¬ p ∣ r ^ j := by
    rw [← hpow]
    simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt]
  have hdiv : p ∣ r ^ j - 1 := by rw [hsub]; exact dvd_mul_right _ _
  have hval := padicValNat.pow_sub_pow ho hgt hdiv hnd (Nat.succ_ne_zero e)
  rw [one_pow, ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp,
    ← Nat.factorization_def _ hp, hsub, Nat.factorization_mul hp.ne_zero hS0,
    Finsupp.add_apply, hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hS, add_zero] at hval
  have hd' : p ^ c ∣ ((r ^ j) ^ (e + 1) - 1) * h := by
    rw [sigma_one_apply_prime_pow hr] at hd
    have hd₁ := Nat.dvd_mul_right_of_dvd hd (r - 1)
    rw [mul_right_comm, geom_sum_mul_of_one_le hr.one_lt.le] at hd₁
    rw [← pow_mul, mul_comm j, pow_mul,
      ← geom_sum_mul_of_one_le (Nat.one_le_pow _ _ hr.pos), mul_assoc]
    exact hd₁.mul_left _
  have hn := Nat.sub_pos_of_lt (one_lt_pow₀ hgt (Nat.succ_ne_zero e))
  rw [hp.pow_dvd_iff_le_factorization (Nat.mul_pos hn hh).ne',
    Nat.factorization_mul hn.ne' hh.ne', Finsupp.add_apply, hval] at hd'
  rw [hp.pow_dvd_iff_le_factorization (Nat.mul_pos (Nat.succ_pos e) hh).ne',
    Nat.factorization_mul (Nat.succ_ne_zero e) hh.ne', Finsupp.add_apply]
  omega

set_option maxHeartbeats 550000 in
private lemma no_pure {K t r e : ℕ} (ht : 0 < t) (hr : r.Prime) (hkr : K ≤ r)
    (hk : 3 ≤ K) (he : 2 ≤ e) (ho : Even e) (hdiv : t ∣ e + 1)
    (hA : sigma 1 (t ^ 2) = r ^ e) (hB : sigma 1 (r ^ e) = K * t ^ 2) : False := by
  have ht' := Nat.le_of_dvd (Nat.succ_pos e) hdiv
  have hr3 : 3 ≤ r := hk.trans hkr
  by_cases he2 : e = 2
  · subst e
    interval_cases t
    · simp at hA
      nlinarith
    · norm_num at hdiv
    · have hs : sigma 1 (3 ^ 2) = 13 := by rw [sigma_one_apply]; decide
      rw [hs] at hA
      rcases le_or_gt r 3 with h | h <;> nlinarith
  have he4 : 4 ≤ e := by obtain ⟨k, hk'⟩ := ho; omega
  have hpow (n : ℕ) (hn : 4 ≤ n) : (n + 1) ^ 2 < 3 ^ (n - 1) := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ 3]
      nlinarith only [hn, ih]
  apply (hpow e he4).not_ge
  calc
    3 ^ (e - 1) ≤ r ^ (e - 1) := Nat.pow_le_pow_left hr3 _
    _ ≤ t ^ 2 := by
      apply Nat.le_of_mul_le_mul_right _ hr.pos
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e), mul_comm (t ^ 2)]
      refine le_trans (b := sigma 1 (r ^ e)) ?_ ?_
      · rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        exact Nat.le_add_left _ _
      · rw [hB]
        exact Nat.mul_le_mul_right _ hkr
    _ ≤ (e + 1) ^ 2 := Nat.pow_le_pow_left ht' _

set_option maxHeartbeats 550000 in
private lemma pure_divisor {u r e h : ℕ} (hu : 0<u) (ho : Odd u) (hr : r.Prime)
    (hh : 0<h) (hA : sigma 1 (u^2) ∣ r^e) (hB : u^2 ∣ sigma 1 (r^e)*h) :
    u ∣ (e+1)*h := by
  have hf := (isMultiplicative_sigma.multiplicative_factorization (sigma 1)
    (pow_ne_zero 2 hu.ne'))
  rw [Finsupp.prod,Nat.support_factorization,Nat.primeFactors_pow _ two_ne_zero] at hf
  rw [hf] at hA
  apply (Nat.factorization_le_iff_dvd hu.ne' (by positivity : (e+1)*h ≠ 0)).mp
  intro p
  by_cases hp : p ∈ u.primeFactors
  · have hpr := Nat.prime_of_mem_primeFactors hp
    have hc : p ∈ u.factorization.support := by rw [Nat.support_factorization]; exact hp
    have hc' : 0 < u.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc)
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hr).mp ((dvd_prod_of_mem _ hp).trans hA)
    rw [Nat.factorization_pow, Finsupp.smul_apply,smul_eq_mul] at hj
    have hd : p^(2*u.factorization p) ∣ u^2 := by
      rw [mul_comm 2,pow_mul]
      exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd u p) 2
    have he := reverse_lte hpr (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
      (by omega) hr hh hj (hd.trans hB)
    exact (hpr.pow_dvd_iff_le_factorization (by positivity : (e+1)*h ≠ 0)).mp
      ((pow_dvd_pow p (by omega : u.factorization p ≤ 2*u.factorization p-1)).trans he)
  · rw [← Nat.support_factorization] at hp
    rw [Finsupp.notMem_support_iff.mp hp]
    exact Nat.zero_le _

/- A prime remainder may occur at only one of the smaller primes. -/
set_option maxHeartbeats 550000 in
private lemma one_exception {t r e h : ℕ} (ht : 0<t) (hh : h.Prime)
    (he : sigma 1 (t^2)=h*r^e) :
    ∃ p ∈ t.primeFactors, h ∣ sigma 1 (p^(2*t.factorization p)) ∧
      sigma 1 ((ordCompl[p] t)^2) ∣ r^e := by
  have hf := (isMultiplicative_sigma.multiplicative_factorization (sigma 1)
    (pow_ne_zero 2 ht.ne'))
  rw [Finsupp.prod,Nat.support_factorization,Nat.primeFactors_pow _ two_ne_zero] at hf
  have hd := dvd_mul_right h (r^e)
  rw [← he] at hd
  rw [hf] at hd
  have hn := mt hh.coprime_iff_not_dvd.mp (not_not.mpr hd)
  rw [Nat.coprime_prod_right_iff] at hn
  push Not at hn
  obtain ⟨p,hp,hpn⟩ := hn
  have hpd := not_not.mp (mt hh.coprime_iff_not_dvd.mpr hpn)
  rw [Nat.factorization_pow, Finsupp.smul_apply,smul_eq_mul] at hpd
  refine ⟨p,hp,hpd,?_⟩
  have hv := Nat.ordProj_mul_ordCompl_eq_self t p
  have hrw : t^2=p^(2*t.factorization p)*(ordCompl[p] t)^2 := by
    rw [mul_comm 2,pow_mul,← mul_pow]
    exact congrArg (fun z : ℕ => z^2) hv.symm
  rw [hrw,isMultiplicative_sigma.map_mul_of_coprime
    (((Nat.coprime_ordCompl (Nat.prime_of_mem_primeFactors hp) ht.ne').pow_left _).pow_right _)] at he
  apply (Nat.mul_dvd_mul_iff_left hh.pos).mp
  rw [← he]
  exact Nat.mul_dvd_mul hpd (dvd_refl _)

set_option maxHeartbeats 550000 in
private lemma cuts {t r e h K : ℕ} (ht : 0<t) (ho : Odd t) (hr : r.Prime)
    (hk : 3 ≤ K) (hkr : K ≤ r) (he : 2 ≤ e) (hev : Even e) (hh : 0<h)
    (ha : sigma 1 (t^2)=h*r^e) (hb : sigma 1 (r^e)*h = K*t^2) :
    1<h ∧ (h.Prime → ∃ p ∈ t.primeFactors, h ∣ sigma 1 (p^(2*t.factorization p)) ∧
      sigma 1 ((ordCompl[p] t)^2) ∣ r^e ∧ ordCompl[p] t ∣ (e+1)*h) := by
  have hd : t^2 ∣ sigma 1 (r^e)*h := by rw [hb]; exact dvd_mul_left _ _
  constructor
  · by_contra! hle
    obtain rfl : h=1 := by omega
    rw [one_mul] at ha
    rw [mul_one] at hb
    have hv := pure_divisor ht ho hr hh (dvd_of_eq ha) hd
    rw [mul_one] at hv
    exact no_pure ht hr hkr hk he hev hv ha hb
  intro hp
  obtain ⟨p,hp',hpd,hs⟩ := one_exception ht hp ha
  have hv := Nat.ordCompl_dvd t p
  exact ⟨p,hp',hpd,hs,pure_divisor (Nat.ordCompl_pos p ht.ne') (ho.of_dvd_nat hv) hr hh hs
    ((pow_dvd_pow_of_dvd hv 2).trans hd)⟩

/- Prime remainder. The cofactor after deleting the exceptional block divides (e+1)h. -/
def H1 : Prop :=
  ∀ t : ℕ, 0<t → Odd t →
    let k := t.primeFactors.card+1
    let A := sigma 1 (t^2)
    ∀ K r h e : ℕ, K=A/t^2+1 → 3≤K → K≤k+1 → Odd K → Squarefree K → K.Coprime t →
    let D := K*t^2-A
    0<D → r=K*t^2/D → r.Prime → (∀ p : ℕ, p.Prime → p ∣ t^2 → p+2 ≤ r) →
    h=K*t^2%D → h.Prime → h ∣ A → e=Nat.log r (A/h) → 2≤e → Even e → r^e=A/h →
    K*(t^2*r^e) ≤ (K*k+1)^(2^(k*2)) →
    ∀ p ∈ t.primeFactors, h ∣ sigma 1 (p^(2*t.factorization p)) →
    sigma 1 ((ordCompl[p] t)^2) ∣ r^e → ordCompl[p] t ∣ (e+1)*h →
    sigma 1 (r^e)*h ≠ K*t^2

/- Composite remainder. Division and a logarithm again leave only t free. -/
def H2 : Prop :=
  ∀ t : ℕ, 0<t → Odd t →
    let k := t.primeFactors.card+1
    let A := sigma 1 (t^2)
    ∀ K r h e : ℕ, K=A/t^2+1 → 3≤K → K≤k+1 → Odd K → Squarefree K → K.Coprime t →
    let D := K*t^2-A
    0<D → r=K*t^2/D → r.Prime → (∀ p : ℕ, p.Prime → p ∣ t^2 → p+2 ≤ r) →
    h=K*t^2%D → 1<h → ¬h.Prime → h ∣ A → e=Nat.log r (A/h) → 2≤e → Even e → r^e=A/h →
    K*(t^2*r^e) ≤ (K*k+1)^(2^(k*2)) →
    (∀ u : ℕ, u ∣ t → sigma 1 (u^2) ∣ r^e → u ∣ (e+1)*h) →
    sigma 1 (r^e)*h ≠ K*t^2

set_option maxHeartbeats 1050000 in
theorem main : H1 → H2 → OMA.R_oeis_a386424_R1.H1 := by
  intro h1 h2 w ho hw _ he
  rw [← sigma_one_apply] at he
  obtain ⟨K,hk,hko,hks,hcw,hs⟩ := pp_extract hw ho he
  obtain ⟨t,r,e,ht,hot,hr,_,he2,hev,hc,hw',hlt⟩ := take_last hw ho
  obtain ⟨hcard,hk',hkr⟩ := final_support hw ht hr he2 hw' hlt hs
  have hbound := integral_bound ho.pow (by omega : 0<K) hs
  rw [hcard,hs,hw'] at hbound
  have hct : K.Coprime t := by
    apply Nat.Coprime.of_dvd_right _ (hcw.pow_right 2)
    rw [hw']
    exact (dvd_pow_self t two_ne_zero).trans (dvd_mul_right _ _)
  rw [hw',isMultiplicative_sigma.map_mul_of_coprime hc,← mul_assoc] at hs
  have ha : 0 < sigma 1 (t^2) := by
    rw [sigma_one_apply]
    exact lt_of_lt_of_le Nat.one_pos (single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr (by positivity)))
  obtain ⟨hD,hK,hr',hh,hrp,hd⟩ := exact_block ha (show 0<t^2 by positivity) hk hr hkr he2 hs
  let h := K*t^2%(K*t^2-sigma 1 (t^2))
  have hA : sigma 1 (t^2)=h*r^e := by rw [hrp];exact (Nat.mul_div_cancel' hd).symm
  have hB : sigma 1 (r^e)*h=K*t^2 := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hr.pos e)
    rw [mul_assoc,← hA,mul_comm,hs]
  have hlog : e=Nat.log r (sigma 1 (t^2)/h) := by rw [← hrp, Nat.log_pow hr.one_lt]
  obtain ⟨hh',hex⟩ := cuts ht hot hr hk hkr he2 hev hh hA hB
  by_cases hp : h.Prime
  · obtain ⟨p,hp',hpd,hsg,hord⟩ := hex hp
    exact h1 t ht hot K r h e hK hk hk' hko hks hct hD hr' hr hlt rfl hp hd hlog he2 hev hrp
      hbound p hp' hpd hsg hord hB
  refine h2 t ht hot K r h e hK hk hk' hko hks hct hD hr' hr hlt rfl hh' hp hd hlog he2 hev hrp
    hbound ?_ hB
  intro u hu hsg
  apply pure_divisor (Nat.pos_of_dvd_of_pos hu ht) (hot.of_dvd_nat hu) hr hh hsg
  rw [hB]
  exact (pow_dvd_pow_of_dvd hu 2).trans (dvd_mul_left _ _)

end OMA.R_oeis_a386424_R1_H1_R2

