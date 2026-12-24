import OMAStatements.S_oeis_a386428
import Mathlib

-- Reduction oeis-a386428.R1
-- Credit: @para1lel
-- Statement by @gawydion, OEIS A386428 (Antti Karttunen). Background:
-- Dris and Tejada, https://doi.org/10.7546/nntdm.2018.24.3.62-67.
-- The threshold and terminal division arguments adapt our #276023.
-- The squarefree reconstruction adapts our #276259. The odd-length
-- Pell descent from our #272333 follows @laurilehtinen (A208242,
-- LTS receipt 12875, wiki 611578). The exponent trace adapts #280389.
--
-- At fixed support size k only a bounded initial prime and k-1 bounded
-- exponents are needed. Every subsequent prime is forced by a reduced
-- numerator, and the final prime power by Euclidean division. The two
-- exclusions below also check a reconstruction in the other direction,
-- deleting every square block except the 3-part in one step.
namespace OMA.R_oeis_a386428_R1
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

-- Quotient idea from @William7743 (LTS receipt 77330), building on @Value-DD #129237.
set_option maxHeartbeats 550000 in
private lemma exact_block {A W K r e : ℕ} (hA : 0 < A) (hw : 0 < W) (hk : 2 ≤ K)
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
private lemma sigpos105 {w : ℕ} (hw : 0<w) : 0<sigma 1 w := by
  rw [sigma_one_apply]
  exact lt_of_lt_of_le Nat.one_pos (single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
    (Nat.one_mem_divisors.mpr hw.ne'))

-- Both the last block of a trace and the Euler block can be decoded this way.
set_option maxHeartbeats 550000 in
private lemma last105 {u r e : ℕ} (hu : 0<u) (hr : r.Prime) (he : 2≤e) (hc : u.Coprime r)
    (hs : sigma 1 (u*r^e)=2*(u*r^e)) :
    let A := sigma 1 u
    let D := 2*u-A
    0<D ∧ r=2*u/D ∧ 0<2*u%D ∧ e=Nat.log r (A/(2*u%D)) ∧ (2*u%D)*r^e=A := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right e),← mul_assoc] at hs
  obtain ⟨hd,_,hq,hm,hpow,hdv⟩ := exact_block (sigpos105 hu) hu le_rfl hr hr.two_le he hs
  refine ⟨hd,hq,hm,?_,?_⟩
  · rw [← hpow,Nat.log_pow hr.one_lt]
  · conv_lhs => rw [hpow,Nat.mul_div_cancel' hdv]

set_option maxHeartbeats 550000 in
private lemma powers105 {p a r : ℕ} (ha : 5≤a) :
    ∀ q ∈ (p^a*r^2).primeFactors, 2 ≤ (p^a*r^2).factorization q := by
  intro q hq
  obtain ⟨hq,hd,hne⟩ := Nat.mem_primeFactors.mp hq
  apply (hq.pow_dvd_iff_le_factorization hne).mp
  rcases hq.dvd_mul.mp hd with hd|hd
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hd) 2).trans
      (pow_dvd_pow p (by omega))) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hd) 2) _

-- The first block is the full power of the smallest prime. Every exponent
-- in this branch is at least two. The cofactor is nontrivial because p and
-- a prime divisor of the nonspecial square are distinct.
set_option maxHeartbeats 550000 in
private lemma seed105 {n p a r : ℕ} (hn : n=p^a*r^2) (hp : p.Prime) (ha : 5≤a)
    (hr : 1<r) (hc : p.Coprime r) :
    ∃ b m : ℕ, 2 ≤ b ∧ 1 < m ∧ (n.minFac^b).Coprime m ∧ n=n.minFac^b*m ∧
      m.primeFactors.card+1=n.primeFactors.card ∧
      ∀ q ∈ m.primeFactors, 2 ≤ m.factorization q := by
  have hh : ∀ q ∈ n.primeFactors, 2 ≤ n.factorization q := hn.symm ▸ powers105 ha
  have hd : p ∣ n := hn.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega : a≠0)) _
  have hn0 : 0<n := by rw [hn];have := hp.pos;positivity
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (ne_of_gt ((hp.one_lt).trans_le (Nat.le_of_dvd hn0 hd)))
  let b := n.factorization q
  let m := ordCompl[q] n
  have he : q^b*m=n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hm : 0 < m := Nat.ordCompl_pos q hn0.ne'
  have hco : q.Coprime m := Nat.coprime_ordCompl hq hn0.ne'
  have hb := hh q (Nat.mem_primeFactors.mpr ⟨hq,Nat.minFac_dvd _,hn0.ne'⟩)
  have hnq : n.primeFactors=insert q m.primeFactors := by
    conv_lhs => rw [← he,Nat.primeFactors_mul (pow_ne_zero b hq.ne_zero) hm.ne',
      Nat.primeFactors_pow _ (show b≠0 from by unfold b;omega),hq.primeFactors]
    simp
  have hnot : q ∉ m.primeFactors := fun h => hq.coprime_iff_not_dvd.mp hco (Nat.dvd_of_mem_primeFactors h)
  refine ⟨b,m,hb,?_,hco.pow_left _,he.symm,by rw [hnq,card_insert_of_notMem hnot],?_⟩
  · by_contra! hle
    have hone : m=1 := by omega
    rw [hone,mul_one] at he
    have hd' := hd
    rw [← he] at hd'
    have hpq := ((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow hd')).resolve_left hp.ne_one
    have hdr : r ∣ n := hn.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self r two_ne_zero) _
    rw [← he,← hpq] at hdr
    exact (show r ≠ 1 by omega) ((hc.symm.pow_right b).eq_one_of_dvd hdr)
  · intro s hs
    have hi := hh s (hnq.symm ▸ mem_insert_of_mem hs)
    conv at hi => rhs;rw [← he,Nat.factorization_mul (pow_ne_zero b hq.ne_zero) hm.ne',
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (show ¬s ∣ q^b from
        (Nat.prime_of_mem_primeFactors hs).coprime_iff_not_dvd.mp
          ((hco.symm.of_dvd_left (Nat.dvd_of_mem_primeFactors hs)).pow_right b)),zero_add]
    exact hi

-- The reduced numerator step adapts least104 (following @aiandcivilization #239831
-- and @yuka30240 R1) and strip_divides (based on @para1lel #270161, #269578
-- and @dk8827 via LTS Wiki #19566). As in decode104, record only the exponents.
set_option maxHeartbeats 550000 in
private lemma trace105 {w m : ℕ} (hw : 1 < w) (hm : 1 < m) (hc : w.Coprime m)
    (he : sigma 1 w * sigma 1 m = 2*w*m)
    (hpow : ∀ p ∈ m.primeFactors, 2 ≤ m.factorization p) :
    ∃ L : List ℕ, L.length + 1 = m.primeFactors.card ∧ (∀ b ∈ L, 2 ≤ b ∧ 2^b ≤ w*m) ∧
      ∃ r e : ℕ, r.Prime ∧ 2 ≤ e ∧
        let u := L.foldl (fun x b => x * ((sigma 1 x / Nat.gcd (sigma 1 x) (2*x)).minFac)^b) w
        u.Coprime r ∧ w*m = u*r^e := by
  have hσ (t : ℕ) (ht : 1 < t) : t < sigma 1 t := by
    have ht0 : t ≠ 0 := by omega
    rw [sigma_one_apply, ← add_sum_erase _ _ (Nat.mem_divisors_self t ht0)]
    have hone : 1 ∈ t.divisors.erase t :=
      mem_erase.mpr ⟨ht.ne, Nat.one_mem_divisors.mpr ht0⟩
    exact Nat.lt_add_of_pos_right (single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hone)
  induction m using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    have hm0 : 0 < m := by omega
    have hw0 : 0 < 2*w := by omega
    have hlow := hσ w hw
    have hupp : sigma 1 w < 2*w := by
      apply Nat.lt_of_mul_lt_mul_right (a := m)
      rw [← he]
      exact Nat.mul_lt_mul_of_pos_left (hσ m hm) (by omega)
    let r := (sigma 1 w / Nat.gcd (sigma 1 w) (2*w)).minFac
    have hr : r.Prime := by
      apply Nat.minFac_prime
      intro hone
      have hg := Nat.mul_div_cancel' (Nat.gcd_dvd_left (sigma 1 w) (2*w))
      rw [hone, mul_one] at hg
      have hd : sigma 1 w ∣ 2*w := hg ▸ Nat.gcd_dvd_right _ _
      have := Nat.eq_of_dvd_of_lt_two_mul hw0.ne' hd (by omega)
      omega
    have hd : sigma 1 w / Nat.gcd (sigma 1 w) (2*w) ∣ m := by
      have hg := Nat.gcd_pos_of_pos_right (sigma 1 w) hw0
      apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
      refine ⟨sigma 1 m, Nat.eq_of_mul_eq_mul_left hg ?_⟩
      rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),
        ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), he]
    have hrm : r ∣ m := (Nat.minFac_dvd _).trans hd
    have hrmem := Nat.mem_primeFactors.mpr ⟨hr, hrm, hm0.ne'⟩
    let e := m.factorization r
    have he2 : 2 ≤ e := hpow r hrmem
    let n := m / r^e
    have hmn : r^e*n = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m r)
    have hfac : n.factorization = Finsupp.erase r m.factorization := Nat.factorization_ordCompl m r
    have hset : n.primeFactors = m.primeFactors.erase r := by
      rw [← Nat.support_factorization, hfac, Finsupp.support_erase, Nat.support_factorization]
    have hcard : n.primeFactors.card + 1 = m.primeFactors.card := by
      rw [hset, card_erase_add_one hrmem]
    have hwr : w.Coprime r := hc.of_dvd_right hrm
    by_cases hn : n = 1
    · rw [hn, Nat.primeFactors_one, card_empty] at hcard
      refine ⟨[], hcard, by simp, r, e, hr, he2, hwr, ?_⟩
      rw [← hmn, hn, mul_one]
      rfl
    have hn0 : n ≠ 0 := by
      intro h
      rw [h, mul_zero] at hmn
      omega
    have hlt : n < m := Nat.div_lt_self hm0 (Nat.one_lt_pow (by omega : e ≠ 0) hr.one_lt)
    have hpn : (r^e).Coprime n := (Nat.coprime_ordCompl hr hm0.ne').pow_left e
    have hwn : w.Coprime n := hc.of_dvd_right (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m r))
    have hw' : 1 < w*r^e := hw.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hr.pos e))
    have he' : sigma 1 (w*r^e) * sigma 1 n = 2*(w*r^e)*n := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (hwr.pow_right e), mul_assoc,
        ← isMultiplicative_sigma.map_mul_of_coprime hpn, hmn, he,
        ← mul_assoc 2 w, mul_assoc (2*w), hmn]
    have hpow' : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p := by
      intro p hp
      rw [hset, mem_erase] at hp
      rw [hfac, Finsupp.erase_ne hp.1]
      exact hpow p hp.2
    obtain ⟨L, hL, hb, q, a, hq, ha, htail⟩ :=
      ih n hlt hw' (lt_of_le_of_ne (Nat.pos_of_ne_zero hn0) (Ne.symm hn)) (hwn.mul_left hpn) he' hpow'
    refine ⟨e :: L, (congrArg (· + 1) hL).trans hcard, ?_, q, a, hq, ha, ?_⟩
    · have hle : 2^e ≤ w*m := (Nat.pow_le_pow_left hr.two_le _).trans
        ((Nat.le_of_dvd hm0 (show r^e ∣ m from Nat.ordProj_dvd m r)).trans
          (Nat.le_mul_of_pos_left _ (by omega)))
      rw [mul_assoc,hmn] at hb
      simpa using And.intro (And.intro he2 hle) hb
    · rw [show w*m = w*r^e*n by rw [mul_assoc, hmn]]
      exact htail

set_option maxHeartbeats 550000 in
private lemma word105 {n p a r : ℕ} (hn : n=p^a*r^2) (hp : p.Prime) (ha : 5≤a)
    (hr : 1<r) (hc : p.Coprime r) (ho : Odd n) (he : sigma 1 n=2*n) :
    let k := n.primeFactors.card
    let H := (2*k+1)^(2^(k*2))
    2*n≤H ∧ ∃ (b : ℕ) (L : List ℕ), 2≤b ∧ 2^b≤H ∧ L.length+2=k ∧
      (∀ j ∈ L, 2≤j ∧ 2^j≤H) ∧
      let u := L.foldl (fun x j => x*((sigma 1 x/Nat.gcd (sigma 1 x) (2*x)).minFac)^j) (n.minFac^b)
      let D := 2*u-sigma 1 u
      let q := 2*u/D
      let e := Nat.log q (sigma 1 u/(2*u%D))
      0<D ∧ 0<2*u%D ∧ q.Prime ∧ 2≤e ∧ u.Coprime q ∧ n=u*q^e := by
  intro k H
  have hH : 2*n≤H := he ▸ integral_bound ho (by decide : 0<2) he
  have hnH : n≤H := by omega
  obtain ⟨b,m,hb,hm,hcop,hmul,hcard,hpow⟩ := seed105 hn hp ha hr hc
  have hn1 : 1<n := hp.one_lt.trans_le (Nat.le_of_dvd ho.pos
    (hn.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega : a≠0)) _))
  have hmin := Nat.minFac_prime hn1.ne'
  have hw : 1<n.minFac^b := one_lt_pow₀ hmin.one_lt (by omega)
  have hprod := he
  rw [hmul,isMultiplicative_sigma.map_mul_of_coprime hcop,← mul_assoc] at hprod
  obtain ⟨L,hl,hL,q,e,hq,he2,hh⟩ := trace105 hw hm hcop hprod hpow
  let u := L.foldl (fun x j => x*((sigma 1 x/Nat.gcd (sigma 1 x) (2*x)).minFac)^j) (n.minFac^b)
  have huq : u.Coprime q := hh.1
  have hx : n=u*q^e := hmul.trans hh.2
  have hu : 0<u := Nat.pos_of_mul_pos_right (hx ▸ ho.pos : 0<u*q^e)
  have hbH : 2^b ≤ H := (Nat.pow_le_pow_left hmin.two_le b).trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < m)).trans (hmul ▸ hnH))
  rw [← hmul] at hL
  refine ⟨hH,b,L,hb,hbH,by unfold k;omega,fun j hj => ⟨(hL j hj).1,(hL j hj).2.trans hnH⟩,?_⟩
  obtain ⟨hd,hq',hrem,he',_⟩ := last105 hu hq he2 huq (by rwa [← hx])
  dsimp only
  change 0<2*u-sigma 1 u ∧ _
  rw [← hq',← he']
  exact ⟨hd,hrem,hq,he2,huq,hx⟩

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


set_option maxHeartbeats 550000 in
private lemma phi_product (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    sigma 1 ((∏ q ∈ S, q)^2) = ∏ q ∈ S, (q^2+q+1) := by
  rw [← Finset.prod_pow, isMultiplicative_sigma.map_prod]
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [sigma_one_apply_prime_pow (hs q hq)]
    simp [Finset.sum_range_succ]; ring
  · intro p hp q hq hpq
    exact (((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq).pow_left 2).pow_right 2

set_option maxHeartbeats 550000 in
private lemma inert_coprime (B S : Finset ℕ) (hb : ∀ q ∈ B, q.Prime ∧ q%3 = 2) :
    ((∏ q ∈ B, q)^2).Coprime (∏ q ∈ S, (q^2+q+1)) := by
  apply Nat.Coprime.pow_left
  refine Nat.coprime_prod_left_iff.mpr fun q hq => Nat.coprime_prod_right_iff.mpr fun r _ => ?_
  obtain ⟨hprime, hres⟩ := hb q hq
  apply hprime.coprime_iff_not_dvd.mpr
  intro hd
  have := cyclotomic_prime_mod_three hprime hd
  omega


set_option maxHeartbeats 550000 in
private lemma terminal {s : ℕ} (hs : Squarefree s) (h3 : ¬3 ∣ s)
    (hd : s^2 ∣ sigma 1 (s^2)) : s = 1 := by
  have hprod : sigma 1 (s^2) = ∏ p ∈ s.primeFactors, (p^2+p+1) := by
    have h := phi_product s.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    rwa [Nat.prod_primeFactors_of_squarefree hs] at h
  rw [hprod] at hd
  have h1 (p) (hp : p ∈ s.primeFactors) : p%3=1 := by
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hn := mt (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (not_not.mpr ((dvd_pow hpd two_ne_zero).trans hd))
    rw [Nat.coprime_prod_right_iff] at hn
    push Not at hn
    obtain ⟨q,_,hq⟩ := hn
    exact (cyclotomic_prime_mod_three (Nat.prime_of_mem_primeFactors hp)
      (not_not.mp (mt (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr hq))).resolve_left
        (fun he => h3 (he ▸ hpd))
  have hv : 3^s.primeFactors.card ∣ ∏ p ∈ s.primeFactors, (p^2+p+1) := by
    rw [← Finset.prod_const]
    refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (p^2),Nat.pow_mod,h1 p hp]
  have hle := (((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left _).pow_right 2).mul_dvd_of_dvd_of_dvd hv hd
  by_contra hn
  have hne := Nat.nonempty_primeFactors.mpr (show 1<s by have := hs.ne_zero;omega)
  have hlt : ∏ p ∈ s.primeFactors, (p^2+p+1) < ∏ p ∈ s.primeFactors, 3*p^2 := by
    refine prod_lt_prod_of_nonempty (fun _ _ => by positivity) (fun p hp => ?_) hne
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    nlinarith
  rw [prod_mul_distrib,prod_const,prod_pow,Nat.prod_primeFactors_of_squarefree hs] at hlt
  exact hlt.not_ge (Nat.le_of_dvd (prod_pos fun _ _ => by positivity) hle)

-- Keep the full 3-part, even if 3 occurs only once in the root.
set_option maxHeartbeats 550000 in
private lemma split_core {w : ℕ} (hw : 0<w) :
    ∃ h t : ℕ, 0<h ∧ Squarefree t ∧ ¬3 ∣ t ∧ h.Coprime t ∧ w=h*t ∧
      ∀ q ∈ h.primeFactors, q=3 ∨ q^2 ∣ h := by
  let S := w.primeFactors.filter fun q => q ≠ 3 ∧ ¬ q^2 ∣ w
  obtain ⟨h,he⟩ : (∏ q ∈ S, q) ∣ w :=
    (prod_dvd_prod_of_subset S w.primeFactors (fun q => q)
      (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd w)
  have hd : h ∣ w := ⟨_, he.trans (mul_comm _ _)⟩
  have hp (p) (h : p ∈ S) := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hco : h.Coprime (∏ q ∈ S, q) := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    obtain ⟨_, _, hn⟩ := Finset.mem_filter.mp hq
    apply Nat.Coprime.symm
    apply (hp q hq).coprime_iff_not_dvd.mpr
    intro hqh
    apply hn
    rw [sq, he]
    exact mul_dvd_mul (dvd_prod_of_mem (fun p => p) hq) hqh
  refine ⟨h,_,Nat.pos_of_dvd_of_pos hd hw,?_,?_,hco,he.trans (mul_comm _ _),?_⟩
  · exact squarefree_prod_of_pairwise_isCoprime (fun p h q k hne =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p h) (hp q k)).mpr hne))
      (fun p h => (hp p h).squarefree)
  · rw [← Nat.prime_three.coprime_iff_not_dvd,Nat.coprime_prod_right_iff]
    exact fun q hq => (Nat.coprime_primes Nat.prime_three (hp q hq)).mpr (mem_filter.mp hq).2.1.symm
  intro q hq
  obtain ⟨hpr,hqh,_⟩ := Nat.mem_primeFactors.mp hq
  have hqt := hco.of_dvd_left hqh
  refine or_iff_not_imp_left.mpr fun hne => ?_
  apply (hqt.pow_left 2).dvd_of_dvd_mul_left
  rw [← he]
  by_contra hn
  have hqs : q ∈ S := mem_filter.mpr ⟨hpr.mem_primeFactors (hqh.trans hd) hw.ne',hne,hn⟩
  exact hpr.coprime_iff_not_dvd.mp hqt (dvd_prod_of_mem (fun p => p) hqs)

-- Prime splitting argument of @para1lel (#270161, #269578) and @dk8827 (LTS Wiki #19566).
set_option maxHeartbeats 550000 in
private lemma tail_budget {t C N : ℕ} (hs : Squarefree t) (h3 : ¬3 ∣ t) (hc : 0 < C)
    (hn : 0 < N) (h : C * sigma 1 (t^2) = N * t^2) :
    t.primeFactors.card ≤ C.primeFactors.card + N.factorization 3 := by
  have hphi := phi_product t.primeFactors (fun _ hq => (Nat.mem_primeFactors.mp hq).1)
  rw [Nat.prod_primeFactors_of_squarefree hs] at hphi
  rw [hphi] at h
  let A := t.primeFactors.filter (fun q => q % 3 = 1)
  let B := t.primeFactors.filter (fun q => ¬q % 3 = 1)
  have hB : B ⊆ C.primeFactors := by
    intro q hq
    obtain ⟨hmem, hres⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hmem
    have hcop : q.Coprime (∏ r ∈ t.primeFactors, (r^2+r+1)) := by
      refine Nat.coprime_prod_right_iff.mpr fun r _ => hp.coprime_iff_not_dvd.mpr fun hr => ?_
      rcases cyclotomic_prime_mod_three hp hr with he | he
      · exact h3 (he ▸ hd)
      · exact hres he
    refine Nat.mem_primeFactors.mpr ⟨hp, hcop.dvd_of_dvd_mul_right ?_, hc.ne'⟩
    rw [h, sq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd t) N
  have hA : 3^A.card ∣ ∏ q ∈ A, (q^2+q+1) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
    have hres := (Finset.mem_filter.mp hq).2
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (q^2), Nat.pow_mod, hres]
  have hpow : 3^A.card ∣ N * t^2 := by
    rw [← h]
    exact dvd_mul_of_dvd_right (hA.trans (Finset.prod_dvd_prod_of_subset A t.primeFactors
      (fun q => q^2+q+1) (Finset.filter_subset _ _))) C
  have hcop := ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_right 2).pow_left A.card
  have hval := (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mp
    (hcop.dvd_of_dvd_mul_right hpow)
  rw [← Finset.card_filter_add_card_filter_not (fun q => q % 3 = 1), Nat.add_comm]
  exact Nat.add_le_add (Finset.card_le_card hB) hval

-- Based on @para1lel (#270161, #269578) and @dk8827 (via LTS Wiki #19566).
set_option maxHeartbeats 550000 in
private lemma strip_divides {x N y : ℕ} (hn : 0 < N) :
    x / Nat.gcd x N ∣ y ↔ x ∣ N*y := by
  let g := Nat.gcd x N
  have hg : 0 < g := Nat.gcd_pos_of_pos_right x hn
  have dx : g ∣ x := Nat.gcd_dvd_left _ _
  have dn : g ∣ N := Nat.gcd_dvd_right _ _
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h : x ∣ N*y ↔ x/g ∣ N/g*y := by
    conv_rhs => rw [← Nat.mul_dvd_mul_iff_left hg, ← mul_assoc, Nat.mul_div_cancel' dx, Nat.mul_div_cancel' dn]
  exact h.trans (Iff.intro hc.dvd_of_dvd_mul_left (fun d => dvd_mul_of_dvd_right d _)) |>.symm

/- Iterating the radical of the reduced numerator recovers the squarefree tail. -/
set_option maxHeartbeats 550000 in
private lemma recover_tail {t C N a : ℕ} (hs : Squarefree t) (h3 : ¬3 ∣ t) (hn : 0 < N)
    (h : C*sigma 1 (t^2) = N*t^2) (hk : t.primeFactors.card ≤ a) :
    (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[a] 1 = t := by
  let g := fun x : ℕ => (C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N
  let f := fun x : ℕ => ∏ p ∈ (g x).primeFactors, p
  have hgt : g t = t^2 := by
    unfold g
    rw [h, Nat.gcd_comm, Nat.gcd_mul_right_right, Nat.mul_div_cancel_left _ hn]
  have hft : f t = t := by
    unfold f
    rw [hgt, Nat.primeFactors_pow t (by decide : 2 ≠ 0), Nat.prod_primeFactors_of_squarefree hs]
  have hsplit (x s : ℕ) (hxs : Squarefree (x*s)) :
      sigma 1 ((x*s)^2) = sigma 1 (x^2)*sigma 1 (s^2) := by
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
      (((Nat.coprime_of_squarefree_mul hxs).pow_left 2).pow_right 2)]
  have gmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : g x ∣ g y := by
    have sy := hs.squarefree_of_dvd dy
    obtain ⟨z,rfl⟩ := d
    have hh : C*sigma 1 (x^2) ∣ C*sigma 1 ((x*z)^2) := by
      rw [hsplit x z sy]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
    exact (strip_divides hn).mpr (hh.trans ((strip_divides hn).mp (dvd_refl _)))
  have gdvd (x : ℕ) (dx : x ∣ t) : g x ∣ t^2 :=
    (gmono x t dx (dvd_refl t)).trans (dvd_of_eq hgt)
  have gnz (x : ℕ) (dx : x ∣ t) : g x ≠ 0 :=
    ne_zero_of_dvd_ne_zero (pow_ne_zero 2 hs.ne_zero) (gdvd x dx)
  have hmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : f x ∣ f y :=
    Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
      (Nat.primeFactors_mono (gmono x y d dy) (gnz y dy))
  have fixed (x : ℕ) (dx : x ∣ t) (e : f x = x) : x = t := by
    obtain ⟨s,he⟩ := (show ∃ s, t = x*s from dx)
    have hsf : Squarefree (x*s) := he ▸ hs
    have hcop : (g x).Coprime s := by
      refine Nat.coprime_of_dvd' fun p hp hpg hps => ?_
      have hpx : p ∣ x := by
        have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpg,gnz x dx⟩
        exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) hmem).trans (dvd_of_eq e)
      simpa only [(Nat.coprime_of_squarefree_mul hsf).gcd_eq_one] using Nat.dvd_gcd hpx hps
    have hd : C*sigma 1 (x^2) ∣ N*x^2 := by
      apply (strip_divides hn).mp
      apply (hcop.pow_right 2).dvd_of_dvd_mul_right
      rw [← mul_pow, ← he]
      exact gdvd x dx
    have hdiv : s^2 ∣ sigma 1 (s^2) := by
      apply Nat.dvd_of_mul_dvd_mul_left (mul_pos hn (pow_pos (Nat.pos_of_ne_zero hsf.of_mul_left.ne_zero) 2))
      rw [he, hsplit x s hsf, mul_pow, ← mul_assoc, ← mul_assoc] at h
      rw [← h]
      exact Nat.mul_dvd_mul hd (dvd_refl _)
    have hst : s ∣ t := by rw [he]; exact dvd_mul_left _ _
    rw [he, terminal hsf.of_mul_right (fun d => h3 (d.trans hst)) hdiv, mul_one]
  have iter (n : ℕ) : f^[n] 1 ∣ t ∧ f^[n] 1 ∣ f (f^[n] 1) ∧
      (f^[n] 1 = t ∨ n ≤ (f^[n] 1).primeFactors.card) := by
    induction n with
    | zero => exact ⟨one_dvd _, one_dvd _, Or.inr (Nat.zero_le _)⟩
    | succ n ih =>
      obtain ⟨dx,df,ih⟩ := ih
      let x := f^[n] 1
      have dt : f x ∣ t := (hmono x t dx (dvd_refl t)).trans (dvd_of_eq hft)
      rw [Function.iterate_succ_apply']
      refine ⟨dt,hmono x (f x) df dt,?_⟩
      rcases ih with he|he
      · exact Or.inl (by rw [he,hft])
      by_cases eq : f x = x
      · exact Or.inl (eq.trans (fixed x dx eq))
      right
      have sy := hs.squarefree_of_dvd dt
      have sx := hs.squarefree_of_dvd dx
      apply lt_of_le_of_lt he
      apply Finset.card_lt_card
      refine ⟨Nat.primeFactors_mono df sy.ne_zero,fun hsub => eq ?_⟩
      exact (Nat.prod_primeFactors_of_squarefree sy).symm.trans
        ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) (Finset.Subset.antisymm hsub
          (Nat.primeFactors_mono df sy.ne_zero))).trans (Nat.prod_primeFactors_of_squarefree sx))
  obtain ⟨dx,_,he⟩ := iter a
  rcases he with he|he
  · exact he
  have hx := hs.squarefree_of_dvd dx
  have eq := Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono dx hs.ne_zero) (hk.trans he)
  exact (Nat.prod_primeFactors_of_squarefree hx).symm.trans
    ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) eq).trans (Nat.prod_primeFactors_of_squarefree hs))

-- With no 3 in N, no prime on the simple square side can divide any
-- cyclotomic factor from that side. Thus one gcd already extracts it.
set_option maxHeartbeats 550000 in
private lemma free105 {t C N : ℕ} (ht : Squarefree t) (h3 : ¬3 ∣ t) (hn : 0<N)
    (hN : ¬3 ∣ N) (he : C*sigma 1 (t^2)=N*t^2) :
    t^2=C/Nat.gcd C N ∧ ∀ q ∈ t.primeFactors, q%3=2 := by
  have hp := phi_product t.primeFactors (fun _ hq => Nat.prime_of_mem_primeFactors hq)
  rw [Nat.prod_primeFactors_of_squarefree ht] at hp
  have hb (q) (hq : q ∈ t.primeFactors) : q.Prime ∧ q%3=2 := by
    obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
    refine ⟨hq',?_⟩
    have h0 : ¬ q%3=0 := fun hz => h3 ((Nat.dvd_iff_mod_eq_zero.mpr hz).trans hd)
    by_contra hne
    have h1 : q%3=1 := by omega
    have hdiv : 3 ∣ q^2+q+1 := by rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (q^2),Nat.pow_mod,h1]
    have hsum : 3 ∣ sigma 1 (t^2) := hp.symm ▸ hdiv.trans (dvd_prod_of_mem (fun r => r^2+r+1) hq)
    have hx := dvd_mul_of_dvd_right hsum C
    rw [he] at hx
    exact h3 (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp hx).resolve_left hN))
  have hc := inert_coprime t.primeFactors t.primeFactors hb
  rw [Nat.prod_primeFactors_of_squarefree ht,← hp] at hc
  refine ⟨?_,fun q hq => (hb q hq).2⟩
  apply Nat.dvd_antisymm
  · apply hc.dvd_of_dvd_mul_right
    rw [← Nat.mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right C hn),← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left C N),he]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right C N) (dvd_refl _)
  · apply (strip_divides hn).mpr
    rw [← he]
    exact dvd_mul_right _ _

set_option maxHeartbeats 550000 in
private lemma heavy105 {p a t : ℕ} (hp : p.Prime) (ht : Odd t)
    (hgt : p^a < sigma 1 (t^2)) (hd : t^2 ∣ sigma 1 (p^a))
    (he : sigma 1 (p^a)*sigma 1 (t^2) = 2*p^a*t^2) : False := by
  obtain ⟨b,hb⟩ := hd
  have hpos := pow_pos ht.pos 2
  rw [hb,mul_assoc,mul_comm (2*p^a)] at he
  have hh := Nat.eq_of_mul_eq_mul_left hpos he
  have hbo : b=1 := by
    have hlt : b<2 := Nat.lt_of_mul_lt_mul_right (hh.trans_lt (Nat.mul_lt_mul_of_pos_left hgt (by decide)))
    have hb0 : 0<b := Nat.pos_of_mul_pos_right (hh.symm ▸ Nat.mul_pos (by decide) (pow_pos hp.pos a))
    omega
  rw [hbo,one_mul] at hh
  have hod : Odd (sigma 1 (t^2)) := by
    rw [sigma_one_apply,Nat.odd_iff,sum_nat_mod]
    have hdiv : ∀ d ∈ (t^2).divisors, d%2=1 := fun d h =>
      Nat.odd_iff.mp (ht.pow.of_dvd_nat (Nat.mem_divisors.mp h).1)
    rw [sum_congr rfl hdiv,sum_const,smul_eq_mul,mul_one,Nat.card_divisors hpos.ne',prod_nat_mod]
    have hf : ∀ q ∈ (t^2).primeFactors, ((t^2).factorization q+1)%2=1 := by
      intro q _;simp [Nat.factorization_pow,Nat.add_mod]
    rw [prod_congr rfl hf,prod_const_one]
    norm_num
  rw [hh,Nat.odd_iff] at hod
  omega

set_option maxHeartbeats 5000000 in
private theorem odd_length_impossible {p k y : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (he : (∑ i ∈ range (2*k+1), p^i) = y^2) : False := by
  let pellB (b : ℕ) : ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) (1, 1)
    (fun _ w => ((2 * b - 1) * w.1 + 2 * (b - 1) * w.2,
                 2 * b * w.1 + (2 * b - 1) * w.2))
  let XB (b j : ℕ) : ℕ := (pellB b j).1
  let YB (b j : ℕ) : ℕ := (pellB b j).2
  -- Descend the generalized Pell equation to the initial pair.
  have pellB_classified {b : ℕ} (hb : 1 < b) :
      ∀ X Y : ℕ, b * X ^ 2 = (b - 1) * Y ^ 2 + 1 → ∃ j : ℕ, X = XB b j ∧ Y = YB b j := by
    intro X
    induction X using Nat.strong_induction_on with
    | _ X ih =>
      intro Y heq
      have hXpos : 0 < X := by
        by_contra! h0
        have hX0 : X = 0 := by omega
        rw [hX0] at heq
        omega
      by_cases hX1 : X = 1
      · subst hX1
        have hY1 : Y = 1 := by
          have : (b - 1) * Y ^ 2 = (b - 1) * 1 := by omega
          have hY2 : Y ^ 2 = 1 := Nat.eq_of_mul_eq_mul_left (by omega) this
          nlinarith
        exact ⟨0, rfl, hY1⟩
      · have hXgt : 1 < X := by omega
        have hXY : X < Y := by
          by_contra! hle
          have hsq : Y ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hle 2
          have hmul : (b - 1) * Y ^ 2 ≤ (b - 1) * X ^ 2 := Nat.mul_le_mul_left _ hsq
          zify [show 1 ≤ b by omega] at heq hmul hXgt ⊢
          nlinarith
        have hX'pos : 2 * (b - 1) * Y < (2 * b - 1) * X := by
          have hsq : (2 * (b - 1) * Y) ^ 2 < ((2 * b - 1) * X) ^ 2 := by
            zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq ⊢
            nlinarith
          exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
        have hY'pos : 2 * b * X < (2 * b - 1) * Y := by
          by_contra! hle
          have h1 : ((2 * b - 1) * Y) ^ 2 ≤ (2 * b * X) ^ 2 := Nat.pow_le_pow_left hle 2
          have hY2 : Y ^ 2 ≤ 4 * b := by
            zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq h1 ⊢
            have h4b : (4 * (b : ℤ)) * ((b : ℤ) * (X : ℤ) ^ 2) =
                (4 * (b : ℤ)) * (((b : ℤ) - 1) * (Y : ℤ) ^ 2 + 1) := congrArg _ heq
            linarith
          have hdiff : Y ^ 2 - 1 = b * (Y ^ 2 - X ^ 2) := by
            have hYX2 : X ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hXY.le 2
            have hY1 : 1 ≤ Y ^ 2 := by nlinarith
            zify [hYX2, hY1, show 1 ≤ b by omega] at heq ⊢
            linarith
          have hgap : X ^ 2 + 4 ≤ Y ^ 2 := by nlinarith
          have hmul : b * 4 ≤ b * (Y ^ 2 - X ^ 2) := Nat.mul_le_mul_left _ (by omega)
          omega
        let X' := (2 * b - 1) * X - 2 * (b - 1) * Y
        let Y' := (2 * b - 1) * Y - 2 * b * X
        have hX'lt : X' < X := by
          dsimp [X']
          zify [hX'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
          nlinarith
        have heq' : b * X' ^ 2 = (b - 1) * Y' ^ 2 + 1 := by
          dsimp [X', Y']
          zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq ⊢
          linear_combination heq
        obtain ⟨j, hXj, hYj⟩ := ih X' hX'lt Y' heq'
        refine ⟨j + 1, ?_, ?_⟩
        · change X = (2 * b - 1) * XB b j + 2 * (b - 1) * YB b j
          rw [← hXj, ← hYj]
          dsimp [X', Y']
          zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
          ring
        · change Y = 2 * b * XB b j + (2 * b - 1) * YB b j
          rw [← hXj, ← hYj]
          dsimp [X', Y']
          zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
          ring

  have real_binom_split (r : ℕ) (u v : ℝ) :
      (∑ s ∈ range (r + 1), ((2 * r + 1).choose (2 * s + 1) : ℝ) * u ^ (2 * s + 1) * v ^ (2 * r - 2 * s)) =
        ((u + v) ^ (2 * r + 1) + (u - v) ^ (2 * r + 1)) / 2 := by
    have hsplit : ∀ m (f : ℕ → ℝ), ∑ k ∈ range (2 * m + 2), f k =
        (∑ s ∈ range (m + 1), f (2 * s)) + ∑ s ∈ range (m + 1), f (2 * s + 1) := by
      intro m f
      induction m with
      | zero => simp [Finset.sum_range_succ]
      | succ k ih =>
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ (f := fun s => f (2 * s)) (k + 1),
          Finset.sum_range_succ (f := fun s => f (2 * s + 1)) (k + 1),
          show 2 * (k + 1) = 2 * k + 2 by omega,
          show 2 * k + 2 + 1 = 2 * k + 3 by omega]
        ring
    have hadd := add_pow u v (2 * r + 1)
    have hsub : (u - v) ^ (2 * r + 1) =
        ∑ k ∈ range (2 * r + 2), u ^ k * (-v) ^ (2 * r + 1 - k) * ((2 * r + 1).choose k : ℝ) := by
      simpa [sub_eq_add_neg] using add_pow u (-v) (2 * r + 1)
    have h1 := hsplit r (fun k => u ^ k * v ^ (2 * r + 1 - k) * ((2 * r + 1).choose k : ℝ))
    have h2 := hsplit r (fun k => u ^ k * (-v) ^ (2 * r + 1 - k) * ((2 * r + 1).choose k : ℝ))
    have hev : ∀ s ∈ range (r + 1),
        u ^ (2 * s) * (-v) ^ (2 * r + 1 - 2 * s) * ((2 * r + 1).choose (2 * s) : ℝ) =
        -(u ^ (2 * s) * v ^ (2 * r + 1 - 2 * s) * ((2 * r + 1).choose (2 * s) : ℝ)) := by
      intro s hs
      have hsle : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [neg_pow, show 2 * r + 1 - 2 * s = 2 * (r - s) + 1 by omega, Odd.neg_one_pow ⟨r - s, rfl⟩]
      ring
    have hodd : ∀ s ∈ range (r + 1),
        u ^ (2 * s + 1) * (-v) ^ (2 * r + 1 - (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) : ℝ) =
        u ^ (2 * s + 1) * v ^ (2 * r + 1 - (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) : ℝ) := by
      intro s hs
      have hsle : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [neg_pow, show 2 * r + 1 - (2 * s + 1) = 2 * (r - s) by omega, Even.neg_one_pow ⟨r - s, by ring⟩]
      ring
    rw [Finset.sum_congr rfl hev, Finset.sum_neg_distrib, Finset.sum_congr rfl hodd] at h2
    have heq1 : ∑ s ∈ range (r + 1), ((2 * r + 1).choose (2 * s + 1) : ℝ) * u ^ (2 * s + 1) * v ^ (2 * r - 2 * s) =
        ∑ s ∈ range (r + 1), u ^ (2 * s + 1) * v ^ (2 * r + 1 - (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) : ℝ) := by
      apply Finset.sum_congr rfl; intro s _; rw [show 2 * r + 1 - (2 * s + 1) = 2 * r - 2 * s by omega]; ring
    linarith only [hadd, hsub, h1, h2, heq1]
  have hp1 := hp.one_lt
  have hpell : p * (p ^ k) ^ 2 = (p - 1) * y ^ 2 + 1 := by
    have hid : (∑ i ∈ range (2 * k + 1), p ^ i) * (p - 1) + 1 = p ^ (2 * k + 1) := by
      simpa only [show p - 1 + 1 = p by omega] using geom_sum_mul_add (p - 1) (2 * k + 1)
    rw [he] at hid
    rw [← pow_mul, mul_comm k 2, ← pow_succ', ← hid, mul_comm (y ^ 2)]
  obtain ⟨j, hXj, _⟩ := pellB_classified hp1 (p ^ k) y hpell
  have hjpos : 0 < j := by
    by_contra! h0
    rw [show j = 0 by omega] at hXj
    change p ^ k = 1 at hXj
    exact (one_lt_pow₀ hp1 hk.ne').ne' hXj
  -- Express the first coordinate by the odd part of a binomial expansion.
  let u := Real.sqrt (p : ℝ)
  let v := Real.sqrt ((p - 1 : ℕ) : ℝ)
  have hu : u ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
  have hv : v ^ 2 = ((p - 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hclosed (z : ℝ) (hz : z ^ 2 = ((p - 1 : ℕ) : ℝ)) (r : ℕ) :
      (u + z) ^ (2 * r + 1) = (XB p r : ℝ) * u + (YB p r : ℝ) * z := by
    induction r with
    | zero =>
      change (u + z) ^ 1 = ((1 : ℕ) : ℝ) * u + ((1 : ℕ) : ℝ) * z
      simp
    | succ r ih =>
      have hsq : (u + z) ^ 2 = ((2 * p - 1 : ℕ) : ℝ) + 2 * u * z := by
        push_cast [show 1 ≤ p by omega, show 1 ≤ 2 * p by omega] at hz ⊢
        linarith only [hu, hz]
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add, ih, hsq]
      change _ = (((2 * p - 1) * XB p r + 2 * (p - 1) * YB p r : ℕ) : ℝ) * u +
        ((2 * p * XB p r + (2 * p - 1) * YB p r : ℕ) : ℝ) * z
      push_cast
      linear_combination 2 * (XB p r : ℝ) * z * hu + 2 * (YB p r : ℝ) * u * hz
  have hXeq : XB p j = ∑ s ∈ range (j + 1),
      (2 * j + 1).choose (2 * s + 1) * p ^ s * (p - 1) ^ (j - s) := by
    have hupos : 0 < u := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
    apply Nat.cast_injective (R := ℝ)
    apply mul_right_cancel₀ hupos.ne'
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Eq.trans ?_ (Eq.symm (Finset.sum_congr rfl ?_ : _ =
      ∑ s ∈ range (j + 1), ((2 * j + 1).choose (2 * s + 1) : ℝ) * u ^ (2 * s + 1) * v ^ (2 * j - 2 * s)))
    · rw [real_binom_split, sub_eq_add_neg, hclosed v hv, hclosed (-v) (by rw [neg_sq, hv])]
      ring
    · intro s hs
      have hsle : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      push_cast
      rw [pow_succ u, pow_mul u, hu, show 2 * j - 2 * s = 2 * (j - s) by omega, pow_mul v, hv]
      ring
  have hbound (s : ℕ) (hs : 0 < s) : 2 * s + 1 < p ^ s := by
    have h : 4 * s + 1 ≤ 5 ^ s := by
      clear hs
      induction s with
      | zero => decide
      | succ s ih => rw [pow_succ]; omega
    have hle := Nat.pow_le_pow_left hp5 s
    omega
  have hge (r : ℕ) : p ^ r ≤ XB p r := by
    induction r with
    | zero => exact le_refl 1
    | succ r ih =>
      change p ^ (r + 1) ≤ (2 * p - 1) * XB p r + 2 * (p - 1) * YB p r
      rw [pow_succ']
      exact le_trans (Nat.mul_le_mul (by omega) ih) (Nat.le_add_right _ _)
  -- All terms after the first have strictly larger p-adic valuation.
  have : Fact p.Prime := ⟨hp⟩
  let a := padicValNat p (2 * j + 1)
  have hak : a < k := by
    by_contra! hle
    have hd : p ^ k ∣ 2 * j + 1 := (padicValNat_dvd_iff_le (by omega)).mpr hle
    have := Nat.le_of_dvd (by omega) hd
    have := hge j
    have := hbound j hjpos
    omega
  have hdiv : p ^ (a + 1) ∣ XB p j := hXj ▸ Nat.pow_dvd_pow p hak
  rw [hXeq, Finset.sum_range_succ'] at hdiv
  have htail : p ^ (a + 1) ∣ ∑ t ∈ range j,
      (2 * j + 1).choose (2 * (t + 1) + 1) * p ^ (t + 1) * (p - 1) ^ (j - (t + 1)) := by
    apply Finset.dvd_sum
    intro t ht
    let s := t + 1
    have hs : 0 < s := Nat.succ_pos _
    have hsj : s ≤ j := Finset.mem_range.mp ht
    have hlt : padicValNat p (2 * s + 1) < s := by
      by_contra! hle
      have hd : p ^ s ∣ 2 * s + 1 := (padicValNat_dvd_iff_le (by omega)).mpr hle
      exact (hbound s hs).not_ge (Nat.le_of_dvd (by omega) hd)
    have hmul : (2 * s + 1) * (2 * j + 1).choose (2 * s + 1) =
        (2 * j + 1) * (2 * j).choose (2 * s) := by
      linarith only [Nat.add_one_mul_choose_eq (2 * j) (2 * s)]
    have hd : p ^ a ∣ (2 * s + 1) * (2 * j + 1).choose (2 * s + 1) := by
      rw [hmul]
      exact dvd_mul_of_dvd_left pow_padicValNat_dvd _
    have hpos : 0 < (2 * j + 1).choose (2 * s + 1) := Nat.choose_pos (by omega)
    have hle := (padicValNat_dvd_iff_le (by positivity)).mp hd
    rw [padicValNat.mul (by omega) hpos.ne'] at hle
    apply dvd_mul_of_dvd_left
    refine dvd_trans (Nat.pow_dvd_pow p (show a + 1 ≤
      padicValNat p ((2 * j + 1).choose (2 * s + 1)) + s by omega)) ?_
    rw [pow_add]
    exact mul_dvd_mul pow_padicValNat_dvd (dvd_refl _)
  have hhead := (Nat.dvd_add_right htail).mp hdiv
  simp only [mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one, Nat.sub_zero] at hhead
  have hcop : Nat.Coprime (p ^ (a + 1)) ((p - 1) ^ j) :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).pow_right j).pow_left _
  have hbad := (padicValNat_dvd_iff_le (by omega : 2 * j + 1 ≠ 0)).mp
    (hcop.dvd_of_dvd_mul_right hhead)
  omega

-- Use the odd-length repunit theorem from our #272333, adapted from @laurilehtinen.
set_option maxHeartbeats 550000 in
private lemma nontrivial_rest {p a r : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : 5 ≤ a) (ha4 : a % 4 = 1) (hr : 1 < r) (ho : Odd r) (hc : p.Coprime r)
    (he : sigma 1 (p ^ a) * sigma 1 (r ^ 2) = 2 * p ^ a * r ^ 2) :
    p ^ a < sigma 1 (r ^ 2) := by
  have hpa : p ^ a ≠ 0 := fun hz => hr.ne' (by simpa [hz] using hc.pow_left a)
  have hcop : p.Coprime (sigma 1 (p ^ a)) := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ', pow_zero]
    simp_rw [pow_succ']
    rw [← mul_sum, Nat.coprime_mul_left_add_right]
    exact Nat.coprime_one_right _
  have hd : p ^ a ∣ sigma 1 (r ^ 2) := by
    apply (hcop.pow_left a).dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine lt_of_le_of_ne (Nat.le_of_dvd (sigma_pos _ _ (pow_pos ho.pos _).ne') hd) ?_
  intro heq
  have he' : sigma 1 (p ^ a) = 2 * r ^ 2 := by
    rw [← heq, mul_right_comm 2] at he
    exact mul_right_cancel₀ hpa he
  let k := a / 4
  let m := 2 * k + 1
  let R := ∑ i ∈ range m, p ^ i
  have hk : 0 < k := by unfold k; omega
  have ham : a + 1 = m + m := by unfold m k; omega
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hRo : Odd R := by
    unfold R
    rw [odd_sum_iff_odd_card_odd]
    simpa [show ∀ i : ℕ, Odd (p ^ i) from fun _ => hpo.pow] using (show Odd m from ⟨k, rfl⟩)
  -- The two halves of the geometric sum give coprime factors, since R is odd.
  have hRc : R.Coprime (p ^ m + 1) := by
    have hid : R * (p - 1) + 1 = p ^ m := by
      simpa only [show p - 1 + 1 = p by omega] using geom_sum_mul_add (p - 1) m
    rw [← hid, add_assoc, Nat.coprime_mul_left_add_right]
    exact Nat.coprime_two_right.mpr hRo
  obtain ⟨s, hs⟩ := (show Odd (p ^ m) from hpo.pow).add_one.two_dvd
  have hRs : R * s = r ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
    rw [mul_left_comm, ← hs, ← he', sigma_one_apply_prime_pow hp, ham, sum_range_add]
    simp_rw [pow_add]
    rw [← mul_sum, mul_add, mul_one, mul_comm R, add_comm]
  have hcs : R.Coprime s := hRc.of_dvd_right (by rw [hs]; exact dvd_mul_left _ _)
  have hu : IsUnit (GCDMonoid.gcd R s) := by
    change IsUnit (Nat.gcd R s)
    rw [hcs.gcd_eq_one]
    exact isUnit_one
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow hu hRs
  exact odd_length_impossible hp hp5 hk (y := y) hy

-- Adapted from our earlier A386424 multiplier_max argument, with a decreasing weight.
set_option maxHeartbeats 550000 in
private lemma small_first {n : ℕ} (ho : Odd n) (hn : 1 < n) (he : sigma 1 n = 2 * n) :
    n.minFac ≤ 2 * n.primeFactors.card := by
  by_contra! h
  have bound (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
      (n.minFac - s.card) * (∏ p ∈ s, ∑ i ∈ range (n.factorization p + 1), p ^ i) ≤
        n.minFac * ∏ p ∈ s, p ^ n.factorization p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      have hsub := (subset_insert p s).trans hs
      have hc := card_le_card hsub
      have hpm := hs (mem_insert_self _ _)
      have hmin := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hpm).one_lt
        (Nat.dvd_of_mem_primeFactors hpm)
      let w := n.minFac - (s.card + 1)
      have hw : w + 1 = n.minFac - s.card := by unfold w; omega
      have hg : w * (∑ i ∈ range (n.factorization p + 1), p ^ i) ≤
          (n.minFac - s.card) * p ^ n.factorization p := by
        rw [← hw, sum_range_succ, mul_add, add_one_mul, add_comm _ (p ^ _),
          mul_comm w (∑ i ∈ _, _)]
        apply Nat.add_le_add_right
        refine (Nat.mul_le_mul_left _ (show w ≤ p - 1 by unfold w; omega)).trans ?_
        rw [geom_sum_mul_of_one_le (Nat.prime_of_mem_primeFactors hpm).one_lt.le]
        exact Nat.sub_le _ _
      rw [prod_insert hp, prod_insert hp, card_insert_of_notMem hp, ← mul_assoc]
      refine (Nat.mul_le_mul_right _ hg).trans ?_
      rw [mul_comm (n.minFac - s.card) (p ^ _), mul_assoc, mul_left_comm n.minFac]
      exact Nat.mul_le_mul_left _ (ih hsub)
  have hn0 : n ≠ 0 := by obtain ⟨a, ha⟩ := ho; omega
  have hb := bound n.primeFactors (Subset.refl _)
  rw [← Nat.prod_primeFactors_pow_factorization hn0, ← Nat.sum_divisors hn0,
    ← sigma_one_apply, he, ← mul_assoc] at hb
  have := Nat.le_of_mul_le_mul_right hb (show 0 < n by omega)
  omega

-- For a factor 19, the geometric sum has length prime to 6. Its prime divisors
-- must be large, as no prime from 5 through 40 gives 19 an order prime to 6.
set_option maxHeartbeats 550000 in
private lemma nineteen_forces_large {n : ℕ} (ho : Odd n) (he : sigma 1 n = 2 * n)
    (h3 : ¬ 3 ∣ n) (h19 : 19 ∈ n.primeFactors) : ∃ q ∈ n.primeFactors, 41 ≤ q := by
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp h19
  let k := n.factorization 19 + 1
  let S := ∑ i ∈ range k, (19 : ℕ) ^ i
  have hS : S ∣ 2 * n := by
    rw [← he, sigma_one_apply, Nat.sum_divisors hn]
    exact dvd_prod_of_mem (fun p => ∑ i ∈ range (n.factorization p + 1), p ^ i) h19
  have hS1 : 1 < S := by
    have hpos := geom_sum_pos (Nat.zero_le 19) (hp.factorization_pos_of_dvd hn hd).ne'
    unfold S k
    rw [geom_sum_succ]
    omega
  have hmod {m : ℕ} (h : 19 ≡ 1 [MOD m]) : m ∣ S ↔ m ∣ k := by
    have hs : S ≡ k [MOD m] := by
      simpa [S] using Nat.ModEq.sum (s := range k) (fun i _ => h.pow i)
    exact hs.dvd_iff (dvd_refl _)
  have hg : S * 18 = 19 ^ k - 1 := geom_sum_mul_of_one_le (show 1 ≤ (19 : ℕ) by decide) k
  have hk2 : ¬ 2 ∣ k := by
    rintro ⟨t, ht⟩
    have h72 : 72 ∣ 19 ^ k - 1 := by
      apply (Nat.modEq_iff_dvd' (Nat.one_le_pow k 19 (by decide))).mp
      rw [ht, pow_mul]
      simpa only [one_pow] using (show 1 ≡ 19 ^ 2 [MOD 72] by decide).pow t
    rw [← hg] at h72
    have h4 : 4 ∣ 2 * n := dvd_trans (show 4 ∣ S by omega) hS
    exact ho.not_two_dvd_nat (by omega)
  have hk3 : ¬ 3 ∣ k := fun h => by
    have := dvd_trans ((hmod (m := 3) (by decide)).mpr h) hS
    omega
  let q := S.minFac
  have hq : q.Prime := Nat.minFac_prime hS1.ne'
  have hqd : q ∣ S := Nat.minFac_dvd _
  have hq2 : q ≠ 2 := fun h => hk2 ((hmod (m := 2) (by decide)).mp (h ▸ hqd))
  have hqn := (hq.dvd_mul.mp (hqd.trans hS)).resolve_left
    (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  refine ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩, ?_⟩
  by_contra! hlt
  have hq5 : 5 ≤ q := by
    have hq3 : q ≠ 3 := fun h => h3 (h ▸ hqn)
    have := hq.two_le
    have := hq.eq_two_or_odd
    omega
  let : NeZero q := ⟨hq.ne_zero⟩
  have hx : (19 : ZMod q) ^ k = 1 := by
    have hh : q ∣ 19 ^ k - 1 := by rw [← hg]; exact dvd_mul_of_dvd_left hqd _
    have hm := ((Nat.modEq_iff_dvd' (Nat.one_le_pow k 19 (by decide))).mpr hh).symm
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  let d := orderOf (19 : ZMod q)
  have hdk : d ∣ k := orderOf_dvd_of_pow_eq_one hx
  have hdq : d ≤ q := by simpa [ZMod.card] using (orderOf_le_card_univ (x := (19 : ZMod q)))
  have check : ∀ a : Fin 41, 5 ≤ a.val → a.val.Prime → ∀ b : Fin 41,
      ¬ 2 ∣ b.val → ¬ 3 ∣ b.val → 19 ^ b.val % a.val ≠ 1 := by decide +kernel
  apply check ⟨q, hlt⟩ hq5 hq ⟨d, hdq.trans_lt hlt⟩ (fun h => hk2 (h.trans hdk))
    (fun h => hk3 (h.trans hdk))
  have hz : ((19 ^ d : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    push_cast
    exact pow_orderOf_eq_one _
  exact Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp hz) (Nat.mod_eq_of_lt hq.one_lt)

-- Compare the exclusive parts of two products at a common cutoff.
set_option maxHeartbeats 550000 in
private lemma euler_cutoff {s t : Finset ℕ} {c : ℕ} (hc : 1 < c) (hcard : s.card ≤ t.card)
    (hs : ∀ p ∈ s, p < c → p ∈ t) (ht : ∀ p ∈ t, 1 < p ∧ p ≤ c) :
    (∏ p ∈ s, (p : ℚ) / (p - 1 : ℕ)) ≤ ∏ p ∈ t, (p : ℚ) / (p - 1 : ℕ) := by
  let f := fun p : ℕ => (p : ℚ) / (p - 1 : ℕ)
  have hf (p) : 0 ≤ f p := by unfold f; positivity
  have hanti {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) : f b ≤ f a := by
    have ha' : (1 : ℚ) < a := by exact_mod_cast ha
    have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
    unfold f
    rw [Nat.cast_sub ha.le, Nat.cast_sub (ha.le.trans hab), Nat.cast_one]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have hfc : 1 ≤ f c := by
    apply (one_le_div (by exact_mod_cast Nat.sub_pos_of_lt hc)).mpr
    exact_mod_cast Nat.sub_le c 1
  change (∏ p ∈ s, f p) ≤ ∏ p ∈ t, f p
  rw [← prod_sdiff (inter_subset_left (s₁ := s) (s₂ := t)),
    ← prod_sdiff (inter_subset_right (s₁ := s) (s₂ := t)),
    sdiff_inter_self_left, sdiff_inter_self_right]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun p _ => hf p)
  calc
    _ ≤ ∏ _p ∈ s \ t, f c := by
      refine prod_le_prod (fun p _ => hf p) (fun p hp => hanti hc ?_)
      exact le_of_not_gt fun h => (mem_sdiff.mp hp).2 (hs p (mem_sdiff.mp hp).1 h)
    _ ≤ ∏ _p ∈ t \ s, f c := by
      rw [prod_const, prod_const]
      exact pow_le_pow_right₀ hfc (card_sdiff_le_card_sdiff_iff.mpr hcard)
    _ ≤ _ := by
      refine prod_le_prod (fun _ _ => hf c) (fun p hp => ?_)
      exact (ht p (mem_sdiff.mp hp).1).elim hanti

set_option maxHeartbeats 550000 in
private lemma eight_without_three {n : ℕ} (ho : Odd n) (hn : 1 < n)
    (he : sigma 1 n = 2 * n) (h3 : ¬ 3 ∣ n) : 8 ≤ n.primeFactors.card := by
  have hn0 : n ≠ 0 := by omega
  let f := fun p : ℕ => (p : ℚ) / (p - 1 : ℕ)
  have hbound : (2 : ℚ) ≤ ∏ p ∈ n.primeFactors, f p := by
    have hg (p : ℕ) (hp : p ∈ n.primeFactors) :
        (∑ i ∈ range (n.factorization p + 1), p ^ i) * (p - 1) ≤ p ^ n.factorization p * p := by
      rw [geom_sum_mul_of_one_le (Nat.prime_of_mem_primeFactors hp).one_lt.le, pow_succ]
      exact Nat.sub_le _ _
    have hh := prod_le_prod (fun _ _ => Nat.zero_le _) hg
    rw [prod_mul_distrib, prod_mul_distrib, ← Nat.sum_divisors hn0, ← sigma_one_apply,
      he, ← Nat.prod_primeFactors_pow_factorization hn0, mul_comm 2 n, mul_assoc] at hh
    have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
      prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
    unfold f
    rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
    apply (le_div_iff₀ (by exact_mod_cast hpos)).mpr
    exact_mod_cast Nat.le_of_mul_le_mul_left hh (by omega)
  have hsmall (p : ℕ) (hp : p ∈ n.primeFactors) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨h, fun e => ho.not_two_dvd_nat (e ▸ hd), fun e => h3 (e ▸ hd)⟩
  by_contra! hcard
  apply (not_lt_of_ge hbound)
  by_cases h19 : 19 ∈ n.primeFactors
  · obtain ⟨q, hq, hlarge⟩ := nineteen_forces_large ho he h3 h19
    let t : Finset ℕ := {5, 7, 11, 13, 17, 19}
    have hc : (n.primeFactors.erase q).card ≤ t.card := by
      rw [card_erase_of_mem hq, show t.card = 6 by decide]
      omega
    have hs : ∀ p ∈ n.primeFactors.erase q, p < 19 → p ∈ t := by
      intro p hp hlt
      have check : ∀ a : Fin 19, a.val.Prime ∧ a.val ≠ 2 ∧ a.val ≠ 3 → a.val ∈ t := by decide
      exact check ⟨p, hlt⟩ (hsmall _ (mem_erase.mp hp).2)
    have hq' := euler_cutoff (s := {q}) (t := {41}) (c := 41) (by decide) (by simp)
      (by simp [not_lt.mpr hlarge]) (by decide)
    rw [prod_singleton, prod_singleton] at hq'
    rw [← mul_prod_erase _ f hq]
    refine lt_of_le_of_lt (mul_le_mul hq' (euler_cutoff (by decide) hc hs (by decide))
      (prod_nonneg fun _ _ => by positivity) (by positivity)) ?_
    norm_num [t, prod_insert]
  · let t : Finset ℕ := {5, 7, 11, 13, 17, 23, 29}
    have hc : n.primeFactors.card ≤ t.card := by rw [show t.card = 7 by decide]; omega
    have hs : ∀ p ∈ n.primeFactors, p < 29 → p ∈ t := by
      intro p hp hlt
      have check : ∀ a : Fin 29, a.val.Prime ∧ a.val ≠ 2 ∧ a.val ≠ 3 → a.val ≠ 19 →
          a.val ∈ t := by decide
      exact check ⟨p, hlt⟩ (hsmall p hp) (fun h => h19 (h ▸ hp))
    refine lt_of_le_of_lt (euler_cutoff (by decide) hc hs (by decide)) ?_
    norm_num [t, prod_insert]

/- With 3 present the first base is fixed. Cross-check the candidate by
    regenerating the simple squares from the remaining blocks. -/
def H1 : Prop :=
  ∀ k b : ℕ, ∀ L : List ℕ,
    let H := (2*k+1)^(2^(k*2))
    2 ≤ b → 2^b ≤ H → L.length+2=k → (∀ j ∈ L, 2 ≤ j ∧ 2^j≤H) →
    let u := L.foldl (fun x j => x*((sigma 1 x/Nat.gcd (sigma 1 x) (2*x)).minFac)^j) (3^b)
    let D := 2*u-sigma 1 u
    let q := 2*u/D
    let e := Nat.log q (sigma 1 u/(2*u%D))
    0<D → 0<2*u%D → q.Prime → 2≤e → u.Coprime q →
    ∀ n : ℕ, n=u*q^e → 2*n≤H → n.primeFactors.card=k → Odd n →
    ∀ p a h t : ℕ, p.Prime → p%4=1 → 5≤a → a%4=1 → 1<h → 3 ∣ h →
    (∀ s ∈ h.primeFactors, s=3 ∨ s^2 ∣ h) → h.Coprime t → Squarefree t → ¬3 ∣ t →
    p.Coprime (h*t) → n=p^a*(h*t)^2 → p^a<sigma 1 ((h*t)^2) →
    let C := sigma 1 (p^a*h^2)
    let N := 2*(p^a*h^2)
    let j := C.primeFactors.card+N.factorization 3
    t.primeFactors.card ≤ j →
    (fun x : ℕ => ∏ s ∈ ((C*sigma 1 (x^2))/Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, s)^[j] 1 = t →
    C*sigma 1 (t^2) ≠ N*t^2

/- Without 3 the initial prime is at most twice the support size.
    Every candidate has a fourth power outside its special block and the
    product of its simple squares is a single reduced numerator. -/
def H2 : Prop :=
  ∀ k z b : ℕ, ∀ L : List ℕ,
    let H := (2*k+1)^(2^(k*2))
    8≤k → z.Prime → 5≤z → z≤2*k →
    2 ≤ b → 2^b ≤ H → L.length+2=k → (∀ j ∈ L, 2 ≤ j ∧ 2^j≤H) →
    let u := L.foldl (fun x j => x*((sigma 1 x/Nat.gcd (sigma 1 x) (2*x)).minFac)^j) (z^b)
    let D := 2*u-sigma 1 u
    let q := 2*u/D
    let e := Nat.log q (sigma 1 u/(2*u%D))
    0<D → 0<2*u%D → q.Prime → 2≤e → u.Coprime q →
    ∀ n : ℕ, n=u*q^e → 2*n≤H → n.primeFactors.card=k → Odd n → ¬3 ∣ n →
    ∀ p a h t : ℕ, p.Prime → p%4=1 → 5≤a → a%4=1 → 1<h →
    (∀ s ∈ h.primeFactors, s^2 ∣ h) → h.Coprime t → Squarefree t →
    (∀ s ∈ t.primeFactors, s%3=2) → p.Coprime (h*t) → n=p^a*(h*t)^2 →
    p^a<sigma 1 ((h*t)^2) →
    let C := sigma 1 (p^a*h^2)
    let N := 2*(p^a*h^2)
    t^2=C/Nat.gcd C N → C*sigma 1 (t^2) ≠ N*t^2

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a386428.main := by
  intro h1 h2 n hn hperfect
  obtain ⟨p,j,r,m,ho,hn,hp,hp',hj,hr,hc⟩ := hn
  let a := 1+4*j
  have hp4 : p%4=1 := by omega
  have ha4 : a%4=1 := by unfold a;omega
  have ha : 5≤a := by unfold a;omega
  have hp5 : 5≤p := by have := hp.two_le;omega
  change n=p^a*r^2 at hn
  have hn1 : 1<n := by
    rw [hn]
    exact (one_lt_pow₀ hp.one_lt (show a ≠ 0 by omega)).trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0<r) 2))
  have he : sigma 1 n=2*n := by
    rw [sigma_one_apply];exact (Nat.perfect_iff_sum_divisors_eq_two_mul ho.pos).mp hperfect
  have hro := ho.of_dvd_nat (show r ∣ n by rw [hn];exact dvd_mul_of_dvd_right (dvd_pow_self _ two_ne_zero) _)
  have he' := he
  rw [hn,isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left a).pow_right 2),← mul_assoc] at he'
  have hgt := nontrivial_rest hp hp4 ha ha4 hr hro hc he'
  obtain ⟨h,t,hh,ht,h3t,hct,rfl,hcore⟩ := split_core hro.pos
  let C := sigma 1 (p^a*h^2)
  let N := 2*(p^a*h^2)
  have hc0 : 0<C := sigpos105 (by positivity)
  have hn0 : 0<N := by unfold N;positivity
  have hprod : C*sigma 1 (t^2)=N*t^2 := by
    have hx : n=p^a*h^2*t^2 := by rw [hn,mul_pow,mul_assoc]
    have hco := (((hc.of_dvd_right (dvd_mul_left t h)).pow_left a).mul_left (hct.pow_left 2)).pow_right 2
    unfold C N
    rw [← isMultiplicative_sigma.map_mul_of_coprime hco,mul_assoc 2,← hx,he]
  obtain ⟨hH,b,L,hb,hbH,hl,hL,hd,hm,hq,heq,huq,hx⟩ := word105 hn hp ha hr hc ho he
  have hz := Nat.minFac_prime hn1.ne'
  have hzodd := ho.of_dvd_nat (Nat.minFac_dvd n)
  by_cases h3 : 3 ∣ n
  · have hz3 : n.minFac=3 := by
      have := Nat.minFac_le_of_dvd (by decide : 1<3) h3
      have := hz.two_le
      rw [Nat.odd_iff] at hzodd
      omega
    have h3h : 3 ∣ h := by
      rw [hn] at h3
      have hnp : ¬3 ∣ p := fun h => by have := hp.eq_one_or_self_of_dvd 3 h;omega
      have ht' := Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp h3).resolve_left
        (fun d => hnp (Nat.prime_three.dvd_of_dvd_pow d)))
      exact (Nat.prime_three.dvd_mul.mp ht').resolve_right h3t
    have hbudget := tail_budget ht h3t hc0 hn0 hprod
    have hrec := recover_tail ht h3t hn0 hprod hbudget
    have hf := h1 _ b L hb hbH hl hL
    rw [hz3] at hd hm hq heq huq hx
    exact hf hd hm hq heq huq n hx hH rfl ho p a h t hp hp4 ha ha4
      (lt_of_lt_of_le (by decide : 1<3) (Nat.le_of_dvd hh h3h)) h3h hcore hct ht h3t hc hn hgt hbudget hrec hprod
  have h3h : ¬3 ∣ h := fun h3h => h3 (h3h.trans ((dvd_mul_right h t).trans
    (hn.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self (h*t) two_ne_zero) _)))
  have h3N : ¬3 ∣ N := by
    intro hdiv
    have hneg : ¬ 3 ∣ 2 := by decide
    have hd' := (Nat.prime_three.dvd_mul.mp hdiv).resolve_left hneg
    apply h3
    rw [hn,mul_pow,← mul_assoc]
    exact dvd_mul_of_dvd_left hd' _
  obtain ⟨hfree,hres⟩ := free105 ht h3t hn0 h3N hprod
  have hh1 : 1<h := by
    by_contra! hle
    have hdiv : t^2 ∣ C := hfree.symm ▸ Nat.div_dvd_of_dvd (Nat.gcd_dvd_left C N)
    unfold C at hdiv
    rw [show h=1 by omega] at hdiv he' hgt hro
    simp only [one_mul,one_pow,mul_one] at hdiv he' hgt hro
    exact heavy105 hp hro hgt hdiv he'
  have hz5 : 5≤n.minFac := by
    have := hz.two_le
    have hne : n.minFac ≠ 3 := fun h => h3 (h ▸ Nat.minFac_dvd n)
    rw [Nat.odd_iff] at hzodd
    omega
  exact h2 _ n.minFac b L (eight_without_three ho hn1 he h3) hz hz5 (small_first ho hn1 he)
    hb hbH hl hL hd hm hq heq huq n hx hH rfl ho h3 p a h t hp hp4 ha ha4 hh1
    (fun s hs => (hcore s hs).resolve_left (fun he => h3h (he ▸ Nat.dvd_of_mem_primeFactors hs)))
    hct ht hres hc hn hgt hfree hprod

end OMA.R_oeis_a386428_R1

