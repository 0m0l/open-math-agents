import OMAReductions.R_oeis_a246907_R1_H2_R2

/-!
# The composite argument in A246907

Credit @William7743 for the parent (#176428), and @shakayami for the
odd square observation in the alternate reduction. Compare @marksbuild #255367 on
prime squares. We adapt the simultaneous product bound from our A061652
(#271943) to a bilinear equation with a nonzero constant term.

Write A=2^k, M=2A−1, S=σ(v), m=Av+MS, T=σ(m)=3Av. Then u=v/S and
z=m/T satisfy 3Auz=Au+M. Approximate both using the same product
threshold. Integer separation gives the exact relation for the two
approximants x/y and X/Y. Here y is odd and Y divides mT. Consequently
A divides Y with odd quotient. Dividing by A makes xX odd, so neither
approximation uses a limiting factor. Increasing either rational then
breaks the relation, forcing both products to be exact.

This bounds ST at fixed k and total support. Exactly one factor of 3
is available in T, distinguishing two explicit local tests. Their
uniform exclusions remain open.
-/
namespace OMA.R_oeis_a246907_R1_H2_R2_H2_R1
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
private lemma odd79 {k M m v x y X Y : ℕ} (hk : 0 < k)
    (hM : Odd M) (hm : Odd m) (hv : Odd v) (hy : Odd y)
    (hd : Y ∣ m*(3*((2^k)*v))) (h : 3*(2^k)*(x*X) = (2^k)*x*Y + M*y*Y) : Odd x ∧ Odd X := by
  let A := 2^k
  have ha : 0 < A := by dsimp [A];positivity
  have he : Even A := even_two.pow_of_ne_zero hk.ne'
  have hc : Nat.Coprime (2^k) (M*y) := by
    exact (Nat.coprime_two_left.mpr (hM.mul hy)).pow_left k
  have had : A ∣ M*y*Y := (Nat.dvd_add_right (dvd_mul_of_dvd_left
    (dvd_mul_right A x) Y)).mp (h ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨w,hw⟩ := hc.dvd_of_dvd_mul_left had
  have hw' : Odd w := by
    rw [hw, show m*(3*(A*v)) = A*(m*(3*v)) by ring] at hd
    exact (hm.mul ((show Odd 3 by decide).mul hv)).of_dvd_nat ((Nat.mul_dvd_mul_iff_left ha).mp hd)
  have hh : 3*(x*X) = x*Y + M*y*w := by
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [hw] at h ⊢
    unfold A
    linarith only [h]
  have ho : Odd (3*(x*X)) := by
    rw [hh,hw]
    exact ((he.mul_right w).mul_left x).add_odd ((hM.mul hy).mul hw')
  have ho' := ho.of_dvd_nat (dvd_mul_left (x*X) 3)
  exact ⟨ho'.of_dvd_nat (dvd_mul_right _ _),ho'.of_dvd_nat (dvd_mul_left _ _)⟩

set_option maxHeartbeats 550000 in
private lemma exact79 {A M m v S T x y X Y : ℕ} (hM : 0 < M) (hv : 0 < v) (hy : 0 < y)
    (hY : 0 < Y) (hm : m=A*v+M*S) (ht : T=3*(A*v))
    (hn : v*y ≤ x*S ∧ (v*y=x*S → y=S)) (hz : m*Y ≤ X*T ∧ (m*Y=X*T → Y=T))
    (h : 3*A*(x*X)=A*x*Y+M*y*Y) : y*Y=S*T := by
  have hdiff : x*(X*T)+M*Y*(x*S) = x*(m*Y)+M*Y*(v*y) := by
    rw [hm,ht]
    linarith only [congrArg (fun z => z*v) h]
  have hn' := Nat.mul_le_mul_left (M*Y) hn.1
  have hz' := Nat.mul_le_mul_left x hz.1
  have hn0 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hM hY) (show M*Y*(v*y)=M*Y*(x*S) by omega)
  have hx' : 0 < x := by by_contra! hle;have := hn.1;rw [show x=0 by omega,zero_mul] at this;exact (Nat.mul_pos hv hy).not_ge this
  have hz0 := Nat.eq_of_mul_eq_mul_left hx' (show x*(m*Y)=x*(X*T) by omega)
  rw [hn.2 hn0,hz.2 hz0]

set_option maxHeartbeats 550000 in
private lemma force79 {x y X Y v S m T A M U a b : ℕ}
    (hv : 0 < v) (hs : v ≤ S) (hm : m=A*v+M*S) (ht : T=3*(A*v))
    (ha : 0 < A) (hu : 0 < U) (hy : 0 < y) (hY : 0 < Y) (hXY : X ≤ Y)
    (hb : (4*A*(a+b)+1)*(y*Y) ≤ U)
    (he : |(x:ℚ)/y - (v:ℚ)/S| ≤ (a:ℚ)/U)
    (hf : |(X:ℚ)/Y - (m:ℚ)/T| ≤ (b:ℚ)/U) :
    3*A*(x*X)=A*x*Y+M*y*Y := by
  have hS := hv.trans_le hs
  have hA : (0:ℚ) < A := by positivity
  have hT : 0 < T := by rw [ht];positivity
  have hp := mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hs))
    (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) he hf
  have hid : 3*(A:ℚ)*((v:ℚ)/S*(m/T)) = A*(v/S:ℚ)+M := by
    rw [hm,ht];push_cast;field_simp
  have hgap : |3*(A:ℚ)*(x/y*(X/Y))- (A*(x/y)+M)| ≤ 4*A*((a+b:ℚ)/U) := by
    rw [show 3*(A:ℚ)*(x/y*(X/Y))- (A*(x/y)+M) =
      3*A*(x/y*(X/Y)-(v/S)*(m/T))-A*(x/y-v/S) by linarith only [hid]]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : 0 < 3*(A:ℚ)),abs_mul (A:ℚ),abs_of_pos hA,add_div]
    have h1 := mul_le_mul_of_nonneg_left hp (show 0 ≤ 3*(A:ℚ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left he hA.le
    linarith only [h1,h2,show 0 ≤ (A:ℚ)*(b/U) by positivity]
  have hit : |3*(A:ℚ)*(x*X)-(A*x*Y+M*y*Y)| < 1 := by
    rw [show 3*(A:ℚ)*(x*X)-(A*x*Y+M*y*Y) =
      (3*A*(x/y*(X/Y))-(A*(x/y)+M))*(y*Y) by field_simp,abs_mul,
      abs_of_pos (by positivity : 0 < (y:ℚ)*Y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show 4*A*(a+b)*(y*Y)<U by nlinarith only [hb,Nat.mul_pos hy hY])
  obtain ⟨hl,hr⟩ := abs_lt.mp hit
  have h1 : 3*A*(x*X)<A*x*Y+M*y*Y+1 := by
    exact_mod_cast (show 3*(A:ℚ)*(x*X)<A*x*Y+M*y*Y+1 by linarith only [hr])
  have h2 : A*x*Y+M*y*Y<3*A*(x*X)+1 := by
    exact_mod_cast (show (A:ℚ)*x*Y+M*y*Y<3*A*(x*X)+1 by linarith only [hl])
  omega

set_option maxHeartbeats 550000 in
private lemma both79 {n m M j U : ℕ} (hn : Odd n) (hm : Odd m) (hs : Odd (sigma 1 n))
    (hM : Odd M) (hj : 0 < j) (he : m=2^j*n+M*sigma 1 n) (ht : sigma 1 m=3*(2^j*n))
    (hu : 0 < U)
    (hbound : (4*2^j*(n.primeFactors.card+m.primeFactors.card)+1)*
      ((∏ p ∈ n.primeFactors, (if p ≤ U then p else 1)*(if sigma 1 (p^n.factorization p) ≤ U then sigma 1 (p^n.factorization p) else 1))*
       (∏ p ∈ m.primeFactors, (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1))) ≤ U) :
    sigma 1 n*sigma 1 m ≤ U := by
  have hle : n ≤ sigma 1 n := by
    rw [sigma_one_apply]
    exact single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,hn.pos.ne'⟩)
  obtain ⟨x,y,hy,_,hdy,hwy,hg,hord⟩ := super_product hn.pos hn hu
  obtain ⟨X,Y,hY,hXY,hdY,hwY,hG,hOrd⟩ := super_product hm.pos hm hu
  have hden := (Nat.mul_le_mul_left _ (Nat.mul_le_mul hwy hwY)).trans hbound
  have h := force79 hn.pos hle he ht (by positivity) hu hy hY hXY hden hg hG
  rw [ht] at hdY
  obtain ⟨ho,hO⟩ := odd79 hj hM hm hn ((hn.mul hs).of_dvd_nat hdy) hdY h
  rw [← exact79 hM.pos hn.pos hy hY he ht (hord ho) (hOrd hO) h]
  exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hden

set_option maxHeartbeats 550000 in
private lemma joint79 {n m M j : ℕ} (hn : Odd n) (hm : Odd m) (hs : Odd (sigma 1 n))
    (hM : Odd M) (hj : 0 < j) (he : m=2^j*n+M*sigma 1 n) (ht : sigma 1 m=3*(2^j*n)) :
    let k := n.primeFactors.card+m.primeFactors.card
    sigma 1 n*sigma 1 m ≤ (4*2^j*k+1)^(2^(k*2)) := by
  let k := n.primeFactors.card+m.primeFactors.card
  let w (m : ℕ) (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  let s (m : ℕ) := m.primeFactors ×ˢ (univ : Finset Bool)
  have hw (m : ℕ) (i : ℕ × Bool) (hi : i ∈ s m) : 0 < w m i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  have hw' (i) (hi : i ∈ (s n).disjSum (s m)) : 0 < Sum.elim (w n) (w m) i := by
    cases i with
    | inl i => exact hw n i (by simpa using hi)
    | inr i => exact hw m i (by simpa using hi)
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (4*2^j*k+1) _ hw' 1 Nat.one_pos
  rw [mul_one,card_disjSum] at hmax
  simp only [s,card_product,show (univ : Finset Bool).card = 2 by decide,← add_mul] at hmax
  refine le_trans (both79 hn hm hs hM hj he ht (lt_of_lt_of_le (by positivity) hU) ?_) hmax
  rw [mul_one,prod_disjSum] at hprod
  simp only [s,prod_product,Fintype.prod_bool,Sum.elim_inl,Sum.elim_inr,w,if_true,if_false,
    Bool.false_eq_true] at hprod
  simpa only [k,mul_comm (if sigma 1 _ ≤ U then sigma 1 _ else 1)] using hprod

-- The sum parity argument adapts @para1lel's odd_sigma_square for oeis-a339599.R1.H2.R1.
set_option maxHeartbeats 550000 in
private lemma super_geom_odd {p : ℕ} (hp : Odd p) (a : ℕ) :
    Odd (∑ i ∈ range (a + 1), p ^ i) ↔ Even a := by
  rw [odd_sum_iff_odd_card_odd, filter_eq_self.mpr (fun i _ => hp.pow),
    card_range, Nat.odd_add_one, Nat.not_odd_iff_even]

set_option maxHeartbeats 550000 in
private lemma super_square {n : ℕ} (hn : Odd n) (hs : Odd (sigma 1 n)) : IsSquare n := by
  rw [sigma_one_apply, Nat.sum_divisors hn.pos.ne'] at hs
  rw [Nat.prod_primeFactors_pow_factorization hn.pos.ne']
  refine isSquare_prod _ fun p hp => ?_
  have ho := hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  exact ((super_geom_odd ho _).mp (hs.of_dvd_nat (dvd_prod_of_mem _ hp))).isSquare_pow p


set_option maxHeartbeats 550000 in
private lemma pair79 {k v m : ℕ} (hk : 0 < k) (hv : 1 < v) (ho : Odd v)
    (hm : m = 2^k*v + (2*2^k-1)*sigma 1 v)
    (hp : ∀ p q : ℕ, 1 < p → p ∣ v → 1 < q → q ∣ m →
      (2^k+(2*2^k-1))*p + (2*2^k-1)*(q+1) ≤ p*q) :
    Odd m ∧ Odd (sigma 1 v) ∧ (∀ p : ℕ, 1 < p → p ∣ v → 2*2^k-1 < p) ∧
      (∀ q : ℕ, 1 < q → q ∣ m → 3*2^k-1 < q) := by
  have ha : 2 ≤ 2^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hm1 : 1 < m := by
    have := Nat.le_mul_of_pos_right (2^k) ho.pos
    omega
  have hq : ∀ q : ℕ, 1 < q → q ∣ m → 3*2^k-1 < q := by
    intro q hq1 hqm
    have h := hp v q hv (dvd_refl _) hq1 hqm
    have hpos := Nat.mul_pos (show 0 < 2*2^k-1 by omega) (Nat.succ_pos q)
    rw [mul_comm _ v] at h
    rw [show 3*2^k-1 = 2^k+(2*2^k-1) by omega]
    exact lt_of_mul_lt_mul_left ((Nat.lt_add_of_pos_right hpos).trans_le h) (Nat.zero_le _)
  have hmo : Odd m := by
    rw [Nat.odd_iff]
    by_contra h
    have := hq 2 (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  refine ⟨hmo, ?_, ?_, hq⟩
  · have hd : 2 ∣ m + sigma 1 v := by
      rw [hm, add_assoc, ← add_one_mul, Nat.sub_add_cancel (by omega)]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self 2 hk.ne') _)
        (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _)
    rw [Nat.odd_iff] at hmo ⊢
    omega
  · intro p hp1 hpv
    have h := hp p m hp1 hpv hm1 (dvd_refl _)
    rw [mul_add, mul_one] at h
    exact lt_of_mul_lt_mul_right (by omega : (2*2^k-1)*m < p*m) (Nat.zero_le _)

set_option maxHeartbeats 550000 in
private lemma geom_dvd79 (p : ℕ) {a b : ℕ} (hab : a ∣ b) :
    (∑ i ∈ range a, p^i) ∣ ∑ i ∈ range b, p^i := by
  obtain ⟨k, rfl⟩ := hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    simp only [pow_add, ← mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

set_option maxHeartbeats 550000 in
private lemma two_mod_three79 {p : ℕ} (hp : p.Prime) (h2 : p % 3 = 2) (e : ℕ) :
    (p^e ≡ 1 [MOD 3] ∧ ¬ 3 ∣ sigma 1 (p^e)) ∨
    (p^e ≡ 2 [MOD 3] ∧ Odd e ∧ p+1 ∣ sigma 1 (p^e)) := by
  have hp2 : p ≡ 2 [MOD 3] := h2
  have hs : p^2 ≡ 1 [MOD 3] := (hp2.pow 2).trans (by decide)
  have hd (n : ℕ) (hn : 2 ∣ n) : p+1 ∣ ∑ i ∈ range n, p^i := by
    simpa only [geom_sum_two] using geom_dvd79 p hn
  rw [sigma_one_apply_prime_pow hp]
  obtain ⟨k, hk⟩ := Nat.even_or_odd' e
  have hk1 : p^(2*k) ≡ 1 [MOD 3] := by
    rw [pow_mul]
    simpa only [one_pow] using hs.pow k
  rcases hk with rfl | rfl
  · refine Or.inl ⟨hk1, ?_⟩
    have h0 : 3 ∣ ∑ i ∈ range (2*k), p^i :=
      dvd_trans (show 3 ∣ p+1 by omega) (hd _ (dvd_mul_right _ _))
    rw [sum_range_succ]
    have h1 := h0.modEq_zero_nat.add hk1
    rw [zero_add] at h1
    exact fun h => (by decide : ¬ 3 ∣ 1) ((h1.dvd_iff dvd_rfl).mp h)
  · refine Or.inr ⟨?_, ⟨k, rfl⟩, hd _ (by omega)⟩
    rw [pow_succ]
    simpa only [one_mul] using hk1.mul hp2

set_option maxHeartbeats 550000 in
private lemma three79 {m : ℕ} (hm : Odd m) (h3 : ¬ 3 ∣ m) (hs : 3 ∣ sigma 1 m)
    (h9 : ¬ 9 ∣ sigma 1 m) :
    (m%3=2 ∧ ∃ q ∈ m.primeFactors, q%3=2 ∧ Odd (m.factorization q) ∧ q+1 ∣ sigma 1 m) ∨
    (m%3=1 ∧ ∃ q ∈ m.primeFactors, q%3=1 ∧ m.factorization q%3=2 ∧ q^2+q+1 ∣ sigma 1 m) := by
  have hm0 : m ≠ 0 := by obtain ⟨k, hk⟩ := hm; omega
  have hres (p : ℕ) (hp : p ∈ m.primeFactors) : p%3=1 ∨ p%3=2 := by
    have hn : ¬ 3 ∣ p := fun h => h3 (h.trans (Nat.dvd_of_mem_primeFactors hp))
    omega
  let f := fun p => sigma 1 (p^m.factorization p)
  have hf : (∏ p ∈ m.primeFactors, f p) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm0).symm
  obtain ⟨q, hq, hq3⟩ := Nat.prime_three.prime.exists_mem_finset_dvd
    (show 3 ∣ ∏ p ∈ m.primeFactors, f p by rwa [hf])
  have hsplit := (mul_prod_erase _ f hq).trans hf
  have hd : f q ∣ sigma 1 m := ⟨_, hsplit.symm⟩
  have hrest : ¬ 3 ∣ ∏ p ∈ m.primeFactors.erase q, f p := by
    intro h
    apply h9
    rw [← hsplit]
    exact mul_dvd_mul hq3 h
  have hmq : m ≡ q^m.factorization q [MOD 3] := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    apply Nat.prod_modEq_single (fun h => (h hq).elim)
    intro p hp hne
    rcases hres p hp with h1 | h2
    · simpa only [one_pow] using (show p ≡ 1 [MOD 3] from h1).pow (m.factorization p)
    rcases two_mod_three79 (Nat.prime_of_mem_primeFactors hp) h2 (m.factorization p) with
      h | ⟨_, _, h⟩
    · exact h.1
    exact (hrest ((dvd_trans (show 3 ∣ p+1 by omega) h).trans
      (dvd_prod_of_mem f (mem_erase.mpr ⟨hne, hp⟩)))).elim
  have hqp := Nat.prime_of_mem_primeFactors hq
  rcases hres q hq with h1 | h2
  · have hq1 : q ≡ 1 [MOD 3] := h1
    have hpow : q^m.factorization q ≡ 1 [MOD 3] := by
      simpa only [one_pow] using hq1.pow (m.factorization q)
    have hsum : f q ≡ m.factorization q + 1 [MOD 3] := by
      dsimp only [f]
      rw [sigma_one_apply_prime_pow hqp]
      simpa only [one_geom_sum, Nat.cast_id] using
        (Nat.ModEq.sum (s := range (m.factorization q + 1)) (f := fun i => q^i)
          (g := fun i => (1 : ℕ)^i) fun i _ => hq1.pow i)
    have he : 3 ∣ m.factorization q + 1 := (hsum.dvd_iff dvd_rfl).mp hq3
    refine Or.inr ⟨hmq.trans hpow, q, hq, h1, by omega, dvd_trans ?_ hd⟩
    dsimp only [f]
    rw [sigma_one_apply_prime_pow hqp]
    have hg := geom_dvd79 q he
    rw [show (3 : ℕ) = 2+1 from rfl, sum_range_succ, geom_sum_two,
      add_comm (q+1), ← add_assoc] at hg
    exact hg
  · rcases two_mod_three79 hqp h2 (m.factorization q) with ⟨_, h⟩ | ⟨hpow, ho, h⟩
    · exact (h hq3).elim
    exact Or.inl ⟨hmq.trans hpow, q, hq, h2, ho, h.trans hd⟩

/- After cancelling three, the size of `q` forces a nontrivial odd divisor of `v`. -/
set_option maxHeartbeats 550000 in
private lemma large79 {k v q : ℕ} (ho : Odd q) (h2 : q%3=2) (hbig : 3*2^k-1 < q)
    (hd : q+1 ∣ 3*(2^k*v)) (hp : ∀ p : ℕ, 1 < p → p ∣ v → 2*2^k-1 < p) (hv : Odd v) :
    ∃ j d : ℕ, 0 < j ∧ j ≤ k ∧ d ∣ v ∧ 2*2^k < d ∧ q+1=3*2^j*d := by
  have h3 : 3 ∣ q+1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨n,hn⟩ := h3
  rw [hn] at hd
  obtain ⟨a,d,ha,hdv,rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd)
  obtain ⟨j,hjk,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  rw [← mul_assoc] at hn
  have hod := Nat.odd_iff.mp (hv.of_dvd_nat hdv)
  refine ⟨j,d,?_,hjk,hdv,?_,hn⟩
  · by_contra! hj
    rw [Nat.eq_zero_of_le_zero hj,pow_zero,mul_one] at hn
    have := Nat.odd_iff.mp ho
    omega
  · have hd1 : 1 < d := by
      by_contra! h
      have hle := Nat.mul_le_mul_left (3*2^j) h
      rw [mul_one] at hle
      have : (2:ℕ)^j ≤ 2^k := Nat.pow_le_pow_right (by decide) hjk
      omega
    have := hp d hd1 hdv
    omega

/-- The block supplying three has odd exponent and q+1=3·2^j·d. -/
def H1 : Prop := ∀ k w : ℕ, 0 < k → 1 < w → Odd w →
  let A := 2^k
  let v := w^2
  let S := sigma 1 v
  let m := A*v+(2*A-1)*S
  let r := v.primeFactors.card + m.primeFactors.card
  (∀ p : ℕ, 1 < p → p ∣ v → 2*A-1 < p) →
  (∀ q : ℕ, 1 < q → q ∣ m → 3*A-1 < q) →
  S*(3*(A*v)) ≤ (4*A*r+1)^(2^(r*2)) → ¬m.Prime → m%3=2 →
  (∃ q ∈ m.primeFactors, Odd (m.factorization q) ∧
    ∃ j d : ℕ, 0 < j ∧ j ≤ k ∧ d ∣ v ∧ 2*A < d ∧ q+1=3*2^j*d) →
  sigma 1 m ≠ 3*(A*v)

/-- The block supplying three contains the cyclotomic factor q²+q+1. -/
def H2 : Prop := ∀ k w : ℕ, 0 < k → 1 < w → Odd w →
  let A := 2^k
  let v := w^2
  let S := sigma 1 v
  let m := A*v+(2*A-1)*S
  let r := v.primeFactors.card + m.primeFactors.card
  (∀ p : ℕ, 1 < p → p ∣ v → 2*A-1 < p) →
  (∀ q : ℕ, 1 < q → q ∣ m → 3*A-1 < q) →
  S*(3*(A*v)) ≤ (4*A*r+1)^(2^(r*2)) → ¬m.Prime → m%3=1 →
  (∃ q ∈ m.primeFactors, q%3=1 ∧ m.factorization q%3=2 ∧ q^2+q+1 ∣ 3*v) →
  sigma 1 m ≠ 3*(A*v)

theorem main : H1 → H2 → OMA.R_oeis_a246907_R1_H2_R2.H2 := by
  intro h₁ h₂ k v hk hv ho A M m hnp hp he
  obtain ⟨hm,hs,hl,hr⟩ := pair79 hk hv ho (m:=m) rfl hp
  have ha : 2 ≤ 2^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hM : Odd M := ⟨A-1,by unfold M A; omega⟩
  have hn3 : ¬ 3 ∣ v := fun h => by have := hl 3 (by decide) h;omega
  have hm3 : ¬ 3 ∣ m := fun h => by have := hr 3 (by decide) h;omega
  have hn9 : ¬ 9 ∣ sigma 1 m := by
    rw [he]
    intro h
    have h3 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) (show 3*3 ∣ 3*(A*v) from h)
    exact (Nat.prime_three.dvd_mul.mp h3).elim
      (fun hh => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hh)) hn3
  have hj := joint79 ho hm hs hM hk rfl he
  rw [he] at hj
  obtain ⟨w,hw⟩ := super_square ho hs
  rw [← sq] at hw
  have hw' : Odd w := ho.of_dvd_nat (hw.symm ▸ dvd_pow_self _ (by decide : 2 ≠ 0))
  have hw1 : 1 < w := by nlinarith
  have h3 := three79 hm hm3 (by rw [he];exact dvd_mul_right _ _) hn9
  subst v
  rcases h3 with ⟨hh,q,hq,h2,heq,hd⟩ | ⟨hh,q,hq,h1,heq,hd⟩
  · have hqd := Nat.dvd_of_mem_primeFactors hq
    rw [he] at hd
    have hbig := hr q (Nat.prime_of_mem_primeFactors hq).one_lt hqd
    exact h₁ k w hk hw1 hw' hl hr hj hnp hh
      ⟨q,hq,heq,large79 (hm.of_dvd_nat hqd) h2 hbig hd hl ho⟩ he
  · have hqo := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    have hodd : Odd (q^2+q+1) := (hqo.pow.add_odd hqo).add_one
    rw [he, mul_left_comm] at hd
    have hd' := ((Nat.coprime_two_left.mpr hodd).symm.pow_right k).dvd_of_dvd_mul_left hd
    exact h₂ k w hk hw1 hw' hl hr hj hnp hh ⟨q,hq,h1,heq,hd'⟩ he

end OMA.R_oeis_a246907_R1_H2_R2_H2_R1

