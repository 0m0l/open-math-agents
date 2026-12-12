import OMAReductions.R_oeis_a114888_R1

/-!
# Odd multiperfect numbers with two prime-sum divisors

Credit to Sven Simon (OEIS A114888), @luciusacarr and @Value-DD (#129864).
The separation and iteration arguments adapt @para1lel #276023 and #270161.

Write n=h t, with h the product of all repeated prime powers and t squarefree
and coprime to h. Let k count the distinct primes of h. Both the support size
and total multiplicity are odd. In particular the multiplier K is even.
The simple primes consume one dyadic factor each, so K ≤ 2k+2.

Only the odd part b of K is needed to reconstruct t. Overestimate the dyadic
part in the denominator of σ(h)σ(x)/(K h) and iterate the resulting reduced
numerator from x=1. At a fixed point the missing odd cofactor s must divide
σ(s), because all excess powers of two cancel. This forces s=1.

Both searches have an explicit finite range at each k. Uniform boundedness
of the successful k remains open for b=1 and for odd b>1.
-/

namespace OMA.R_oeis_a114888_R1_H1_R1
open Finset ArithmeticFunction

/- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
set_option maxHeartbeats 750000 in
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

set_option maxHeartbeats 750000 in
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

set_option maxHeartbeats 750000 in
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
set_option maxHeartbeats 750000 in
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

set_option maxHeartbeats 750000 in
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

set_option maxHeartbeats 750000 in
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

set_option maxHeartbeats 750000 in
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

set_option maxHeartbeats 750000 in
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

set_option maxHeartbeats 750000 in
private lemma cap91 {n k K : ℕ} (ho : Odd n) (hk : 0<K) (he : sigma 1 n = K*n)
    (hj : n.primeFactors.card ≤ 2*k+1) (hm : K ≤ 2*k+2) :
    n ≤ ((2*k+2)*(2*k+1)+1)^(2^((2*k+1)*2)) := by
  have h := integral_bound ho hk he
  refine (Nat.le_mul_of_pos_left n hk).trans ((le_of_eq he.symm).trans (h.trans ?_))
  gcongr
  all_goals omega

set_option maxHeartbeats 750000 in
private lemma finite91 {S : Set ℕ} {B : ℕ}
    (h : ∀ n ∈ S, ∃ k ≤ B, n ≤ ((2*k+2)*(2*k+1)+1)^(2^((2*k+1)*2))) : S.Finite := by
  apply (Set.finite_Iic (((2*B+2)*(2*B+1)+1)^(2^((2*B+1)*2)))).subset
  intro n hn
  obtain ⟨k,hk,hc⟩ := h n hn
  apply Set.mem_Iic.mpr
  refine hc.trans ?_
  gcongr
  all_goals omega

-- Adapted from @para1lel #276664 (shape87), extracting primes of exponent one.
set_option maxHeartbeats 750000 in
private lemma split91 {n : ℕ} (hn : 0 < n) :
    ∃ h t : ℕ, n = h*t ∧ 0 < h ∧ Squarefree t ∧ h.Coprime t ∧
      (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) ∧
      n.primeFactors.card = h.primeFactors.card + t.primeFactors.card := by
  let S := n.primeFactors.filter fun p => n.factorization p = 1
  let t := ∏ p ∈ S, p
  have hp (p) (u : p ∈ S) := Nat.prime_of_mem_primeFactors (mem_filter.mp u).1
  have hs : t.primeFactors = S := Nat.primeFactors_prod hp
  have hd : t ∣ n := (prod_dvd_prod_of_subset S n.primeFactors (fun p => p)
    (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  obtain ⟨h, he⟩ := hd
  have hy : n = h*t := he.trans (mul_comm _ _)
  have hh := Nat.pos_of_dvd_of_pos (show h ∣ n from ⟨t, hy⟩) hn
  have ht := Nat.pos_of_dvd_of_pos (show t ∣ n from ⟨h, he⟩) hn
  have hf (p) (ph : p ∈ h.primeFactors) : p ∉ t.primeFactors ∧ 2 ≤ h.factorization p := by
    have pn := Nat.primeFactors_mono (show h ∣ n from ⟨t, hy⟩) hn.ne' ph
    have pt : t.factorization p ≠ 0 ↔ n.factorization p = 1 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization, hs, mem_filter, and_iff_right pn]
    have pf : h.factorization p ≠ 0 := Finsupp.mem_support_iff.mp ph
    have pe : n.factorization p = h.factorization p + t.factorization p := by
      rw [hy, Nat.factorization_mul hh.ne' ht.ne', Finsupp.add_apply]
    rw [← Nat.support_factorization t, Finsupp.mem_support_iff]
    omega
  have hc := (Nat.disjoint_primeFactors hh.ne' ht.ne').mp
    (disjoint_left.mpr fun {p} u => (hf p u).1)
  refine ⟨h, t, hy, hh, ?_, hc, fun p u => (hf p u).2, ?_⟩
  · exact squarefree_prod_of_pairwise_isCoprime (fun p u q v hne =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p u) (hp q v)).mpr hne))
      (fun p u => (hp p u).squarefree)
  · rw [hy, hc.primeFactors_mul, card_union_of_disjoint hc.disjoint_primeFactors]

set_option maxHeartbeats 750000 in
private lemma sums91 {n h t K : ℕ} (ho : Odd n) (he : sigma 1 n = K*n) (hn : n = h*t)
    (hc : h.Coprime t) (hs : Squarefree t) (hd : n.primeFactorsList.sum ∣ n)
    (hf : (∑ p ∈ n.primeFactors, p) ∣ n) :
    Even K ∧ Odd n.primeFactors.card ∧ Odd n.primeFactorsList.length ∧
    (h.primeFactorsList.sum + ∑ p ∈ t.primeFactors, p) ∣ h*t ∧
    ((∑ p ∈ h.primeFactors, p) + ∑ p ∈ t.primeFactors, p) ∣ h*t := by
  have hl := ho.of_dvd_nat hd
  rw [← List.ofFn_get n.primeFactorsList, Fin.sum_ofFn, odd_sum_iff_odd_card_odd,
    filter_eq_self.mpr (fun i _ => ho.of_dvd_nat (Nat.dvd_of_mem_primeFactorsList
      (List.get_mem _ i))), card_univ, Fintype.card_fin] at hl
  have hf' := ho.of_dvd_nat hf
  rw [odd_sum_iff_odd_card_odd, filter_eq_self.mpr
    (fun _ hp => ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))] at hf'
  refine ⟨Nat.not_odd_iff_even.mp ?_, hf', hl, ?_, ?_⟩
  · intro hK
    apply Nat.not_even_iff_odd.mpr hl
    have hσ : Odd (sigma 1 n) := he.symm ▸ hK.mul ho
    -- Adapted from @para1lel #269425, odd_sigma_square, tracking total multiplicity.
    clear * - ho hσ
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero | one => simp
    | prime_pow p e hp he =>
      have hpo := (Nat.odd_pow_iff he.ne').mp ho
      rw [sigma_one_apply_prime_pow hp, odd_sum_iff_odd_card_odd,
        filter_eq_self.mpr (fun _ _ => hpo.pow), card_range, Nat.odd_add_one] at hσ
      simpa only [hp.primeFactorsList_pow, List.length_replicate] using Nat.not_odd_iff_even.mp hσ
    | coprime a b _ _ hab ha hb =>
      rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at hσ
      rw [Nat.odd_mul] at ho
      rw [(Nat.perm_primeFactorsList_mul_of_coprime hab).length_eq, List.length_append]
      exact (ha ho.1 hσ.1).add (hb ho.2 hσ.2)
  · rw [hn, (Nat.perm_primeFactorsList_mul_of_coprime hc).sum_eq, List.sum_append] at hd
    rwa [← Nat.toFinset_factors, List.sum_toFinset _ hs.nodup_primeFactorsList, List.map_id']
  · rwa [hn, hc.primeFactors_mul, sum_union hc.disjoint_primeFactors] at hf

-- Adapted from @para1lel #276900 (euler74 and the maximum-removal proof of telescope74).
set_option maxHeartbeats 750000 in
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

set_option maxHeartbeats 750000 in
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

set_option maxHeartbeats 750000 in
private lemma size91 {n k j K : ℕ} (ho : Odd n) (he : sigma 1 n = K*n)
    (hkj : n.primeFactors.card=k+j) (hd : 2^j ∣ K) : j ≤ k+1 ∧ K ≤ 2*k+2 := by
  have hl (p) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    omega
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p-1) := prod_pos fun p hp => by have := hl p hp; omega
  have h := euler91 ho.pos
  rw [he, mul_comm K, mul_assoc] at h
  have hb := (Nat.mul_le_mul_left 2 (Nat.le_of_mul_le_mul_left h ho.pos)).trans
    (telescope91 _ hl)
  rw [← mul_assoc] at hb
  have hu := Nat.le_of_mul_le_mul_right hb hpos
  have hK : 0 < K*n := he ▸ sigma_pos 1 n ho.pos.ne'
  have hj : j < K := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_of_dvd (Nat.pos_of_mul_pos_right hK) hd)
  omega

set_option maxHeartbeats 750000 in
private lemma prime_sigma {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simp [sigma_one_apply,hp.divisors,hp.ne_one.symm,add_comm]

set_option maxHeartbeats 750000 in
private lemma sqfree_products {t : ℕ} (hs : Squarefree t) :
    sigma 1 t = ∏ r ∈ t.primeFactors, (r+1) := by
  have e := Nat.prod_primeFactors_of_squarefree hs
  conv_lhs => rw [← e]
  rw [isMultiplicative_sigma.map_prod]
  · exact Finset.prod_congr rfl (fun r hr => prime_sigma (Nat.prime_of_mem_primeFactors hr))
  · intro r hr s hs' hn
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hr) (Nat.prime_of_mem_primeFactors hs')).mpr hn

set_option maxHeartbeats 750000 in
private lemma odd_budget {t : ℕ} (hs : Squarefree t) (ho : Odd t) :
    2^t.primeFactors.card ∣ sigma 1 t := by
  rw [sqfree_products hs, ← Finset.prod_const]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr => ?_
  have h := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
  rw [Nat.odd_iff] at h
  omega

set_option maxHeartbeats 750000 in
private lemma odd_terminal {s : ℕ} (hs : Squarefree s) (ho : Odd s) (hd : s ∣ sigma 1 s) : s = 1 := by
  by_contra hn
  obtain ⟨p,hp,hdp⟩ := Nat.exists_prime_and_dvd hn
  have hne : s.primeFactors.Nonempty := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hdp,hs.ne_zero⟩⟩
  have hle := Nat.le_of_dvd (sigma_pos_iff.mpr (Nat.pos_of_ne_zero hs.ne_zero))
    (((Nat.coprime_two_left.mpr ho).pow_left _).mul_dvd_of_dvd_of_dvd (odd_budget hs ho) hd)
  apply (not_lt_of_ge hle)
  rw [sqfree_products hs]
  calc
    _ < ∏ r ∈ s.primeFactors, (2*r) := Finset.prod_lt_prod_of_nonempty
      (fun _ _ => Nat.succ_pos _) (fun r hr => by have := (Nat.prime_of_mem_primeFactors hr).two_le; omega) hne
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.prod_primeFactors_of_squarefree hs]

set_option maxHeartbeats 750000 in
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

/- From a divisor x of the tail, the reduced numerator of C σ(x)/N
produces another divisor. Iteration from one recovers the entire tail. -/
set_option maxHeartbeats 750000 in
private lemma tail_iteration {t C N a l : ℕ} (hs : Squarefree t) (ho : Odd t)
    (hn : 0 < N) (h : C*sigma 1 t*2^l = N*t) (hk : t.primeFactors.card ≤ a) :
    (fun x : ℕ => (C*sigma 1 x) / Nat.gcd (C*sigma 1 x) N)^[a] 1 = t := by
  let f := fun x : ℕ => (C*sigma 1 x) / Nat.gcd (C*sigma 1 x) N
  have hft : f t = t := by
    apply Nat.dvd_antisymm
    · apply (strip_divides hn).mpr
      rw [← h]
      exact dvd_mul_right _ _
    apply ((Nat.coprime_two_right.mpr ho).pow_right l).dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_left hn
    rw [← h,← mul_assoc N (f t)]
    exact mul_dvd_mul ((strip_divides hn).mp (dvd_refl (f t))) (dvd_refl _)
  have hmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : f x ∣ f y := by
    have sy := hs.squarefree_of_dvd dy
    obtain ⟨z,rfl⟩ := d
    have hh : C*sigma 1 x ∣ C*sigma 1 (x*z) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul sy)]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
    exact (strip_divides hn).mpr (hh.trans ((strip_divides hn).mp (dvd_refl _)))
  have fixed (x : ℕ) (dx : x ∣ t) (e : f x = x) : x = t := by
    obtain ⟨s,he⟩ := dx
    have hsf : Squarefree (x*s) := he ▸ hs
    have hd : C*sigma 1 x ∣ N*x := (strip_divides hn).mp (dvd_of_eq e)
    have xpos := Nat.pos_of_ne_zero hsf.of_mul_left.ne_zero
    have hmul : N*x*s = C*sigma 1 x*(sigma 1 s*2^l) := by
      rw [he, isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hsf)] at h
      rw [mul_assoc, ← h]; ring
    have hdiv : s ∣ sigma 1 s := by
      have hcx := Nat.pos_of_ne_zero (show C*sigma 1 x ≠ 0 from left_ne_zero_of_mul
        (show C*sigma 1 x*(sigma 1 s*2^l) ≠ 0 by rw [← hmul]; exact mul_ne_zero (mul_ne_zero hn.ne' xpos.ne') hsf.of_mul_right.ne_zero))
      have hos := ho.of_dvd_nat (show s ∣ t by rw [he];exact dvd_mul_left _ _)
      apply ((Nat.coprime_two_right.mpr hos).pow_right l).dvd_of_dvd_mul_right
      apply Nat.dvd_of_mul_dvd_mul_left hcx
      rw [← hmul]
      exact Nat.mul_dvd_mul hd (dvd_refl _)
    rw [he, odd_terminal hsf.of_mul_right (ho.of_dvd_nat (by rw [he];exact dvd_mul_left _ _)) hdiv, mul_one]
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
  obtain ⟨dx,df,he⟩ := iter a
  rcases he with he|he
  · exact he
  have hx := hs.squarefree_of_dvd dx
  have eq := Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono dx hs.ne_zero) (hk.trans he)
  exact (Nat.prod_primeFactors_of_squarefree hx).symm.trans
    ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) eq).trans (Nat.prod_primeFactors_of_squarefree hs))

set_option maxHeartbeats 750000 in
private lemma budget91 {K h t : ℕ} (ho : Odd (h*t)) (hs : Squarefree t) (hc : h.Coprime t)
    (hk : 0<K) (he : sigma 1 (h*t)=K*(h*t)) (hke : Even K)
    (hcap : K ≤ 2*h.primeFactors.card+2) (ht : t.primeFactors.card ≤ h.primeFactors.card+1) :
    ∃ b : ℕ, Odd b ∧ b ≤ h.primeFactors.card+1 ∧ 2^t.primeFactors.card*b ≤ K ∧
      2^(K.factorization 2)*b = K ∧
      (fun x : ℕ => (sigma 1 h*sigma 1 x) / Nat.gcd (sigma 1 h*sigma 1 x)
        (2^(2*h.primeFactors.card+2)*b*h))^[h.primeFactors.card+1] 1 = t := by
  let e := K.factorization 2
  let b := K / 2^e
  have hd : 2^e ∣ K := (Nat.prime_two.pow_dvd_iff_le_factorization hk.ne').mpr le_rfl
  have hr : 2^e*b=K := Nat.mul_div_cancel' hd
  have hb : Odd b := by
    rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
    intro hw
    have hmore : 2^(e+1) ∣ K := by
      rw [pow_succ,← hr];exact Nat.mul_dvd_mul_left _ hw
    have hm : e+1 ≤ e := (Nat.prime_two.pow_dvd_iff_le_factorization hk.ne').mp hmore
    omega
  have he1 : 1 ≤ e := (Nat.prime_two.pow_dvd_iff_le_factorization hk.ne').mp
    (by rw [pow_one]; exact even_iff_two_dvd.mp hke)
  have h2 := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<2) he1)
  rw [hr,pow_one] at h2
  have hbp := hb.pos
  have hec : e ≤ 2*h.primeFactors.card+2 := le_trans
    ((Nat.lt_two_pow_self (n := e)).le.trans (Nat.le_of_dvd hk hd)) hcap
  have hot := ho.of_dvd_nat (dvd_mul_left t h)
  have d : 2^t.primeFactors.card ∣ K := by
    apply ((Nat.coprime_two_left.mpr ho).pow_left _).dvd_of_dvd_mul_right
    rw [← he,isMultiplicative_sigma.map_mul_of_coprime hc]
    exact dvd_mul_of_dvd_right (odd_budget hs hot) _
  refine ⟨b,hb,by omega,?_,hr,?_⟩
  · rw [← hr]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      ((Nat.prime_two.pow_dvd_iff_le_factorization hk.ne').mp d))
  have hhp := (ho.of_dvd_nat (dvd_mul_right h t)).pos
  apply tail_iteration hs hot (by positivity) (l := 2*h.primeFactors.card+2-e) _ ht
  rw [← isMultiplicative_sigma.map_mul_of_coprime hc,he,← hr]
  calc
    _ = (2^e * 2^(2*h.primeFactors.card+2-e))*b*h*t := by ring
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le hec]

def H1 : Prop :=
  ∃ B : ℕ, ∀ h : ℕ, Odd h → (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) →
    let k := h.primeFactors.card
    let t := (fun x : ℕ => (sigma 1 h*sigma 1 x) / Nat.gcd (sigma 1 h*sigma 1 x)
      (2^(2*k+2)*h))^[k+1] 1
    Squarefree t → h.Coprime t → Odd t →
    h*t ≤ ((2*k+2)*(2*k+1)+1)^(2^((2*k+1)*2)) →
    Odd (k+t.primeFactors.card) → Odd (h*t).primeFactorsList.length →
    (h.primeFactorsList.sum + ∑ p ∈ t.primeFactors,p) ∣ h*t →
    ((∑ p ∈ h.primeFactors,p) + ∑ p ∈ t.primeFactors,p) ∣ h*t →
    ∀ K ∈ Icc 2 (2*k+2), 2^t.primeFactors.card ≤ K → 2^(K.factorization 2)=K →
      sigma 1 h*sigma 1 t = K*(h*t) → k ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ h : ℕ, Odd h → (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) →
    let k := h.primeFactors.card
    ∀ b ∈ Icc 3 (k+1), Odd b →
    let t := (fun x : ℕ => (sigma 1 h*sigma 1 x) / Nat.gcd (sigma 1 h*sigma 1 x)
      (2^(2*k+2)*b*h))^[k+1] 1
    Squarefree t → h.Coprime t → Odd t →
    h*t ≤ ((2*k+2)*(2*k+1)+1)^(2^((2*k+1)*2)) →
    Odd (k+t.primeFactors.card) → Odd (h*t).primeFactorsList.length →
    (h.primeFactorsList.sum + ∑ p ∈ t.primeFactors,p) ∣ h*t →
    ((∑ p ∈ h.primeFactors,p) + ∑ p ∈ t.primeFactors,p) ∣ h*t →
    ∀ K ∈ Icc 2 (2*k+2), Even K → 2^t.primeFactors.card*b ≤ K → 2^(K.factorization 2)*b=K →
      sigma 1 h*sigma 1 t = K*(h*t) → k ≤ B

set_option maxHeartbeats 1250000 in
theorem main : H1 → H2 → OMA.R_oeis_a114888_R1.H1 := by
  rintro ⟨B,h1⟩ ⟨C,h2⟩
  apply finite91 (B := max B C)
  rintro n ⟨ho,_,hn,⟨K,hK⟩,hd,hf⟩
  rw [mul_comm n] at hK
  have hk : 0<K := Nat.pos_of_ne_zero (left_ne_zero_of_mul
    (show K*n ≠ 0 by rw [← hK]; exact (sigma_pos_iff.mpr ho.pos).ne'))
  obtain ⟨h,t,rfl,hh,hs,hc,hp,hcard⟩ := split91 hn
  obtain ⟨heven,hj,hm,hs1,hs2⟩ := sums91 ho hK rfl hc hs hd hf
  have hot := ho.of_dvd_nat (dvd_mul_left t h)
  have hoh := ho.of_dvd_nat (dvd_mul_right h t)
  have he := hK
  rw [isMultiplicative_sigma.map_mul_of_coprime hc] at he
  have dd : 2^t.primeFactors.card ∣ K := by
    apply ((Nat.coprime_two_left.mpr ho).pow_left _).dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_mul_of_dvd_right (odd_budget hs hot) _
  obtain ⟨hl,hu⟩ := size91 ho hK hcard dd
  have hnlim := cap91 (k := h.primeFactors.card) ho hk hK (by omega) hu
  refine ⟨h.primeFactors.card,?_,hnlim⟩
  obtain ⟨b,hb,hb1,hb2,hb3,ht⟩ := budget91 ho hs hc hk hK heven hu hl
  have hmem : K ∈ Icc 2 (2*h.primeFactors.card+2) := mem_Icc.mpr ⟨by obtain ⟨a,ha⟩ := heven;omega,hu⟩
  rw [hcard] at hj
  by_cases hb0 : b=1
  · subst b
    simp only [mul_one] at ht hb2 hb3
    specialize h1 h hoh hp
    dsimp only at h1
    rw [ht] at h1
    exact (h1 hs hc hot hnlim hj hm hs1 hs2 K hmem hb2 hb3 he).trans (le_max_left _ _)
  · have hlb : 3 ≤ b := by rw [Nat.odd_iff] at hb;omega
    specialize h2 h hoh hp b (mem_Icc.mpr ⟨hlb,hb1⟩) hb
    dsimp only at h2
    rw [ht] at h2
    exact (h2 hs hc hot hnlim hj hm hs1 hs2 K hmem heven hb2 hb3 he).trans (le_max_right _ _)

end OMA.R_oeis_a114888_R1_H1_R1

