import OMAReductions.R_oeis_a323653_R1

/-!
# A323653, mixed composite multipliers

Antti Karttunen's question, following @baenregod (#125650). The difficulty
with valuations was noted by @sbkoth (#1808564) and @xav999 (#2245366).
The rational approximation lemmas adapt @para1lel #277284 and #276023.

Write the multiperfect number as b u with b supported on the primes of d
and u coprime to d. A telescope gives d ≤ 2(ω(u)+1). The two parts admit
different cuts. For b all primes are small, hence replacing any local
inverse abundancy by its limit strictly decreases the product. For u the
largest limiting prime cannot divide the numerator or d b. Thus both cuts
are exact. This makes the first obstruction finite for each fixed u.

For the second obstruction the integral ratio σ(db)/σ(b) gives a third
cut. For p^c exactly dividing d and p^a exactly dividing b, put
L = p^c σ(p^a), C = σ(p^(a+c)). The approximation to L/C by 1 is strict
and has error at most d/C. A denominator gap then bounds the full σ(db)
in terms of d alone. Hence the second search is finite for fixed ω(u).
Both uniform exclusions remain open.
-/

namespace OMA.R_oeis_a323653_R1_H2_R1
open Finset ArithmeticFunction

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


-- Adapted from @para1lel #277284 (Limit, Prefix and Fixed), following #276023.
-- Approximate inverse abundancy by the exact block, its limit, or one.
set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 850000 in
private lemma cut92 {m U : ℕ} (hm : 0 < m) (hu : 0 < U) :
    let S := m.primeFactors
    let f := fun p => sigma 1 (p^m.factorization p)
    let x := fun p => if p ≤ U then (if f p ≤ U then p^m.factorization p else p-1) else 1
    let y := fun p => if p ≤ U then (if f p ≤ U then f p else p) else 1
    0 < ∏ p ∈ S, y p ∧
      (∏ p ∈ S, y p) ≤ ∏ p ∈ S, (if p ≤ U then p else 1)*(if f p ≤ U then f p else 1) ∧
      |((∏ p ∈ S, x p : ℕ):ℚ)/(∏ p ∈ S, y p : ℕ) - (m:ℚ)/sigma 1 m| ≤ (S.card:ℚ)/U := by
  intro S f x y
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

-- The gap from M / D is too small for two different fractions.
set_option maxHeartbeats 850000 in
private lemma fixed_force96 {a b x y k U D M : ℕ} (ha : 0 < a) (he : M*b=D*a)
    (hD : 0<D) (hy : 0 < y) (hden : (D*k+1)*y ≤ U)
    (hgap : |(x:ℚ)/y - (a:ℚ)/b| ≤ (k:ℚ)/U) : D*x=M*y := by
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hden
  have hb : 0 < b := Nat.pos_of_ne_zero fun h =>
    (Nat.mul_pos hD ha).ne (by rw [← he,h,mul_zero])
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
  omega

set_option maxHeartbeats 850000 in
private lemma prefix96 {u D M : ℕ} (hu : 0 < u) (hd : 0 < D) (hc : D.Coprime u)
    (he : M*sigma 1 u=D*u) (U : ℕ) :
    let S := u.primeFactors
    let f := fun p => sigma 1 (p^u.factorization p)
    let x := fun p => if p ≤ U then (if f p ≤ U then p^u.factorization p else p-1) else 1
    let y := fun p => if p ≤ U then (if f p ≤ U then f p else p) else 1
    D*(∏ p ∈ S, x p) = M*(∏ p ∈ S, y p) → sigma 1 u = ∏ p ∈ S, y p := by
  intro S f x y hxy
  -- The largest prime in a limiting block divides neither D nor any numerator block.
  have hall (p : ℕ) (hp : p ∈ S) (hpU : p ≤ U) : f p ≤ U := by
    by_contra hpf
    let B := S.filter (fun q => q ≤ U ∧ ¬f q ≤ U)
    have hb : B.Nonempty := ⟨p, mem_filter.mpr ⟨hp, hpU, hpf⟩⟩
    let r := B.max' hb
    obtain ⟨hr, hrU, hrf⟩ := mem_filter.mp (show r ∈ B from B.max'_mem hb)
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hdiv : r ∣ D*(∏ q ∈ S, x q) := by
      rw [hxy]
      apply dvd_mul_of_dvd_right
      have hy : y r = r := by simp only [y, if_pos hrU, if_neg hrf]
      exact hy ▸ dvd_prod_of_mem y hr
    have hrd : ¬r ∣ D := hrp.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_primeFactors hr) hc).symm
    have hx := (hrp.dvd_mul.mp hdiv).resolve_left hrd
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
  have hsprod : (∏ p ∈ S, f p) = sigma 1 u :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu.ne').symm
  -- Omitting even one prime strictly decreases the abundancy of the exact blocks.
  have hsmall (p : ℕ) (hp : p ∈ S) : p ≤ U := by
    by_contra hpU
    have hlt : (∏ q ∈ S, q^u.factorization q * y q) < ∏ q ∈ S, x q * f q := by
      apply prod_lt_prod
      · intro q hq
        have hq' := Nat.prime_of_mem_primeFactors hq
        refine Nat.mul_pos (pow_pos hq'.pos _) ?_
        by_cases h : q ≤ U
        · simp only [y, if_pos h, if_pos (hall q hq h)]
          exact (mc_block_ratio hq').1
        · simp [y, h]
      · intro q hq
        by_cases h : q ≤ U
        · simp only [x, y, if_pos h, if_pos (hall q hq h), le_refl]
        · simp only [x, y, if_neg h, mul_one, one_mul]
          exact (mc_block_ratio (Nat.prime_of_mem_primeFactors hq)).2.1
      · refine ⟨p, hp, ?_⟩
        have hp' := Nat.prime_of_mem_primeFactors hp
        have hpe : u.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by
          rw [Nat.support_factorization]; exact hp)
        simp only [x, y, if_neg hpU, mul_one, one_mul, f, sigma_one_apply_prime_pow hp', sum_range_succ]
        exact Nat.lt_add_of_pos_left (sum_pos (fun i _ => pow_pos hp'.pos i)
          (nonempty_range_iff.mpr hpe))
    have hup : (∏ p ∈ S, p^u.factorization p) = u := Nat.prod_factorization_pow_eq_self hu.ne'
    rw [prod_mul_distrib, prod_mul_distrib, hup, hsprod] at hlt
    apply hlt.ne
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [← mul_assoc, ← he, mul_right_comm M, ← hxy, mul_assoc]
  rw [← hsprod]
  refine prod_congr rfl fun p hp => ?_
  simp only [y, if_pos (hsmall p hp), if_pos (hall p hp (hsmall p hp))]

set_option maxHeartbeats 850000 in
private lemma coprime96 {u D M : ℕ} (hu : 0<u) (hd : 0<D) (hc : D.Coprime u)
    (he : M*sigma 1 u=D*u) :
    sigma 1 u ≤ (D*u.primeFactors.card+1)^(2^(u.primeFactors.card*2)) := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^u.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ u.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (D*u.primeFactors.card+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  obtain ⟨hy,hwy,hg⟩ := cut92 hu (lt_of_lt_of_le (by positivity) hU)
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  have hden := (Nat.mul_le_mul_left (D*u.primeFactors.card+1)
    (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))).trans hprod
  have hxy := fixed_force96 hu he hd hy hden hg
  rw [prefix96 hu hd hc he U hxy]
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < D*u.primeFactors.card+1)).trans
    (hden.trans hmax)

-- Complement to the cut argument of @para1lel #277284. All primes are retained,
-- so every limiting block would make the inverse abundancy strictly too small.
set_option maxHeartbeats 850000 in
private lemma smooth_exact96 {b D M U : ℕ} (hb : 0 < b) (hD : 0 < D)
    (hsmall : ∀ p ∈ b.primeFactors, p ≤ U) (he : M*sigma 1 b=D*b) :
    let S := b.primeFactors
    let f := fun p => sigma 1 (p^b.factorization p)
    let x := fun p => if p ≤ U then (if f p ≤ U then p^b.factorization p else p-1) else 1
    let y := fun p => if p ≤ U then (if f p ≤ U then f p else p) else 1
    D*(∏ p ∈ S, x p) = M*(∏ p ∈ S, y p) → sigma 1 b = ∏ p ∈ S, y p := by
  intro S f x y hxy
  have hstrict (q : ℕ) (hq : q ∈ S) : (q-1)*f q < q^b.factorization q * q := by
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hgeom : f q * (q-1) + 1 = q^b.factorization q * q := by
      unfold f
      rw [sigma_one_apply_prime_pow hqp, ← pow_succ]
      simpa only [Nat.sub_add_cancel (show 1 ≤ q from hqp.pos)] using
        geom_sum_mul_add (q-1) (b.factorization q+1)
    rw [mul_comm (q-1), ← hgeom]
    exact Nat.lt_succ_self _
  have hsprod : (∏ p ∈ S, f p) = sigma 1 b :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hb.ne').symm
  have hfull (p : ℕ) (hp : p ∈ S) : f p ≤ U := by
    by_contra hpf
    have hlt : (∏ q ∈ S, x q * f q) < ∏ q ∈ S, q^b.factorization q * y q := by
      apply prod_lt_prod
      · intro q hq
        have hq' := Nat.prime_of_mem_primeFactors hq
        refine Nat.mul_pos ?_ (mc_block_ratio hq').1
        simp only [x, if_pos (hsmall q hq)]
        split
        · exact pow_pos hq'.pos _
        · exact Nat.sub_pos_of_lt hq'.one_lt
      · intro q hq
        simp only [x, y, if_pos (hsmall q hq)]
        split
        · exact le_rfl
        · exact (hstrict q hq).le
      · refine ⟨p, hp, ?_⟩
        simp only [x, y, if_pos (hsmall p hp), if_neg hpf]
        exact hstrict p hp
    have hbp : (∏ p ∈ S, p^b.factorization p) = b := Nat.prod_factorization_pow_eq_self hb.ne'
    rw [prod_mul_distrib, prod_mul_distrib, hbp, hsprod] at hlt
    apply hlt.ne
    symm
    apply Nat.eq_of_mul_eq_mul_left hD
    rw [← mul_assoc, ← he, mul_right_comm M, ← hxy, mul_assoc]
  rw [← hsprod]
  refine prod_congr rfl fun p hp => ?_
  simp only [y, if_pos (hsmall p hp), if_pos (hfull p hp)]

set_option maxHeartbeats 850000 in
private lemma smooth96 {b d u : ℕ} (hb : 0<b) (hd : 1<d) (hu : 0<u)
    (hs : ∀ p : ℕ, p.Prime → p∣b → p∣d) (he : sigma 1 b * sigma 1 u = d*(b*u)) :
    sigma 1 b ≤ (d*u*(b.primeFactors.card+1)+1)^(2^(b.primeFactors.card*2)) := by
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd
  have hD := Nat.mul_pos hd0 hu
  have he' : sigma 1 u * sigma 1 b = d*u*b := by rw [mul_comm, he, mul_assoc, mul_comm u b]
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^b.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ b.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (d*u*(b.primeFactors.card+1)+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  rw [mul_one] at hU
  have hdU : d ≤ U := calc
    d ≤ d*u := Nat.le_mul_of_pos_right _ hu
    _ ≤ d*u*(b.primeFactors.card+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    _ ≤ d*u*(b.primeFactors.card+1)+1 := Nat.le_succ _
    _ ≤ U := hU
  have hsmall (p : ℕ) (hp : p ∈ b.primeFactors) : p ≤ U :=
    (Nat.le_of_dvd hd0 (hs p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))).trans hdU
  obtain ⟨hy,hwy,hg⟩ := cut92 hb (hd0.trans_le hdU)
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  have hden := (Nat.mul_le_mul_left (d*u*(b.primeFactors.card+1)+1)
    (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))).trans hprod
  have hle : d*u*b.primeFactors.card+1 ≤ d*u*(b.primeFactors.card+1)+1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_succ _)) 1
  have hxy := fixed_force96 hb he' hD hy ((Nat.mul_le_mul_right _ hle).trans hden) hg
  rw [smooth_exact96 hb hD hsmall he' hxy]
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < d*u*(b.primeFactors.card+1)+1)).trans
    (hden.trans hmax)

-- For @baenregod's reduction, following @sbkoth #1808564 and @xav999 #2245366.
set_option maxHeartbeats 850000 in
private lemma block_shift96 {p c a : ℕ} (hp : p.Prime) (hc : 0 < c) :
    p ^ c * sigma 1 (p ^ a) < sigma 1 (p ^ (c + a)) ∧
    sigma 1 (p ^ (c + a)) ≤ p ^ c * (sigma 1 (p ^ a) + 1) := by
  have hpos : 0 < ∑ i ∈ range c, p ^ i :=
    sum_pos (fun i _ => pow_pos hp.pos i) ⟨0, mem_range.mpr hc⟩
  have hle : (∑ i ∈ range c, p ^ i) ≤ p ^ c := by
    calc
      _ ≤ (∑ i ∈ range c, p ^ i) * (p - 1) :=
        Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt)
      _ = p ^ c - 1 := geom_sum_mul_of_one_le hp.one_lt.le c
      _ ≤ _ := Nat.sub_le _ _
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, add_assoc c a 1,
    sum_range_add (fun i => p ^ i) c (a + 1)]
  simp_rw [pow_add, ← mul_sum]
  rw [mul_add _ _ 1, mul_one]
  omega

set_option maxHeartbeats 850000 in
private lemma blocks96 {d b : ℕ} (hd : 1 < d) (hb : 0 < b) (hdv : d ∣ b)
    (hs : ∀ p : ℕ, p.Prime → p ∣ b → p ∣ d) :
    let s := d.primeFactors
    let A := fun p => p ^ d.factorization p
    let B := fun p => sigma 1 (p ^ b.factorization p)
    let C := fun p => sigma 1 (p ^ (d.factorization p + b.factorization p))
    (∏ p ∈ s, A p) = d ∧ (∏ p ∈ s, B p) = sigma 1 b ∧
    (∏ p ∈ s, C p) = sigma 1 (d * b) ∧
    (∀ p ∈ s, 0 < A p ∧ 0 < B p ∧ A p * B p < C p ∧ C p ≤ A p * (B p + 1)) := by
  have hd0 : d ≠ 0 := (zero_lt_one.trans hd).ne'
  have heq : b.primeFactors = d.primeFactors := by
    refine Subset.antisymm ?_ (Nat.primeFactors_mono hdv hb.ne')
    intro p h
    obtain ⟨hp, hpb, _⟩ := Nat.mem_primeFactors.mp h
    exact hp.mem_primeFactors (hs p hp hpb) hd0
  dsimp only
  refine ⟨(Nat.prod_primeFactors_pow_factorization hd0).symm, ?_, ?_, ?_⟩
  · rw [isMultiplicative_sigma.multiplicative_factorization _ hb.ne',
      Nat.prod_factorization_eq_prod_primeFactors, heq]
  · rw [isMultiplicative_sigma.multiplicative_factorization _ (mul_ne_zero hd0 hb.ne'),
      Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_mul hd0 hb.ne',
      heq, union_idempotent, Nat.factorization_mul hd0 hb.ne']
    simp only [Finsupp.add_apply]
  · intro p h
    obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp h
    exact ⟨pow_pos hp.pos _, sigma_pos _ _ (pow_ne_zero _ hp.ne_zero),
      block_shift96 hp (hp.factorization_pos_of_dvd hd0 hpd)⟩

-- Approximate each inverse local ratio L/C by one when C is above U.
-- The last implication remembers the equality case of the approximation.
set_option maxHeartbeats 850000 in
private lemma gap96 {L C : ℕ → ℕ} {d U : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, 0<L p ∧ L p<C p ∧ C p≤L p+d) :
    let x := fun p => if C p ≤ U then L p else 1
    let y := fun p => if C p ≤ U then C p else 1
    let X := ∏ p ∈ s,x p
    let Y := ∏ p ∈ s,y p
    let A := ∏ p ∈ s,L p
    let B := ∏ p ∈ s,C p
    0<Y ∧ 0<A ∧ 0<B ∧ A*Y ≤ X*B ∧ U*(X*B) ≤ U*(A*Y) + s.card*d*(Y*B) ∧
      (A*Y=X*B → Y=B) := by
  intro x y
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    obtain ⟨hl,hc,hd⟩ := hs p (mem_insert_self _ _)
    obtain ⟨hy,ha,hb,hm,he,hq⟩ := ih (fun q h => hs q (mem_insert_of_mem h))
    let X := ∏ q ∈ s,x q
    let Y := ∏ q ∈ s,y q
    let A := ∏ q ∈ s,L q
    let B := ∏ q ∈ s,C q
    have hxy : x p ≤ y p := by unfold x y;split <;> omega
    have hyp : 0 < y p := by unfold y;split <;> omega
    have hcp : 0 < C p := by omega
    have hloc : L p*y p ≤ x p*C p := by unfold x y;split <;> simp <;> omega
    have hloc' : U*(x p*C p) ≤ U*(L p*y p)+d*(y p*C p) := by
      unfold x y
      split
      · exact Nat.le_add_right _ _
      · simp only [one_mul,mul_one]; nlinarith
    have hu : U*(X*B) ≤ U*(A*Y)+s.card*d*(Y*B) := he
    have hm' : A*Y ≤ X*B := hm
    have hb' : A ≤ B := prod_le_prod (fun _ _ => Nat.zero_le _) (fun q h => (hs q (mem_insert_of_mem h)).2.1.le)
    simp only [prod_insert hps,card_insert_of_notMem hps]
    refine ⟨Nat.mul_pos hyp hy,Nat.mul_pos hl ha,Nat.mul_pos hcp hb,?_,?_,?_⟩
    · rw [mul_mul_mul_comm, mul_mul_mul_comm (x p)];exact Nat.mul_le_mul hloc hm'
    · change U*(x p*X*(C p*B)) ≤ U*(L p*A*(y p*Y))+(s.card+1)*d*(y p*Y*(C p*B))
      calc
        _ = x p*C p*(U*(X*B)) := by ring
        _ ≤ x p*C p*(U*(A*Y)+s.card*d*(Y*B)) := Nat.mul_le_mul_left _ hu
        _ = U*(x p*C p)*(A*Y) + x p*C p*(s.card*d*(Y*B)) := by ring
        _ ≤ (U*(L p*y p)+d*(y p*C p))*(A*Y) + y p*C p*(s.card*d*(Y*B)) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hloc')
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hxy))
        _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left (d*y p*C p*Y) hb']
    · intro eq
      rw [mul_mul_mul_comm, mul_mul_mul_comm (x p)] at eq
      have hyc : y p = C p := by
        by_contra h
        have hlt : L p*y p < x p*C p := by
          unfold x y at *
          split <;> simp_all
        exact (Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos ha hy)).trans_le
          (Nat.mul_le_mul_left _ hm') |>.ne eq
      have heq : L p*y p = x p*C p := by simp [x,y] at hyc ⊢;split <;> omega
      rw [heq] at eq
      have hx : 0<x p := by unfold x;split <;> omega
      rw [hyc,hq (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hx hcp) eq)]

set_option maxHeartbeats 850000 in
private lemma close96 {v q d X Y U r : ℕ} (hv : 0<v) (hy : 0<Y)
    (hle : d*v*Y ≤ X*(q*v))
    (he : U*(X*(q*v)) ≤ U*(d*v*Y) + r*d*(Y*(q*v)))
    (hu : (r*d*q+1)*Y ≤ U) : d*v*Y = X*(q*v) := by
  by_contra hh
  have hlt : d*Y+1 ≤ X*q := by
    apply Nat.succ_le_of_lt
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le v)
    simpa only [mul_assoc,mul_comm,mul_left_comm] using lt_of_le_of_ne hle hh
  have h1 := Nat.mul_le_mul_left (U*v) hlt
  have h2 := Nat.mul_le_mul_right v hu
  nlinarith only [he,h1,h2,Nat.mul_pos hy hv]

set_option maxHeartbeats 850000 in
private lemma integrality96 {b d : ℕ} (hd : 1<d) (hb : 0<b) (hdv : d∣b)
    (hs : ∀ p : ℕ, p.Prime → p∣b → p∣d) (hint : sigma 1 b ∣ sigma 1 (d*b)) :
    let r := d.primeFactors.card
    sigma 1 (d*b) ≤ (r*d*(2^r*d)+1)^(2^r) := by
  let s := d.primeFactors
  let A := fun p => p ^ d.factorization p
  let B := fun p => sigma 1 (p ^ b.factorization p)
  let C := fun p => sigma 1 (p ^ (d.factorization p + b.factorization p))
  let L := fun p => A p * B p
  obtain ⟨ha,hb',hc,hs'⟩ := blocks96 hd hb hdv hs
  have hL : (∏ p ∈ s,L p) = d * sigma 1 b := by unfold L;rw [prod_mul_distrib,ha,hb']
  have hlocal (p) (hp : p ∈ s) : 0 < L p ∧ L p < C p ∧ C p ≤ L p+d := by
    obtain ⟨h1,h2,h3,h4⟩ := hs' p hp
    have h5 : A p ≤ d := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d p)
    refine ⟨Nat.mul_pos h1 h2,h3,h4.trans ?_⟩
    rw [mul_add,mul_one]; exact Nat.add_le_add_left h5 _
  have hC (p) (hp : p ∈ s) : 0 < C p := (hlocal p hp).1.trans (hlocal p hp).2.1
  obtain ⟨q,hq⟩ := hint
  rw [mul_comm (sigma 1 b)] at hq
  have hv : 0 < sigma 1 b := sigma_pos_iff.mpr hb
  have hqle : q ≤ 2^s.card*d := by
    apply Nat.le_of_mul_le_mul_right _ hv
    rw [←hq,←hc,mul_assoc,←hL,←prod_const,←prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    obtain ⟨h1,h2,_,h4⟩ := hs' p hp
    apply h4.trans
    change A p * (B p + 1) ≤ 2 * (A p * B p)
    rw [mul_left_comm]
    change 0 < B p at h2
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨U,_,hmax,hprod⟩ := product_threshold C (s.card*d*(2^s.card*d)+1) s hC 1 Nat.one_pos
  rw [mul_one] at hmax hprod
  obtain ⟨hy,_,_,hle,he,heq⟩ := gap96 s hlocal
  rw [hL,hc,hq] at hle he heq
  have hu := le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left (s.card*d) hqle) 1)) hprod
  have hy' := heq (close96 hv hy hle he hu)
  rw [hy',← hq] at hprod
  exact (Nat.le_mul_of_pos_left _ (by omega)).trans (hprod.trans hmax)

-- Adapted from @para1lel #276900 (euler74 and the maximum-removal proof of telescope74).
set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 850000 in
private lemma telescope96 (s : Finset ℕ) (hl : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, p) ≤ (s.card+1)*(∏ p ∈ s, (p-1)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · let p := s.max' hn
      have hp : p ∈ s := max'_mem _ hn
      have hsub : s ⊆ Icc 2 p := fun q hq => mem_Icc.mpr ⟨hl q hq, le_max' _ _ hq⟩
      have hc := card_le_card hsub
      rw [Nat.card_Icc] at hc
      have hmax : s.card+1 ≤ p := by have := hl p hp; omega
      have hi := ih (s.erase p) (erase_ssubset hp) (fun q hq => hl q (mem_of_mem_erase hq))
      have hs : p*((s.erase p).card+1) ≤ (s.card+1)*(p-1) := by
        rw [card_erase_of_mem hp, Nat.sub_add_cancel (card_pos.mpr hn)]
        nlinarith only [hmax, show p-1+1 = p by omega]
      rw [← mul_prod_erase _ _ hp, ← mul_prod_erase _ (fun p => p-1) hp]
      refine (Nat.mul_le_mul_left p hi).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hs
    · simp [not_nonempty_iff_eq_empty.mp hn]

set_option maxHeartbeats 850000 in
private lemma multiplier96 {b d u : ℕ} (hb : 0<b) (hu : 0<u) (hd : 1<d)
    (hco : b.Coprime u) (hs : ∀ p : ℕ, p.Prime → p∣b → p∣d)
    (he : sigma 1 b * sigma 1 u = d*(b*u)) :
    b.primeFactors.card ≤ d.primeFactors.card ∧ d ≤ 2*(u.primeFactors.card+1) := by
  have hn := Nat.mul_pos hb hu
  have h1 : b.primeFactors.card ≤ d.primeFactors.card := by
    apply card_le_card
    intro p hp
    obtain ⟨hpp,hpb,_⟩ := Nat.mem_primeFactors.mp hp
    exact hpp.mem_primeFactors (hs p hpp hpb) (by omega)
  refine ⟨h1,?_⟩
  have h2 : d ≤ (b*u).primeFactors.card+1 := by
    have hl (p) (hp : p ∈ (b*u).primeFactors) := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpos : 0 < ∏ p ∈ (b*u).primeFactors, (p-1) := prod_pos fun p hp => by have := hl p hp; omega
    apply Nat.le_of_mul_le_mul_right _ hn
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [←he,← isMultiplicative_sigma.map_mul_of_coprime hco]
    refine (euler91 hn).trans ?_
    rw [mul_comm _ (b*u),mul_assoc (b*u) ((b*u).primeFactors.card+1)]
    exact Nat.mul_le_mul_left _ (telescope96 _ hl)
  rw [Nat.primeFactors_mul hb.ne' hu.ne'] at h2
  have h3 := card_union_le b.primeFactors u.primeFactors
  have h4 : 2*d.primeFactors.card ≤ d := by
    have h5 (k : ℕ) : 2*k ≤ 2^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ];cases k <;> omega
    apply (h5 _).trans
    rw [←prod_const]
    calc
      _ ≤ ∏ p ∈ d.primeFactors, p^d.factorization p := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have hx := Nat.prime_of_mem_primeFactors hp
        exact hx.two_le.trans (Nat.le_self_pow (hx.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).ne' p)
      _ = d := Nat.prod_factorization_pow_eq_self (by omega)
  omega

set_option maxHeartbeats 850000 in
private lemma self96 {n : ℕ} (hn : 0<n) : n ≤ sigma 1 n := by
  rw [sigma_one_apply]
  exact single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl n,hn.ne'⟩)

def H1 : Prop :=
  ∀ u : ℕ, 0<u →
    let k := u.primeFactors.card
    ∀ d ∈ Icc 2 (2*(k+1)), ¬d.Prime → (¬∃ p j : ℕ, p.Prime ∧ d=p^j) → d.Coprime u →
    let r := d.primeFactors.card
    ∀ b ∈ Icc 1 ((d*u*(r+1)+1)^(2^(r*2))), b.Coprime u →
      (∀ p : ℕ, p.Prime → p∣b → p∣d) → ¬d∣b →
      u ≤ (d*b*k+1)^(2^(k*2)) → sigma 1 b * sigma 1 u ≠ d*(b*u)

def H2 : Prop :=
  ∀ k : ℕ, ∀ d ∈ Icc 2 (2*(k+1)), ¬d.Prime → (¬∃ p j : ℕ, p.Prime ∧ d=p^j) →
    let r := d.primeFactors.card
    let T := (r*d*(2^r*d)+1)^(2^r)
    ∀ b ∈ Icc 1 T, d∣b → (∀ p : ℕ, p.Prime → p∣b → p∣d) →
      sigma 1 (d*b) ≤ T → sigma 1 b ∣ sigma 1 (d*b) →
      ∀ u ∈ Icc 1 ((d*b*k+1)^(2^(k*2))), u.primeFactors.card=k → (d*b).Coprime u →
        sigma 1 b * sigma 1 u ≠ d*(b*u)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a323653_R1.H2 := by
  intro h1 h2 b u d hn hd hnp hpp hbu hdu hs he
  change sigma 1 b * sigma 1 u = d*(b*u) at he
  have hb : 0<b := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hu : 0<u := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hd' : 0<d := by omega
  have hco := hdu.mul_left hbu
  obtain ⟨hr,hk⟩ := multiplier96 hb hu hd hbu hs he
  have hm := mem_Icc.mpr (show 2≤d ∧ d≤2*(u.primeFactors.card+1) from ⟨hd,hk⟩)
  have hu' := (self96 hu).trans (coprime96 hu (Nat.mul_pos hd' hb) hco
    (show sigma 1 b * sigma 1 u = d*b*u by rw [he,mul_assoc]))
  by_cases hdv : d∣b
  · refine ⟨hdv,fun hint => ?_⟩
    have ht := integrality96 hd hb hdv hs hint
    have hbt := (Nat.le_mul_of_pos_left b hd').trans ((self96 (Nat.mul_pos hd' hb)).trans ht)
    exact h2 _ d hm hnp hpp b (mem_Icc.mpr ⟨hb,hbt⟩) hdv hs ht hint u
      (mem_Icc.mpr ⟨hu,hu'⟩) rfl hco he
  · exfalso
    have hB := (self96 hb).trans (smooth96 hb hd hu hs he)
    apply h1 u hu d hm hnp hpp hdu b _ hbu hs hdv hu' he
    apply mem_Icc.mpr
    refine ⟨hb,hB.trans ?_⟩
    gcongr <;> omega

end OMA.R_oeis_a323653_R1_H2_R1

